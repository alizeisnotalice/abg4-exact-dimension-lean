"""Check the original adaptive slope leaves against the new coarse entropy slabs."""

from fractions import Fraction
import json
from pathlib import Path
import sys
import time

import numpy as np

from abg4_adaptive_quadtree import (
    PINNED, SOURCE, certified_level, compile_modes, derivative_shells, interval,
)
from probe_r42_mixed_quadrature import check_grid, grouped_span, verify_periodic


def main():
    start = time.monotonic()
    seed = json.loads((SOURCE / 'seed.json').read_text())
    level, *weights = map(Fraction, seed['parameters'])
    modes = compile_modes(seed['shells'], weights, 'triangular')
    verify_periodic.max_frequencies = {
        m: max(abs(mode.i) + abs(mode.j) for mode in modes if mode.shell2 == m)
        for m in seed['shells']
    }
    original_tail = verify_periodic.absolute_tail
    grouped_span(original_tail, 'abs(mode.i) + abs(mode.j)')
    coarse_lo, coarse_hi, _, _, _ = check_grid(modes, level, 128)
    verify_periodic.absolute_tail = original_tail
    higher = derivative_shells(modes, 2)
    target = interval(Fraction(79, 100)**2).lo
    i, j = np.indices((256, 256)).reshape(2, -1)
    stages = []
    slope_upper = 0.
    for grid in (256, 512, 1024):
        data = certified_level(modes, higher, level, grid, i, j, 2048)
        refine = data['slope'] >= target
        extent = grid // 128
        # Check only the leaves used in the terminal adaptive cover.
        a, b = i[~refine] // extent, j[~refine] // extent
        lo = np.maximum(coarse_lo[a, b], data['height_lo'][~refine])
        hi = np.minimum(coarse_hi[a, b], data['height_hi'][~refine])
        overlap = float(np.nextafter((hi - lo).min(), -np.inf)) if len(a) else None
        if len(a):
            assert overlap > 0
            slope_upper = max(slope_upper, float(data['slope'][~refine].max()))
        stages.append(dict(grid=grid, checked=len(i), leaves=len(a), active=int(refine.sum()),
                           coarse_intersection_lower=overlap))
        i = (2*i[refine, None] + np.array([0, 0, 1, 1])).ravel()
        j = (2*j[refine, None] + np.array([0, 1, 0, 1])).ravel()
    assert i.size == 0 and Fraction(slope_upper) < Fraction(79, 100)**2
    result = dict(inputs=PINNED, python=sys.version.split()[0], numpy=np.__version__,
                  slope_squared_upper=slope_upper, exact_slope_squared_threshold='6241/10000',
                  stages=stages, wall_seconds=time.monotonic() - start)
    payload = json.dumps(result, indent=2) + '\n'
    print(payload, end='')


if __name__ == '__main__':
    main()
