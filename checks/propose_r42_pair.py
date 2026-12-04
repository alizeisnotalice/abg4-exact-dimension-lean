"""Emit untrusted dyadic slab and midpoint proposals for row 0, columns 0 and 1."""

import argparse
import json
from fractions import Fraction
from math import ceil, floor
from pathlib import Path
import sys

import numpy as np


def enclosing_ints(interval, col, bits=48):
    scale = 1 << bits
    return [
        floor(Fraction(float(interval.lo[0, col])) * scale),
        ceil(Fraction(float(interval.hi[0, col])) * scale),
    ]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificates", type=Path)
    args = parser.parse_args()
    sys.path.insert(0, str(args.certificates.resolve()))
    from interval_cell import (PI, bisection_float, compile_modes, enclosure, exp_interval,
                               interval, sqrt_interval, trig_table, trig_tiles)
    from verify_periodic import branch_slab

    seed = json.loads((args.certificates / "seed.json").read_text())
    level, *coefficients = map(Fraction, seed["parameters"])
    modes = compile_modes(seed["shells"], coefficients, "triangular")
    grid = 1024
    row = np.array([[0]])
    cols = np.array([[0, 1]])
    cs, sn = trig_table(grid, 0.5)
    trig = trig_tiles(modes, grid, row, cols, cs, sn)
    candidate = bisection_float(modes, float(level), grid, row, cols)
    midpoint = enclosure(modes, interval(level), candidate, trig)
    slab, _ = branch_slab(modes, level, candidate, trig, PI / grid)
    rows = []
    for j in range(2):
        center = round(Fraction(float(candidate[0, j])) * (1 << 48))
        slab_proposal = enclosing_ints(slab, j)
        exp_center = []
        exp_lower = []
        for shell in seed["shells"]:
            decay = -sqrt_interval(interval(shell))
            for out, height in [(exp_center, center), (exp_lower, slab_proposal[0])]:
                value = exp_interval(decay * interval(Fraction(height, 1 << 48)))
                out.append([shell, floor(Fraction(float(value.lo)) * (1 << 48)),
                            ceil(Fraction(float(value.hi)) * (1 << 48))])
        rows.append({
            "i": 0,
            "j": j,
            "center": center,
            "slab": slab_proposal,
            "midpoint": enclosing_ints(midpoint, j),
            "exp_center": exp_center,
            "exp_lower": exp_lower,
        })
    indices = sorted({m.i * (2*j + 1) + m.j for m in modes for j in range(2)})
    trig_proposals = [[n,
                       floor(Fraction(float(cs[n % (2*grid)].lo)) * (1 << 48)),
                       ceil(Fraction(float(cs[n % (2*grid)].hi)) * (1 << 48)),
                       floor(Fraction(float(sn[n % (2*grid)].lo)) * (1 << 48)),
                       ceil(Fraction(float(sn[n % (2*grid)].hi)) * (1 << 48))]
                      for n in indices]
    print(json.dumps({"bits": 48, "rows": rows, "trig": trig_proposals}, indent=2))



if __name__ == "__main__":
    main()
