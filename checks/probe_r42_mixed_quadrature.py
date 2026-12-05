"""Directed test of a 256-square midpoint with 128-square derivative enclosures."""

from fractions import Fraction
import inspect
import json
from pathlib import Path
import sys
import time

import numpy as np

from abg4_fourth_expr import FourthExpressions
from abg4_fourth_jet import PINNED, SOURCE, expanded_raw, jet_keys, proposed_roots
from interval_cell import I, PI, enclosure, interval, stress_density_at_midpoint, sum_enclosed, trig_table, trig_tiles
from verify_periodic import branch_slab, compile_modes
import verify_periodic

from abg4_fixed_centered_raw_probe import grouped_span


def grouped_raw(caps):
    token = "(abs(mode.i) + abs(mode.j))*radius"
    source = inspect.getsource(expanded_raw)
    assert source.count(token) == 1
    namespace = dict(expanded_raw.__globals__, max_frequencies=caps)
    exec(compile(source.replace(token, "max_frequencies[mode.shell2]*radius"),
                 "<grouped-span-replay>", "exec"), namespace)
    return namespace[expanded_raw.__name__]


def check_grid(modes, level, grid, evaluator=None):
    radius = PI / grid
    indices = np.indices((grid, grid)).reshape(2, -1)
    cosine, sine = trig_table(grid, .5)
    keys = jet_keys()
    caps = {m.shell2: max(abs(k.i) + abs(k.j) for k in modes if k.shell2 == m.shell2)
            for m in modes}
    raw_enclosure = grouped_raw(caps) if evaluator is not None else None
    lows, highs, mid_lows, mid_highs, verticals = [], [], [], [], []
    midpoint_sum, fourth_sum, fourth_same_raw_sum = interval(0), interval(0), interval(0)
    for start in range(0, grid**2, 2048):
        i, j = indices[:, start:start + 2048]
        trigs = trig_tiles(modes, grid, i, j, cosine, sine)
        guesses = proposed_roots(modes, level, grid, i, j)
        midpoint = enclosure(modes, interval(level), guesses, trigs)
        tile, vertical = branch_slab(modes, level, guesses, trigs, radius)
        assert np.all((0 < tile.lo) & (tile.lo <= midpoint.lo) & (midpoint.hi <= tile.hi) & (0 < vertical.lo))
        lows.extend(tile.lo)
        highs.extend(tile.hi)
        mid_lows.extend(midpoint.lo)
        mid_highs.extend(midpoint.hi)
        verticals.extend(vertical.lo)
        midpoint_sum += sum_enclosed(stress_density_at_midpoint(modes, midpoint, trigs))
        if evaluator is not None:
            raw = raw_enclosure(modes, level, tile, guesses, trigs, radius, keys)
            fourth_same_raw_sum += sum_enclosed(evaluator(raw, raw[0, 0, 1]))
            fourth_sum += sum_enclosed(evaluator(raw, vertical))
    lo = np.array(lows).reshape(grid, grid)
    hi = np.array(highs).reshape(grid, grid)
    report = {
        "vertical_lower": min(verticals),
        "midpoint_upper": float((midpoint_sum / grid**2).hi),
        "cyclic_overlap_lower": min(overlap_lower(lo, hi, np.roll(lo, 1, axis), np.roll(hi, 1, axis))
                                    for axis in (0, 1)),
    }


    if evaluator is not None:
        report.update(fourth_mean_upper_with_branch_vertical=float((fourth_sum / grid**2).hi),
                      fourth_mean_upper_with_raw_vertical=float((fourth_same_raw_sum / grid**2).hi))
    return lo, hi, np.array(mid_lows).reshape(grid, grid), np.array(mid_highs).reshape(grid, grid), report


def overlap_lower(lo, hi, other_lo, other_hi):
    return float(np.nextafter((np.minimum(hi, other_hi) - np.maximum(lo, other_lo)).min(), -np.inf))


def main():
    start = time.monotonic()
    here = Path(__file__).resolve().parent
    seed = json.loads((SOURCE / "seed.json").read_text())
    level, *weights = map(Fraction, seed["parameters"])
    modes = compile_modes(seed["shells"], weights, "triangular")
    verify_periodic.max_frequencies = {
        m: max(abs(mode.i) + abs(mode.j) for mode in modes if mode.shell2 == m)
        for m in seed["shells"]
    }
    grouped_span(verify_periodic.absolute_tail, "abs(mode.i) + abs(mode.j)")
    evaluator = FourthExpressions(json.loads((here / "fourth-expr-dag.json").read_text()))
    coarse_lo, coarse_hi, _, _, coarse = check_grid(modes, level, 128, evaluator)
    fine_lo, fine_hi, mid_lo, mid_hi, fine = check_grid(modes, level, 256)
    def lift(arr):
        return arr.repeat(2, axis=0).repeat(2, axis=1)
    overlap = overlap_lower(fine_lo, fine_hi, lift(coarse_lo), lift(coarse_hi))
    containment_lower = float(np.nextafter(np.minimum(mid_lo - lift(coarse_lo), lift(coarse_hi) - mid_hi).min(), -np.inf))
    mid_upper = Fraction(-35503, 10**7)
    radius = Fraction(22, 7 * 256)
    fourth_mean_upper = 2500
    error = 7 * radius**4 * fourth_mean_upper / 360
    entropy_upper = mid_upper + error
    original_target = -Fraction(3549, 10**6)
    assert overlap > 0 and Fraction(fine["midpoint_upper"]) < mid_upper
    assert containment_lower > 0, containment_lower
    assert Fraction(coarse["fourth_mean_upper_with_raw_vertical"]) < fourth_mean_upper, coarse
    assert entropy_upper < original_target
    result = dict(inputs=PINNED, python=sys.version.split()[0], numpy=np.__version__, fine=fine, coarse=coarse,
                  parent_child_overlap_lower=overlap, fine_point_parent_containment_lower=containment_lower,
                  exact_fourth_error_upper=str(error),
                  exact_entropy_upper=str(entropy_upper), exact_threshold=str(original_target),
                  exact_slack=str(original_target - entropy_upper), wall_seconds=time.monotonic() - start)
    payload = json.dumps(result, indent=2) + "\n"
    print(payload, end="")


if __name__ == "__main__":
    main()
