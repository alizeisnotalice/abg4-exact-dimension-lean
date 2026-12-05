"""Probe a bounded adaptive midpoint certificate using the pinned directed engine."""
import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys
import time

import numpy as np

from abg4_coarse_margin import PINNED, SOURCE

for name, digest in PINNED.items():
    if hashlib.sha256((SOURCE / name).read_bytes()).hexdigest() != digest:
        raise RuntimeError(f"unexpected directed source: {name}")
sys.path.insert(0, str(SOURCE))

from interval_cell import I, PI, enclosure, interval, stress_density_at_midpoint, sum_enclosed, trig_table, trig_tiles
from verify_periodic import branch_slab, centered_raw, compile_modes, derivative_shells
import inspect
import verify_periodic


def local_hessian_and_slope():
    """Retain each cell's existing upper bound on the squared slope."""
    source = inspect.getsource(verify_periodic.bounded_density_hessian)
    old = "float(slope2.hi.max())"
    if source.count(old) != 1:
        raise RuntimeError("missing pinned slope accumulator")
    namespace = dict(vars(verify_periodic))
    exec(source.replace(old, "slope2.hi"), namespace)
    return namespace["bounded_density_hessian"]


def proposed_roots(modes, level, grid, i, j):
    """Ordinary floating-point Newton iteration for root proposals only."""
    u = (2 * np.pi / grid) * (i + .5)
    v = (2 * np.pi / grid) * (j + .5)
    z = np.full(i.shape, float(level) + .25)
    shells = sorted({mode.shell2 for mode in modes})
    weight = np.zeros((len(shells), len(i)))
    for mode in modes:
        weight[shells.index(mode.shell2)] += float(mode.a) * np.cos(mode.i*u + mode.j*v)
    rates = np.sqrt(np.asarray(shells))[:, None]
    for _ in range(62):
        modes_at_z = weight * np.exp(-rates * z)
        value = z - float(level) + modes_at_z.sum(axis=0)
        if np.abs(value).max() < 2e-12:
            break
        slope = 1 - (rates * modes_at_z).sum(axis=0)
        z = np.maximum(z - np.clip(value / np.maximum(slope, .04), -.20, .20), -.60)
    return z


def certified_level(modes, higher, level, grid, i, j, block_cells):
    radius = PI / grid
    cosine, sine = trig_table(grid, .5)
    evaluate = local_hessian_and_slope()
    records = {name: [] for name in ("height_lo", "height_hi", "vertical", "slope", "mid_lo", "mid_hi", "error")}
    for start in range(0, len(i), block_cells):
        select = slice(start, start + block_cells)
        ir, jr = i[select], j[select]
        trigs = trig_tiles(modes, grid, ir, jr, cosine, sine)
        guesses = proposed_roots(modes, level, grid, ir, jr)
        midpoint = enclosure(modes, interval(level), guesses, trigs)
        tile, p = branch_slab(modes, level, guesses, trigs, radius)
        if not np.all((0 < tile.lo) & (tile.lo <= midpoint.lo) & (midpoint.hi <= tile.hi) & (0 < p.lo)):
            raise ArithmeticError("midpoint and positive graph slab check failed")
        raw = centered_raw(modes, higher, tile, guesses, trigs, radius, 2)
        hessian, slope2, _ = evaluate(raw, p)
        mid = stress_density_at_midpoint(modes, midpoint, trigs) / grid**2
        error = (hessian * radius.square() / (6 * grid**2)).hi
        values = (tile.lo, tile.hi, p.lo, slope2, mid.lo, mid.hi, error)
        for name, result in zip(records, values, strict=True):
            records[name].append(result)
    return {name: np.concatenate(values) for name, values in records.items()}


def edge_overlap(leaves, finest):
    """Refine only the ownership map so every mixed-size edge is tested."""
    owners = np.full((finest, finest), -1, dtype=np.int32)
    lo_parts, hi_parts = [], []
    start = 0
    for grid, i, j, data in leaves:
        extent = finest // grid
        cells = np.arange(start, start + len(i), dtype=np.int32)
        for u in range(extent):
            for v in range(extent):
                sub = (extent*i + u, extent*j + v)
                if np.any(owners[sub] != -1):
                    raise ArithmeticError("adaptive ownership overlap")
                owners[sub] = cells
        lo_parts.append(data["height_lo"])
        hi_parts.append(data["height_hi"])
        start += len(i)
    if np.any(owners < 0):
        raise ArithmeticError("adaptive ownership gap")
    lo = np.concatenate(lo_parts)[owners]
    hi = np.concatenate(hi_parts)[owners]
    overlap = np.inf
    for axis in (0, 1):
        neighbors = np.roll(owners, 1, axis=axis) != owners
        lower = np.maximum(lo, np.roll(lo, 1, axis=axis))
        upper = np.minimum(hi, np.roll(hi, 1, axis=axis))
        overlap = min(overlap, float(np.nextafter((upper-lower)[neighbors].min(), -np.inf)))
    if overlap < 0:
        raise ArithmeticError(f"mixed-level graph slabs mismatch: {overlap}")
    return overlap


def audit(start_grid, levels, block_cells, refinement):
    seed = json.loads((SOURCE / "seed.json").read_text())
    level, *weights = map(lambda value: Fraction(str(value)), seed["parameters"])
    modes = compile_modes(seed["shells"], weights, "triangular")
    higher = derivative_shells(modes, 2)
    slope_target = Fraction(79, 100)**2
    i, j = np.indices((start_grid, start_grid)).reshape(2, -1)
    stage_sizes, leaves = [], []
    for k in range(levels):
        grid = start_grid * 2**k
        data = certified_level(modes, higher, level, grid, i, j, block_cells)
        refine = np.zeros(i.shape, dtype=bool)
        outside_slope_target = data["slope"] >= interval(slope_target).lo
        unresolved = int(outside_slope_target.sum())
        # Use slope violations first and then the directed midpoint error per cell.
        if k + 1 < levels:
            if refinement == "slope":
                if unresolved > 16384:
                    raise ArithmeticError(f"slope refinement exceeds the 65536-cell work budget: {unresolved}")
                refine = outside_slope_target
            elif len(i) >= 4:
                order = np.lexsort((data["error"], outside_slope_target))
                refine[order[-(len(i)//4):]] = True
        stage_sizes.append({"grid": grid, "checked": int(len(i)),
                            "slope_unresolved": unresolved, "subdivided": int(refine.sum())})
        leaves.append((grid, i[~refine], j[~refine], {name: values[~refine] for name, values in data.items()}))
        if not np.any(refine):
            break
        i = (2*i[refine, None] + np.array([0, 0, 1, 1])).ravel()
        j = (2*j[refine, None] + np.array([0, 1, 0, 1])).ravel()

    minimum_overlap = edge_overlap(leaves, leaves[-1][0])
    center, remainder = interval(0), interval(0)
    slope_upper, vertical_lower = 0., np.inf
    for _, _, _, data in leaves:
        if data["slope"].size == 0:
            continue
        center += sum_enclosed(I(data["mid_lo"], data["mid_hi"]))
        remainder += sum_enclosed(interval(data["error"]))
        slope_upper = max(slope_upper, float(data["slope"].max()))
        vertical_lower = min(vertical_lower, float(data["vertical"].min()))
    error = float(remainder.hi)
    entropy = center + I(-error, error)
    target = -Fraction(3549, 10**6)
    return {
        "source_sha256": PINNED,
        "python": sys.version.split()[0],
        "numpy": np.__version__,
        "block_cells": block_cells,
        "refinement": refinement,
        "stages": stage_sizes,
        "all_cell_evaluations": sum(stage["checked"] for stage in stage_sizes),
        "leaf_count": sum(len(i) for _, i, _, _ in leaves),
        "midpoint": [float(center.lo), float(center.hi)],
        "quadrature_error": error,
        "entropy": [float(entropy.lo), float(entropy.hi)],
        "entropy_shortfall_exact": str(Fraction(float(entropy.hi)) - target),
        "frozen_entropy_pass": Fraction(float(entropy.hi)) < target,
        "slope_squared_upper": slope_upper,
        "frozen_slope_pass": Fraction(slope_upper) < slope_target,
        "vertical_lower": vertical_lower,
        "minimum_overlap": minimum_overlap,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--levels", type=int, choices=(2, 3, 4), default=4)
    parser.add_argument("--start-grid", type=int, choices=(128, 256), default=128)
    parser.add_argument("--refinement", choices=("quarter", "slope"), default="quarter")
    parser.add_argument("--block-cells", type=int, default=2048)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    if args.block_cells < 1 or args.start_grid * 2**(args.levels-1) > 1024:
        parser.error("specify a positive block size and a finest grid at most 1024")
    if args.start_grid == 256 and args.refinement == "quarter":
        parser.error("quarter refinement starts at 128 to bound the workload")
    start = time.monotonic()
    result = audit(args.start_grid, args.levels, args.block_cells, args.refinement)
    result["elapsed_seconds"] = time.monotonic() - start
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))
