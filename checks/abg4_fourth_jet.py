"""Upper bound the periodic fourth-order midpoint error using directed interval jets."""
import argparse
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import factorial
import json
from pathlib import Path
import sys
import time

import numpy as np

from abg4_adaptive_quadtree import SOURCE, PINNED, proposed_roots

from interval_cell import I, PI, enclosure, exp_interval, interval, log_interval, stress_density_at_midpoint, sum_enclosed, trig_table, trig_tiles
from verify_periodic import branch_slab, compile_modes

ORDERS = range(5)
ZERO = (0, 0, 0)
UNITS = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def add_index(a, b):
    return tuple(u + v for u, v in zip(a, b, strict=True))


def jet_keys():
    return {add_index(add_index(base, (0, 0, k)), tuple(j*t for t in axis))
            for base in (ZERO, *UNITS) for axis in UNITS[:2]
            for j in ORDERS for k in range(5-j)}


def mul_jet(a, b):
    return [sum((a[j] * b[k-j] for j in range(k+1)), interval(0)) for k in ORDERS]


def sq_jet(a):
    return [sum((2 * a[j] * a[k-j] for j in range((k+1)//2)),
                a[k//2].square() if k % 2 == 0 else interval(0)) for k in ORDERS]


def power_jet(a, n):
    if n == 0:
        return [interval(1), *([interval(0)]*4)]
    if n == 1:
        return a
    if n == 2:
        return sq_jet(a)
    return mul_jet(power_jet(a, n-1), a)


def div_jet(a, b):
    q = []
    for k in ORDERS:
        q.append((a[k] - sum((b[j] * q[k-j] for j in range(1, k+1)), interval(0))) / b[0])
    return q


def log_jet(a):
    result = [log_interval(a[0])]
    for k in range(1,5):
        convolution = sum((a[j] * (k-j) * result[k-j] for j in range(1,k)), interval(0))
        result.append((a[k] - convolution/k) / a[0])
    return result


def compose_axis(raw, base, axis, t, n):
    # Coefficient [s^n] of sum G_{u^a z^b} s^a t(s)^b / (a! b!).
    # Since t[0]=0, b is at most n-a, and the n-th unknown height
    # coefficient enters only as G_z*t[n].
    powers = [power_jet(t, k) for k in range(n+1)]
    output = interval(0)
    for a in range(n+1):
        for b in range(n-a+1):
            if b == 0 and a != n:
                continue
            if a == 0 and b == 0 and n != 0:
                continue
            index = add_index(add_index(base, (0, 0, b)), tuple(a*t for t in axis))
            output += raw[index] * powers[b][n-a] / (factorial(a)*factorial(b))
    return output


def fourth_density(raw, p):
    raw[0, 0, 1] = p
    total = interval(0)
    for axis in UNITS[:2]:
        t = [interval(0) for _ in ORDERS]
        for n in range(1,5):
            t[n] = -compose_axis(raw, ZERO, axis, t, n) / p
        u,v,z = [[compose_axis(raw, base, axis, t, n) for n in ORDERS] for base in UNITS]
        x = [du - dv/2 for du,dv in zip(u,v,strict=True)]
        q = [p2 + x2 + Fraction(3,4)*v2
             for p2,x2,v2 in zip(sq_jet(z),sq_jet(x),sq_jet(v),strict=True)]
        # H = (Q*log(Q)/G_z-Q+1)/2
        fourth_over = div_jet(mul_jet(q,log_jet(q)),z)[4]
        total += interval(((fourth_over - q[4]) * 12).absmax())
    return total


def shell_moments(modes, trigs, keys):
    table = defaultdict(lambda: interval(0))
    uv = sorted({(i,j) for i,j,_ in keys})
    for mode, (cosine, sine) in zip(modes, trigs, strict=True):
        for i,j in uv:
            power = i+j
            factor = mode.i**i * mode.j**j * (-1 if power % 4 in (1,2) else 1)
            if factor:
                table[mode.shell2,i,j] += factor * (sine if power % 2 else cosine)
    return table


def expanded_raw(modes, level, ztile, guesses, trigs, radius, keys):
    zz = ztile - interval(guesses)
    xy = I(-radius.hi, radius.hi)
    margin_z = interval(zz.absmax())
    boxes = (xy, xy, zz)
    squared = (xy.square(), xy.square(), zz.square())
    center_keys = keys | {add_index(key,a) for key in keys for a in UNITS}
    center_keys |= {add_index(key, add_index(a,b)) for key in keys for a,b in product(UNITS,repeat=2)}
    trigonometric = shell_moments(modes,trigs,center_keys)
    weighted = {}
    lower = {}
    rates = {mode.shell2 : mode.lam for mode in modes}
    weights = {mode.shell2 : mode.a for mode in modes}
    for shell, rate in rates.items():
        decay = exp_interval(-rate*interval(guesses)) * weights[shell]
        lower[shell] = exp_interval(-rate*interval(ztile.lo))
        power = decay
        for k in range(8):
            weighted[shell,k] = power
            power *= -rate
    center = {key: sum((weighted[m,key[2]] * trigonometric[m,key[0],key[1]] for m in rates), interval(0))
              for key in center_keys}
    center[ZERO] += interval(guesses) - interval(level)
    center[0,0,1] += 1
    tails = {key: interval(0) for key in keys}
    for mode in modes:
        span = (abs(mode.i) + abs(mode.j))*radius + mode.lam*margin_z
        margin = lower[mode.shell2] * span.square() * span * abs(mode.a) / 6
        rates_abs = [interval(1)]
        for _ in ORDERS:
            rates_abs.append(rates_abs[-1] * mode.lam)
        for i,j,k in keys:
            weight = abs(mode.i)**i * abs(mode.j)**j
            if weight:
                tails[i,j,k] += margin * weight * rates_abs[k]
    raw = {}
    for key in keys:
        value = center[key]
        for i,u in enumerate(UNITS):
            value += boxes[i] * center[add_index(key,u)]
            value += squared[i] * center[add_index(key,add_index(u,u))] / 2
            for j in range(i):
                value += boxes[i] * boxes[j] * center[add_index(key,add_index(u,UNITS[j]))]
        margin = tails[key].hi
        raw[key] = value + I(-margin,margin)
    return raw


def audit(grid, block, row_limit):
    seed = json.loads((SOURCE / "seed.json").read_text())
    level,*weights = map(lambda v: Fraction(str(v)), seed["parameters"])
    modes = compile_modes(seed["shells"],weights,"triangular")
    radius = PI/grid
    keys = jet_keys()
    cosine,sine = trig_table(grid,.5)
    rows = grid if row_limit is None else min(grid,row_limit)
    i,j = np.indices((rows,grid)).reshape(2,-1)
    Hmean = interval(0)
    Msum = interval(0)
    combined_peak = 0.
    slabs = []
    for start in range(0,len(i),block):
        select = slice(start,start+block)
        ir,jr = i[select],j[select]
        trigs = trig_tiles(modes,grid,ir,jr,cosine,sine)
        guesses = proposed_roots(modes,level,grid,ir,jr)
        midpoint = enclosure(modes,interval(level),guesses,trigs)
        tile,p = branch_slab(modes,level,guesses,trigs,radius)
        if not np.all((0 < tile.lo) & (tile.lo <= midpoint.lo) & (midpoint.hi <= tile.hi) & (0 < p.lo)):
            raise ArithmeticError("midpoint and positive monotone slab check failed")
        slabs.append(tile)
        raw = expanded_raw(modes,level,tile,guesses,trigs,radius,keys)
        magnitude = fourth_density(raw,p)
        combined_peak = max(combined_peak,float(magnitude.hi.max()))
        Msum += sum_enclosed(magnitude)
        Hmean += sum_enclosed(stress_density_at_midpoint(modes,midpoint,trigs))
    Mmean = Msum / len(i)
    Hmean = Hmean / len(i)
    error = float((7*radius.square().square()*Mmean/360).hi)
    periodic_overlap = None
    entropy_upper = None
    if rows == grid:
        lo = np.concatenate([tile.lo for tile in slabs]).reshape(grid,grid)
        hi = np.concatenate([tile.hi for tile in slabs]).reshape(grid,grid)
        periodic_overlap = min(float(np.nextafter((np.minimum(hi,np.roll(hi,1,axis=a))
            - np.maximum(lo,np.roll(lo,1,axis=a))).min(), -np.inf)) for a in (0,1))
        if periodic_overlap < 0:
            raise ArithmeticError("periodic branch slabs mismatch")
        entropy_upper = float((Hmean+I(-error,error)).hi)
    return {"grid": grid, "rows": rows, "cells": len(i), "block_cells": block,
            "python": sys.version.split()[0], "numpy": np.__version__, "source_sha256": PINNED,
            "horizontal_axes": 2, "raw_partial_keys": len(keys),
            "fourth_bound_average_upper": float(Mmean.hi), "fourth_bound_peak": combined_peak,
            "midpoint_upper": float(Hmean.hi), "periodic_overlap_lower": periodic_overlap,
            "fourth_error_upper": error, "entropy_upper": entropy_upper,
            "entropy_threshold_pass": entropy_upper is not None and Fraction(entropy_upper) < -Fraction(3549,10**6)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grid",type=int,choices=(128,256,512),default=128)
    parser.add_argument("--block-cells",type=int,default=4096)
    parser.add_argument("--rows",type=int)
    parser.add_argument("output",type=Path)
    args = parser.parse_args()
    if args.block_cells < 1 or (args.rows is not None and args.rows < 1):
        parser.error("positive block size and row limits are required")
    start = time.monotonic()
    result = audit(args.grid,args.block_cells,args.rows)
    result["wall_seconds"] = time.monotonic()-start
    args.output.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))
