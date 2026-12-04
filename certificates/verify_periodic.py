"""Certify a proposed positive smooth graph without a flat-bottom sign test."""

import argparse
from fractions import Fraction
import json
from pathlib import Path

import numpy as np

from interval_cell import (
    I, KEYS, PI, compile_modes, enclosure, exp_interval, interval,
    log_interval, potential, sqrt_interval, stress_density_at_midpoint,
    sum_enclosed, trig_table, trig_tiles, wjet,
)
SHELLS = (1, 3, 4, 7, 9, 12, 13, 16, 19, 21)


def absolute_tail(modes, lower, radius, vertical, order, derivative):
    tail = interval(0)
    exponent = {}
    for mode in modes:
        if mode.shell2 not in exponent:
            exponent[mode.shell2] = exp_interval(-mode.lam * interval(lower))
        span = (abs(mode.i) + abs(mode.j)) * radius + mode.lam * interval(vertical)
        power = span.square() * span if order == 3 else span.square()
        magnitude = interval(abs(mode.a)) * (mode.lam if derivative else 1)
        tail += magnitude * exponent[mode.shell2] * power / (6 if order == 3 else 2)
    return tail


def branch_slab(modes, level, z0, trigs, radius):
    zero = (0, 0, 0)
    unit = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    second = [[tuple(a+b for a, b in zip(x, y)) for y in unit] for x in unit]
    add_z = lambda x: (x[0], x[1], x[2] + 1)
    keys = {zero, *unit, *(x for row in second for x in row)}
    keys |= {add_z(x) for x in keys}
    jet = potential(modes, interval(z0), trigs, None, sorted(keys))
    value0 = interval(z0) - interval(level) + jet[zero]
    slope0 = 1 + jet[unit[2]]
    phase = I(-radius.hi, radius.hi)
    for z_factor in (1.05, 1.20, 1.45, 1.8, 2.2, 2.8):
        residual = value0 + phase * (jet[unit[0]] + I(-jet[unit[1]].absmax(), jet[unit[1]].absmax()))
        for i in range(2):
            residual += phase.square() * jet[second[i][i]] / 2
        residual += phase * phase * jet[second[0][1]]
        residual = interval(residual.absmax()) + absolute_tail(modes, z0, radius, 0, 3, False)
        delta = (interval(z_factor) * residual / slope0 + interval(Fraction(1, 10**10))).hi
        zl = np.nextafter(z0 - delta, -np.inf)
        zh = np.nextafter(z0 + delta, np.inf)
        vertical = I(zl, zh) - interval(z0)
        boxes = [phase, phase, vertical]
        p = slope0
        for i in range(3):
            p += boxes[i] * jet[add_z(unit[i])] + boxes[i].square() * jet[add_z(second[i][i])] / 2
            for j in range(i):
                p += boxes[i] * boxes[j] * jet[add_z(second[i][j])]
        tail = absolute_tail(modes, zl, radius, vertical.absmax(), 3, True)
        p += I(-tail.hi, tail.hi)
        inward = np.minimum((interval(z0) - interval(zl)).lo, (interval(zh) - interval(z0)).lo)
        covered = (p.lo > 0) & ((p * interval(inward)).lo > residual.hi)
        if z_factor == 1.05:
            valid = covered.copy()
            out_zlo, out_zhi, out_plo, out_phi = zl.copy(), zh.copy(), p.lo.copy(), p.hi.copy()
        else:
            choose = covered & ~valid
            out_zlo = np.where(choose, zl, out_zlo)
            out_zhi = np.where(choose, zh, out_zhi)
            out_plo = np.where(choose, p.lo, out_plo)
            out_phi = np.where(choose, p.hi, out_phi)
            valid |= covered
        if np.all(valid):
            return I(out_zlo, out_zhi), I(out_plo, out_phi)
    raise RuntimeError(f"failed branch Taylor enclosure for {np.sum(~valid)} tiles; p0>={slope0.lo.min()}")


def derivative_shells(modes, order):
    limit = 4+order
    higher = [(i, j, k) for i in range(limit) for j in range(limit-i)
              for k in range(limit-i-j) if i+j+k >= 4]
    for m in modes:
        for i, j, k in higher:
            parity = -1 if (i+j) % 4 in (1, 2) else 1
            rate = interval(1)
            for _ in range(k):
                rate *= -m.lam
            m.expand[i, j, k] = parity * interval(m.a * m.i**i * m.j**j) * rate
    return higher


def centered_raw(modes, higher, ztile, guesses, trigs, radius, order):
    phase = I(-radius.hi, radius.hi)
    vertical = ztile - interval(guesses)
    center = potential(modes, interval(guesses), trigs, None, KEYS + higher)
    tails = {key: interval(0) for key in KEYS}
    exponential = {}
    for m in modes:
        if m.shell2 not in exponential:
            exponential[m.shell2] = exp_interval(-m.lam * interval(ztile.lo))
        change = (abs(m.i)+abs(m.j))*radius + m.lam*interval(vertical.absmax())
        mode_tail = exponential[m.shell2] * change.square() / 2
        if order == 2:
            mode_tail *= change / 3
        for key in KEYS:
            tails[key] += mode_tail * interval(m.expand[key].absmax())
    raw = {}
    for i, j, k in KEYS:
        key = i, j, k
        margin = tails[key].hi
        jet = (center[key] + phase*center[i+1, j, k] + phase*center[i, j+1, k]
               + vertical*center[i, j, k+1])
        if order == 2:
            jet += (phase.square()*center[i+2, j, k] + phase.square()*center[i, j+2, k])/2
            jet += (phase*phase)*center[i+1, j+1, k]
            jet += (phase*vertical)*center[i+1, j, k+1] + (phase*vertical)*center[i, j+1, k+1]
            jet += vertical.square()*center[i, j, k+2]/2
        raw[key] = jet + I(-margin, margin)
    return raw


def bounded_density_hessian(raw, p):
    raw[0, 0, 1] = p
    uu, vv = raw[1, 0, 0], raw[0, 1, 0]
    horizontal2 = (uu-vv/2).square() + Fraction(3, 4)*vv.square()
    power = p.square() + horizontal2
    log_power = log_interval(power)
    a0 = power * log_power / 2
    a1 = (1 + log_power) / 2
    a2 = 1 / (2 * power)
    result = interval(0)
    for key in [(1, 0, 0), (0, 1, 0)]:
        z_first = -raw[key] / p
        key_ii = tuple(2*j for j in key)
        key_iz = key[0], key[1], 1
        z_second = -(raw[key_ii] + 2*raw[key_iz]*z_first + raw[0, 0, 2]*z_first.square()) / p
        p0, p1, p2 = wjet(raw, (0, 0, 1), key, z_first, z_second)
        u0, u1, u2 = wjet(raw, (1, 0, 0), key, z_first, z_second)
        v0, v1, v2 = wjet(raw, (0, 1, 0), key, z_first, z_second)
        x0, x1, x2 = u0-v0/2, u1-v1/2, u2-v2/2
        q1 = 2*(p0*p1 + x0*x1 + Fraction(3, 4)*v0*v1)
        q2 = 2*(p1.square() + p0*p2 + x1.square() + x0*x2 + Fraction(3, 4)*(v1.square() + v0*v2))
        second = ((a1/p - Fraction(1, 2))*q2 + a2*q1.square()/p - 2*a1*q1*p1/p.square()
                  - a0*p2/p.square() + 2*a0*p1.square()/(p.square()*p))
        result += interval(second.absmax())
    slope2 = horizontal2 / p.square()
    return result, float(slope2.hi.max()), sqrt_interval(1+slope2)


def audit(source, grid, rows, order):
    data = json.loads(source.read_text())
    shells = data["shells"]
    assert tuple(shells) == SHELLS[:len(shells)]
    level, *coefficients = [Fraction(str(value)) for value in data["parameters"]]
    parameters = np.array([float(level), *map(float, coefficients)])
    modes = compile_modes(shells, coefficients, "triangular")
    higher = derivative_shells(modes, order)
    radius = PI / grid
    cosine, sine = trig_table(grid, 0.5)
    proposed = np.empty((grid, grid))
    # Use a floating approximation only to locate candidate roots. A blocked
    # build keeps memory small. No floating approximation is trusted below.
    for start in range(0, grid, rows):
        stop = min(start + rows, grid)
        i = np.arange(start, stop)[:, None]
        j = np.arange(grid)[None, :]
        phi = 2 * np.pi / grid * (i + .5)
        psi = 2 * np.pi / grid * (j + .5)
        coefficient_table = np.zeros((len(shells), stop - start, grid))
        lambdas = np.sqrt(np.asarray(shells))[:, None, None]
        shell_indices = {shell: k for k, shell in enumerate(shells)}
        for mode in modes:
            k = shell_indices[mode.shell2]
            coefficient_table[k] += float(mode.a) * np.cos(mode.i * phi + mode.j * psi)
        z = np.full((stop - start, grid), parameters[0] + .25)
        for _ in range(62):
            amplitude = coefficient_table * np.exp(-lambdas * z)
            value = z - parameters[0] + amplitude.sum(axis=0)
            derivative = 1 - (lambdas * amplitude).sum(axis=0)
            if np.max(np.abs(value)) < 2e-12:
                break
            z -= np.clip(value / np.maximum(derivative, .04), -.20, .20)
            z = np.maximum(z, -.60)
        proposed[start:stop] = z

    heights_lo = np.empty_like(proposed)
    heights_hi = np.empty_like(proposed)
    center_sum = interval(0)
    hessian_sum = interval(0)
    area_sum = interval(0)
    p_min = np.inf
    slope2_max = 0.0
    for start in range(0, grid, rows):
        stop = min(start + rows, grid)
        i = np.arange(start, stop)[:, None]
        j = np.arange(grid)[None, :]
        trigs = trig_tiles(modes, grid, i, j, cosine, sine)
        guesses = proposed[start:stop]
        center = enclosure(modes, interval(level), guesses, trigs)
        tile, p = branch_slab(modes, level, guesses, trigs, radius)
        # Both enclosures must select the graph branch used by the midpoint Hessian.
        if not np.all((tile.lo <= center.lo) & (center.hi <= tile.hi)):
            raise ArithmeticError(f"midpoint graph bracket outside the monotone tile slab: {start}:{stop}")
        p_min = min(p_min, float(p.lo.min()))
        if p_min <= 0:
            raise RuntimeError(f"failed derivative check in rows {start}:{stop}, lower {p_min}")
        heights_lo[start:stop], heights_hi[start:stop] = tile.lo, tile.hi
        raw = centered_raw(modes, higher, tile, guesses, trigs, radius, order)
        hessian, slope2, area = bounded_density_hessian(raw, p)
        slope2_max = max(slope2_max, slope2)
        center_sum += sum_enclosed(stress_density_at_midpoint(modes, center, trigs))
        hessian_sum += sum_enclosed(hessian)
        area_sum += sum_enclosed(area)
        if start % (16 * rows) == 0:
            print(f"verified rows 0:{stop}/{grid}; lower vertical derivative {p_min:.8g}", flush=True)

    # Adjacent phase squares have a common strip of certified monotonicity.
    # Their positive crossings on each shared edge must agree by uniqueness.
    overlap = np.inf
    for axis in (0, 1):
        lo = np.maximum(heights_lo, np.roll(heights_lo, 1, axis=axis))
        hi = np.minimum(heights_hi, np.roll(heights_hi, 1, axis=axis))
        if np.any(lo > hi):
            raise RuntimeError(f"mismatched graph boxes on axis {axis}")
        overlap = min(overlap, float(np.nextafter((hi-lo).min(), -np.inf)))
    quadrature_error = (radius.square() * (hessian_sum / grid**2) / 6).hi
    center = center_sum / grid**2
    entropy = center + I(-quadrature_error, quadrature_error)
    area = area_sum / grid**2
    return dict(shells=shells, level=str(level), coefficients=list(map(str, coefficients)),
                grid=grid, jet_order=order, vertical_derivative_lower=p_min, maximum_slope_squared=slope2_max,
                minimum_overlap=overlap, height_range=[float(heights_lo.min()), float(heights_hi.max())],
                area_factor=[float(area.lo), float(area.hi)], compensated_midpoint=[float(center.lo), float(center.hi)],
                quadrature_error=float(quadrature_error), entropy=[float(entropy.lo), float(entropy.hi)])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("source", type=Path)
    parser.add_argument("--grid", type=int, default=768)
    parser.add_argument("--rows", type=int, default=12)
    parser.add_argument("--jet-order", default=1, type=int, choices=(1, 2))
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    receipt = audit(args.source, args.grid, args.rows, args.jet_order)
    formatted = json.dumps(receipt, indent=2) + "\n"
    args.output.write_text(formatted)
    print(formatted, end="")
