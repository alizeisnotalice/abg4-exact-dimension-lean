"""Outward-enclosed periodic graph entropy using analytic interval operations.

Only binary64 algebra uses machine floating point. Exponential, logarithm,
and trigonometric intervals are obtained from explicit Taylor tails.
"""

import argparse
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
import json
import math
from pathlib import Path

import numpy as np

from lattice_modes import shell_modes


def down(value):
    return np.nextafter(value, -np.inf)


def up(value):
    return np.nextafter(value, np.inf)


@dataclass(slots=True)
class I:
    lo: object
    hi: object

    def __add__(self, other):
        other = interval(other)
        return I(down(self.lo + other.lo), up(self.hi + other.hi))

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + -interval(other)

    def __rsub__(self, other):
        return interval(other) + -self

    def __mul__(self, other):
        other = interval(other)
        aa = self.lo * other.lo
        ab = self.lo * other.hi
        ba = self.hi * other.lo
        bb = self.hi * other.hi
        return I(down(np.minimum(np.minimum(aa, ab), np.minimum(ba, bb))),
                 up(np.maximum(np.maximum(aa, ab), np.maximum(ba, bb))))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = interval(other)
        if np.any((other.lo <= 0) & (other.hi >= 0)):
            raise ValueError(f"division by interval crossing zero: {np.min(other.lo)}, {np.max(other.hi)}")
        return self * I(down(1 / other.hi), up(1 / other.lo))

    def __rtruediv__(self, other):
        return interval(other) / self

    def square(self):
        ll = self.lo * self.lo
        hh = self.hi * self.hi
        crosses = (self.lo <= 0) & (self.hi >= 0)
        return I(np.where(crosses, 0.0, down(np.minimum(ll, hh))), up(np.maximum(ll, hh)))

    def absmax(self):
        return np.maximum(np.abs(self.lo), np.abs(self.hi))

    def __getitem__(self, indices):
        return I(self.lo[indices], self.hi[indices])


def interval(value):
    if isinstance(value, I):
        return value
    if isinstance(value, Q):
        q = float(value)
        if Q(q) == value:
            return I(q, q)
        if Q(q) > value:
            return I(down(q), q)
        return I(q, up(q))
    return I(value, value)


def retaylor(x, terms):
    result = interval(terms[-1])
    for coeff in terms[-2::-1]:
        result = interval(coeff) + x * result
    return result


def atan_small(x, order):
    power = x
    value = Q(0)
    for k in range(order):
        value += power / (2 * k + 1)
        power *= -x * x
    error = abs(power) / (2 * order + 1)
    return value - error, value + error


def pi_interval():
    alo, ahi = atan_small(Q(1, 5), 40)
    blo, bhi = atan_small(Q(1, 239), 40)
    return I(interval(16 * alo - 4 * bhi).lo, interval(16 * ahi - 4 * blo).hi)


PI = pi_interval()
LOG2_X = Q(1, 3)
LOG2_APPROX = sum(2 * LOG2_X ** (2 * i + 1) / (2 * i + 1) for i in range(40))
LOG2_ERR = 2 * LOG2_X ** 81 / (81 * (1 - LOG2_X ** 2))
LOG2 = I(interval(LOG2_APPROX).lo, interval(LOG2_APPROX + LOG2_ERR).hi)


def trig_table(n, shift):
    number = np.arange(2 * n)
    centered = np.where(number > n, number - 2 * n, number)
    x = PI * (interval(centered) / n)
    x2 = x.square()
    cosine = retaylor(x2, [Q((-1) ** k, math.factorial(2 * k)) for k in range(25)])
    sine = x * retaylor(x2, [Q((-1) ** k, math.factorial(2 * k + 1)) for k in range(25)])
    error = interval(Q(4) ** 50 / math.factorial(50)).hi
    return cosine + I(-error, error), sine + I(-error, error)


def exp_interval(x):
    if np.max(x.absmax()) > 32:
        raise ValueError("exponential outside verified input range")
    small = x / 32
    result = retaylor(small, [Q(1, math.factorial(k)) for k in range(19)])
    error = interval(Q(3, math.factorial(19))).hi
    result += I(-error, error)
    for _ in range(5):
        result = result.square()
    return result


def _log_endpoint(x):
    if np.any(x <= 0):
        raise ValueError(f"logarithm not strictly positive: {np.min(x)}")
    _, e = np.frexp(x)
    mantissa = np.ldexp(x, -e + 1)
    a = (interval(mantissa) - 1) / (interval(mantissa) + 1)
    z = a.square()
    value = 2 * a * retaylor(z, [Q(1, 2 * k + 1) for k in range(18)])
    error = interval(2 * Q(1, 3) ** 37 / (37 * (1 - Q(1, 3) ** 2))).hi
    return value + I(-error, error) + LOG2 * (e - 1)


def log_interval(x):
    return I(_log_endpoint(x.lo).lo, _log_endpoint(x.hi).hi)


def sqrt_interval(x):
    lo = down(np.sqrt(x.lo))
    hi = up(np.sqrt(x.hi))
    ll = up(lo * lo)
    hh = down(hi * hi)
    if np.any(ll > x.lo) or np.any(hh < x.hi):
        lo = down(lo)
        hi = up(hi)
        if np.any(up(lo * lo) > x.lo) or np.any(down(hi * hi) < x.hi):
            raise ValueError("square root bracketing check failed")
    return I(lo, hi)


def trig_tube(c, s, radius):
    tube = I(-radius.hi, radius.hi)
    error = (radius.square() / 2).hi
    return c - s * tube + I(-error, error), s + c * tube + I(-error, error)


def weight_abs_upper(i):
    return float(np.max(i.absmax()))


def phase_monomials():
    return [(i, j, k) for i in range(4) for j in range(4 - i) for k in range(4 - i - j)]


@dataclass
class Mode:
    i: int
    j: int
    shell2: int
    a: Q

    def __post_init__(self):
        self.lam = sqrt_interval(interval(self.shell2))
        self.kx = Q(self.i) - Q(self.j, 2)
        self.ky = self.j * sqrt_interval(interval(3)) / 2
        self.expand = {}
        for i, j, k in phase_monomials():
            power = interval(1)
            for _ in range(k):
                power *= -self.lam
            coefficient = (self.i ** i) * (self.j ** j) * self.a
            parity = (i + j) % 4
            self.expand[i, j, k] = interval(coefficient) * power * (-1 if parity in (1, 2) else 1)


def trig_tiles(modes, n, i, j, cosine, sine):
    result = []
    for m in modes:
        index = np.mod(m.i * (2 * i + 1) + m.j * (2 * j + 1), 2 * n)
        result.append((cosine[index], sine[index]))
    return result


def potential(modes, z, trigs_c, radius, keys):
    result = {k: interval(0) for k in keys}
    shell_exponent = {}
    for mode, (c, s) in zip(modes, trigs_c):
        if mode.shell2 not in shell_exponent:
            shell_exponent[mode.shell2] = exp_interval(-mode.lam * z)
        scale = shell_exponent[mode.shell2]
        if radius is not None:
            c, s = trig_tube(c, s, (abs(mode.i) + abs(mode.j)) * radius)
        for k in keys:
            result[k] += scale * mode.expand[k] * (s if (k[0] + k[1]) % 2 else c)
    return result


KEYS0 = [(0, 0, 0), (1, 0, 0), (0, 1, 0)]
KEYS1 = [(0, 0, 1), (1, 0, 1), (0, 1, 1)]
KEYS = phase_monomials()


def tile_f_height(modes, z, trigs, radius):
    # First-order Taylor centered in u,v prevents interval overestimation from
    # summing mode-wise first derivative bounds at every tile.
    p = potential(modes, z, trigs, None, KEYS0)
    width1 = (interval(p[(1, 0, 0)].absmax()) + interval(p[(0, 1, 0)].absmax())) * radius
    width2 = interval(0)
    shell_exponent = {}
    for m in modes:
        if m.shell2 not in shell_exponent:
            shell_exponent[m.shell2] = exp_interval(-m.lam * z)
        width2 += interval(abs(m.a) * (abs(m.i) + abs(m.j)) ** 2) * shell_exponent[m.shell2]
    width = (width1 + width2 * radius.square() / 2).hi
    return p[(0, 0, 0)] + I(-width, width)


def audit_bottom(modes, height, n, batch):
    cosine, sine = trig_table(n, 0.5)
    radius = PI / n
    max_f = -np.inf
    max_fb = -np.inf
    scale_height_bound = interval(Q(0))
    scale_der_bound = interval(Q(0))
    for m in modes:
        momentum = (abs(m.i) + abs(m.j)) ** 2
        scale_height_bound += interval(abs(m.a) * momentum)
        scale_der_bound += interval(abs(m.a) * momentum) * m.lam
    for a in range(0, n, batch):
        x = np.arange(a, min(a + batch, n))[:, None]
        y = np.arange(n)[None, :]
        trigs = trig_tiles(modes, n, x, y, cosine, sine)
        data = potential(modes, interval(0), trigs, None, KEYS0 + KEYS1)
        for sign, keys, second_order in [(1, KEYS0, scale_height_bound), (-1, KEYS1, scale_der_bound)]:
            bound = sign * data[keys[0]] + radius * (
                interval(data[keys[1]].absmax()) + interval(data[keys[2]].absmax())) + radius.square() * second_order / 2
            if sign == 1:
                max_f = max(max_f, float(np.max(bound.hi)))
            else:
                max_fb = max(max_fb, float(np.max(bound.hi)))
    if not max_f < height.lo:
        raise RuntimeError(f"bottom upper {max_f} is greater than D={height.lo}")
    if not max_fb < 1:
        raise RuntimeError(f"derivative positivity not established: {max_fb}")
    return max_f, max_fb


def bisection_float(modes, height, n, i, j):
    phases = [2 * np.pi / n * (k + 0.5) for k in (i, j)]
    terms = np.array([np.cos(m.i * phases[0] + m.j * phases[1]) * float(m.a) for m in modes])
    lambdas = np.array([np.sqrt(m.shell2) for m in modes])[:, None, None]
    hi = np.full(terms.shape[1:], height + sum(float(abs(m.a)) for m in modes))
    lo = np.zeros_like(hi)
    for _ in range(39):
        z = (hi + lo) / 2
        vals = z - height + np.sum(terms * np.exp(-lambdas * z), axis=0)
        pos = vals >= 0
        hi = np.where(pos, z, hi)
        lo = np.where(pos, lo, z)
    return (lo + hi) / 2


def enclosure(modes, height, z0, trigs, radius=None):
    delta = np.full(z0.shape, 1e-9 if radius is None else 2e-3)
    result_lo, result_hi = np.zeros_like(z0), np.zeros_like(z0)
    recorded = np.zeros(z0.shape, dtype=bool)
    for _ in range(12):
        lo = np.maximum(0.0, z0 - delta)
        hi = z0 + delta
        if radius is None:
            v_lo = potential(modes, interval(lo), trigs, None, KEYS0[:1])[(0, 0, 0)]
            v_hi = potential(modes, interval(hi), trigs, None, KEYS0[:1])[(0, 0, 0)]
        else:
            v_lo = tile_f_height(modes, interval(lo), trigs, radius)
            v_hi = tile_f_height(modes, interval(hi), trigs, radius)
        okay = ((interval(lo) - height + v_lo).hi < 0) & ((interval(hi) - height + v_hi).lo > 0)
        result_lo = np.where(okay & ~recorded, lo, result_lo)
        result_hi = np.where(okay & ~recorded, hi, result_hi)
        recorded |= okay
        if np.all(recorded):
            return I(result_lo, result_hi)
        delta = np.where(recorded, delta, 2 * delta)
    raise RuntimeError(f"graph box failed: {sum((~recorded).flat)} {np.max(delta)}")


def wjet(raw, xyz, index, z_first, z_second):
    value = raw[xyz]
    d_i = np.array(index, dtype=int)
    d_z = np.array((0, 0, 1), dtype=int)
    j0 = np.array(xyz, dtype=int)
    first = raw[tuple(j0 + d_i)] + raw[tuple(j0 + d_z)] * z_first
    second = (raw[tuple(j0 + 2 * d_i)] + 2 * raw[tuple(j0 + d_i + d_z)] * z_first
              + raw[tuple(j0 + 2 * d_z)] * z_first.square() + raw[tuple(j0 + d_z)] * z_second)
    return value, first, second


def stress_density_at_midpoint(modes, zpoint, trigs):
    raw = potential(modes, zpoint, trigs, None, KEYS0[1:] + KEYS1[:1])
    p = 1 + raw[(0, 0, 1)]
    u, v = raw[1, 0, 0], raw[0, 1, 0]
    power = p.square() + u.square() - u * v + v.square()
    return (power / p * log_interval(power) - power + 1) / 2


def entropy_hessian(modes, ztile, trigs, radius, derivative_lower, derivative_upper=np.inf):
    raw = potential(modes, ztile, trigs, radius, KEYS)
    raw[(0, 0, 1)] = 1 + raw[(0, 0, 1)]
    p0 = raw[(0, 0, 1)]
    p = I(np.maximum(p0.lo, derivative_lower), np.minimum(p0.hi, derivative_upper))
    if np.any(p.lo > p.hi):
        raise ArithmeticError('empty vertical derivative interval')
    raw[(0, 0, 1)] = p
    uu, vv = raw[(1, 0, 0)], raw[(0, 1, 0)]
    # In normalized triangular physical coordinates use Q=p²+(u-v/2)²+3v²/4.
    horizontal2 = (uu - vv / 2).square() + Q(3, 4) * vv.square()
    power = p.square() + horizontal2
    log_power = log_interval(power)
    a0 = power * log_power / 2
    a1 = (1 + log_power) / 2
    a2 = 1 / (2 * power)
    result = interval(0)
    for i in range(2):
        key = (int(i == 0), int(i == 1), 0)
        z_first = -raw[key] / p
        key_ii = tuple(2 * j for j in key)
        key_iz = (key[0], key[1], 1)
        z_second = -(raw[key_ii] + 2 * raw[key_iz] * z_first + raw[(0, 0, 2)] * z_first.square()) / p
        p0, p1, p2 = wjet(raw, (0, 0, 1), key, z_first, z_second)
        u0, u1, u2 = wjet(raw, (1, 0, 0), key, z_first, z_second)
        v0, v1, v2 = wjet(raw, (0, 1, 0), key, z_first, z_second)
        x0, x1, x2 = u0 - v0 / 2, u1 - v1 / 2, u2 - v2 / 2
        q1 = 2 * (p0 * p1 + x0 * x1 + Q(3, 4) * v0 * v1)
        q2 = 2 * (p1.square() + p0 * p2 + x1.square() + x0 * x2 + Q(3, 4) * (v1.square() + v0 * v2))
        density_second = ((a1 / p - Q(1, 2)) * q2 + a2 * q1.square() / p
                          - 2 * a1 * q1 * p1 / p.square() - a0 * p2 / p.square()
                          + 2 * a0 * p1.square() / (p.square() * p))
        result += interval(density_second.absmax())
    area_factor = sqrt_interval(1 + horizontal2 / p.square())
    return result, float(np.min(p.lo)), float(np.max((horizontal2 / p.square()).hi)), area_factor


def sum_enclosed(values):
    n = values.lo.size
    if not (np.all(np.isfinite(values.lo)) and np.all(np.isfinite(values.hi)) and np.all(values.lo <= values.hi)):
        raise ArithmeticError('invalid interval in summation')
    assert n * 2 ** -53 < 0.25
    a, b = float(np.sum(values.lo)), float(np.sum(values.hi))
    radius = up(up(n * n * 2 ** -50) * weight_abs_upper(values))
    return I(down(a - radius), up(b + radius))


def compile_modes(shells, coefficients, lattice):
    return [Mode(i, j, q, c / len(group))
            for q, group, c in zip(shells, shell_modes(shells, lattice), coefficients)
            for i, j in group]


def certify(shells, coefficients, height, nb, n, batch, quadrant=False):
    modes = compile_modes(shells, coefficients, "triangular")
    height = interval(height)
    bottom, derivative = audit_bottom(modes, height, nb, batch)
    derivative_lower = down(1 - derivative)
    print(f"certified bottom f <= {bottom:.13g}, |D|f <= {derivative:.13g}", flush=True)
    phase_radius = PI / n
    cosine, sine = trig_table(n, 0.5)
    centered_integral, hess_integral, area_sum = interval(0), interval(0), interval(0)
    derivative_graph_lower = np.inf
    slope_squared_upper = 0.0
    root_low, root_high = np.inf, -np.inf
    for a in range(0, n, batch):
        i = np.arange(a, min(a + batch, n))[:, None]
        j = np.arange(n)[None, :]
        trigs = trig_tiles(modes, n, i, j, cosine, sine)
        t0 = bisection_float(modes, (height.lo + height.hi) / 2, n, i, j)
        zcenter = enclosure(modes, height, t0, trigs)
        ztile = enclosure(modes, height, t0, trigs, phase_radius)
        estimate = stress_density_at_midpoint(modes, zcenter, trigs)
        hess, p_lo, slope2, area = entropy_hessian(modes, ztile, trigs, phase_radius, derivative_lower)
        derivative_graph_lower = min(derivative_graph_lower, p_lo)
        slope_squared_upper = max(slope_squared_upper, slope2)
        root_low = min(root_low, float(np.min(ztile.lo)))
        root_high = max(root_high, float(np.max(ztile.hi)))
        centered_integral += sum_enclosed(estimate)
        hess_integral += sum_enclosed(hess)
        area_sum += sum_enclosed(area)
        if (a // batch) % 16 == 0:
            print(f"certifying tile rows {a}–{min(a+batch,n)-1}/{n}, last avg derivative upper {np.mean(hess.hi):.6g}", flush=True)
    centered_integral /= n * n
    mean_hess = hess_integral / (n * n)
    mean_area = area_sum / (n * n)
    quadrature_error = (phase_radius.square() * mean_hess / 6).hi
    integral = centered_integral + I(-quadrature_error, quadrature_error)
    result = {
        "shells": shells,
        "coefficients": [str(c) for c in coefficients],
        "height": [height.lo, height.hi],
        "bottom_grid": nb, "quadrature_grid": n,
        "baseline_potential_upper": bottom,
        "baseline_Df_upper": derivative,
        "midpoint": [centered_integral.lo, centered_integral.hi],
        "average_hessian_upper": mean_hess.hi,
        "periodic_area_factor_interval": [mean_area.lo, mean_area.hi],
        "graph_vertical_derivative_lower": derivative_graph_lower,
        "graph_slope_squared_upper": slope_squared_upper,
        "graph_height_range": [root_low, root_high],
        "quadrature_error": quadrature_error,
        "entropy_interval": [integral.lo, integral.hi],
    }
    print(json.dumps(result, indent=2), flush=True)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--n", type=int, default=192)
    parser.add_argument("--nb", type=int, default=256)
    parser.add_argument("--batch", type=int, default=16)
    parser.add_argument("--shells", type=int, nargs="+", default=[1, 3, 4, 7, 9, 12])
    parser.add_argument("--coeff", nargs="+", default=["18335/10000", "-8470/10000", "-1875/10000", "3611/10000", "-733/10000", "-825/10000"])
    parser.add_argument("--height", default="211/200")
    parser.add_argument("--out", default="certification.json")
    args = parser.parse_args()
    result = certify(args.shells, list(map(Q, args.coeff)), Q(args.height), args.nb, args.n, args.batch)
    Path(args.out).write_text(json.dumps(result, indent=2) + "\n")
