"""Replay the rational half-order angular barrier on 0 <= t <= 1."""
from fractions import Fraction as F

DEN = 100_000_000
A = (61500820, 15759791, 7538525, 4346483, 2744403, 1828482,
     1262230, 893534, 644513, 471696, 349238, 261025, 196631, 1197015)
q = [F(1), *(-F(k, DEN) for k in A), F(0)]
lower = sum(q)
# L(t^j) = (50/41)j^2 t^(j-1) + (3/4-j(j+1))t^j.
residual = [(F(50, 41)*(j+1)**2*q[j+1] + (F(3, 4)-j*(j+1))*q[j])
            * (164*DEN) for j in range(15)]
assert all(a.denominator == 1 for a in residual)
assert all(a < 0 for a in residual[:-1]) and residual[-1] > 0
assert residual[-2]+residual[-1] == -167770
assert lower == F(502807, 50_000_000)
escape = 2/lower/8**12
assert escape == F(390625, 134971226324992) < F(1, 2**28)
print("angular_minimum =", lower)
print("scaled_residual =", [int(a) for a in residual])
print("escape_upper =", escape)
