"""Exact rational checks for the local R42 projected model and scaling."""
from fractions import Fraction as Q
from platform import python_version

core = Q(1, 4)
coefficient_window = Q(355, 1000)
assert 2 * core**2 <= coefficient_window**2
assert Q(1, 16) * Q(1, 8) == Q(1, 128)
assert 128 * 10 <= 2048

# These rational fixtures exercise the orientation of the proved scaling law.
for t, lam in [(Q(3, 7), Q(5, 11)), (Q(1, 128), Q(77, 100)), (Q(2), Q(3))]:
    area_pushforward = 1 / t**2
    derivative_normalization = t / (t * lam)
    assert area_pushforward * derivative_normalization == 1 / (t**2 * lam)

print(f"Python {python_version()}")
print(f"Core window squared slack = {coefficient_window**2 - 2 * core**2}")
print(f"Model norm lower endpoint = {Q(1, 16) * Q(1, 8)}")
print(f"Fourier upper estimate = {128 * 10}")
print("Exact rational normalization checks passed for three positive scales.")
