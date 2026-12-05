"""Exact rational checks of the marked cap and smoothstep margin."""
from fractions import Fraction as Q
from platform import python_version

outer_half_width = Q(3, 10)
core_half_width = Q(1, 4)
top_height = Q(1, 10)
radius_bound = Q(46, 100)
smoothstep_slope = Q(15, 8)

radius_squared = 2 * outer_half_width**2 + top_height**2
assert radius_squared < radius_bound**2
axis_slope = 2 * outer_half_width * smoothstep_slope / (
    outer_half_width**2 - core_half_width**2
)
top_slope = smoothstep_slope / top_height
assert max(axis_slope, top_slope) <= 50
assert 3 * (3 * 50) ** 2 <= 512**2

print(f"Python {python_version()}")
print(f"Squared enclosing radius = {radius_squared}")
print(f"Squared radius slack = {radius_bound**2 - radius_squared}")
print(f"Horizontal and vertical slope bounds = {axis_slope}, {top_slope}")
