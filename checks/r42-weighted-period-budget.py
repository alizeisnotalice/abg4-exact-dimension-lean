"""Exact rational bookkeeping for the two rectangular averaging errors."""
from fractions import Fraction as Q
from platform import python_version

epsilon = Q(1, 2**102)
width = 2 * (Q(1, 4) - Q(1, 2**45))
periods = 32 * epsilon
wave_bound = Q(2**13)
weight_bound = Q(2**12)
derivative_bound = Q(2**30)
published_budget = 2**55 * epsilon

assert 0 <= width <= Q(1, 2)
def primitive_bound(side_length):
    return 2 * wave_bound * periods * (
        weight_bound + derivative_bound * side_length
    ) * side_length

actual_width_bound = primitive_bound(width)
coarser_bound = primitive_bound(Q(1, 2))
assert actual_width_bound <= coarser_bound <= published_budget / 2
assert 2 * coarser_bound <= published_budget

print(f"Python {python_version()}")
print(f"Width upper bound = {Q(1, 2)}")
print(f"Single averaging error / epsilon <= {coarser_bound / epsilon}")
print(f"Two estimated errors / certified P <= {2 * coarser_bound / published_budget}")
