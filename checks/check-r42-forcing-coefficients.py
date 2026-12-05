from fractions import Fraction
from platform import python_version

epsilon = Fraction(1, 2**102)
width = Fraction(1, 2**45)
inverse_sqrt_width = Fraction(5_931_642)
sqrt_epsilon_over_width = Fraction(263_418, 10**14)

numerators = {
    1: 19_787_344,
    3: -9_381_309,
    4: -5_847_249,
    7: 8_671_814,
    12: -1_633_475,
    13: -2_246_900,
    19: 534_629,
    21: 524_175,
}
root_majorants = {
    1: Fraction(1),
    3: Fraction(7, 4),
    4: Fraction(2),
    7: Fraction(8, 3),
    12: Fraction(7, 2),
    13: Fraction(29, 8),
    19: Fraction(35, 8),
    21: Fraction(37, 8),
}

for shell, root in root_majorants.items():
    assert root > 0 and root**2 >= shell

fourier_sum = sum(
    Fraction(abs(numerator), 10**7) * root_majorants[shell]
    for shell, numerator in numerators.items()
)
assert fourier_sum < 9

certified_coefficients = [
    2**34 * epsilon,
    2**38 * epsilon * inverse_sqrt_width,
    2**19 * epsilon * inverse_sqrt_width / width,
    Fraction(2**35, 2**51),
    2**15 * sqrt_epsilon_over_width,
]
squared_majorants = [
    (6 * 2**31 * epsilon)**2,
    (90 * 2**30 * epsilon / width)**2 * 3 * width,
    (23_040 * epsilon / width**2)**2 * 3 * width,
    (36 * 2**30)**2 * epsilon / 2,
    (17_280 / width)**2 * 3 * width * epsilon / 2,
]
print("Python", python_version())
print("Exact Fourier weighted shell majorant", fourier_sum)
for index, (bound, coefficient) in enumerate(
    zip(squared_majorants, certified_coefficients, strict=True), start=1
):
    ratio = bound / coefficient**2
    assert ratio <= 1
    print(f"Squared forcing term {index}, ratio to certified coefficient squared = {ratio}")
forcing = sum(certified_coefficients)
print("Exact combined coefficient F =", forcing)
