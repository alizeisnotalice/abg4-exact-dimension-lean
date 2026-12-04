"""Enumerate one representative of each opposite pair in a reciprocal shell."""
from math import isqrt


def shell_modes(shells, lattice):
    bound = isqrt(2*max(shells))+2
    result = [[] for _ in shells]
    for i in range(bound+1):
        for j in range(-bound,bound+1):
            if i == 0 and j <= 0:
                continue
            radius = i*i+j*j-(i*j if lattice=="triangular" else 0)
            if radius in shells:
                result[shells.index(radius)].append((i,j))
    return result
