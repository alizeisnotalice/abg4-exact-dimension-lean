"""Propose the first 32 actual R42 cells for exact slope replay."""
from fractions import Fraction
import json

import numpy as np

from abg4_adaptive_quadtree import SOURCE, proposed_roots
from interval_cell import PI, enclosure, interval, trig_table, trig_tiles
from verify_periodic import branch_slab, compile_modes

GRID = 1024
SCALE = 1 << 48


def emit():
    source = json.loads((SOURCE / "seed.json").read_text())
    level, *weights = map(lambda x: Fraction(str(x)), source["parameters"])
    modes = compile_modes(source["shells"], weights, "triangular")
    rows = np.zeros(32, dtype=np.int64)
    cols = np.arange(32)
    guesses = proposed_roots(modes, level, GRID, rows, cols)
    cosine, sine = trig_table(GRID, .5)
    trigs = trig_tiles(modes, GRID, rows, cols, cosine, sine)
    slab, _ = branch_slab(modes, level, guesses, trigs, PI / GRID)
    mid = enclosure(modes, interval(level), guesses, trigs)
    z = np.rint(guesses * SCALE).astype(np.int64)
    lo = np.floor(slab.lo * SCALE).astype(np.int64)
    hi = np.ceil(slab.hi * SCALE).astype(np.int64)
    mlo = np.floor(mid.lo * SCALE).astype(np.int64)
    mhi = np.ceil(mid.hi * SCALE).astype(np.int64)
    print("module\n\npublic import ABG4.SlopeBlockReplay\n\n@[expose] public section")
    print("namespace ABG4.SlopeBlock32\nopen ABG4.RowReplay")
    print("\ndef cells : List Proposal := [")
    print(",\n".join("  ⟨" + ",".join(str(k) for k in cell) + "⟩"
                     for cell in zip(rows, cols, z, lo, hi, mlo, mhi, strict=True)))
    print("]\n\nend ABG4.SlopeBlock32")


if __name__ == "__main__":
    emit()
