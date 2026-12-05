"""Generate dyadic slab proposals for a row segment of the R42 128-square grid."""

import argparse
from fractions import Fraction
import json

import numpy as np

from abg4_adaptive_quadtree import SOURCE, proposed_roots
from abg4_fixed_centered_raw_probe import grouped_span
from interval_cell import PI, trig_table, trig_tiles
import verify_periodic


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--row', type=int, choices=range(128), default=0)
    parser.add_argument('--first', type=int, choices=range(128), default=0)
    parser.add_argument('--count', type=int, default=1)
    args = parser.parse_args()
    if not 0 < args.count <= 128 - args.first:
        parser.error('segment must lie within one 128-square row')
    seed = json.loads((SOURCE / 'seed.json').read_text())
    level, *weights = map(Fraction, seed['parameters'])
    modes = verify_periodic.compile_modes(seed['shells'], weights, 'triangular')
    verify_periodic.max_frequencies = {m: max(abs(k.i)+abs(k.j) for k in modes if k.shell2 == m)
                                       for m in seed['shells']}
    grouped_span(verify_periodic.absolute_tail, 'abs(mode.i) + abs(mode.j)')
    i, j = np.full(args.count, args.row), np.arange(args.first, args.first + args.count)
    guesses = proposed_roots(modes, level, 128, i, j)
    cosine, sine = trig_table(128, .5)
    trigs = trig_tiles(modes, 128, i, j, cosine, sine)
    slab, _ = verify_periodic.branch_slab(modes, level, guesses, trigs, PI/128)
    D = 1 << 48
    rows = zip(i, j, np.rint(guesses*D).astype(np.int64), np.floor(slab.lo*D).astype(np.int64),
               np.ceil(slab.hi*D).astype(np.int64), strict=True)
    print('module\n\npublic import ABG4.FixedR42Parent\n\n@[expose] public section\n')
    print('namespace ABG4.FixedR42ParentPilot\nopen ABG4.RowReplay\n')
    print('def proposals : List Proposal := [')
    print(',\n'.join('  ⟨' + ','.join(map(str, row)) + ',0,0⟩' for row in rows))
    print(']\n\nend ABG4.FixedR42ParentPilot')


if __name__ == '__main__':
    main()
