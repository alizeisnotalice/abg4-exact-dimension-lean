# R42 adjacent-cell replay

The sample consists of row 0, columns 0 and 1 of the 1024 by 1024 phase grid. The proposal exporter uses 48-bit dyadic endpoints. The verified arithmetic uses precision 64 unless a proposal is explicitly rounded to precision 48. The calculations are deterministic.

## Replay

```sh
lake build +ABG4.RowReplayPairGeometry:olean
lake build +ABG4.FixedCenterReplaySound:olean
zsh checks/benchmark_row_centers.sh
shasum -a 256 -c checks/r42-pair-SHA256SUMS
shasum -a 256 -c checks/r42-fixed-center-SHA256SUMS
```

Lean 4.36.0 on arm64 Darwin and Mathlib revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` were used.
The Lean replay consumes the embedded rational proposal data. Python is used only
to regenerate proposal input. From the R42 certificate source folder, the
exporter requires these files and SHA-256 digests.

| File | SHA-256 |
| --- | --- |
| seed.json | `7b652baf57d18b9f2dd366a3e80fd216da15d0180d4029400dd6b1ef5fef3d13` |
| interval_cell.py | `548d67f5a8b3d1e44d92d49e27d47bfe8315f11034023374bde68585d6b832cb` |
| verify_periodic.py | `82e8fafc1ca8e6dca9539ac060559382cc2d1ea303f7bd590653f03c7edf427a` |
| lattice_modes.py | `850199b6d33a7b0a49df9594b994350062cfb7464238de352cd4882f2021e121` |

```sh
python -B checks/propose_r42_pair.py /path/to/r42/certificates
lake env lean --run checks/ExportRowReplayPair.lean
```

Python 3.13.18 and NumPy 2.5.4 produced the recorded proposal JSON. The Lean
exporter reproduced the 112 center and 38 tile jet proposal rows byte for byte.

## Results

The two cells use 23 shared trigonometric arguments and 40 exponential
enclosures. The wider slabs and tighter midpoint brackets from the proposal
JSON pass strict kernel-checked comparison. Both slabs have \(G_z\ge 2/5\).
The cells share their root at the edge, and the actual total second derivative
of the density is negative in each phase direction along a C² zero branch in
these slabs. The four Hessian interval guards are checked by the kernel.

The targeted rational cache build took 309.26 seconds of real time, including
the trigonometric and exponential checks and 112 center enclosures. The
subsequent slab, midpoint, tile Hessian and geometry build took 14.085 seconds.
The 14 audited pair declarations use only `propext`, `Classical.choice`, and
`Quot.sound`.

The fixed-point alternative checks the same 112 center entries with one
additional outward \(2^{-48}\) unit on each side. Six entries needed the
enlargement in executable comparison. The targeted kernel build took 5.487
seconds with dependencies already built. The matched 12-entry kernel sample
with identical enlarged outer boxes took 9.01 seconds using rational arithmetic
and 2.75 seconds using the fixed-point evaluator. These timings include Lean
startup.

The fixed-point center evaluator sums integer-weighted trig moments per shell
and then evaluates three rounded products per shell and partial. A larger
replay can share these shell moments across vertical orders, verify tile and
Hessian arithmetic as fixed-point records, and use separate block modules to
preserve accepted proofs across later builds. The full-grid overlap and entropy
aggregate remains open.
