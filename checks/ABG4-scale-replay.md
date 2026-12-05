# R42 shell-factorized kernel replay

The optimized Lean replay verifies row 0, columns 0 and 1 of the frozen
\(1024^2\) phase grid. Each actual R42 slab has vertical derivative at least
\(2/5\), each tight midpoint bracket contains a crossing, and the slabs
select the same crossing everywhere along their shared edge. The four
kernel-checked Hessian guards imply strict negativity of the two actual
pure phase second derivatives along every \(C^2\) zero branch in the two slabs.

## Arithmetic and timings

A center partial separates into a sum of products over ten shells. A
horizontal trigonometric moment is shared across all vertical orders, and
the amplitude, height decay and vertical power are shared across horizontal
orders. The pair checks 420 horizontal moments, 120 vertical factors and 112
center enclosures. It checks 38 tile enclosures after adding two outward
\(2^{-48}\) units to each original tile bound. The original slab and tight
midpoint endpoints are retained. The vertical exponential uses a certified
\(1/1024\)-height step, binary powering and a degree-seven Taylor polynomial
for the sub-bin displacement. The uniform local remainder is
\(2(1/128)^8/8!\).

The grid angle is a character of \(\mathbb Z/2048\mathbb Z\). Lean proves the
exact integer-weighted sparse shell reduction, the character convolution
law and the masked grid transform. The sparse shell has at most six residue
buckets. Its fixed-point interval evaluation is sound for all grid indices
and horizontal derivative orders. One kernel-checked 80-bit primitive-root
enclosure suffices to construct the 2,048-entry table. Materialized table
blocks can be verified from their preceding entry using the shared anchor.
The executable table measurement produced 2,048 entries with largest real
or imaginary endpoint gap \(77604\cdot 2^{-80}\).

Each accepted contiguous row block can carry one integer upper sum at the
common scale for each quadrature quantity. `FixedPeriodicSums.upper_append`
composes adjacent blocks by integer addition.
`FixedPeriodicSums.entropy_from_integer_rows` combines completed rows and
the two exact budgets with the existing analytic entropy theorem, given the
pointwise cell derivative bounds.

Lean 4.36.0 on arm64 Darwin with Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` gave these wall times.
The matched comparisons run the same interval inclusion propositions with
the different evaluators. Source check times include Lean startup and use
already compiled imports.

| Check | Original seconds | New seconds |
| --- | ---: | ---: |
| 40 matched height-decay comparisons | 7.82 | 3.20 |
| 12 matched trigonometric comparisons | 2.38 | 2.21 |
| Source check of all 40 optimized height-decay comparisons | | 3.17 |
| Source check of all 46 optimized trigonometric comparisons | | 3.45 |
| Source check of the factored centers | | 7.02 |
| Source check of the slabs, shared edge, midpoint roots and actual Hessians | | 13.33 |

Cumulative Lean type checking in the matched height comparison fell from
8.58 to 0.776 seconds. The matched trigonometric type checking fell from
0.258 to 0.108 seconds. All these timings are single recorded runs.
The preceding rational pair replay spent 309.26 wall seconds on the cache
stage and 14.085 seconds on the final stage. The optimized source imports
the original proposal data and generic checking lemmas. Its imports exclude
`RowReplayPair`, `RowReplayPairProof` and `RowReplayPairGeometry`. The
optimized final Lake target rebuilt in 14.98 seconds with its dependencies
already built.

The 33 audited declarations report only `propext`, `Classical.choice` and
`Quot.sound`.

## Directed coarse and adaptive evidence

The frozen entropy threshold is \(-0.003549\), and the frozen squared-slope
threshold is \(0.6241\). Uniform signed-kernel quadrature at \(512^2\) yielded
an entropy upper endpoint of \(-0.0035476678928707235\).
The adaptive probes use the pinned directed interval arithmetic and local
absolute-kernel midpoint bounds. They weight each accepted leaf by its true
area, check positive vertical derivative and midpoint containment on every
box, and check slab overlap on all mixed-size edges with the periodic
ownership map.

| Refinement rule | Cell evaluations | Leaves | Finest cells | Wall seconds | Entropy upper | Squared-slope upper |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Start at \(128^2\), refine a quarter per level by slope then error | 65,536 | 53,248 | 16,384 | 8.269 | -0.0034455300511870863 | 0.6686936284293055 |
| Start at \(256^2\), refine each unresolved slope enclosure | 132,128 | 115,480 | 41,168 | 16.964 | -0.003515995786662232 | 0.6240991100298069 |

The slope-only strategy certifies the strict geometric target in directed
arithmetic. Its minimum overlap is greater than \(0.00016628\), and its
vertical derivative lower bound is greater than \(0.23972\). Both adaptive
entropy estimates miss the frozen threshold. Their unequal-weight midpoint
upper endpoints already miss the threshold before the Hessian remainder is
added. A fourth-order periodic midpoint estimate with constant \(7a^4/360\)
is verified in Lean. To use that estimate on R42 requires actual fourth
phase derivative enclosures and a two-dimensional quadrature application.

The full-grid exact replay and strict entropy conclusion remain open. The
global trigonometric and row-accumulation interfaces support reusable
certificates across later blocks. They leave per-cell root and jet generation
and verification to those blocks.

## Reproduction

The pinned Lean toolchain, source, proposal data and old file hashes are
listed in `r42-pair-SHA256SUMS` and `r42-fixed-center-SHA256SUMS`.
The directed probes look for this project's `certificates` directory and verify all four input hashes before
loading modules. Python 3.13.18 and NumPy 2.5.4 ran the probes.

```sh
shasum -a 256 -c checks/abg4-scale-replay.sha256
lake build +ABG4.ShellMomentPairProof:olean +ABG4.FixedCharacterGrid:olean +ABG4.FixedPeriodicSums:olean +ABG4.PeriodicPeano4:olean
lake env lean checks/AuditScaleReplay.lean
zsh checks/benchmark_height_exp.sh
zsh checks/benchmark_character_table.sh
lake env lean --run checks/ExportShellMomentPair.lean > checks/r42-pair-shell-cache.tsv
python3 -B checks/generate_shell_moment_cache.py
python3 -B checks/abg4_adaptive_quadtree.py checks/abg4_adaptive_quadtree.json
python3 -B checks/abg4_adaptive_quadtree.py --start-grid 256 --levels 3 --refinement slope checks/abg4_adaptive_slope.json
```

Replay alone uses the embedded Lean integer data. Export and Python
conversion are reproducibility tools for those inputs. Lean checks the
individual enclosures regardless of their source. Time-bearing JSON and
log hashes refer to these recorded runs. Re-running the calculations
reproduces the mathematical fields while recording new timings.
