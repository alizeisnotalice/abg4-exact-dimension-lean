# R42 fourth-order entropy and adaptive slope

## Lean verification

On row 0, columns 0–31 of the frozen \(1024^2\) phase grid, Lean checks
the centered residual, positive height, positive vertical derivative,
and the strict inequality
\[
 \frac{(G_u-G_v/2)^2+(3/4)G_v^2}{G_z^2}<(79/100)^2
\]
throughout each real slab. The 31 neighboring slab intersections are
kernel-checked, and the real roots agree wherever two consecutive cells
meet. The computed values use the original potential and derivative
definitions with the shared certified 80-bit phase anchor. The source
enumerates all 32 exact cell indices.

Checking eight separate four-cell theorems took 62.34 seconds wall
time and 60.21 seconds user time with imports already built. The four-cell
pilot took 6.42 seconds in Lean type checking. A monolithic proposition
over all 32 cells was interrupted after approximately seven minutes
without a result. These timings leave the 132,128-cell adaptive replay
outside the demonstrated kernel workload. No full-grid Lean calculation
was launched.

`IntegerRectSlabs.lean` proves that a coarse slab transfers to each
closed fine tile owned by it, and that neighbor slab overlaps on the
integer grid suffice to glue the actual global zero graph at edges and
corners. Periodic integer-lifted slab data give a periodic graph. The
positive-vertical continuous branch has \(C^4\) regularity by the implicit
function theorem.

`PeriodicTensorPeano4.lean` proves the two-dimensional midpoint bound with
constant \(7a^4/360\) from enclosures of the actual pure fourth partials
on cells of halfwidth \(a\). `R42FourthQuadrature.lean` supplies the actual
R42 endpoint from the conservative finite budgets
\[
  \operatorname{midpointMean}\le -35503/10^7,\qquad
  \operatorname{mean}(M_u+M_v)\le 755 .
\]
The resulting error is at most \(2210791/6629282021376\), and the
conclusion is \(\mathrm{periodMean}(T)<-3549/10^6\). Both signed period
endpoint identities for the derivatives of the density follow from the
periodicity of the selected graph and the actual R42 potential.

`ExprAxisDerivative.lean` proves that the exported finite symbolic
expression evaluates to the actual fourth phase derivative of the
compensated density along a positive-vertical zero branch. Its interval
soundness theorem accepts any sound enclosure of the required raw modal
partials and certifies the resulting enclosure of the actual derivative.
`EntropyTaylorRecurrence.lean` separately verifies the normalized
coefficient recurrences for multiplication, division and logarithm and
the conversion of the fourth density coefficient to a fourth derivative.

The axiom audit covers 19 declarations. The two purely finite cell-index
and neighbor checks have no axioms. Each other declaration uses exactly
`propext`, `Classical.choice` and `Quot.sound`.

## Whole-period directed checks

Two deterministic runs evaluate both phase directions throughout all
65,536 actual \(256^2\) cells. Both use the same pinned directed raw
derivative enclosures, through total order five with degree-two centered
Taylor increments. The normalized-jet run solves each coefficient of the
implicit graph equation by dividing by the positive zeroth vertical jet.
The expression run evaluates the 1,624-node DAG exported from the exact
Lean fourth-derivative expression. Both retain the same midpoint estimate
and periodic slab overlaps.

| Directed calculation | Mean fourth bound upper | Fourth error upper | Entropy upper | Seconds |
| --- | ---: | ---: | ---: | ---: |
| Normalized Taylor coefficients | 754.6368984138479 | 3.327922509740546e-7 | -0.003550023895146343 | 11.08 |
| Exported Lean derivative expression | 341.6283534328036 | 1.506569172199602e-7 | -0.0035502060304800974 | 7.79 |

The midpoint upper bound is \(-0.0035503566873973176\). All intervals
used to select the branch pass the directed midpoint containment,
positive height and vertical derivative checks. The minimum periodic
overlap of the coarse slabs exceeds \(0.00016628848\).

The adaptive geometry replay starts from those same \(256^2\) slabs and
subdivides only cells whose slope enclosure has yet to reach
\((79/100)^2\). Of 132,128 total cell evaluations, 41,168 are at the
finest resolution. It gives squared slope at most
\(0.6240991100298069\) on the complete periodic domain. The additional
parent-child check reports a minimum overlap of \(0.00981234311699397\)
from 256 to 512 and \(0.004998042279687808\) from 512 to 1024, confirming
that the two runs refer to the same root graph. The combined quantitative
whole-period checks are directed Python calculations. Their finite
numeric comparisons still require exact Lean replay to discharge the
hypotheses of the compiled global theorems.

## Reproduction

Use Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
Python 3.13.18 and NumPy 2.5.4. The analytic source and exact replay
consume the existing ABG4 declarations. The Python tools verify the four
frozen input hashes from this project's `certificates` directory before importing them.

```sh
shasum -a 256 -c checks/r42-fourth-SHA256SUMS
lake build +ABG4.SlopeBlock32:olean +ABG4.IntegerRectSlabs:olean +ABG4.R42FourthQuadrature:olean +ABG4.EntropyTaylorRecurrence:olean +ABG4.ExprAxisDerivative:olean
lake env lean checks/AuditFourthAndSlope.lean
python3 -B checks/make_slope_block32.py | diff - ABG4/SlopeBlock32Data.lean
lake env lean --run checks/ExportFourthExpr.lean | diff - checks/fourth-expr-dag.json
python3 -B checks/abg4_fourth_jet.py --grid 256 --block-cells 2048 checks/abg4_fourth_jet.256.json
python3 -B checks/abg4_fourth_expr.py --grid 256 --block-cells 2048 checks/abg4_fourth_expr.256.json
python3 -B checks/abg4_adaptive_parent_overlap.py checks/abg4_adaptive_parent_overlap.json
```

Time-bearing receipt hashes refer to the recorded executions. The source
path and frozen dependencies are listed in `r42-fourth-SHA256SUMS`,
`r42-pair-SHA256SUMS` and `r42-fixed-center-SHA256SUMS`.
