# Fourth phase derivatives of the R42 entropy density

`ABG4.ExprAxisDerivative.H_line_fourth` identifies the fourth derivative
along either phase coordinate with the corresponding expression
`fourthExpr`. The theorem assumes a $C^2$ zero graph and positive
vertical derivative at the evaluation point. The chain rule and local
positivity give the two additional derivatives of the explicit Hessian.
`H_line_fourth_box` proves that a successful exact Lean interval replay for
the expression bounds the actual derivative. Both theorems, the structural
chain rule, and the guard lemmas audited here depend on `propext`,
`Classical.choice`, and `Quot.sound`.

The JSON export contains 1,624 distinct nodes shared across both axes.
Its `u` and `v` fields are zero-based output node indices. An `arg` node
contains phase-U, phase-V, and height derivative orders. A `rat` node
contains integer numerator and positive denominator. All other arguments
are node indices smaller than the index of their parent. Each output uses
35 distinct raw partials and requires total order at most five. Expanding
the shared JSON table produced exactly the same nested arrays as a direct
prefix export of the Lean expressions.

The directed Python comparison reused the normalized jet runner's pinned
R42 parameters, cell slabs, order-five raw enclosures, and periodic fourth
error coefficient $7r^4/360$, where $r=\pi/256$. It replaced only the
fourth derivative evaluator. The $256\times256$ run returned the upper
bound $751248693954673/2199023255552<342$ for the cell mean of
$\sup|\partial_u^4 H|+\sup|\partial_v^4 H|$. The resulting entropy upper
endpoint was $-8186217756650831/2305843009213693952$, strictly below
$-3549/10^6$. The normalized evaluator's existing receipt gives
$754.6368984138479$ for the same mean and uses the same midpoint and slab
bounds. These grid-wide comparisons use outward-rounded binary64
intervals in the pinned Python engine. The grid-wide arithmetic remains
outside the Lean kernel.

Run these commands from the workspace root with Lean 4.36.0, Python
3.13.18, and NumPy 2.5.4.

```sh
lake build +ABG4.ExprAxisDerivative:olean
lake env lean checks/AuditFourthExpr.lean
lake env lean --run checks/ExportFourthExpr.lean | cmp - checks/fourth-expr-dag.json
python3 -B checks/abg4_fourth_expr.py --grid 256 --block-cells 2048 \
  /dev/null
shasum -c checks/r42-fourth-SHA256SUMS
```

The receipt records the wall time, which changes on reruns.
