# R42 mixed-grid replay

## Exact conditional entropy result

`ABG4.FixedR42ParentGraph.periodic_entropy_of_mixed_cells` constructs the actual positive periodic C⁴ zero graph with positive vertical derivative and proves `periodMean T < -(3549/1000000 : ℝ)` from finite guards. The zero graph, cyclic slab overlaps, and both pure fourth derivatives use (128^2=16,384) parent tiles. The (256^2) fine samples use signed root brackets and point density enclosures. Each bracket is contained in its parent height slab, so strict monotonicity identifies its root with the periodic parent graph. The quadrature theorem retains the fine side length and replicates each parent bound four times. Thus the fourth stage has one quarter as many cells, and the fine stage needs neither broad slabs nor face checks.

The internal exact budgets are a fine midpoint mean at most (-35503/10^7) and parent fourth mean at most (2500). The rational quadrature error bound is (1830125/1657320505344). Their sum is (-459543348837719/129478164480000000), with exact slack (25343098199/129478164480000000) against the frozen threshold. The old 755 cap belongs to the all-fine proof. A 128-square midpoint rule with its own larger quadrature spacing was tried separately and failed.

`ABG4.FixedR42ParentPilot.actual_first_parent` verifies the two actual fourth intervals for parent (i=j=0), including the exact raw interval checks. At scale (2^{80}), the signed x interval has endpoints `-23833724604642473294754442` and `55545250167340197739685818`, and the signed y interval has endpoints `-22792024057662290295518906` and `54210901255962639256861486`. `FixedR42ParentPilot.Fine.first_point` and `.second_point` check exact fine sample guards for row 0 columns 0 and 1.

Observed wall times with imports available were 2.81 seconds for the mixed finite budget and 2.49 seconds for the parent-graph endpoint. The pilot replay module took 5.76 seconds after its checkpoint module was built. The sparse checkpoint kernel check was reported at 3.97 seconds, and its private Lean artifact is approximately 3.9 MiB. Full-scale representation costs remain to be demonstrated.

## Actual broad-slope linkage

`ABG4.FixedR42ParentSlope.slope_on_selected_root` carries through the existing strict squared-slope estimate ((79/100)^2) from an intersecting certified leaf slab to the same root used by entropy. Its sample theorem checks the first eight leaves of the existing (1024^2) grid row 0 against the first actual (128^2) parent, using the existing kernel-checked broad-slab slope analysis. It preserves the original graph slope formula and threshold. Its module built in 2.48 seconds with imports available.

The grouped-shell directed slope run bounded squared slope by `0.6240991100298069` on the 115,480 adaptive leaves of the original 256, 512, and 1024 resolutions, with positive minimum height overlap with the entropy parent slabs at all three resolutions. The smallest directed overlap lower bound was `0.00019862416555316284`. The whole slope run took 13.00 seconds.

## Whole-period directed entropy evidence

The grouped-shell directed run obtained a fine midpoint upper bound `-0.0035503566873973176`, parent fourth mean upper `2235.873533278006` using the raw vertical intervals, parent cyclic overlap lower bound `0.0006885498563353741`, and fine bracket containment lower bound `0.0002883553157078111`. It uses the same grouped shell caps as the fixed-point checker. This run uses directed binary64. The finite exact fixed-point hypotheses of the global theorem, including the full sums, remain open in Lean.

## Reproduction

Lean 4.36.0 with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The Python probes use 3.13.18 and NumPy 2.5.4. Root proposals are deterministic. The pinned source hashes and run times are in the JSON receipts. The exact sample arithmetic uses signed integers and outward dyadic rounding, with the jet and raw mesh set to 80 bits and the slab heights to 48 bits. No random parameters are used.

```sh
shasum -a 256 -c checks/r42-mixed-quadrature.sha256
lake build +ABG4.FixedR42ParentGraph:olean +ABG4.FixedR42ParentSlope:olean
lake env lean checks/AuditR42MixedQuadrature.lean
python3 -B checks/make_r42_parent_pilot.py | cmp - ABG4/FixedR42ParentPilotProposals.lean
lake env lean --run checks/ExportR42ParentPilot.lean | cmp - ABG4/FixedR42ParentPilotData.lean
python3 -B checks/generate_r42_parent_pilot_checkpoints.py | cmp - ABG4/FixedR42ParentPilotCheckpoints.lean
python3 -B checks/probe_r42_mixed_quadrature.py
python3 -B checks/probe_r42_mixed_slope.py
```

The 16 declaration audit found only `propext`, `Classical.choice`, and `Quot.sound` where applicable. The build and probe commands exited normally. The existing frozen exact proof sources were checked against their prior manifest.
