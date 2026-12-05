# Calibrating an exact dimension for a three-dimensional Brownian exit law

Haotian Tang, Yibo Peng, and Zhihao Zheng

[English manuscript](paper/paper-en.pdf) · [LaTeX source](paper/paper-en.tex) · [Theorem correspondence](THEOREMS.md)

## Classical result

The manuscript proves that the ordinary Brownian first-exit law at the center of the specified six-face domain has almost-everywhere local dimension and upper Hausdorff dimension \(2+21667200125/953884995657993\). It constructs the mixed root and proves the physical flux, return, entropy and trapping estimates that yield the endpoint. The exact mixing frequency is defined intrinsically by the two homogeneous information and contraction rates and is reported in formula form. The numerical certification covers the rational dimension endpoint and its strict homogeneous surplus.

## Lean result

The Lean development constructs a bounded connected open cube graft from six isometric copies of one horizontal root. The actual mixed-root measure has full cylinder coverage, uniform second moments and almost-sure Euclidean ball trapping. Uniform paired aperture comparisons give the all-prefix word transfer, and the actual homogeneous word laws give both information and contraction rate limits. The rational endpoint theorem requires the generator bounds and the strict high-seed stationary surplus. [Actual trapping](ABG4/MixedWindowTrapping.lean) · [Homogeneous rate laws](ABG4/MixedHomogeneousCoding.lean) · [Rational endpoint](ABG4/MixedHomogeneousEndpoint.lean)

The periodic generator and tapered graph use the actual triangular Fourier potential. The central mesh and the eight ring facets use exact upward nodal rounding. The oriented Whitney windows are disjoint and have the prescribed old fluid under the central slope and taper bounds. The finite and limiting mixed domains have actual two-sided graph comparisons, with interior and exterior balls of radius \(r/8\) at every boundary point and scale \(r\). Periodic divergence identifies the compensated entropy with physical signed surface entropy. Lean checks two adjacent R42 cells through the Hessian signs and 32 adjacent cells through the strict squared-slope bound. It also verifies the actual fourth phase derivatives and the tensor midpoint error. The directed verifier evaluates the complete \(256^2\) fourth-order entropy grid and the adaptive slope covering. [Oriented windows](ABG4/OrientedFacetWindows.lean) · [Phase geometry](ABG4/MixedPhaseGeometryIntegration.lean) · [Fourth-order and slope replay](checks/ABG4-fourth-and-slope.md)

The planar entrance law equals the distributional Laplacian of height minus mean exit height. Lean derives the actual affine flux density and exterior R42 Green bounds, and checks the comparison-field forcing, trace and centered bulk energy bounds. The actual Harnack and aperture estimates give the full infinite long-age charge starting at age 8192. The signed entropy decrement over the physical sites and the combined finite-age account remain to be bound. [Exterior flux](ABG4/PhysicalFarFlux.lean) · [Centered energy](ABG4/RellichR42CartesianEnergy.lean) · [One-sided trace](ABG4/RellichR42SiteTrace.lean) · [Long-age tail](ABG4/PhysicalMixedAgePartition.lean)

The normalized pure high aperture has almost-sure local dimension \(h_1/\chi_1\). The coarsened stage and terminal observations use the same Brownian paths, with displacement and aperture switch errors tending to zero. The actual cubic grid has entropy rate at most \(h_1/\chi_1\) under this law, so a terminal entropy lower bound gives a strict rate surplus when the site budgets are complete. [Pure high local dimension](ABG4/MixedHighLocalDimension.lean) · [Brownian coupling](ABG4/MixedHighGridCoupling.lean) · [Grid entropy](ABG4/TerminalGridEntropy.lean)

The mixed quadrature uses \(128^2\) parent cells for the fourth partials and \(256^2\) fine midpoint evaluations. Lean proves the exact two-grid implication at the original entropy threshold, checks the first parent and two fine midpoint guards, and places eight actual slope slabs on the selected parent graph. It separately replays the complete first row of 256 midpoint bounds. The full mixed mesh is verified by the directed evaluator. [Mixed grid](checks/R42MixedQuadrature.md)

## Reproduction

Use Lean v4.36.0 and the committed Lake manifest, which pins mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

~~~sh
lake exe cache get
lake build
lake env lean Axioms.lean
lake env lean checks/AuditR42MixedQuadrature.lean
python3 -B certificates/replay.py
~~~

The numerical integration uses NumPy. Python 3.13.18 and NumPy 2.5.4 produced both archived directed receipts. The default replay checks both receipt hashes, the rational transfer expressions and the mixed geometry. A fresh double integration, including the midpoint-branch assertion added here, can be requested explicitly.

~~~sh
python3 -B certificates/replay.py --integrate
python3 -B checks/probe_r42_mixed_quadrature.py
python3 -B checks/probe_r42_mixed_slope.py
python3 -B checks/check-r42-forcing-coefficients.py
latexmk -pdf -outdir=build/tex paper/paper-en.tex
~~~

The full replay writes newly generated receipts to a temporary directory and compares them with the two archived files. It respects the configured process temporary directory. No random seed is used. The two row partitions share the same interval arithmetic and do not constitute independent implementations.

The full replay completed with exit status 0 on 2026-12-05 using Python 3.13.18, NumPy 2.5.4, and a temporary directory on the data volume. Both 1024×1024 grids were recomputed with outward-enclosed IEEE binary64 interval arithmetic and explicit Taylor remainders. The replay checked that each enclosed midpoint root belongs to the monotone slab used for its Hessian bound. The regenerated receipts matched the archived SHA-256 digests.

The default Lake build completed 8,862 jobs. The 355 main and 16 mixed-grid axiom queries used only `propext`, `Classical.choice`, and `Quot.sound`. The exported Lean derivative expression matched the archived 1,624-node expression byte for byte. A separate directed replay with 7,680-cell blocks gave entropy upper bound \(-0.003550206030116804\). The exact forcing replay checks the five squared coefficient majorants. [Lake output](certificates/build.txt) · [Axiom output](certificates/axioms.txt) · [Fourth-order checks](checks/ABG4-fourth-and-slope.md) · [Forcing replay](checks/r42-rellich-forcing.txt)

| Row block | Receipt SHA-256 |
| --- | --- |
| 17 | `70b82a6f362ad6b66118d430a8a8c752e22e55fb969fdc1ed189f03bcf0b0cc0` |
| 28 | `6ee997a820cbc7fbfa3ab246ba8440ac251f8972cb96fac07bf17db3e85d071b` |

The exact `Fraction` checks passed for both receipts, including the periodic entropy bound, numerical majorants for the normal trace, site entropy and physical return ages, and the strict surplus `21667200125/953884995657993`. The mixed geometry and cone scalar checks also passed. These checks certify the stated numerical bounds. The manuscript gives the continuum PDE and Brownian transfer arguments.

## Provenance

The analytical source is pinned to [Math-Research-2 at f8cbc3d2](https://github.com/alizeisnotalice/Math-Research-2/tree/f8cbc3d2ed6029628e29bc1adc7724d2a08357f9/bishop-icm-harmonic-measure/paper). The source of the rational profile, original receipts, rational estimates and geometric comparisons is the [coarser Wolff construction](https://github.com/alizeisnotalice/Math-Research-2/tree/f8cbc3d2ed6029628e29bc1adc7724d2a08357f9/bishop-icm-harmonic-measure/paper/coarser-wolff). The periodic interval engine and triangular mode enumeration come from [the ten-shell evidence bundle](https://github.com/alizeisnotalice/Math-Research-2/tree/f8cbc3d2ed6029628e29bc1adc7724d2a08357f9/bishop-icm-harmonic-measure/paper/ten-shell-lower/evidence). The numerical engine now also verifies at every grid cell that the enclosed midpoint root lies inside the monotone slab used to bound the Hessian. The four source files for the other verifications and numerical primitives retain their upstream contents. The reference PDE analysis is in [round 33](https://github.com/alizeisnotalice/Math-Research-2/tree/f8cbc3d2ed6029628e29bc1adc7724d2a08357f9/bishop-icm-harmonic-measure/paper/ten-shell-wolff) and the mixed Brownian analysis in [round 36](https://github.com/alizeisnotalice/Math-Research-2/blob/f8cbc3d2ed6029628e29bc1adc7724d2a08357f9/bishop-icm-harmonic-measure/paper/ten-shell-prescription/proof-source-en.md).
