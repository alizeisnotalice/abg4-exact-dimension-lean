# Calibrating an exact dimension for a three-dimensional Brownian exit law

| Author | Affiliation | Entering cohort |
| --- | --- | --- |
| Haotian Tang | School of Mathematical Sciences, Beijing Normal University | 2024 |
| Yibo Peng | School of Mathematical Sciences, Beijing Normal University | 2025 |
| Zhihao Zheng | School of Physics and Astronomy, Beijing Normal University | 2026 |

[English manuscript](paper/paper-en.pdf) · [LaTeX source](paper/paper-en.tex) · [Theorem correspondence](THEOREMS.md) · [Lean verification](certificates/final-verification.md)

## Classical result

The manuscript proves that the ordinary Brownian first-exit law at the center of the specified six-face domain has almost-everywhere local dimension and upper Hausdorff dimension \(2+21667200125/953884995657993\). It constructs the mixed root and proves the physical flux, return, entropy and trapping estimates that yield the endpoint. The exact mixing frequency is defined intrinsically by the two homogeneous information and contraction rates and is reported in formula form. The numerical certification covers the rational dimension endpoint and its strict homogeneous surplus.

## Lean result

`ABG4.R42QuarterFinal.exact_dimension` proves the same center-pole endpoint for the six-face construction. It gives a bounded connected open set in `Ambient 3` containing the origin. Its ordinary Brownian exit measure is carried by the frontier, has almost-everywhere local dimension \(2+21667200125/953884995657993\), and has this same upper Hausdorff dimension. The companion theorem `ABG4.R42QuarterFinal.generator_and_high_sites` constructs the rounded-generator bounds and physical high-site estimates used by the proof. [Final Lean declarations](ABG4/R42QuarterFinal.lean) · [Physical assembly](ABG4/R42QuarterPhysicalEndpoint.lean)

The Lean development constructs a bounded connected open cube graft from six isometric copies of one horizontal root. The actual mixed-root measure has full cylinder coverage, uniform second moments and almost-sure Euclidean ball trapping. Uniform paired aperture comparisons give the all-prefix word transfer, and the actual homogeneous word laws give both information and contraction rate limits. The mixed-root transfer uses the generator bounds and the strict high-seed stationary surplus furnished by the physical assembly. [Actual trapping](ABG4/MixedWindowTrapping.lean) · [Homogeneous rate laws](ABG4/MixedHomogeneousCoding.lean) · [Rational endpoint](ABG4/MixedHomogeneousEndpoint.lean)

The periodic generator and tapered graph use the actual triangular Fourier potential. The central mesh and the eight ring facets use exact upward nodal rounding. The oriented Whitney windows are disjoint and have the prescribed old fluid under the central slope and taper bounds. The finite and limiting mixed domains have actual two-sided graph comparisons, with interior and exterior balls of radius \(r/8\) at every boundary point and scale \(r\). Periodic divergence identifies the compensated entropy with physical signed surface entropy. Lean checks two adjacent R42 cells through the Hessian signs and 32 adjacent cells through the strict squared-slope bound. It also verifies the actual fourth phase derivatives and the tensor midpoint error. The directed verifier evaluates the complete \(256^2\) fourth-order entropy grid and the adaptive slope covering. [Oriented windows](ABG4/OrientedFacetWindows.lean) · [Phase geometry](ABG4/MixedPhaseGeometryIntegration.lean) · [Fourth-order and slope replay](checks/ABG4-fourth-and-slope.md)

The planar entrance law equals the distributional Laplacian of height minus mean exit height. Lean derives the actual affine face flux, its exact projected density and scaling, and the comparison-field forcing, trace and centered bulk energy bounds. The far entropy estimate uses the actual exterior Green function and the escape factor \(391/405\), with a local squared flux bound and shared affine atlas as inputs. [Projected flux](ABG4/RellichR42ProjectedFaceLaw.lean) · [Centered energy](ABG4/RellichR42CartesianEnergy.lean) · [Far entropy](ABG4/RellichR42FarEntropy.lean)

At each finite stage a grid cell of side \(8^{-m}\) cuts at most \(2^{70}8^{-2m}\) of surface area. The actual aperture density agrees with the inward derivative off the finite affine seams. Quantitative seam-tube flux decay gives integrability of both the density and its signed entropy. The normalized pure high aperture has almost-sure local dimension \(h_1/\chi_1\). Coarsening and comparison on the same Brownian paths transfer a lower bound on the signed entropy decrement to that dimension. [Stage area](ABG4/MixedHighStageArea.lean) · [Entropy integrability](ABG4/MixedHighStageTraceTail.lean) · [Entropy transfer](ABG4/MixedHighEntropyTransfer.lean)

The actual pre-group and serial old stages have comparison half-balls of radii \(12/5\) and \(37/50\) in the respective unit site coordinates. The actual aperture and Harnack bounds give the infinite tail starting at age 8192. The finite-age proof identifies ring charges and complete fine tiles on the active site. [Comparison balls](ABG4/PhysicalGroupFlatBall.lean) · [Fine tiles](ABG4/PhysicalMixedFineTiles.lean) · [Renewal budget](ABG4/PhysicalMixedAgeRenewal.lean)

The shared affine far atlas covers the actual boundary up to null seams. The oriented core calculation and the near, rim and far integrations give one whole-plane entropy decrease at each serial site. The exact \(t^2\lambda\) scaling restores physical units. The complete deep-age calculation uses the same serial old core law. The calibrated theorem accepts the R42 periodic root guards and the corresponding literal generator. It derives the normalized site estimates and both width-group age payments. [Signed site ledger](ABG4/ActualSerialSiteLedger.lean) · [Deep-age charge](ABG4/ActualSerialDeepAge.lean) · [Guarded exact endpoint](ABG4/R42PhysicalEndpoint.lean)

The actual centered periodic model has unit mean flux and the signed mean from the periodic integral. Weighted averaging on the measured core gives the explicit error \(P\), including the physical affine slope weight and its logarithm. [Weighted period mean](ABG4/RellichR42PeriodicCore.lean)

The mixed quadrature uses \(128^2\) parent cells for the fourth partials and \(256^2\) fine midpoint evaluations. Central reflection reduces the midpoint sum to twice the sum of its first 128 rows. Coordinate exchange and central reflection reduce the parent grid to 4,160 orbit representatives. The weighted fourth-derivative mean bound of 2,900 preserves the strict entropy threshold \(-3549/10^6\). [Mixed grid](checks/R42MixedQuadrature.md) · [Midpoint fold](ABG4/R42HalfMidpointFold.lean) · [Parent orbit assembly](ABG4/R42QuarterParentMerge.lean) · [Fourth-derivative budget](ABG4/R42QuarterParentBudget.lean)

The quarter slope covering uses 27,859 leaves from 2,585 replay shards. The final Lean module combines the parent, midpoint and slope ledgers. It verifies that both the midpoint and slope enclosures attach to the selected parent root branch. Reflection and coordinate exchange extend the quarter slope bound to the full phase grid. [Quarter slope](ABG4/R42QuarterSlope.lean) · [Final assembly](ABG4/R42QuarterFinal.lean) · [SHA-256 source inventory](certificates/r42-kernel-source.sha256)

## Reproduction

Use Lean v4.36.0 and the committed Lake manifest, which pins mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

From the checkout root, verify the source inventory, build the project and run the endpoint audit. The audit writes the law as the first exit of Euclidean Brownian motion and checks probability, frontier support, the almost-everywhere limit and upper Hausdorff dimension. [Endpoint audit](checks/R42EndpointAudit.lean)

~~~sh
shasum -a 256 -c certificates/r42-kernel-source.sha256
lake exe cache get
lake build
lake env lean checks/R42EndpointAudit.lean
~~~

The earlier directed certificates and auxiliary audits can also be replayed.

~~~sh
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
python3 -B checks/r42-core-model-and-flux-scaling.py
python3 -B checks/r42-marked-cap-constants.py
python3 -B checks/r42-weighted-period-budget.py
latexmk -pdf -outdir=build/tex paper/paper-en.tex
~~~

The full replay writes newly generated receipts to a temporary directory and compares them with the two archived files. It respects the configured process temporary directory. No random seed is used. The two row partitions share the same interval arithmetic and do not constitute independent implementations.

The full replay completed with exit status 0 on 2026-12-05 using Python 3.13.18, NumPy 2.5.4, and a temporary directory on the data volume. Both 1024×1024 grids were recomputed with outward-enclosed IEEE binary64 interval arithmetic and explicit Taylor remainders. The replay checked that each enclosed midpoint root belongs to the monotone slab used for its Hessian bound. The regenerated receipts matched the archived SHA-256 digests.

The earlier Lake build recorded in the archived log completed 9,168 jobs. The 437 main and 16 mixed-grid axiom queries used only `propext`, `Classical.choice`, and `Quot.sound`. The exported Lean derivative expression matched the archived 1,624-node expression byte for byte. A separate directed replay with 7,680-cell blocks gave entropy upper bound \(-0.003550206030116804\). The exact rational replays check the squared forcing, affine flux scaling, marked-cap and weighted averaging constants. [Lake output](certificates/build.txt) · [Axiom output](certificates/axioms.txt) · [Fourth-order checks](checks/ABG4-fourth-and-slope.md) · [Marked cap](checks/r42-marked-cap-constants.txt) · [Weighted average](checks/r42-weighted-period-budget.txt)

| Row block | Receipt SHA-256 |
| --- | --- |
| 17 | `70b82a6f362ad6b66118d430a8a8c752e22e55fb969fdc1ed189f03bcf0b0cc0` |
| 28 | `6ee997a820cbc7fbfa3ab246ba8440ac251f8972cb96fac07bf17db3e85d071b` |

The exact `Fraction` checks passed for both receipts, including the periodic entropy bound, numerical majorants for the normal trace, site entropy and physical return ages, and the strict surplus `21667200125/953884995657993`. The mixed geometry and cone scalar checks also passed. These checks certify the stated numerical bounds. The manuscript gives the continuum PDE and Brownian transfer arguments.

## Provenance

The analytical source is pinned to [Math-Research-2 at f8cbc3d2](https://github.com/alizeisnotalice/Math-Research-2/tree/f8cbc3d2ed6029628e29bc1adc7724d2a08357f9/bishop-icm-harmonic-measure/paper). The source of the rational profile, original receipts, rational estimates and geometric comparisons is the [coarser Wolff construction](https://github.com/alizeisnotalice/Math-Research-2/tree/f8cbc3d2ed6029628e29bc1adc7724d2a08357f9/bishop-icm-harmonic-measure/paper/coarser-wolff). The periodic interval engine and triangular mode enumeration come from [the ten-shell evidence bundle](https://github.com/alizeisnotalice/Math-Research-2/tree/f8cbc3d2ed6029628e29bc1adc7724d2a08357f9/bishop-icm-harmonic-measure/paper/ten-shell-lower/evidence). The numerical engine now also verifies at every grid cell that the enclosed midpoint root lies inside the monotone slab used to bound the Hessian. The four source files for the other verifications and numerical primitives retain their upstream contents. The reference PDE analysis is in [round 33](https://github.com/alizeisnotalice/Math-Research-2/tree/f8cbc3d2ed6029628e29bc1adc7724d2a08357f9/bishop-icm-harmonic-measure/paper/ten-shell-wolff) and the mixed Brownian analysis in [round 36](https://github.com/alizeisnotalice/Math-Research-2/blob/f8cbc3d2ed6029628e29bc1adc7724d2a08357f9/bishop-icm-harmonic-measure/paper/ten-shell-prescription/proof-source-en.md).
