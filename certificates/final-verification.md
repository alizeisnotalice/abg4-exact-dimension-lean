# Lean verification

The source uses Lean 4.36.0 and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The SHA-256 of the 4,743-file endpoint source inventory is `e1b86738351a2978dd62130ebc4c78a3d4195c9a0a0ed562965d0d0f065fe571`. [Pinned toolchain](../lean-toolchain) · [Lake manifest](../lake-manifest.json) · [Source inventory](r42-kernel-source.sha256)

## Periodic certificate

The parent proof covers 4,160 orbit representatives and all 16,384 parent tiles. It checks 32,768 edge identifications and 65,536 midpoint containments. The midpoint proof uses 128 rows by central reflection. The slope proof uses 27,859 leaves in 2,585 shards and checks all 512 directory rows. The physical assembly checks the midpoint and slope enclosures on the same selected parent root graph. [Parent guards](../ABG4/QuarterParentLedger/Guards.lean) · [Slope atlas](../ABG4/R42SlopeVerifiedAtlas.lean) · [Final numerical assembly](../ABG4/R42QuarterFinal.lean)

## Dimension transfer and ordinary exit law

The mixed-root proof turns the homogeneous information and contraction rates into the almost-sure local dimension of the limiting aperture measure. The physical endpoint transfers it to the entire exit law of the bounded connected six-face domain at the origin and identifies its upper Hausdorff dimension. The endpoint audit states the law in terms of Euclidean Brownian first exit and includes full probability and frontier support. [Mixed-root transfer](../ABG4/MixedHomogeneousEndpoint.lean) · [Physical endpoint](../ABG4/R42QuarterPhysicalEndpoint.lean) · [First-exit audit](../checks/R42EndpointAudit.lean)

The production assembly compiled the numerical certificate, the generator and high-site estimates, and the exact-dimension theorem. Its five axiom queries used only `propext`, `Classical.choice` and `Quot.sound`. The separate source scan found no Lean `sorry`, `admit` or new axiom declarations in the proof files. [Audited endpoint declarations](../ABG4/R42QuarterFinal.lean)

An isolated Lean 4.36.0 run of the first-exit audit against the checked production assembly exited with code 0. The same audit checks the strict positivity of the rational gain. Its five axiom queries each used only the three standard axioms above. [First-exit audit output](r42-endpoint-axioms.txt)

## Standalone source build

On 7 December 2026, the standalone release checkout completed `lake --fail-fast build` with exit status 0 and 17,716 jobs. Lake resumed the source build from its completed artifacts and used the pinned dependency cache. The build compiled `ABG4` and `ABG4.R42QuarterFinal`. The five axiom queries printed by the latter module again reported only `propext`, `Classical.choice` and `Quot.sound`. [Final declarations](../ABG4/R42QuarterFinal.lean)
