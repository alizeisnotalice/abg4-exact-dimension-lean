module

public import ABG4.PhysicalMixedFineCharge
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section
namespace ABG4.PhysicalMixedFineTiles
open Set Filter MeasureTheory Harmonic PhysicalStage WidthAgeGeometry PhysicalMixedLayout PhysicalMixedDeepAge
  PhysicalMixedFineEligibility PhysicalMixedFineCharge PhysicalMixedFiniteAge PhysicalEdgeStrip PhysicalEdgeFlux PhysicalEntropyNear
  RoundedGenerator SixFaces
open scoped ENNReal

set_option maxRecDepth 16000
set_option linter.constructorNameAsVariable false


noncomputable abbrev deepSquare : Set (Ambient 2) :=
  square ((Certificate.a : ℝ)-2*(Certificate.eta : ℝ))

noncomputable def tileSelector {ι : Type} [Fintype ι]
    (T : ι → Set (Ambient 2)) (S : Set (Ambient 2)) : Finset ι := by
  classical
  exact Finset.univ.filter (fun k => (T k ∩ S).Nonempty)

private theorem mem_tileSelector {ι : Type} [Fintype ι]
    (T : ι → Set (Ambient 2)) (S : Set (Ambient 2)) (k : ι) :
    k ∈ tileSelector T S ↔ (T k ∩ S).Nonempty := by
  classical
  simp [tileSelector]

/-- Use complete half-open tiles which actually meet the deep projection. -/
@[irreducible] noncomputable def actualFineTiles : Finset MeshTileIndex := tileSelector meshTile deepSquare

theorem mem_actualFineTiles (k : MeshTileIndex) :
    k ∈ actualFineTiles ↔ (meshTile k ∩ deepSquare).Nonempty := by
  unfold actualFineTiles
  exact mem_tileSelector meshTile deepSquare k

private theorem lower_axis_position (i : Fin meshSize) :
    meshAxis i = -(Certificate.c : ℝ)+(i.val : ℝ)*(Certificate.tau : ℝ) := by
  simp [meshAxis,r42MeshAxis]

private theorem axisTile_exists {u : ℝ} (hu₀ : -(Certificate.c : ℝ) ≤ u)
    (hu₁ : u < (Certificate.c : ℝ)) :
    ∃ i : Fin meshSize, u ∈ Ico (meshAxis i) (meshAxis i+(Certificate.tau : ℝ)) := by
  let η := (Certificate.tau : ℝ)
  let c := (Certificate.c : ℝ)
  let v := (u+c)/η
  have hη : 0 < η := by norm_num [η,Certificate.tau,Certificate.eps,Certificate.delta]
  have hv : 0 ≤ v := div_nonneg (by linarith only [hu₀]) hη.le
  have he : -(Certificate.c : ℝ)+(meshSize : ℝ)*η = (Certificate.c : ℝ) := by
    have hh : (r42MeshAxis meshSize : ℝ) = (Certificate.c : ℝ) :=
      congrArg (fun q : ℚ => (q : ℝ)) r42_meshAxis_endpoints.2.2
    simpa only [r42MeshAxis,Rat.cast_add,Rat.cast_mul,Rat.cast_neg,Rat.cast_natCast,η] using hh
  have hlt : v < (meshSize : ℝ) := (div_lt_iff₀ hη).mpr (by dsimp [c]; linarith only [he,hu₁])
  let i : Fin meshSize := ⟨Nat.floor v,(Nat.floor_lt hv).mpr hlt⟩
  have hL := (le_div_iff₀ hη).mp (Nat.floor_le hv)
  have hH := (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one v)
  refine ⟨i,?_⟩
  rw [lower_axis_position]
  change -(Certificate.c : ℝ)+(Nat.floor v : ℝ)*η ≤ u ∧
    u < -(Certificate.c : ℝ)+(Nat.floor v : ℝ)*η+η
  dsimp [c] at hL hH
  constructor
  · linarith only [hL]
  · rw [add_mul,one_mul] at hH
    linarith only [hH]

private theorem mem_completeTiles_of_mem (cells : Finset MeshTileIndex)
    (k : MeshTileIndex) (hk : k ∈ cells) {x : Ambient 2} (hx : x ∈ meshTile k) :
    x ∈ completeTiles cells := by
  exact mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨hk,hx⟩⟩

theorem deepSquare_subset_fineTiles : deepSquare ⊆ completeTiles actualFineTiles := by
  intro x hx
  have hRad : (Certificate.a : ℝ)-2*(Certificate.eta : ℝ) < (Certificate.c : ℝ) := by
    norm_num [Certificate.a,Certificate.c,Certificate.eta,Certificate.w]
  have hi (k : Fin 2) : x.ofLp k ∈ Ioo (-(Certificate.c : ℝ)) (Certificate.c : ℝ) :=
    abs_lt.mp ((hx k).trans_lt hRad)
  obtain ⟨i,hi₀⟩ := axisTile_exists (hi 0).1.le (hi 0).2
  obtain ⟨j,hj₀⟩ := axisTile_exists (hi 1).1.le (hi 1).2
  let ij : MeshTileIndex := (i,j)
  have ht : x ∈ meshTile ij := ⟨hi₀,hj₀⟩
  classical
  have hTile : ij ∈ actualFineTiles := by
    rw [mem_actualFineTiles]
    exact ⟨x,ht,hx⟩
  exact @mem_completeTiles_of_mem actualFineTiles ij hTile x ht


theorem fineTiles_subset_projectedCore : completeTiles actualFineTiles ⊆ projectedCore := by
  classical
  intro y hy
  simp only [completeTiles,mem_iUnion] at hy
  obtain ⟨k,hk,hy⟩ := hy
  rw [mem_actualFineTiles] at hk
  obtain ⟨x,hx,hDeep⟩ := hk
  exact meshSquare_subset_core_of_deep_gate (meshTile_subset_meshSquare k hx) hDeep
    (meshTile_subset_meshSquare k hy)

private theorem fineTiles_in_deep_open_projection {y : Ambient 2}
    (hy : y ∈ completeTiles actualFineTiles) (i : Fin 2) :
    |y.ofLp i| < (Certificate.a : ℝ)-(Certificate.eta : ℝ) := by
  classical
  simp only [completeTiles,mem_iUnion] at hy
  obtain ⟨k,hk,hy⟩ := hy
  rw [mem_actualFineTiles] at hk
  obtain ⟨x,hx,hDeep⟩ := hk
  have hτ : (Certificate.tau : ℝ) < (Certificate.eta : ℝ) := by
    norm_num [Certificate.tau,Certificate.eps,Certificate.delta,Certificate.eta]
  have hDiff : |y.ofLp i-x.ofLp i| ≤ (Certificate.tau : ℝ) := by
    apply abs_le.mpr
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl
    · exact ⟨by linarith only [hx.1.2,hy.1.1],by linarith only [hx.1.1,hy.1.2]⟩
    · exact ⟨by linarith only [hx.2.2,hy.2.1],by linarith only [hx.2.1,hy.2.2]⟩
  have hh := abs_sub_abs_le_abs_sub (y.ofLp i) (x.ofLp i)
  linarith only [hDiff,hh,hτ,hDeep i]

/-- The exact whole-tile post-site aperture containing the deep branch. -/
noncomputable def actualFineTileAperture {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered)
    (p : ℝ) (n : ℕ) : Set (Ambient 3) :=
  let s := (tree tapered p).site n
  let post := fluidStage p (positiveProfile B) (tree tapered p).site (n+1)
  siteWindow s ∩ frontier post ∩
    (fun x => dropLast (s.placement.chart.symm x)) ⁻¹' completeTiles actualFineTiles

theorem actualFineTileAperture_measurable {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (n : ℕ) :
    MeasurableSet (actualFineTileAperture B p n) := by
  let s := (tree tapered p).site n
  exact ((s.placement.chart.isOpenMap _ isOpen_horizontalPyramid).measurableSet.inter
    isClosed_frontier.measurableSet).inter
    (((continuous_dropLast 2).comp s.placement.chart.symm.continuous).measurable
      (measurableSet_completeTiles actualFineTiles))

theorem actualFineEligible_subset_tiles {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (n : ℕ) :
    actualFineEligible B p n ⊆ actualFineTileAperture B p n := by
  intro x hx
  obtain ⟨z,⟨hz,hDeep,_⟩,rfl⟩ := hx.1
  let Q := ((tree tapered p).site n).placement
  refine ⟨⟨⟨z,hz,rfl⟩,hx.2⟩,?_⟩
  change dropLast (Q.chart.symm (Q.chart z)) ∈ completeTiles actualFineTiles
  rw [Q.chart.symm_apply_apply]
  exact deepSquare_subset_fineTiles hDeep

theorem actualFineTileAperture_local {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (n : ℕ) :
    actualFineTileAperture B p n ⊆ deepSiteOpen (tapered := tapered) p n ∩
      frontier (fluidStage p (positiveProfile B) (tree tapered p).site (n+1)) := by
  intro x hx
  refine ⟨⟨hx.1.1,mem_iInter.mpr fun i => ?_⟩,hx.1.2⟩
  exact fineTiles_in_deep_open_projection hx.2 i

/-- The fine-age budget on the selected physical whole-tile aperture.
Its hypotheses are the flux representation and quantitative estimates
on that actual aperture. -/
theorem actual_fine_tile_age_sum {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered)
    (p : ℝ) (n : ℕ) (hHigh : highLabel p ((tree tapered p).site n).generation)
    {normal modelNormal jac modelJac : Ambient 2 → ℝ}
    (flux : CoreFluxBounds normal modelNormal jac modelJac)
    (osc : ∀ k ∈ actualFineTiles, ∃ m ≥ 0, ∀ᵐ x ∂volume.restrict (meshTile k),
      m ≤ modelJac x*modelNormal x ∧ modelJac x*modelNormal x ≤ (Certificate.ratio : ℝ)*m)
    (mActual centralDerivative : ℝ) (hDerivative : 0 ≤ centralDerivative)
    (hMass : (Certificate.aMin : ℝ) ≤ mActual)
    (periodMass : (∫ x in projectedCore, modelJac x*modelNormal x) ≤ mActual+(Certificate.P : ℝ)) :
    let post := fluidStage p (positiveProfile B) (tree tapered p).site (n+1)
    let Q := ((tree tapered p).site n).placement
    let t := octadicScale Q.exponent
    eligibleProjectedPostLaw post (actualFineTileAperture B p n) Q =
      (volume.restrict (completeTiles actualFineTiles)).withDensity
        (fun x => ENNReal.ofReal ((centralDerivative*t^2)*(jac x*normal x))) →
    (∑ j ∈ Finset.range 8192, rootExperiment (deepPostAgeEvent B p n j)) ≤
      ENNReal.ofReal ((Certificate.actualAge : ℝ)*((centralDerivative*t^2)*mActual)) :=
  actual_high_deepPostAge_sum B p n hHigh actualFineTiles fineTiles_subset_projectedCore
    (actualFineTileAperture_measurable B p n) (actualFineEligible_subset_tiles B p n)
    (actualFineTileAperture_local B p n) flux osc mActual centralDerivative hDerivative hMass periodMass

end ABG4.PhysicalMixedFineTiles
