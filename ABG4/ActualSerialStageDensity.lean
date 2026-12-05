module

public import ABG4.ActualStageEntropyBalance
public import ABG4.MixedHighStageTrace

@[expose] public section

namespace ABG4.ActualSerialStageDensity

open ActualStageEntropyBalance Filter Harmonic MeasureTheory Metric MixedHighStageTrace
open MixedHighStageArea MixedHighStageTraceGeometry MixedPhaseGeometry OctadicWhitney
open OrganizedSites PhysicalMixedLayout PhysicalStage RoundedGenerator Set SixFaces
open scoped ContDiff ENNReal InnerProductSpace RealInnerProductSpace Topology

noncomputable section

variable {t : Ambient 2 → ℝ}

private theorem graft_subset (B : GeneratorBounds t) (n : ℕ) :
    graftStage 1 (positiveProfile B) (tree t 1).site n ⊆ horizontalPyramid :=
  graftStage_subset_horizontalPyramid 1 (positiveProfile B) (tree t 1).site
    (facetIncidence B 1).inside_root n

/-- The whole-plane entrance flux of each serial stage is locally finite. -/
instance siteFlux_finiteOnCompacts (B : GeneratorBounds t) (n : ℕ) :
    IsFiniteMeasureOnCompacts (siteFlux B n) :=
  planarEntranceMeasure_finiteOnCompacts (site_open B n) (horizontalRoot_bounded_below (graft_subset B n))
    isCompact_rootFootprint (fun _ hx => planeEmbed_outside_horizontalRoot (graft_subset B n) hx)

/-- True Euclidean frontier area is locally finite at every serial stage,
including stages midway through an equal-width group. -/
instance siteArea_locallyFinite (B : GeneratorBounds t) (n : ℕ) :
    IsLocallyFiniteMeasure (siteArea B n) := by
  constructor
  intro z
  let D := stage B 1 n
  by_cases hz : z ∈ frontier D
  · let r := octadicScale (exponent t 1 n) / 160
    have hr : 0 < r := div_pos (octadicScale_pos _) (by norm_num)
    have hw (j : ℕ) (hj : j < n) : 160*r ≤ octadicScale (exponent t 1 j) := by
      have h := width_antitone ((layout (roundedNodeHeight t) 1).physical_exponent_monotone hj.le)
      change octadicScale (exponent t 1 n) ≤ octadicScale (exponent t 1 j) at h
      dsimp only [r]
      linarith only [h]
    obtain ⟨G⟩ := finite_stage_graph_chart B 1 (profileSlope_of_generatorBounds B 1) hr n hw hz
    refine ⟨ball z r, ball_mem_nhds z hr, ?_⟩
    rw [siteArea, Measure.restrict_apply isOpen_ball.measurableSet, inter_comm]
    exact (chart_surfaceBall_le (site_open B n) hr G).trans_lt ENNReal.ofReal_lt_top
  · have hm : MeasurableSet (frontier D)ᶜ := isClosed_frontier.measurableSet.compl
    refine ⟨(frontier D)ᶜ, isClosed_frontier.isOpen_compl.mem_nhds hz, ?_⟩
    rw [siteArea, Measure.restrict_apply hm, compl_inter_self, measure_empty]
    exact ENNReal.zero_lt_top

/-- The unbounded stage flux is absolutely continuous with respect to true
frontier area. Outside a countable polar line cover it is locally an affine
inward flux. -/
theorem siteFlux_absolutelyContinuous (B : GeneratorBounds t) (n : ℕ) :
    siteFlux B n ≪ siteArea B n := by
  let D := stage B 1 n
  let S := frontier D
  let Z := finiteStageSeams B 1 n
  let ν := siteFlux B n
  let σ := siteArea B n
  have hD := site_open B n
  have hUpper : upperHalfSpace 2 ⊆ D := subset_union_left
  have hLower : ∀ x ∈ D, -(1/10:ℝ) ≤ x.ofLp 2 := horizontalRoot_bounded_below (graft_subset B n)
  have hZ : ν Z = 0 := planarEntranceMeasure_null_of_lineCover hD hUpper hLower
    (finiteStageSeams_lineCover B 1 n)
  have hS : ν Sᶜ = 0 := outward_planarEntranceMeasure_frontier_compl hD hUpper hLower
  have hChart (x : ↥(S \ Z)) : AffineFaceAt D x :=
    affineFaceAt_stage_off_seams B 1 n x.property.1 x.property.2
  choose r L hr hHalf using hChart
  let V (x : ↥(S \ Z)) := ball (x : Ambient 3) (r x/4)
  have hCover : S \ Z ⊆ ⋃ x, V x := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (div_pos (hr ⟨x,hx⟩) (by norm_num))⟩
  obtain ⟨I,hI,hICover⟩ := (HereditarilyLindelofSpace.isLindelof (S \ Z)).elim_countable_subcover V
    (fun _ => isOpen_ball) hCover
  intro A hA
  have hCap (x : ↥(S \ Z)) : ν (A ∩ V x) = 0 := by
    have hV : MeasurableSet (V x) := isOpen_ball.measurableSet
    rw [← Measure.restrict_apply' hV]
    have hHeight : ∀ y ∈ D, -(1/10:ℝ) ≤ planarHeight y := hLower
    obtain ⟨g,_,_,hg⟩ := actual_local_affine_planarFlux hD hUpper hHeight
      (hr x) (L x) (hHalf x)
    change ν.restrict (V x) = _ at hg
    rw [hg]
    apply withDensity_absolutelyContinuous _ _
    have hEq : ((μHE[2] : Measure (Ambient 3)).restrict (S ∩ V x)) = σ.restrict (V x) := by
      change ((μHE[2] : Measure (Ambient 3)).restrict (S ∩ V x)) =
        (((μHE[2] : Measure (Ambient 3)).restrict S).restrict (V x))
      rw [Measure.restrict_restrict hV, inter_comm]

    rw [hEq, Measure.restrict_apply' hV]
    exact measure_mono_null inter_subset_left hA
  apply measure_mono_null (t := (Sᶜ ∪ Z) ∪ ⋃ x ∈ I, A ∩ V x)
  · intro x hx
    by_cases hSx : x ∈ S \ Z
    · obtain ⟨c,hcI,hc⟩ := mem_iUnion₂.mp (hICover hSx)
      exact Or.inr (mem_iUnion₂.mpr ⟨c,hcI,hx,hc⟩)
    · exact Or.inl (by simpa only [mem_union,mem_compl_iff,Set.mem_sdiff,not_and_or,not_not] using hSx)
  apply measure_union_null (measure_union_null hS hZ)
  let _ := hI.to_subtype
  rw [biUnion_eq_iUnion]
  exact measure_iUnion_null fun x => hCap x

/-- The canonical full-plane density is the real Radon–Nikodym derivative. -/
def serialStageDensity (B : GeneratorBounds t) (n : ℕ) (z : Ambient 3) : ℝ :=
  ((siteFlux B n).rnDeriv (siteArea B n) z).toReal

theorem measurable_serialStageDensity (B : GeneratorBounds t) (n : ℕ) :
    Measurable (serialStageDensity B n) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

theorem siteFlux_eq_withDensity_serialStageDensity (B : GeneratorBounds t) (n : ℕ) :
    siteFlux B n = (siteArea B n).withDensity (fun z => ENNReal.ofReal (serialStageDensity B n z)) := by
  rw [← Measure.withDensity_rnDeriv_eq _ _ (siteFlux_absolutelyContinuous B n)]
  exact withDensity_congr_ae ((Measure.rnDeriv_lt_top _ _).mono
    (fun _ hx => (ENNReal.ofReal_toReal hx.ne).symm))

/-- The stage-balance input now only needs aperture entropy integrability
for this canonical real density. -/
def actualSiteDensities (B : GeneratorBounds t)
    (hEntropy : ∀ n, Integrable (fun z => fluxEntropy (serialStageDensity B n z)) (apertureArea B n)) :
    SiteDensities B where
  density := serialStageDensity B
  measurable_density := measurable_serialStageDensity B
  nonnegative := fun _ => ae_of_all _ fun _ => ENNReal.toReal_nonneg
  measure_eq := siteFlux_eq_withDensity_serialStageDensity B
  aperture_entropy_integrable := hEntropy


/-- The full-plane Radon–Nikodym representative agrees with the nonnegative
inward derivative on every regular affine chart of the serial stage. -/
theorem serialStageDensity_eq_inward_derivative (B : GeneratorBounds t) (n : ℕ)
    {z : Ambient 3} {r : ℝ} (hr : 0 < r) (L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3)
    (hHalf : ∀ x ∈ ball z r, x ∈ stage B 1 n ↔ 0 < ⟪x-z,affineFaceNormal L⟫_ℝ) :
    ∃ g : Ambient 3 → ℝ, ContDiff ℝ ∞ g ∧
      EqOn g (planarFluxPotential (stage B 1 n))
        (closedBall z (r/4) ∩ {x | 0 ≤ ⟪x-z,affineFaceNormal L⟫_ℝ}) ∧
      serialStageDensity B n =ᵐ[(siteArea B n).restrict (ball z (r/4))]
        fun x => max 0 (fderiv ℝ g x (affineFaceNormal L)) := by
  obtain ⟨g,hg,hAgree,hFlux⟩ := actual_local_affine_planarFlux (site_open B n)
    (show upperHalfSpace 2 ⊆ stage B 1 n from subset_union_left)
    (horizontalRoot_bounded_below (graft_subset B n)) hr L hHalf
  let V := ball z (r/4)
  have hV : MeasurableSet V := isOpen_ball.measurableSet
  have hEq : ((μHE[2] : Measure (Ambient 3)).restrict (frontier (stage B 1 n) ∩ V)) =
      (siteArea B n).restrict V := by
    rw [siteArea, Measure.restrict_restrict hV, inter_comm]
  change (siteFlux B n).restrict V = _ at hFlux
  rw [hEq, siteFlux_eq_withDensity_serialStageDensity B n, restrict_withDensity hV] at hFlux
  have hd : Continuous (fun x => fderiv ℝ g x (affineFaceNormal L)) :=
    ((hg.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).continuous
  have hAE := (withDensity_eq_iff_of_sigmaFinite
    (measurable_serialStageDensity B n).ennreal_ofReal.aemeasurable
    hd.measurable.ennreal_ofReal.aemeasurable).mp hFlux
  refine ⟨g,hg,hAgree,?_⟩
  filter_upwards [hAE] with x hx
  have h := congrArg ENNReal.toReal hx
  change (ENNReal.ofReal (serialStageDensity B n x)).toReal =
    (ENNReal.ofReal (fderiv ℝ g x (affineFaceNormal L))).toReal at h
  have hx₀ : 0 ≤ serialStageDensity B n x := ENNReal.toReal_nonneg
  rwa [ENNReal.toReal_ofReal hx₀, ENNReal.toReal_ofReal', max_comm] at h

/-- Local signed trace integrability propagates global aperture entropy
integrability along the actual serial stages from the flat baseline. -/
theorem serialStageEntropy_integrable_of_signed_changes (B : GeneratorBounds t)
    (hShared : ∀ n, IntegrableOn
      (fun z => fluxEntropy (serialStageDensity B (n+1) z) - fluxEntropy (serialStageDensity B n z))
      (sharedSurface B n) (μHE[2]))
    (hReplacement : ∀ n, IntegrableOn (fun z => fluxEntropy (serialStageDensity B (n+1) z))
      (replacementSurface B n) (μHE[2])) (n : ℕ) :
    Integrable (fun z => fluxEntropy (serialStageDensity B n z)) (apertureArea B n) := by
  induction n with
  | zero =>
    have hOne := initial_siteDensity_ae_eq_one B (measurable_serialStageDensity B 0)
      (ae_of_all _ (fun _ => ENNReal.toReal_nonneg)) (siteFlux_eq_withDensity_serialStageDensity B 0)
    have hZero : (fun z => fluxEntropy (serialStageDensity B 0 z)) =ᵐ[siteArea B 0] 0 := by
      filter_upwards [hOne] with z hz
      simp only [fluxEntropy, hz, Pi.one_apply, Real.log_one, mul_zero, Pi.zero_apply]
    exact (integrable_zero _ _ _).congr (ae_restrict_of_ae hZero.symm)
  | succ n ih =>
    let E₀ : Ambient 3 → ℝ := fun z => fluxEntropy (serialStageDensity B n z)
    let E₁ : Ambient 3 → ℝ := fun z => fluxEntropy (serialStageDensity B (n+1) z)
    let W := openFootprintWindow
    let old := frontier (stage B 1 n)
    let new := frontier (stage B 1 (n+1))
    let C := sharedSurface B n ∩ W
    let A := replacementSurface B n
    have hA : A ⊆ W := by
      intro z hz
      by_contra hW
      have hExt : z ∈ exterior := by
        rw [exterior, ← frontier_outside_aperture B (n+1)]
        exact ⟨hz.1, hW⟩
      rw [exterior, ← frontier_outside_aperture B n] at hExt
      exact hz.2 hExt.1
    have hPartition : C ∪ A = new ∩ W := by
      ext z
      constructor
      · rintro (hz | hz)
        · exact ⟨hz.1.2, hz.2⟩
        · exact ⟨hz.1, hA hz⟩
      · intro hz
        by_cases hOld : z ∈ old
        · exact Or.inl ⟨⟨hOld, hz.1⟩, hz.2⟩
        · exact Or.inr ⟨hz.1, hOld⟩
    have hOldArea : apertureArea B n = (μHE[2] : Measure (Ambient 3)).restrict (old ∩ W) := by
      rw [apertureArea, siteArea, Measure.restrict_restrict isOpen_openFootprintWindow.measurableSet,
        inter_comm]
    have hOldInt : IntegrableOn E₀ (old ∩ W) μHE[2] := by
      change Integrable E₀ ((μHE[2] : Measure (Ambient 3)).restrict (old ∩ W))
      rwa [← hOldArea]
    have hOldShared : IntegrableOn E₀ C μHE[2] := hOldInt.mono_set (fun _ hz => ⟨hz.1.1, hz.2⟩)
    have hSigned : IntegrableOn (fun z => E₁ z - E₀ z) C μHE[2] :=
      (hShared n).mono_set inter_subset_left
    have hNewShared : IntegrableOn E₁ C μHE[2] := by
      refine (hOldShared.add hSigned).congr_fun_ae ?_
      exact ae_of_all _ (fun z => by change E₀ z + (E₁ z - E₀ z) = E₁ z; ring)
    have hNewInt : IntegrableOn E₁ (new ∩ W) μHE[2] :=
      hPartition ▸ integrableOn_union.mpr ⟨hNewShared, hReplacement n⟩
    have hNewArea : apertureArea B (n+1) = (μHE[2] : Measure (Ambient 3)).restrict (new ∩ W) := by
      rw [apertureArea, siteArea, Measure.restrict_restrict isOpen_openFootprintWindow.measurableSet,
        inter_comm]
    rw [hNewArea]
    exact hNewInt

end
end ABG4.ActualSerialStageDensity
