module

public import ABG4.MixedShiftedPower

@[expose] public section

namespace ABG4.MixedHomogeneousAperture

open Filter Harmonic MeasureTheory Metric MixedLongRunTransfer MixedPhaseGeometry
open MixedPrefixGeometry MixedShiftedOutward MixedShiftedPower OrganizedSites PhysicalMixedLayout PhysicalStage
open RoundedGenerator Set SixFaces
open scoped ENNReal Topology

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {t : Ambient 2 → ℝ}

private theorem physicalPrefixChart_eq_homeomorph (p : ℝ)
    (a : (rules (roundedNodeHeight t) p).Address) :
    physicalPrefixChart (layout (roundedNodeHeight t) p) a = (prefixChart p a).toMeasurableEquiv := by
  rw [prefixChart_numbered]
  rfl

private theorem reverse_shifted_local :
    ∃ Λ C θ : ℝ, 1 < Λ ∧ 0 ≤ C ∧ 0 < θ ∧ θ < 1 ∧
      ∀ {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ)
        (a : (rules (roundedNodeHeight t) p).Address),
        let U := suffixRoot B p a.val.length
        let L := layout (roundedNodeHeight t) p
        let μ := planarEntranceMeasure (mixedGraft_topology B p).2.2.2.1
        let ν := planarEntranceMeasure (suffixRoot_open B p a.val.length)
        ∀ s, 0 < s → ∀ x ∈ retainedWallPatch U 0 1 (1/10) s,
          let ballU := ball x (rootWallWindowRadius (1/5) (1/10) Λ s/2)
          MeasurePowerBound (normalizeOn ν (ballU ∩ openFootprintWindow))
            ((normalizeOn μ ((physicalPrefixChart L a).symm ⁻¹' ballU ∩
              physicalPrefixAperture L a)).map (physicalPrefixChart L a).symm) C θ := by
  obtain ⟨hK,hM,hε,hεK⟩ := phase_constants
  obtain ⟨Λ,C,θ,hΛ,hC,hθ,hθ₁,hComp⟩ :=
    ABG5.uniform_phase_return_power_comparison_similarity_local 2 hK hM hε hεK
  refine ⟨Λ,C,θ,hΛ,hC,hθ,hθ₁,?_⟩
  intro t B p a U L μ ν s hs x hx ballU
  let R := rules (roundedNodeHeight t) p
  let P := (L.numbered.site (R.index a)).placement
  let e := physicalPrefixChart L a
  let m := octadicScale P.exponent
  have hm : 0 < m := octadicScale_pos _
  have he : (exitSimilarity P.center hm P.frame : Ambient 3 → Ambient 3) = e := rfl
  let D := horizontalRoot (mixedGraft B p)
  have hD := (mixedGraft_topology B p).2.2.2.1
  have hU := suffixRoot_open B p a.val.length
  have hShared : e ⁻¹' D ∩ horizontalPyramid = U ∩ horizontalPyramid := by
    dsimp [e,L]
    rw [physicalPrefixChart_eq_homeomorph]
    exact genuine_suffix_agreement B p a
  let r := rootWallWindowRadius (1/5) (1/10) Λ s
  have hrb : 0 < r ∧ ball x (Λ*r) ⊆ horizontalPyramid :=
    retained_return_ball_subset_unitPyramid hΛ.le hs hx
  obtain ⟨_,hLocal⟩ := physical_prefix_return_windows_agree L a hShared hx.1.1
    (mul_pos (zero_lt_one.trans hΛ) hrb.1) hrb.2
  have hImage : e '' (U ∩ ball x (Λ*r)) = D ∩ ball (e x) (Λ*(m*r)) := by
    rw [← hLocal, e.image_preimage, show m*(Λ*r) = Λ*(m*r) by ring]
  have h := hComp hD hU (actual_mixed_outwardPhaseModels B p)
    (shiftedRoot_outwardPhaseModels B p a.val.length) x hx.1.1 r hrb.1 P.center hm P.frame
    (show exitSimilarity P.center hm P.frame '' (U ∩ ball x (Λ*r)) =
      D ∩ ball (exitSimilarity P.center hm P.frame x) (Λ*(m*r)) from by rw [he]; exact hImage)
  change _ ∧ ABG5.MeasurePowerBound
    ((normalizeOn (planarEntranceMeasure hU) (Uᶜ ∩ ball x (r/2))).map e)
    (normalizeOn (planarEntranceMeasure hD) (Dᶜ ∩ ball (e x) (m*r/2))) C θ at h
  have hMap := h.2.map e.symm.measurable
  rw [Measure.map_map e.symm.measurable e.measurable,
    show (e.symm ∘ e : Ambient 3 → Ambient 3) = id by funext z; exact e.symm_apply_apply z,
    Measure.map_id, show m*r/2 = m*(r/2) by ring] at hMap
  have hUsub : ballU ⊆ horizontalPyramid := (ball_subset_ball
    (show r/2 ≤ Λ*r by nlinarith [mul_lt_mul_of_pos_right hΛ hrb.1])).trans hrb.2
  have hAsub : e.symm ⁻¹' ballU ⊆ physicalPrefixAperture L a := by
    rw [physicalPrefixAperture_eq_window (geometry B p) a]
    intro y hy
    exact ⟨e.symm y,hUsub hy,e.apply_symm_apply y⟩
  change MeasurePowerBound (normalizeOn ν (ballU ∩ openFootprintWindow))
    ((normalizeOn μ ((e.symm ⁻¹' ballU) ∩ physicalPrefixAperture L a)).map e.symm) C θ
  rw [inter_eq_left.mpr (hUsub.trans horizontalPyramid_subset_openFootprintWindow),
    inter_eq_left.mpr hAsub]
  change MeasurePowerBound (normalizeOn ν (ball x (r/2)))
    ((normalizeOn μ (e.symm ⁻¹' ball x (r/2))).map e.symm) C θ
  rw [physicalPrefixChart_symm_preimage_ball L a]
  change MeasurePowerBound (normalizeOn ν (Uᶜ ∩ ball x (r/2)))
    ((normalizeOn μ (Dᶜ ∩ ball (e x) (m*(r/2)))).map e.symm) C θ at hMap
  rw [normalizeOn_planar_innerTarget hU, normalizeOn_planar_innerTarget hD] at hMap
  exact hMap

private theorem homogeneous_suffix_root (B : GeneratorBounds t) (label : Bool) (n : ℕ) :
    suffixRoot B (homogeneousParameter label) n =
      horizontalRoot (mixedGraft B (homogeneousParameter label)) := by
  rw [← suffixRoot_zero_eq_mixedRoot]
  apply MixedMatchedReturn.suffixRoot_eq_of_match B
  intro k
  exact (homogeneous_label label (n+k)).trans (homogeneous_label label (0+k)).symm

private theorem apertureWord_level (t : Ambient 2 → ℝ) (p : ℝ)
    (a : (rules (roundedNodeHeight t) p).Address) {x y : Ambient 3}
    (hx : x ∈ (layout (roundedNodeHeight t) p).window a)
    (hy : y ∈ (layout (roundedNodeHeight t) p).window a) :
    dist x y ≤ 2 * prefixScale p a := by
  have h := physical_dist_le_of_mem_siteWindow _ hx hy
  have he := sitePlacement_eq_wordPlacement (roundedNodeHeight t) p a
  change ((layout (roundedNodeHeight t) p).numbered.site
    ((rules (roundedNodeHeight t) p).index a)).placement = _ at he
  simpa only [prefixScale, ← he] using h

private theorem suffix_flux_in_homogeneous_root (B : GeneratorBounds t) (label : Bool) (n : ℕ) :
    planarEntranceMeasure (suffixRoot_open B (homogeneousParameter label) n) =
      planarEntranceMeasure (mixedGraft_topology B (homogeneousParameter label)).2.2.2.1 := by
  ext S hS
  rw [planarEntranceMeasure_apply _ hS, planarEntranceMeasure_apply _ hS,
    homogeneous_suffix_root B label n]

private theorem homogeneous_reference_wall (B : GeneratorBounds t) (label : Bool) :
    ∃ C β : ℝ, 0 ≤ C ∧ 0 < β ∧
      let p := homogeneousParameter label
      let μ := planarEntranceMeasure (mixedGraft_topology B p).2.2.2.1
      let D := horizontalRoot (mixedGraft B p)
      ∀ s, 0 < s → s < 1 →
        (normalizeOn μ openFootprintWindow).real (doublePyramidBadWall D 0 1 (1/5) s) ≤ C*s^β := by
  let p := homogeneousParameter label
  let R := rules (roundedNodeHeight t) p
  let L := layout (roundedNodeHeight t) p
  let a := R.root
  let μ := planarEntranceMeasure (mixedGraft_topology B p).2.2.2.1
  let D := horizontalRoot (mixedGraft B p)
  have he : prefixChart p a = Homeomorph.refl _ := by
    apply Homeomorph.ext
    intro z
    exact OctadicPlacement.unit_chart_apply z
  have hW : L.window a = horizontalPyramid := by
    rw [originalWindow_eq_wordWindow]
    change OctadicPlacement.unit.chart '' horizontalPyramid = _
    exact (Set.image_congr (fun z _ => OctadicPlacement.unit_chart_apply z)).trans (Set.image_id _)
  have hTop := mixedGraft_topology B p
  have hBra : frontier D ∩ openFootprintWindow = doublePyramidRoot D 0 1 (1/5) := by
    have hh := shifted_frontier_footprint_eq B p 0
    rw [suffixRoot_zero_eq_mixedRoot] at hh
    exact hh
  have hSupport : μ (frontier D)ᶜ = 0 :=
    outward_planarEntranceMeasure_frontier_compl hTop.2.2.2.1 subset_union_left
      (horizontalRoot_bounded_below hTop.1)
  have hNorm : normalizeOn μ openFootprintWindow = normalizeOn μ (L.window a) := by
    rw [hW]
    apply normalizeOn_congr_restrict
    apply Measure.restrict_congr_set
    filter_upwards [ae_iff.mpr hSupport] with z hz
    constructor
    · intro hf
      have hh : z ∈ doublePyramidRoot D 0 1 (1/5) := hBra ▸ ⟨hz,hf⟩
      exact horizontalPyramid_eq_unitDoublePyramid.symm ▸ hh.2
    · exact fun hy => horizontalPyramid_subset_openFootprintWindow hy
  obtain ⟨C,β,hC,hβ,hT⟩ := mixed_prefix_wall_power B p
  refine ⟨C,β,hC,hβ,?_⟩
  dsimp only
  intro s hs hs₁
  have h := hT a s hs hs₁
  rw [he] at h
  simp only [Homeomorph.refl_symm, Homeomorph.refl_apply, preimage_id] at h
  change (normalizeOn μ (L.window a)).real (doublePyramidBadWall D 0 1 (1/5) s) ≤ C*s^β at h
  rw [← hNorm] at h
  exact h

/-- The enclosing root aperture has a polynomial lower bound on the
mass of a normalized retained ball, uniform over the physical prefixes. -/
private theorem homogeneous_source_ball_lower (B : GeneratorBounds t) (p : ℝ)
    {Λ : ℝ} (hΛ : 1 < Λ) :
    ∃ c b : ℝ, 0 < c ∧ 0 ≤ b ∧ ∀ (a : (rules (roundedNodeHeight t) p).Address),
      let L := layout (roundedNodeHeight t) p
      let μ := planarEntranceMeasure (mixedGraft_topology B p).2.2.2.1
      let U := suffixRoot B p a.val.length
      ∀ s, 0 < s → s < 1 → ∀ x ∈ retainedWallPatch U 0 1 (1/10) s,
        c*s^b ≤ ((normalizeOn μ (physicalPrefixAperture L a)).map (physicalPrefixChart L a).symm).real
          (ball x (rootWallWindowRadius (1/5) (1/10) Λ s/2)) := by
  obtain ⟨K,hK,hDoub⟩ := mixed_flux_doubling B p
  let r₀ := rootWallWindowRadius (1/5) (1/10) Λ 1/2
  let J := max 1 (3/r₀)
  let b := Real.log K/Real.log 2
  have hr₀ : 0 < r₀ := by dsimp [r₀,rootWallWindowRadius]; positivity
  have hJ : 1 ≤ J := le_max_left _ _
  refine ⟨(K*J^b)⁻¹,b,by positivity,div_nonneg (Real.log_nonneg hK) (Real.log_pos (by norm_num)).le,?_⟩
  intro a L μ U s hs hs₁ x hx
  let e := physicalPrefixChart L a
  let w := octadicScale (L.numbered.site ((rules (roundedNodeHeight t) p).index a)).placement.exponent
  let r := rootWallWindowRadius (1/5) (1/10) Λ s
  have hw : 0 < w := octadicScale_pos _
  have hr : r/2 = s*r₀ := by dsimp [r,r₀,rootWallWindowRadius]; ring
  obtain ⟨hrp,hIn⟩ := retained_return_ball_subset_unitPyramid hΛ.le hs hx
  have hWin : ball x (r/2) ⊆ horizontalPyramid :=
    (ball_subset_ball (by nlinarith [mul_lt_mul_of_pos_right hΛ hrp])).trans hIn
  have hSame : e ⁻¹' horizontalRoot (mixedGraft B p) ∩ horizontalPyramid =
      U ∩ horizontalPyramid := by
    dsimp [e,L]
    rw [physicalPrefixChart_eq_homeomorph]
    exact genuine_suffix_agreement B p a
  have hwFront := (physical_prefix_return_windows_agree L a hSame hx.1.1 (half_pos hrp) hWin).1
  obtain ⟨hPos,hFin⟩ := physical_prefix_aperture_mass B p a
  have hCenter : e x ∈ L.window a := ⟨x, hWin (mem_ball_self (half_pos hrp)), rfl⟩
  have hLarge : physicalPrefixAperture L a ⊆ ball (e x) (J*(w*r₀)) := by
    rw [physicalPrefixAperture_eq_window (geometry B p) a]
    intro y hy
    have hyDist := apertureWord_level t p a hy hCenter
    have hEW : prefixScale p a = w := by
      unfold prefixScale w L
      rw [sitePlacement_eq_wordPlacement]
    rw [hEW] at hyDist
    have hJr : (3:ℝ) ≤ J*r₀ := (div_le_iff₀ hr₀).mp (le_max_right _ _)
    exact mem_ball.mpr (by nlinarith only [hyDist,mul_le_mul_of_nonneg_left hJr hw.le,hw])
  have hSmall : μ (ball (e x) (s*(w*r₀)) ∩ physicalPrefixAperture L a) =
      μ (ball (e x) (s*(w*r₀))) := by
    have hrsa : s*(w*r₀) = w*(r/2) := by rw [hr]; ring
    rw [inter_eq_left.mpr]
    rw [hrsa]
    change ball (physicalPrefixChart L a x)
      (octadicScale (L.numbered.site ((rules (roundedNodeHeight t) p).index a)).placement.exponent*(r/2))
        ⊆ physicalPrefixAperture L a
    rw [← physicalPrefixChart_symm_preimage_ball L a x (r/2),
      physicalPrefixAperture_eq_window (geometry B p) a]
    intro y hy
    exact ⟨e.symm y,hWin hy,e.apply_symm_apply y⟩
  change _ ≤ ((normalizeOn μ (physicalPrefixAperture L a)).map e.symm).real (ball x (r/2))
  rw [hr]
  exact mapped_prefix_ball_mass_lower L a hJ hK hs hs₁.le hr₀ hPos hFin hLarge hSmall
    (hDoub (e x) hwFront)

/-- The genuine homogeneous root aperture obeys the reverse power
comparison against every pulled-back actual prefix aperture. -/
theorem homogeneous_aperture_reverse_power (B : GeneratorBounds t) (label : Bool) :
    ∃ C θ : ℝ, 0 ≤ C ∧ 0 < θ ∧ θ < 1 ∧
      let p := homogeneousParameter label
      let L := layout (roundedNodeHeight t) p
      let μ := planarEntranceMeasure (mixedGraft_topology B p).2.2.2.1
      ∀ (a : (rules (roundedNodeHeight t) p).Address),
        MeasurePowerBound (physicalRootProbability (mixedGraft B p))
          ((normalizeOn μ (physicalPrefixAperture L a)).map (physicalPrefixChart L a).symm) C θ := by
  let p := homogeneousParameter label
  let L := layout (roundedNodeHeight t) p
  let hD := (mixedGraft_topology B p).2.2.2.1
  let μ := planarEntranceMeasure hD
  obtain ⟨Λ,C₀,a₀,hΛ,hC₀,ha₀,ha₀₁,hLocal⟩ := reverse_shifted_local
  obtain ⟨C₁,β,hC₁,hβ,hWall⟩ := homogeneous_reference_wall B label
  obtain ⟨c,b,hc,hb,hLower⟩ := homogeneous_source_ball_lower B p hΛ
  let κ := rootWallWindowRadius (1/5) (1/10) Λ 1
  let N := (16*(22/5:ℝ)/κ+2)^3
  let A := 3+b*a₀
  let C := max (N*C₀*c^(-a₀)) C₁ * ((1/2)^(-A) + (1/2)^β)
  let θ := a₀*(β/(A+β))
  have hκ : 0 < κ := by dsimp [κ,rootWallWindowRadius]; positivity
  have hA : 0 < A := add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg hb ha₀.le)
  have hC : 0 ≤ C :=
    mul_nonneg (hC₁.trans (le_max_right _ _)) (by positivity)
  have hθ : 0 < θ := mul_pos ha₀ (div_pos hβ (add_pos hA hβ))
  have hθ₁ : θ < 1 := calc
    θ < a₀*1 := mul_lt_mul_of_pos_left ((div_lt_one (add_pos hA hβ)).mpr (by linarith)) ha₀
    _ < 1 := by simpa only [mul_one] using ha₀₁
  refine ⟨C,θ,hC,hθ,hθ₁,?_⟩
  dsimp only
  intro a
  let U := suffixRoot B p a.val.length
  let ν := planarEntranceMeasure (suffixRoot_open B p a.val.length)
  let F := physicalPrefixAperture L a
  let e := (physicalPrefixChart L a).symm
  have hU : U = horizontalRoot (mixedGraft B p) := homogeneous_suffix_root B label a.val.length
  have hν : ν = μ := suffix_flux_in_homogeneous_root B label a.val.length
  have hPhys : physicalRootProbability (mixedGraft B p) = normalizeOn ν openFootprintWindow := by
    rw [hν]
    exact physicalRootProbability_eq_normalizeOn_planar (mixedGraft_topology B p).1 hD
  obtain ⟨hν₀,hν₁⟩ := shifted_reference_aperture_mass B p a.val.length
  obtain ⟨hμ₀,hμ₁⟩ := physical_prefix_aperture_mass B p a
  let _ := normalizeOn_isProbabilityMeasure ν openFootprintWindow hν₀.ne' hν₁
  let _ := normalizeOn_isProbabilityMeasure μ F hμ₀.ne' hμ₁
  let _ : IsProbabilityMeasure ((normalizeOn μ F).map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  change MeasurePowerBound (physicalRootProbability (mixedGraft B p)) ((normalizeOn μ F).map e) C θ
  rw [hPhys]
  apply unitPyramid_power_of_retained_returns (zero_lt_one.trans hΛ).le hC₀ hc hb ha₀ hβ
    (shifted_aperture_thin B p a.val.length) (D := U) ?_ ?_ ?_
  · intro s hs hs₁
    change (normalizeOn ν openFootprintWindow).real
      (doublePyramidBadWall U 0 1 (1/5) s) ≤ C₁*s^β
    rw [hU,hν]
    exact hWall s hs hs₁
  · intro s hs hs₁ x hx r
    have hrr : 0 < r ∧ ball x (Λ*r) ⊆ horizontalPyramid :=
      retained_return_ball_subset_unitPyramid hΛ.le hs hx
    have hsub : ball x (r/2) ⊆ openFootprintWindow :=
      ((ball_subset_ball (show r/2 ≤ Λ*r by nlinarith [mul_lt_mul_of_pos_right hΛ hrr.1])).trans
        hrr.2).trans horizontalPyramid_subset_openFootprintWindow
    have hxD : x ∈ frontier (horizontalRoot (mixedGraft B p)) := hU ▸ hx.1.1
    let M := mixedFluxData B p
    refine ⟨?_,hLower a s hs hs₁ x hx⟩
    rw [normalizeOn_real ν _ isOpen_ball.measurableSet, inter_eq_left.mpr hsub, hν]
    exact div_pos (ENNReal.toReal_pos (M.positive_ball x hxD _ (half_pos hrr.1)).ne'
        (M.finite_ball _ _))
      (ENNReal.toReal_pos (hν ▸ hν₀.ne') (hν ▸ hν₁))
  · intro s hs hs₁ x hx r
    let V := ball x (r/2)
    have he := normalizeOn_map_equiv e (normalizeOn μ F) (F := e ⁻¹' V)
      (e.measurable (show MeasurableSet V from isOpen_ball.measurableSet))
    rw [image_preimage_eq V e.surjective] at he
    rw [← he, normalizeOn_nested (e.measurable isOpen_ball.measurableSet) hμ₀.ne' hμ₁,
      normalizeOn_nested isOpen_ball.measurableSet hν₀.ne' hν₁]
    exact hLocal B p a s hs x hx

private theorem homogeneous_aperture_forward_power (B : GeneratorBounds t) (label : Bool) :
    ∃ C θ : ℝ, 0 ≤ C ∧ 0 < θ ∧ θ < 1 ∧
      let p := homogeneousParameter label
      let L := layout (roundedNodeHeight t) p
      let μ := planarEntranceMeasure (mixedGraft_topology B p).2.2.2.1
      ∀ (a : (rules (roundedNodeHeight t) p).Address),
        MeasurePowerBound
          ((normalizeOn μ (physicalPrefixAperture L a)).map (physicalPrefixChart L a).symm)
          (physicalRootProbability (mixedGraft B p)) C θ := by
  let p := homogeneousParameter label
  let hD := (mixedGraft_topology B p).2.2.2.1
  obtain ⟨Λ,C₀,C₁,c,b,a₀,β,hΛ,hC₀,hC₁,hc,hb,ha₀,ha₀₁,hβ,hPaired⟩ :=
    actual_paired_planar_returns B p
  let κ := rootWallWindowRadius (1/5) (1/10) Λ 1
  let N := (16*(22/5:ℝ)/κ+2)^3
  let A := 3+b*a₀
  let C := max (N*C₀*c^(-a₀)) C₁ * ((1/2)^(-A) + (1/2)^β)
  let θ := a₀*(β/(A+β))
  have hA : 0 < A := add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg hb ha₀.le)
  have hC : 0 ≤ C := mul_nonneg (hC₁.trans (le_max_right _ _)) (by positivity)
  have hθ : 0 < θ := mul_pos ha₀ (div_pos hβ (add_pos hA hβ))
  have hθ₁ : θ < 1 := calc
    θ < a₀*1 := mul_lt_mul_of_pos_left ((div_lt_one (add_pos hA hβ)).mpr (by linarith)) ha₀
    _ < 1 := by simpa only [mul_one] using ha₀₁
  refine ⟨C,θ,hC,hθ,hθ₁,?_⟩
  dsimp only
  intro a
  have hRef : normalizeOn (planarEntranceMeasure (suffixRoot_open B p a.val.length)) openFootprintWindow =
      physicalRootProbability (mixedGraft B p) := by
    rw [suffix_flux_in_homogeneous_root B label a.val.length]
    exact (physicalRootProbability_eq_normalizeOn_planar (mixedGraft_topology B p).1 hD).symm
  have h := (hPaired a).aperture_power
  rw [hRef] at h
  exact h

private theorem powerBound_weaken_for_probability {μ ν : Measure (Ambient 3)}
    [IsProbabilityMeasure ν] {C D θ η : ℝ} (hC : 0 ≤ C) (hCD : C ≤ D)
    (hη : 0 < η) (hθη : η ≤ θ) (h : MeasurePowerBound μ ν C θ) :
    MeasurePowerBound μ ν D η := by
  intro S hS
  have hq : ν.real S ≤ 1 := by
    simpa only [measureReal_def, ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (show ν S ≤ 1 from prob_le_one)
  have hpow : (ν.real S)^θ ≤ (ν.real S)^η := by
    by_cases hz : ν.real S = 0
    · simp only [hz, Real.zero_rpow (hη.trans_le hθη).ne', Real.zero_rpow hη.ne', le_refl]
    · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz)) hq hθη
  exact (h S hS).trans ((mul_le_mul_of_nonneg_left hpow hC).trans
    (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg ENNReal.toReal_nonneg _)))

/-- The actual conditional prefix apertures of a homogeneous root and
its own root aperture obey both power comparisons, uniformly in the prefix. -/
theorem homogeneous_aperture_twoSided_power (B : GeneratorBounds t) (label : Bool) :
    ∃ C θ : ℝ, 1 ≤ C ∧ 0 < θ ∧ θ < 1 ∧
      let p := homogeneousParameter label
      let L := layout (roundedNodeHeight t) p
      let μ := planarEntranceMeasure (mixedGraft_topology B p).2.2.2.1
      ∀ (a : (rules (roundedNodeHeight t) p).Address),
        let P := ((normalizeOn μ (physicalPrefixAperture L a)).map (physicalPrefixChart L a).symm)
        MeasurePowerBound P (physicalRootProbability (mixedGraft B p)) C θ ∧
        MeasurePowerBound (physicalRootProbability (mixedGraft B p)) P C θ := by
  obtain ⟨C₁,θ₁,hC₁,hθ₁,hθ₁',hF⟩ := homogeneous_aperture_forward_power B label
  obtain ⟨C₂,θ₂,hC₂,hθ₂,hθ₂',hR⟩ := homogeneous_aperture_reverse_power B label
  let p := homogeneousParameter label
  let L := layout (roundedNodeHeight t) p
  let μ := planarEntranceMeasure (mixedGraft_topology B p).2.2.2.1
  let C := max 1 (max C₁ C₂)
  let θ := min θ₁ θ₂
  have hC : 1 ≤ C := le_max_left _ _
  have hθ : 0 < θ := lt_min hθ₁ hθ₂
  have hθ' : θ < 1 := (min_le_left _ _).trans_lt hθ₁'
  refine ⟨C,θ,hC,hθ,hθ',?_⟩
  dsimp only
  intro a
  let P := ((normalizeOn μ (physicalPrefixAperture L a)).map (physicalPrefixChart L a).symm)
  let _ := physicalRootProbability_isProbabilityMeasure (horizontalRootMeasure_univ_pos
    (mixedGraft_topology B p).1 (mixedGraft_topology B p).2.2.2.1).ne'
  obtain ⟨hPos,hFin⟩ := physical_prefix_aperture_mass B p a
  let _ := normalizeOn_isProbabilityMeasure μ (physicalPrefixAperture L a) hPos.ne' hFin
  let _ : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (physicalPrefixChart L a).symm.measurable.aemeasurable).mpr
      inferInstance
  exact ⟨powerBound_weaken_for_probability hC₁ ((le_max_left _ _).trans (le_max_right _ _))
      hθ (min_le_left _ _) (hF a),
    powerBound_weaken_for_probability hC₂ ((le_max_right _ _).trans (le_max_right _ _))
      hθ (min_le_right _ _) (hR a)⟩

end
end ABG4.MixedHomogeneousAperture
