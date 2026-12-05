module

public import ABG4.MixedShiftedOutward
public import ABG4.MixedWindowTrapping

@[expose] public section

namespace ABG4.MixedShiftedPower

open Filter Harmonic MeasureTheory Metric MixedLongRunTransfer MixedPhaseGeometry MixedPrefixGeometry
open MixedShiftedOutward OrganizedSites PhysicalMixedLayout PhysicalStage RoundedGenerator Set SixFaces
open scoped ENNReal Topology

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {t : Ambient 2 → ℝ}

local instance wordMeasurableSpace {count : ℕ → ℕ} : MeasurableSpace (Word count) := ⊤

private theorem physicalPrefixChart_eq_homeomorph (p : ℝ)
    (a : (rules (roundedNodeHeight t) p).Address) :
    physicalPrefixChart (layout (roundedNodeHeight t) p) a = (prefixChart p a).toMeasurableEquiv := by
  rw [prefixChart_numbered]
  rfl

/-- Uniform comparison of the actual local entrance laws of the physical
parent and its literal shifted suffix, in the suffix's coordinates. -/
theorem actual_shifted_localReturns :
    ∃ Λ C θ : ℝ, 1 < Λ ∧ 0 ≤ C ∧ 0 < θ ∧ θ < 1 ∧
      ∀ {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ)
        (a : (rules (roundedNodeHeight t) p).Address),
        let U := suffixRoot B p a.val.length
        let L := layout (roundedNodeHeight t) p
        let μ := planarEntranceMeasure (mixedGraft_topology B p).2.2.2.1
        let ν := planarEntranceMeasure (suffixRoot_open B p a.val.length)
        ∀ s, 0 < s → ∀ x ∈ retainedWallPatch U 0 1 (1/10) s,
          let ballU := ball x (rootWallWindowRadius (1/5) (1/10) Λ s/2)
          MeasurePowerBound
            ((normalizeOn μ ((physicalPrefixChart L a).symm ⁻¹' ballU ∩
              physicalPrefixAperture L a)).map (physicalPrefixChart L a).symm)
            (normalizeOn ν (ballU ∩ openFootprintWindow)) C θ := by
  obtain ⟨hK,hM,hε,hεK⟩ := phase_constants
  obtain ⟨Λ,C,θ,hΛ,hC,hθ,hθ₁,hComp⟩ :=
    ABG5.uniform_phase_return_power_comparison_similarity_local 2 hK hM hε hεK
  refine ⟨Λ,C,θ,hΛ,hC,hθ,hθ₁,?_⟩
  intro t B p a U L μ ν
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
  apply pairedPlanar_localReturns_of_prefix_agreement (geometry B p) a hD hU hΛ hShared
  intro x hx _ r hr hLocal
  have hImage : e '' (U ∩ ball x (Λ*r)) = D ∩ ball (e x) (Λ*(m*r)) := by
    rw [← hLocal, e.image_preimage, show m*(Λ*r) = Λ*(m*r) by ring]
  have h := hComp hD hU (actual_mixed_outwardPhaseModels B p)
    (shiftedRoot_outwardPhaseModels B p a.val.length) x hx r hr P.center hm P.frame
    (show exitSimilarity P.center hm P.frame '' (U ∩ ball x (Λ*r)) =
      D ∩ ball (exitSimilarity P.center hm P.frame x) (Λ*(m*r)) from by rw [he]; exact hImage)
  change ABG5.MeasurePowerBound
    (normalizeOn (planarEntranceMeasure hD) (Dᶜ ∩ ball (e x) (m*r/2)))
    ((normalizeOn (planarEntranceMeasure hU) (Uᶜ ∩ ball x (r/2))).map e)
    C θ ∧ _ at h
  have hMap := h.1.map e.symm.measurable
  rw [Measure.map_map e.symm.measurable e.measurable,
    show (e.symm ∘ e : Ambient 3 → Ambient 3) = id by
      funext z; exact e.symm_apply_apply z, Measure.map_id,
    show m*r/2 = m*(r/2) by ring] at hMap
  exact hMap

private theorem shifted_aperture_thin (B : GeneratorBounds t) (p : ℝ) (i : ℕ) :
    doublePyramidRoot (suffixRoot B p i) 0 1 (1/5) ⊆ closedThinPyramid 0 1 (1/10) := by
  intro z hz j
  have hpyr := horizontalPyramid_eq_unitDoublePyramid.symm ▸ hz.2
  have hf := horizontalPyramid_subset_openFootprintWindow hpyr
  have h := suffix_frontier_thin_projection B p i hz.1 hf j
  exact ⟨by simpa [pyramidWallGap] using (sub_nonneg.mpr (hf j).le),
    by simpa [pyramidHeight,pyramidWallGap] using h⟩

private theorem shifted_frontier_footprint_eq (B : GeneratorBounds t) (p : ℝ) (i : ℕ) :
    frontier (suffixRoot B p i) ∩ openFootprintWindow =
      doublePyramidRoot (suffixRoot B p i) 0 1 (1/5) := by
  ext z
  constructor
  · rintro ⟨hz,hf⟩
    refine ⟨hz, horizontalPyramid_eq_unitDoublePyramid ▸ ?_⟩
    intro j
    have h := suffix_frontier_thin_projection B p i hz hf j
    have hp : 0 < 1/2-|z.ofLp j.castSucc| := sub_pos.mpr (hf j)
    change |z.ofLp 2| < (1/5:ℝ)*(1/2-|z.ofLp j.castSucc|)
    linarith only [h,hp]
  · rintro ⟨hz,hp⟩
    exact ⟨hz, horizontalPyramid_subset_openFootprintWindow
      (horizontalPyramid_eq_unitDoublePyramid.symm ▸ hp)⟩

private theorem shifted_reference_aperture_mass (B : GeneratorBounds t) (p : ℝ) (i : ℕ) :
    let ν := planarEntranceMeasure (suffixRoot_open B p i)
    0 < ν openFootprintWindow ∧ ν openFootprintWindow ≠ ∞ := by
  intro ν
  have hpyr := suffixGraft_subset_pyramid B p i
  have hU : IsOpen (horizontalRoot (suffixGraft B p i)) := suffixRoot_open B p i
  change 0 < planarEntranceMeasure hU openFootprintWindow ∧
    planarEntranceMeasure hU openFootprintWindow ≠ ∞
  rw [← horizontalRootMeasure_univ_eq_planarEntranceMeasure hpyr hU]
  exact ⟨horizontalRootMeasure_univ_pos hpyr hU, measure_ne_top _ _⟩

private theorem physical_prefix_aperture_mass (B : GeneratorBounds t) (p : ℝ)
    (a : (rules (roundedNodeHeight t) p).Address) :
    let L := layout (roundedNodeHeight t) p
    let μ := planarEntranceMeasure (mixedGraft_topology B p).2.2.2.1
    0 < μ (physicalPrefixAperture L a) ∧ μ (physicalPrefixAperture L a) ≠ ∞ := by
  intro L μ
  let R := rules (roundedNodeHeight t) p
  let s := L.numbered.site (R.index a)
  let w := octadicScale s.placement.exponent
  have hw := octadicScale_pos s.placement.exponent
  let F := mixedFluxData B p
  rw [physicalPrefixAperture_eq_window (geometry B p) a]
  obtain ⟨x,hx,hCore⟩ := mixed_address_frontier_core B p a
  refine ⟨(F.positive_ball x hx _ (mul_pos (by norm_num : (0:ℝ) < 1/80) (octadicScale_pos _))).trans_le
    (measure_mono hCore), ?_⟩
  have hCenter : s.placement.chart 0 ∈ siteWindow s := by
    refine ⟨0, ?_, rfl⟩
    intro j
    change |(0:ℝ)| < (1/5:ℝ)*(1/2-|0|)
    norm_num
  have hS : L.window a ⊆ ball (s.placement.chart 0) (3*w) := by
    intro y hy
    have he := physical_dist_le_of_mem_siteWindow s hy hCenter
    exact mem_ball.mpr (he.trans_lt (by linarith only [hw]))
  exact ne_top_of_le_ne_top (F.finite_ball _ _) (measure_mono hS)

private theorem shifted_ref_retained_mass_lower (B : GeneratorBounds t) (p : ℝ)
    {Λ K : ℝ} (hΛ : 1 < Λ) (hK : 1 ≤ K)
    (hDouble : ∀ i, let U := suffixRoot B p i
      let ν := planarEntranceMeasure (suffixRoot_open B p i)
      ∀ x ∈ frontier U, ∀ r > 0, ν (ball x (2*r)) ≤ ENNReal.ofReal K*ν (ball x r)) :
    ∃ c b : ℝ, 0 < c ∧ 0 ≤ b ∧ ∀ i, let U := suffixRoot B p i
      let ν := planarEntranceMeasure (suffixRoot_open B p i)
      ∀ s, 0 < s → s < 1 → ∀ x ∈ retainedWallPatch U 0 1 (1/10) s,
        c*s^b ≤ (normalizeOn ν openFootprintWindow).real
          (ball x (rootWallWindowRadius (1/5) (1/10) Λ s/2)) := by
  let r₀ := rootWallWindowRadius (1/5) (1/10) Λ 1 / 2
  let A := max 1 ((44/5:ℝ)/r₀)
  let b := Real.log K/Real.log 2
  have hb : 0 ≤ b := div_nonneg (Real.log_nonneg hK) (Real.log_pos (by norm_num)).le
  refine ⟨(K*A^b)⁻¹,b,by dsimp [A]; positivity,hb,?_⟩
  intro i U ν s hs hs₁ x hx
  have hSupport : ν (frontier U)ᶜ = 0 :=
    outward_planarEntranceMeasure_frontier_compl (suffixRoot_open B p i) subset_union_left
      (horizontalRoot_bounded_below (suffixGraft_subset_pyramid B p i))
  let F := doublePyramidRoot U 0 1 (1/5)
  have hMeasure : ν openFootprintWindow = ν F := by
    apply measure_congr
    filter_upwards [ae_iff.mpr hSupport] with y hy
    have he : frontier U ∩ openFootprintWindow = F := shifted_frontier_footprint_eq B p i
    rw [← he]
    exact ⟨fun hh => ⟨hy,hh⟩, fun hh => hh.2⟩
  have hNorm : normalizeOn ν openFootprintWindow = normalizeOn ν F := by
    apply normalizeOn_congr_restrict
    apply Measure.restrict_congr_set
    filter_upwards [ae_iff.mpr hSupport] with y hy
    have he : frontier U ∩ openFootprintWindow = F := shifted_frontier_footprint_eq B p i
    rw [← he]
    exact ⟨fun hh => ⟨hy,hh⟩, fun hh => hh.2⟩
  obtain ⟨hPos,hFin⟩ := shifted_reference_aperture_mass B p i
  change 0 < ν openFootprintWindow at hPos
  change ν openFootprintWindow ≠ ∞ at hFin
  rw [hMeasure] at hPos hFin
  rw [hNorm]
  exact unitPyramid_retained_ball_fraction hΛ hK hs hs₁.le hSupport (shifted_aperture_thin B p i)
    hPos hFin (hDouble i) hx

private theorem physical_retained_mass_positive (B : GeneratorBounds t) (p : ℝ)
    (a : (rules (roundedNodeHeight t) p).Address)
    {Λ s : ℝ} (hΛ : 1 < Λ) (hs : 0 < s)
    {x : Ambient 3} (hx : x ∈ retainedWallPatch (suffixRoot B p a.val.length) 0 1 (1/10) s) :
    let L := layout (roundedNodeHeight t) p
    let μ := planarEntranceMeasure (mixedGraft_topology B p).2.2.2.1
    let e := physicalPrefixChart L a
    let r := rootWallWindowRadius (1/5) (1/10) Λ s
    0 < ((normalizeOn μ (physicalPrefixAperture L a)).map e.symm).real (ball x (r/2)) := by
  intro L μ e r
  have hR : 0 < r ∧ ball x (Λ*r) ⊆ horizontalPyramid :=
    retained_return_ball_subset_unitPyramid hΛ.le hs hx
  have hSmall : ball x (r/2) ⊆ horizontalPyramid :=
    (ball_subset_ball (by nlinarith [mul_lt_mul_of_pos_right hΛ hR.1])).trans hR.2
  have hFront : e x ∈ frontier (horizontalRoot (mixedGraft B p)) := by
    have h := (genuine_return_window B p a hx.1.1 (half_pos hR.1) hSmall).1
    dsimp [e,L]
    rw [physicalPrefixChart_eq_homeomorph]
    exact h
  have hSubset : (e.symm ⁻¹' ball x (r/2)) ⊆ physicalPrefixAperture L a := by
    rw [physicalPrefixAperture_eq_window (geometry B p) a]
    intro y hy
    exact ⟨e.symm y, hSmall hy, e.apply_symm_apply y⟩
  have hPre := physicalPrefixChart_symm_preimage_ball L a x (r/2)
  have hRadius : 0 < octadicScale (L.numbered.site ((rules (roundedNodeHeight t) p).index a)).placement.exponent*
      (r/2) := mul_pos (octadicScale_pos _) (half_pos hR.1)
  obtain ⟨hPos,hFin⟩ := physical_prefix_aperture_mass B p a
  let F := mixedFluxData B p
  rw [map_measureReal_apply e.symm.measurable isOpen_ball.measurableSet,
    normalizeOn_real μ _ (isOpen_ball.measurableSet.preimage e.symm.measurable),
    inter_eq_left.mpr hSubset]
  change 0 < μ.real (e.symm ⁻¹' ball x (r/2)) / μ.real (physicalPrefixAperture L a)
  rw [show e.symm ⁻¹' ball x (r/2) = ball (e x) (_*(r/2)) from hPre]
  exact div_pos (ENNReal.toReal_pos (F.positive_ball _ hFront _ hRadius).ne' (F.finite_ball _ _))
    (ENNReal.toReal_pos hPos.ne' hFin)

private theorem shifted_source_wall_tail (B : GeneratorBounds t) (p : ℝ) :
    ∃ C β : ℝ, 0 ≤ C ∧ 0 < β ∧ ∀ (a : (rules (roundedNodeHeight t) p).Address),
      let L := layout (roundedNodeHeight t) p
      let μ := planarEntranceMeasure (mixedGraft_topology B p).2.2.2.1
      let U := suffixRoot B p a.val.length
      ∀ s, 0 < s → s < 1 →
        ((normalizeOn μ (physicalPrefixAperture L a)).map (physicalPrefixChart L a).symm).real
          (doublePyramidBadWall U 0 1 (1/5) s) ≤ C*s^β := by
  obtain ⟨C,β,hC,hβ,hWall⟩ := mixed_prefix_wall_power B p
  refine ⟨C,β,hC,hβ,?_⟩
  intro a L μ U s hs hs₁
  let V := (prefixChart p a) ⁻¹' horizontalRoot (mixedGraft B p)
  have hRoot : doublePyramidRoot V 0 1 (1/5) = doublePyramidRoot U 0 1 (1/5) :=
    doublePyramidRoot_eq_of_agree (by
      rw [← horizontalPyramid_eq_unitDoublePyramid]
      exact genuine_suffix_agreement B p a)
  have hBad : doublePyramidBadWall V 0 1 (1/5) s = doublePyramidBadWall U 0 1 (1/5) s := by
    unfold doublePyramidBadWall
    rw [hRoot]
  rw [← hBad, map_measureReal_apply (physicalPrefixChart L a).symm.measurable
    (measurableSet_doublePyramidBadWall V 0 1 (1/5) s),
    physicalPrefixAperture_eq_window (geometry B p) a]
  change (normalizeOn μ (L.window a)).real
    ((physicalPrefixChart L a).symm ⁻¹' doublePyramidBadWall V 0 1 (1/5) s) ≤ _
  dsimp [L]
  rw [physicalPrefixChart_eq_homeomorph]
  exact hWall a s hs hs₁

/-- The paired data use both literal planar fluxes and constants independent
of the prefix and of the depth of its isolated future. -/
theorem actual_paired_planar_returns (B : GeneratorBounds t) (p : ℝ) :
    ∃ Λ C₀ C₁ c b θ β : ℝ, 1 < Λ ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 < c ∧ 0 ≤ b ∧ 0 < θ ∧ θ < 1 ∧ 0 < β ∧
      ∀ (a : (rules (roundedNodeHeight t) p).Address),
        let L := layout (roundedNodeHeight t) p
        PairedPlanarReturnData (suffixRoot B p a.val.length)
          (planarEntranceMeasure (mixedGraft_topology B p).2.2.2.1)
          (planarEntranceMeasure (suffixRoot_open B p a.val.length))
          (physicalPrefixAperture L a) openFootprintWindow (physicalPrefixChart L a).symm
          Λ C₀ C₁ c b θ β := by
  obtain ⟨Λ,C₀,θ,hΛ,hC₀,hθ,hθ₁,hLocal⟩ := actual_shifted_localReturns
  obtain ⟨C₁,β,hC₁,hβ,hWall⟩ := shifted_source_wall_tail B p
  obtain ⟨hK,hM,hε,hεK⟩ := phase_constants
  obtain ⟨K,_,hF⟩ := ABG5.planarEntranceMeasure_doubling_of_bilateral_phase_models 2 hK hM hε hεK
  have hDu (i : ℕ) :
      ∀ x ∈ frontier (suffixRoot B p i), ∀ r > 0,
        planarEntranceMeasure (suffixRoot_open B p i) (ball x (2*r)) ≤
          ENNReal.ofReal (max 1 K)*planarEntranceMeasure (suffixRoot_open B p i) (ball x r) := by
    have G := shiftedRoot_outwardPhaseModels B p i
    obtain ⟨floor,hFloor⟩ := G.lower
    intro x hx r hr
    have h := (hF (suffixRoot_open B p i) G.connected G.upper (H := -floor)
      (by simpa only [neg_neg] using hFloor) G.localModels x hx r hr).2
    exact h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)
  obtain ⟨c,b,hc,hb,hMass⟩ := shifted_ref_retained_mass_lower B p hΛ (le_max_left 1 K) hDu
  refine ⟨Λ,C₀,C₁,c,b,θ,β,hΛ,hC₀,hC₁,hc,hb,hθ,hθ₁,hβ,?_⟩
  intro a L
  obtain ⟨hs₀,hs₁⟩ := physical_prefix_aperture_mass B p a
  obtain ⟨hr₀,hr₁⟩ := shifted_reference_aperture_mass B p a.val.length
  refine ⟨(zero_lt_one.trans hΛ).le,hC₀,hc,hb,hθ,hβ,hs₀.ne',hs₁,hr₀.ne',hr₁,
    shifted_aperture_thin B p a.val.length,hWall a,?_,fun s hs _ => hLocal B p a s hs⟩
  intro s hs hs₁ x hx
  exact ⟨physical_retained_mass_positive B p a hΛ hs hx, hMass a.val.length s hs hs₁ x hx⟩

/-- The mixed transfer follows from the homogeneous information and
width rates. The aperture power, long-run geometry and moments are
derived from the physical Brownian experiments. -/
theorem actual_word_transfer_from_homogeneous_rates (B : GeneratorBounds t) (p : ℝ)
    (hRate χRate : Bool → ℝ)
    (homogeneous : ∀ label, ∀ᵐ z ∂(homogeneousExperiment B label).law,
      Tendsto (fun k => blockInformation ((homogeneousExperiment B label).wordLaw k) k
        ((homogeneousExperiment B label).code.word 0 k z)) atTop (𝓝 (hRate label)) ∧
      Tendsto (fun k => PhysicalAddressCode.wordWidth k
        ((homogeneousExperiment B label).code.word 0 k z)) atTop (𝓝 (χRate label))) :
    Nonempty (PhysicalWordTransfer (PhysicalAddressCode.ofGeometry (geometry B p))
      (physicalRootProbability (mixedGraft B p)) p (positiveProfile B) hRate χRate) := by
  let A := PhysicalAddressCode.ofGeometry (geometry B p)
  let μ := physicalRootProbability (mixedGraft B p)
  have hLen (n : ℕ) (a : (rules (roundedNodeHeight t) p).Address)
      (ha : μ (A.atDepth n ⁻¹' {a}) ≠ 0) : a.val.length = n := by
    have hNE : (A.atDepth n ⁻¹' {a}).Nonempty :=
      nonempty_iff_ne_empty.mpr (fun h => ha (h ▸ measure_empty))
    obtain ⟨z,hz⟩ := hNE
    have hz' : A.atDepth n z = a := hz
    rw [← hz', A.depth]
  obtain ⟨M⟩ := mixed_step_moments B p
  obtain ⟨Λ,C₀,C₁,c,b,θ,β,hΛ,hC₀,_,hc,hb,hθ,hθ₁,hβ,hCompare⟩ :=
    actual_paired_planar_returns B p
  refine ⟨PhysicalWordTransfer.of_pairedReturns (geometry B p) A (mixedGraft_topology B p).1
    (mixedGraft_topology B p).2.2.2.1 M (homogeneousExperiment B) (shiftedExperiment B p)
    homogeneous (physicalLongRunGeometry B p) (mixed_ae_coded_window B p)
    (C₁ := C₁) (zero_lt_one.trans hΛ).le hC₀ hc hb hθ hθ₁ hβ ?_ ?_⟩
  · intro n a ha
    have haLen := hLen n a ha
    have h := hCompare a
    simp only [haLen] at h
    simpa only [shiftedExperiment_graft, suffixRoot] using h
  · intro n k a ha
    exact actual_word_chart_agreement B p n k a (hLen n a ha)

end
end ABG4.MixedShiftedPower
