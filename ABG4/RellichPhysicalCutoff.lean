module

public import ABG4.RellichCapGeometry
public import ABG4.RellichCutoffBound

/-!
# Rellich estimate for a physical correction locally smooth off the seams
-/

@[expose] public section

namespace ABG4.Periodic

open Filter Function MeasureTheory Set
open scoped ContDiff Topology
open ABG4.PhysicalStage

noncomputable section

/-- The direct Rellich passage uses smooth extensions only locally away
from the seams. The input seam integral uses the original physical
correction and the volume energy on the original cap. -/
theorem capProfile_R42_trace_bound_of_local_extensions (P : CapProfile)
    (hLip : LipschitzWith 1 P.height)
    (φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)))
    (hφ : Tendsto (fun j ↦ (φ j).rOut) atTop (𝓝 0))
    {L M U₁ W F : ℝ} {v ψ : Phase × ℝ → ℝ} {g : Phase → ℝ}
    (hL : 0 ≤ L) (hψ : ContDiff ℝ 1 ψ) (hW : 0 ≤ W) (hF : 0 ≤ F)
    (hTop : ∀ p ∈ rellichSquare L, (P.height ∘ rellichHorizontalPoint) p ≤ M)
    (hψTop : ∀ p ∈ rellichSquare L, ψ (p,M) = 0)
    (hψx : ∀ y z, ψ ((L,y),z) = 0 ∧ ψ ((0,y),z) = 0)
    (hψy : ∀ x z, ψ ((x,L),z) = 0 ∧ ψ ((x,0),z) = 0)
    (hψBounds : ∀ w ∈ rellichGraphCap (P.height ∘ rellichHorizontalPoint) L M,
      0 ≤ ψ w ∧ ψ w ≤ 1)
    (hψGrad : ∀ w ∈ rellichActiveCap (P.height ∘ rellichHorizontalPoint) L M ψ,
      Real.sqrt (cartGradSq ψ w) ≤ 512)
    (hArea : volume.real (rellichSquare L) ≤ 1)
    (hBdry : EqOn (rellichGraphTrace (P.height ∘ rellichHorizontalPoint) v) g (rellichSquare L))
    (hTrace : ∀ᵐ p ∂volume.restrict (rellichSquare L), rellichSlopeSq g p ≤ U₁^2)
    (hWi : IntegrableOn (cartGradSq v) (rellichActiveCap (P.height ∘ rellichHorizontalPoint) L M ψ))
    (hFi : IntegrableOn (fun w ↦ (cartLaplacian v w)^2)
      (rellichActiveCap (P.height ∘ rellichHorizontalPoint) L M ψ))
    (hWb : (∫ w in rellichActiveCap (P.height ∘ rellichHorizontalPoint) L M ψ,
      cartGradSq v w) ≤ W)
    (hFb : (∫ w in rellichActiveCap (P.height ∘ rellichHorizontalPoint) L M ψ,
      (cartLaplacian v w)^2) ≤ F^2)
    (χ : ℕ → Phase × ℝ → ℝ) (hχ : ∀ j, ContDiff ℝ 1 (χ j))
    (hχBounds : ∀ j w, w ∈ rellichGraphCap (P.height ∘ rellichHorizontalPoint) L M →
      0 ≤ χ j w ∧ χ j w ≤ 1)
    (hLocal : let H := P.height ∘ rellichHorizontalPoint
      let cap := rellichGraphCap H L M
      ∀ j w, w ∈ cap ∩ tsupport (χ j) → ∃ V : Phase × ℝ → ℝ,
        ContDiffAt ℝ 2 V w ∧ V =ᶠ[𝓝[cap] w] v)
    (hUnique : let H := P.height ∘ rellichHorizontalPoint
      ∀ᵐ p ∂volume.restrict (rellichTraceWindow H L ψ),
        UniqueDiffWithinAt ℝ (rellichGraphCap H L M) (p,H p))
    (hχlim : let H := P.height ∘ rellichHorizontalPoint
      ∀ᵐ p ∂volume.restrict (rellichTraceWindow H L ψ),
        Tendsto (fun j ↦ χ j (p,H p)) atTop (𝓝 1))
    (hSeam : let H := P.height ∘ rellichHorizontalPoint
      Tendsto (fun j ↦ ∫ w in rellichGraphCap H L M,
        |ψ w| * Real.sqrt (cartGradSq (χ j) w) * cartGradSq v w) atTop (𝓝 0)) :
    let H := P.height ∘ rellichHorizontalPoint
    let U := rellichTraceWindow H L ψ
    let q := fun p ↦ cartGradSqWithin (rellichGraphCap H L M) v (p,H p)
    let R := 64*(U₁^2 + 512*W + 2*Real.sqrt W*F)
    IntegrableOn q U ∧ IntegrableOn (fun p ↦ rellichGraphJacobian H p * q p) U ∧
      (∫ p in U, rellichGraphJacobian H p * q p) ≤ R ∧ (∫ p in U, q p) ≤ R := by
  intro H U q R
  let S := rellichSquare L
  let cap := rellichGraphCap H L M
  let op := rellichOpenCap H L M
  let ac := rellichActiveCap H L M ψ
  let μ : Measure (Phase × ℝ) := volume.restrict cap
  let ν : Measure Phase := volume.restrict U
  have hH : Continuous H := P.continuous_height.comp rellichHorizontalPoint.continuous
  have hC := isCompact_rellichGraphCap hH L M
  have hO := isOpen_rellichOpenCap hH L M
  obtain ⟨V, w, hOpen, hK, hw, hEq, hGrad, hLap⟩ : ∃ (V : ℕ → Set (Phase × ℝ))
      (w : ℕ → Phase × ℝ → ℝ), (∀ j, IsOpen (V j)) ∧
        (∀ j, cap ∩ tsupport (χ j) ⊆ V j) ∧ (∀ j, ContDiff ℝ 2 (w j)) ∧
        (∀ j, EqOn (w j) v (cap ∩ V j)) ∧
        (∀ j, EqOn (cartGradSq (w j)) (cartGradSq v) (op ∩ V j)) ∧
        (∀ j, EqOn (cartLaplacian (w j)) (cartLaplacian v) (op ∩ V j)) := by
    have e (j : ℕ) := exists_smooth_cap_extension hH
      (hC.inter_right (isClosed_tsupport (χ j))) (hLocal j)
    choose V w hV hX hw hEq hD hL using e
    exact ⟨V,w,hV,hX,hw,hEq,hD,hL⟩
  have hBoth : ∀ᵐ x ∂μ, x ∈ cap ∧ x ∈ op := by
    have hop : ∀ᵐ x ∂μ, x ∈ op := by
      change ∀ᵐ x ∂volume.restrict cap, x ∈ op
      rw [restrict_rellichGraphCap_eq_open hH L M]
      exact ae_restrict_mem hO.measurableSet
    filter_upwards [hop, ae_restrict_mem (μ := volume) hC.measurableSet] with x hx hx'
    exact ⟨hx',hx⟩
  have hCut (j : ℕ) (x : Phase × ℝ) (hx : x ∈ cap) :
      χ j x ≠ 0 → x ∈ V j :=
    fun h ↦ hK j ⟨hx, subset_tsupport (χ j) h⟩
  have hActiveMeas : MeasurableSet (tsupport ψ) := (isClosed_tsupport ψ).measurableSet
  have hActEq : volume.restrict ac = μ.restrict (tsupport ψ) := by
    rw [Measure.restrict_restrict hActiveMeas, inter_comm]
    rfl
  have hBound (j : ℕ) :
      (∫ x in cap, χ j x * rellichVolumeDensity (w j) ψ x) ≤ 3*512*W + 2*Real.sqrt W*F := by
    have hA : ∀ᵐ x ∂volume.restrict ac, x ∈ cap ∧ x ∈ op := by
      rw [hActEq]
      exact ae_restrict_of_ae hBoth
    have hG : ∀ᵐ x ∂volume.restrict ac,
        χ j x * cartGradSq (w j) x ≤ cartGradSq v x := by
      filter_upwards [hA] with x hx
      by_cases hz : χ j x = 0
      · rw [hz,zero_mul]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      · rw [hGrad j ⟨hx.2, hCut j x hx.1 hz⟩]
        exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (hχBounds j x hx.1).2
    have hF : ∀ᵐ x ∂volume.restrict ac,
        χ j x * (cartLaplacian (w j) x)^2 ≤ (cartLaplacian v x)^2 := by
      filter_upwards [hA] with x hx
      by_cases hz : χ j x = 0
      · simp [hz,sq_nonneg]
      · rw [hLap j ⟨hx.2,hCut j x hx.1 hz⟩]
        exact mul_le_of_le_one_left (sq_nonneg _) (hχBounds j x hx.1).2
    have hG₀ : ∀ᵐ x ∂volume.restrict ac, 0 ≤ χ j x * cartGradSq (w j) x :=
      hA.mono fun x hx ↦ mul_nonneg (hχBounds j x hx.1).1
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hF₀ : ∀ᵐ x ∂volume.restrict ac, 0 ≤ χ j x * (cartLaplacian (w j) x)^2 :=
      hA.mono fun x hx ↦ mul_nonneg (hχBounds j x hx.1).1 (sq_nonneg _)
    have hw' : ContDiff ℝ (1+1) (w j) := (hw j).of_le (by norm_num)
    have hGF := (cartGradSq_contDiff hw').continuous
    have hLF : Continuous (cartLaplacian (w j)) := continuous_finsetSum _ fun i _ ↦
      (cartPartial_contDiff (n := 0)
        ((cartPartial_contDiff hw' i).of_le (by norm_num)) i).continuous
    have hi := hWi.mono_nonneg ((hχ j).continuous.mul hGF).aestronglyMeasurable hG₀ hG
    have hiF := hFi.mono_nonneg ((hχ j).continuous.mul (hLF.pow 2)).aestronglyMeasurable hF₀ hF
    exact (le_abs_self _).trans (abs_rellichVolumeDensity_weighted_integral_le hH (hw j) hψ
      (hχ j).continuous (by norm_num) ‹0 ≤ F› (fun x hx ↦ (hχBounds j x hx).1)
      hψBounds hψGrad ((integral_mono_ae hi hWi hG).trans hWb)
      ((integral_mono_ae hiF hFi hF).trans hFb))
  have hSq : Ioo (0 : ℝ) L ×ˢ Ioo (0 : ℝ) L =ᵐ[(volume : Measure Phase)] S := by
    rw [Measure.volume_eq_prod, show S = Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L by
      ext p
      change (_ ∧ _) ∧ (_ ∧ _) ↔ (_ ∧ _) ∧ (_ ∧ _)
      tauto]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  have hSI : ∀ᵐ p ∂volume.restrict S, p ∈ Ioo (0 : ℝ) L ×ˢ Ioo (0 : ℝ) L := by
    rw [Measure.restrict_congr_set hSq.symm]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  have hGP : Continuous (fun p : Phase ↦ (p,H p)) := continuous_id.prodMk hH
  have hT (j : ℕ) : ∀ᵐ p ∂volume.restrict S,
      ((χ j) * ψ) (p,H p) ≠ 0 → rellichTraceGradSq H (w j) p ≤ U₁^2 := by
    filter_upwards [hSI,hTrace] with p hp hgp hη
    have hpS : p ∈ S := ⟨⟨hp.1.1.le,hp.2.1.le⟩,⟨hp.1.2.le,hp.2.2.le⟩⟩
    have hV : (p,H p) ∈ V j := hCut j _ ⟨hpS,le_rfl,hTop p hpS⟩
      (fun hz ↦ hη (by simp [hz]))
    have hNeighborhood : ∀ᶠ x in 𝓝 p, x ∈ Ioo (0 : ℝ) L ×ˢ Ioo (0 : ℝ) L ∧ (x,H x) ∈ V j :=
      ((isOpen_Ioo.prod isOpen_Ioo).inter ((hOpen j).preimage hGP)).mem_nhds ⟨hp,hV⟩
    have hFun : rellichGraphTrace H (w j) =ᶠ[𝓝 p] g := by
      filter_upwards [hNeighborhood] with x hx
      have hxS : x ∈ S := ⟨⟨hx.1.1.1.le,hx.1.2.1.le⟩,⟨hx.1.1.2.le,hx.1.2.2.le⟩⟩
      exact (hEq j ⟨⟨hxS,le_rfl,hTop x hxS⟩,hx.2⟩).trans (hBdry hxS)
    simpa only [rellichTraceGradSq, rellichSlopeSq, hFun.fderiv_eq] using hgp
  have hErr : Tendsto (fun j ↦ ∫ x in cap, rellichCutoffError (w j) ψ (χ j) x) atTop (𝓝 0) := by
    apply tendsto_rellichCutoffError_of_seam_energy hH hψ w χ hw hχ
    refine hSeam.congr ?_
    intro j
    apply integral_congr_ae
    filter_upwards [hBoth] with x hx
    by_cases hs : x ∈ tsupport (χ j)
    · rw [hGrad j ⟨hx.2,hK j ⟨hx.1,hs⟩⟩]
    · have hz : cartGradSq (χ j) x = 0 := by
        simp [cartGradSq,cartPartial,fderiv_of_notMem_tsupport ℝ hs]
      simp [hz]
  have hUmeas : MeasurableSet U := (isClosed_eq (hψ.continuous.comp hGP)
    continuous_const).measurableSet.inter measurableSet_Icc
  have hAgree : ∀ j, ∀ᵐ p ∂ν, χ j (p,H p) ≠ 0 → cartGradSq (w j) (p,H p) = q p := by
    intro j
    filter_upwards [ae_restrict_mem (μ := volume) hUmeas,hUnique] with p hp hu hnc
    have hc : (p,H p) ∈ cap := ⟨hp.2,le_rfl,hTop p hp.2⟩
    exact cartGradSq_eq_within_of_extension (hOpen j) ((hw j).differentiable (by norm_num))
      (hEq j) ⟨hc,hCut j _ hc hnc⟩ hu
  have hlim : ∀ᵐ p ∂ν, Tendsto (fun j ↦ cartGradSq (w j) (p,H p)) atTop (𝓝 (q p)) := by
    filter_upwards [hχlim,ae_all_iff.2 hAgree] with p hp ha
    apply tendsto_const_nhds.congr'
    filter_upwards [hp.eventually_ne (by norm_num : (1 : ℝ) ≠ 0)] with j hj
    exact (ha j hj).symm
  have hqm : AEMeasurable q ν :=
    aemeasurable_of_tendsto_metrizable_ae atTop (fun j ↦ by
      have hw' : ContDiff ℝ (1+1) (w j) := (hw j).of_le (by norm_num)
      exact ((cartGradSq_contDiff hw').continuous.comp hGP).measurable.aemeasurable) hlim
  exact capProfile_R42_trace_bound_of_cutoffs P hLip φ hφ hL hψ hW ‹0 ≤ F› hTop hψTop
    hψx hψy hψBounds hArea w χ hw hχ hχBounds hBound hT hErr q hqm
    (ae_of_all _ fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hAgree hχlim

#print axioms capProfile_R42_trace_bound_of_local_extensions

end
end ABG4.Periodic
