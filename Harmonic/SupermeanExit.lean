module

public import Harmonic.DynkinFiniteExit
public import Harmonic.Exhaustion
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Stopped supermean inequality on bounded open domains

A compactly supported smooth extension agrees with the test on the whole
closure of the domain. Thus both its Laplacian at interior points and its
value at the exit agree with those of the original test. The Dynkin identity
for a nonnegative generator, applied to the negative of this extension,
gives the supermean inequality.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology Laplacian

public section

namespace Harmonic

variable {n : ℕ}

/-- A C³ test defined near a compact set has a compactly supported C³
extension agreeing with it on that compact set. -/
theorem exists_contDiff_compactSupport_eqOn_isCompact {K U : Set (Ambient n)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {f : Ambient n → ℝ}
    (hf : ContDiffOn ℝ 3 f U) :
    ∃ v : Ambient n → ℝ, ContDiff ℝ 3 v ∧ HasCompactSupport v ∧ EqOn v f K := by
  obtain ⟨V, hV, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨χ, hχ, _, hSupp, hOne⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := 3) hV hK.isClosed hKV
  refine ⟨χ * f, contDiff_iff_contDiffAt.2 fun x ↦ ?_,
    (show HasCompactSupport χ by simpa [HasCompactSupport, tsupport, hSupp] using hVc).mul_right,
    fun x hx ↦ by simp [hOne x |>.mp hx]⟩
  by_cases hx : x ∈ U
  · exact hχ.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hx))
  · have hx' : x ∈ (closure V)ᶜ := fun h ↦ hx (hVU h)
    have hz : χ * f =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx'] with y hy
      have hχ0 : χ y = 0 := Function.notMem_support.mp (by
        rw [hSupp]
        exact fun h ↦ hy (subset_closure h))
      simp [hχ0]
    exact contDiffAt_const.congr_of_eventuallyEq hz

private theorem supermeanExit_compactSupport (pole : Ambient n)
    {domain : Set (Ambient n)} (hD : IsOpen domain)
    (hFin : ∀ᵐ path ∂euclideanWiener n pole, exitTime domain path ≠ ⊤)
    {f : Ambient n → ℝ} (hf : ContDiff ℝ 3 f) (hcompact : HasCompactSupport f)
    (hΔD : ∀ x ∈ domain, (Δ f) x ≤ 0) :
    (∫ path, f (exitPoint domain path) ∂euclideanWiener n pole) ≤ f pole := by
  let v := -f
  have hv : ContDiff ℝ 3 v := hf.neg
  have hvc : HasCompactSupport v := hcompact.neg
  have hvΔ := continuous_laplacian_of_contDiff (hv.of_le (by decide))
  obtain ⟨F, hF⟩ := hv.continuous.bounded_above_of_compact_support hvc
  obtain ⟨G, hG⟩ := hvΔ.bounded_above_of_compact_support (hasCompactSupport_laplacian hvc)
  obtain ⟨K, hK, hstep⟩ := gaussianGenerator_estimate_compactSupport hv hvc
  have hgn : ∀ x ∈ domain, 0 ≤ (Δ v) x / 2 := by
    intro x hx
    change 0 ≤ (Δ (-f)) x / 2
    rw [InnerProductSpace.laplacian_neg]
    exact div_nonneg (neg_nonneg.mpr (hΔD x hx)) (by norm_num)
  have hGB : ∀ x, |(Δ v) x / 2| ≤ G / 2 := by
    intro x
    rw [abs_div, abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num)]
    exact div_le_div_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hG x) (by norm_num)
  have hDyn := (dynkin_exit_of_stepEstimate_nonneg pole hD hFin
    hv.continuous (hvΔ.div_const 2) (by simpa only [Real.norm_eq_abs] using hF) hGB
    hK hstep hgn).2
  have hOcc : ∀ path, 0 ≤ exitOccupation domain (fun x ↦ (Δ v) x / 2) path := by
    intro path
    rw [← exitOccupation_abs_eq_of_nonneg hD hgn path, exitOccupation]
    exact intervalIntegral.integral_nonneg_of_forall
      ((exitTime domain path).toNNReal.coe_nonneg) fun _ ↦ abs_nonneg _
  have hLe := integral_nonneg_of_ae (μ := euclideanWiener n pole) (Eventually.of_forall hOcc)
  rw [← hDyn] at hLe
  simpa [v, integral_neg, sub_eq_add_neg, add_comm, sub_nonneg] using hLe

/-- The stopped supermean inequality on a bounded open domain for a C³
test on an open neighborhood of the closure, with nonpositive Laplacian on
the domain. -/
theorem integral_exitPoint_le_of_laplacian_nonpos (hn : 0 < n) (pole : Ambient n)
    {domain U : Set (Ambient n)} (hD : IsOpen domain) (hbounded : Bornology.IsBounded domain)
    (hpole : pole ∈ domain) (hU : IsOpen U) (hDU : closure domain ⊆ U)
    {f : Ambient n → ℝ} (hf : ContDiffOn ℝ 3 f U) (hΔ : ∀ x ∈ domain, (Δ f) x ≤ 0) :
    (∫ path, f (exitPoint domain path) ∂euclideanWiener n pole) ≤ f pole := by
  obtain ⟨v, hv, hvc, hvEq⟩ :=
    exists_contDiff_compactSupport_eqOn_isCompact hbounded.isCompact_closure hU hDU hf
  have hΔv : ∀ x ∈ domain, (Δ v) x ≤ 0 := by
    intro x hx
    have hxD : ∀ᶠ y in 𝓝 x, y ∈ domain := hD.mem_nhds hx
    have hLocal : v =ᶠ[𝓝 x] f := hxD.mono fun _ hy ↦ hvEq (subset_closure hy)
    rw [(InnerProductSpace.laplacian_congr_nhds hLocal).self_of_nhds]
    exact hΔ x hx
  have hFin := euclideanWiener_ae_finiteExit hn pole hbounded
  have hEq : (fun path ↦ v (exitPoint domain path)) =ᵐ[euclideanWiener n pole]
      fun path ↦ f (exitPoint domain path) := by
    filter_upwards [hFin, euclideanWiener_ae_start pole] with path hFinite hStart
    exact hvEq (frontier_subset_closure (exitPoint_mem_frontier hD (hStart.symm ▸ hpole) hFinite))
  rw [← integral_congr_ae hEq, ← hvEq (subset_closure hpole)]
  exact supermeanExit_compactSupport pole hD hFin hv hvc hΔv

/-- The stopped supermean inequality in terms of normalized harmonic measure. -/
theorem integral_harmonicMeasure_le_of_laplacian_nonpos (hn : 0 < n) (pole : Ambient n)
    {domain U : Set (Ambient n)} (hD : IsOpen domain) (hbounded : Bornology.IsBounded domain)
    (hpole : pole ∈ domain) (hU : IsOpen U) (hDU : closure domain ⊆ U)
    {f : Ambient n → ℝ} (hf : ContDiffOn ℝ 3 f U) (hΔ : ∀ x ∈ domain, (Δ f) x ≤ 0) :
    (∫ x, f x ∂harmonicMeasure domain pole) ≤ f pole := by
  obtain ⟨v, hv, _, hvEq⟩ :=
    exists_contDiff_compactSupport_eqOn_isCompact hbounded.isCompact_closure hU hDU hf
  have hEq : v =ᵐ[harmonicMeasure domain pole] f := by
    refine (ae_iff.2 (harmonicMeasure_frontier_compl hD hpole)).mono ?_
    intro x hx
    exact hvEq (frontier_subset_closure hx)
  have hFin := euclideanWiener_ae_finiteExit hn pole hbounded
  rw [← integral_congr_ae hEq, harmonicMeasure_eq_firstExitLaw,
    firstExitLaw_eq_map_of_ae_finiteExit _ _ hFin,
    integral_map (measurable_exitPoint hD).aemeasurable hv.continuous.measurable.aestronglyMeasurable]
  have hPathEq : (fun path ↦ v (exitPoint domain path)) =ᵐ[euclideanWiener n pole]
      fun path ↦ f (exitPoint domain path) := by
    filter_upwards [hFin, euclideanWiener_ae_start pole] with path hFinite hStart
    exact hvEq (frontier_subset_closure (exitPoint_mem_frontier hD (hStart.symm ▸ hpole) hFinite))
  rw [integral_congr_ae hPathEq]
  exact integral_exitPoint_le_of_laplacian_nonpos hn pole hD hbounded hpole hU hDU hf hΔ

end Harmonic
