module

public import Harmonic.DynkinStopping
public import Harmonic.GaussianGenerator

/-!
# Brownian Dynkin formula with the Laplacian

The uniform Gaussian generator estimate specializes the bounded-first-exit
Dynkin identity to half the Laplacian.
-/

open MeasureTheory
open scoped Laplacian NNReal ENat

public section

namespace Harmonic

/-- Dynkin's formula for a bounded C³ test with bounded half-Laplacian
and third derivative, up to the first exit capped at T. -/
theorem dynkin_boundedExit_laplacian {n : ℕ} (pole : Ambient n)
    {domain : Set (Ambient n)} (hD : IsOpen domain) (T : Time)
    {f : Ambient n → ℝ} (hf : ContDiff ℝ 3 f) {F G C : ℝ}
    (hF : ∀ x, |f x| ≤ F) (hG : ∀ x, |(Δ f) x / 2| ≤ G)
    (hC : 0 ≤ C) (h₃ : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ C) :
    (∫ path, f (path (boundedExitTime domain T path)) ∂euclideanWiener n pole) - f pole =
      ∫ path, (∫ s in (0 : ℝ)..(boundedExitTime domain T path : ℝ),
        (Δ f) (path (Real.toNNReal s)) / 2) ∂euclideanWiener n pole := by
  obtain ⟨K, hK, hstep⟩ := gaussianGenerator_estimate_contDiff hf hF hC h₃
  have hΔ := continuous_laplacian_of_contDiff (hf.of_le (by decide))
  exact dynkin_boundedExit_of_stepEstimate pole hD T hf.continuous
    (hΔ.div_const 2) hF hG hK hstep

/-- Dynkin's formula for a compactly supported C³ test at the first
exit capped at T. -/
theorem dynkin_boundedExit_laplacian_compactSupport {n : ℕ} (pole : Ambient n)
    {domain : Set (Ambient n)} (hD : IsOpen domain) (T : Time)
    {f : Ambient n → ℝ} (hf : ContDiff ℝ 3 f) (hcompact : HasCompactSupport f) :
    (∫ path, f (path (boundedExitTime domain T path)) ∂euclideanWiener n pole) - f pole =
      ∫ path, (∫ s in (0 : ℝ)..(boundedExitTime domain T path : ℝ),
        (Δ f) (path (Real.toNNReal s)) / 2) ∂euclideanWiener n pole := by
  obtain ⟨F, hF⟩ := hf.continuous.bounded_above_of_compact_support hcompact
  have hΔ := continuous_laplacian_of_contDiff (hf.of_le (by decide))
  obtain ⟨G, hG⟩ := hΔ.bounded_above_of_compact_support (hasCompactSupport_laplacian hcompact)
  obtain ⟨K, hK, hstep⟩ := gaussianGenerator_estimate_compactSupport hf hcompact
  refine dynkin_boundedExit_of_stepEstimate pole hD T hf.continuous
    (hΔ.div_const 2) (F := F) (G := G / 2) ?_ ?_ hK hstep
  · simpa only [Real.norm_eq_abs] using hF
  · intro x
    rw [abs_div, abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num)]
    exact div_le_div_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hG x) (by norm_num)

end Harmonic
