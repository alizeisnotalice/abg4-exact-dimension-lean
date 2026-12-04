module

public import ABG4.GridEntropy
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
namespace ABG4
open MeasureTheory Real Finset Set

private theorem xlogx_tangent {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    (1+Real.log a)*x-a ≤ x*Real.log x := by
  by_cases h : x=0
  · simp [h, ha.le]
  have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
  have sub := Real.log_le_sub_one_of_pos (div_pos ha hpos)
  rw [Real.log_div ha.ne' h] at sub
  have H := mul_le_mul_of_nonneg_right sub hx
  simp only [sub_mul, div_mul_cancel₀ a h, one_mul] at H
  linarith only [H]

/-- The continuum density on one cap controls the discrete cap information
with its actual surface area. -/
theorem cell_surface_entropy {X : Type*} [MeasurableSpace X] (σ : Measure X)
    [IsFiniteMeasure σ] (f : X → ℝ) (hf : Integrable f σ)
    (hE : Integrable (fun x => f x*Real.log (f x)) σ) (h0 : 0 ≤ᵐ[σ] f)
    (mass : 0 < ∫ x, f x ∂σ) (area : 0 < σ.real univ) :
    (∫ x, f x ∂σ)*Real.log ((∫ x, f x ∂σ)/σ.real univ) ≤ ∫ x, f x*Real.log (f x) ∂σ := by
  let m := ∫ x, f x ∂σ
  let v := σ.real univ
  let a := m/v
  have ha : 0 < a := div_pos mass area
  have H := integral_mono_ae
    ((hf.const_mul (1+Real.log a)).sub (integrable_const (μ := σ) a)) hE
    (h0.mono fun x hx => xlogx_tangent hx ha)
  simp only [Pi.sub_apply] at H
  rw [integral_sub (hf.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    smul_eq_mul] at H
  change (1+Real.log a)*m-v*a ≤ _ at H
  have cancel : v*a=m := by dsimp [a]; field_simp [show v ≠ 0 from area.ne']
  rw [cancel] at H
  change m*Real.log a ≤ _
  linarith only [H]

/-- A common cap-area upper envelope gives the physical-grid entropy lower
bound after normalization by the genuine root mass. -/
theorem grid_entropy_of_surface_caps {I : Type*} [Fintype I]
    (w E : I → ℝ) (_w0 : ∀ i, 0 ≤ w i) {M A : ℝ} (hM : 0 < M) (hA : 0 < A)
    (total : ∑ i, w i = M) (caps : ∀ i, w i*Real.log (w i/A) ≤ E i) :
    Real.log M-Real.log A-(∑ i, E i)/M ≤ gridEntropy (fun i => w i/M) := by
  have atom (i : I) (v : ℝ) (hv : 0<v) :
      w i*Real.log (w i/v) = w i*Real.log (w i)-w i*Real.log v := by
    by_cases h : w i = 0
    · simp [h]
    · rw [Real.log_div h hv.ne', mul_sub]
  have capsum := sum_le_sum (s := univ) fun i _ => caps i
  simp_rw [atom _ A hA, sum_sub_distrib, ← sum_mul, total] at capsum
  have clean : (∑ i, w i/M * Real.log (w i/M)) =
      ((∑ i, w i*Real.log (w i))-M*Real.log M)/M := by
    calc
      _ = (∑ i, w i*Real.log (w i/M))/M := by
        rw [sum_div]; apply sum_congr rfl; intro i _; ring
      _ = _ := by simp only [atom _ M hM, sum_sub_distrib, ← sum_mul, total]
  rw [gridEntropy, clean]
  apply (le_neg_iff_add_nonpos_left).2
  field_simp
  linarith only [capsum]

end ABG4
