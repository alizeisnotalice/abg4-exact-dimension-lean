module

public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Tactic

@[expose] public section

namespace ABG4
open MeasureTheory Filter Finset
open scoped Topology
noncomputable section

/-- Partial sums of the normalized information or contraction innovations. -/
def harmonicSum (x : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ range n, x k / (k+1 : ℝ)

theorem summation_by_parts (x : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range n, x k = n*harmonicSum x n - ∑ k ∈ range n, harmonicSum x k := by
  induction n with
  | zero => simp [harmonicSum]
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    have step : harmonicSum x (n+1) = harmonicSum x n + x n/(n+1:ℝ) := by
      simp [harmonicSum, sum_range_succ]
    rw [step, Nat.cast_succ]
    field_simp
    ring

theorem kronecker {x : ℕ → ℝ} {l : ℝ} (h : Tendsto (harmonicSum x) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => (∑ k ∈ range n, x k)/(n:ℝ)) atTop (𝓝 0) := by
  have hl := h.sub h.cesaro
  rw [sub_self] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [summation_by_parts x n]
  have ne : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp

/-- An almost-sure martingale strong law. The martingale property and the
uniform L¹ bound concern the weighted sums and need independent proof for
the given probability law. -/
theorem centered_strong_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (ℱ : Filtration ℕ ‹MeasurableSpace Ω›) (D : ℕ → Ω → ℝ)
    (hM : Martingale (fun n ω => harmonicSum (fun j => D j ω) n) ℱ μ)
    (hL : (⨆ n, eLpNorm (fun ω => harmonicSum (fun j => D j ω) n) 1 μ) < ⊤) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ k ∈ range n, D k ω)/(n:ℝ)) atTop (𝓝 0) := by
  filter_upwards [hM.submartingale.exists_ae_tendsto_of_bdd hL] with ω hω
  obtain ⟨l, hl⟩ := hω
  exact kronecker hl

/-- Centering a finite conditional distribution, without independence. -/
theorem weighted_centering {α : Type*} (S : Finset α) (q X : α → ℝ)
    (h : ∑ a ∈ S, q a = 1) :
    ∑ a ∈ S, q a * (X a - ∑ b ∈ S, q b * X b) = 0 := by
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul, h, one_mul, sub_self]
end
end ABG4
