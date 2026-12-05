module

public import ABG4.PeriodicGenerator
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public section
namespace ABG4.EntropyTaylorRecurrence
open Finset
open scoped BigOperators ContDiff

/-- Taylor coefficients at a real point, normalized by factorials. -/
noncomputable def coeff (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  iteratedDeriv n f x / (n.factorial : ℝ)

@[simp] theorem coeff_zero (f : ℝ → ℝ) (x : ℝ) : coeff f 0 x = f x := by
  simp [coeff]

theorem coeff_deriv (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    coeff (deriv f) n x = (n+1 : ℝ) * coeff f (n+1) x := by
  unfold coeff
  rw [← iteratedDeriv_succ', Nat.factorial_succ]
  push_cast
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hs : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

theorem coeff_mul {f g : ℝ → ℝ} {n : ℕ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    coeff (f*g) n x = ∑ i ∈ range (n+1), coeff f i x * coeff g (n-i) x := by
  rw [coeff, iteratedDeriv_mul hf hg, sum_div]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ n := by have := mem_range.mp hi; omega
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_choose ℝ hi']
  unfold coeff
  field_simp

theorem coeff_mul_succ {f g : ℝ → ℝ} {n : ℕ} {x : ℝ}
    (hf : ContDiffAt ℝ (↑(n+1) : ℕ∞ω) f x) (hg : ContDiffAt ℝ (↑(n+1) : ℕ∞ω) g x) :
    coeff (f*g) (n+1) x = f x * coeff g (n+1) x +
      ∑ i ∈ range (n+1), coeff f (i+1) x * coeff g (n-i) x := by
  rw [coeff_mul hf hg, sum_range_succ']
  simp only [coeff_zero, Nat.sub_zero, Nat.add_sub_add_right, add_comm]

theorem coeff_div_succ {f g : ℝ → ℝ} {n : ℕ} {x : ℝ}
    (hf : ContDiff ℝ (↑(n+1) : ℕ∞ω) f) (hg : ContDiff ℝ (↑(n+1) : ℕ∞ω) g)
    (hpos : ∀ y, g y ≠ 0) :
    coeff (f/g) (n+1) x =
      (coeff f (n+1) x -
        ∑ i ∈ range (n+1), coeff g (i+1) x * coeff (f/g) (n-i) x) / g x := by
  have hq := hf.div hg hpos
  have h := coeff_mul_succ hg.contDiffAt hq.contDiffAt (x := x)
  have hgf : g*(f/g) = f := by
    funext y
    simp only [Pi.mul_apply, Pi.div_apply]
    field_simp [hpos y]
  rw [hgf] at h
  apply (eq_div_iff (hpos x)).2
  linarith only [h]

theorem coeff_log_succ {f : ℝ → ℝ} {n : ℕ} {x : ℝ}
    (hf : ContDiff ℝ (↑(n+1) : ℕ∞ω) f) (hp : ∀ y, 0 < f y) :
    coeff (Real.log ∘ f) (n+1) x =
      (coeff f (n+1) x -
        (∑ i ∈ range n, coeff f (i+1) x * (n-i : ℕ) * coeff (Real.log ∘ f) (n-i) x) /
          (n+1 : ℝ)) / f x := by
  let L := Real.log ∘ f
  have hL : ContDiff ℝ (↑(n+1) : ℕ∞ω) L := hf.log fun y => (hp y).ne'
  have hD : ContDiff ℝ (n : ℕ∞ω) (deriv L) := by
    apply hL.deriv'
  have hfn : ContDiff ℝ (n : ℕ∞ω) f := hf.of_le (by simp)
  have h := coeff_mul hfn.contDiffAt hD.contDiffAt (x := x)
  have hEq : f * deriv L = deriv f := by
    funext y
    have hy : DifferentiableAt ℝ f y := (hf.differentiable (by positivity)) y
    have hlog := (hy.hasDerivAt.log (hp y).ne').deriv
    change f y * deriv L y = deriv f y
    rw [show deriv L y = _ from hlog]
    field_simp [(hp y).ne']
  rw [hEq, coeff_deriv, sum_range_succ'] at h
  simp only [coeff_deriv, coeff_zero, Nat.sub_zero] at h
  have hsum : (∑ i ∈ range n, coeff f (i+1) x *
        (↑(n-(i+1)) + 1) * coeff L (n-(i+1)+1) x) =
      ∑ i ∈ range n, coeff f (i+1) x * (n-i : ℕ) * coeff L (n-i) x := by
    apply sum_congr rfl
    intro i hi
    have E : n-(i+1)+1 = n-i := by have := mem_range.mp hi; omega
    have E' : (↑(n-(i+1)) : ℝ) + 1 = ↑(n-i) := by exact_mod_cast E
    rw [E, E']
  have hsum' : (∑ i ∈ range n, coeff f (i+1) x *
        ((↑(n-(i+1)) + 1) * coeff L (n-(i+1)+1) x)) =
      ∑ i ∈ range n, coeff f (i+1) x * (n-i : ℕ) * coeff L (n-i) x := by
    simpa only [← mul_assoc] using hsum
  rw [hsum'] at h
  change coeff L (n+1) x = _
  apply (eq_div_iff (hp x).ne').2
  have hn : (n : ℝ)+1 ≠ 0 := by positivity
  apply (eq_sub_iff_add_eq).2
  apply mul_right_cancel₀ hn
  rw [add_mul, div_mul_cancel₀ _ hn]
  calc
    _ = _ + f x * ((↑n + 1) * coeff L (n+1) x) := by ring
    _ = _ := h.symm.trans (mul_comm _ _)

set_option maxHeartbeats 1000000 in
/-- Convert the normalized coefficient computed by the directed entropy jet
back to the actual fourth derivative. -/
theorem fourth_density {P Q : ℝ → ℝ} {x : ℝ}
    (hP : ContDiff ℝ 4 P) (hQ : ContDiff ℝ 4 Q)
    (hposP : ∀ t, 0 < P t) (hposQ : ∀ t, 0 < Q t) :
    iteratedDeriv 4 (fun t => (Q t*Real.log (Q t)/P t-Q t+1)/2) x =
      12*(coeff (Q*(Real.log ∘ Q)/P) 4 x-coeff Q 4 x) := by
  let A := Q*(Real.log ∘ Q)/P
  let F : ℝ → ℝ := (A-Q)+(fun _ => 1)
  have hA : ContDiff ℝ 4 A := (hQ.mul (hQ.log fun t => (hposQ t).ne')).div hP
    fun t => (hposP t).ne'
  have hC : ContDiffAt ℝ (4:ℕ) (fun _ : ℝ => (1:ℝ)) x := contDiffAt_const
  have S : ContDiffAt ℝ (4:ℕ) (A-Q) x := hA.contDiffAt.sub hQ.contDiffAt
  have hF : iteratedDeriv 4 F x = iteratedDeriv 4 A x - iteratedDeriv 4 Q x := by
    unfold F
    rw [iteratedDeriv_add S hC, iteratedDeriv_sub hA.contDiffAt hQ.contDiffAt]
    norm_num [iteratedDeriv_const]
  change iteratedDeriv 4 (fun t => F t/2) x = 12*(coeff A 4 x-coeff Q 4 x)
  rw [iteratedDeriv_div_const, hF]
  norm_num [coeff,Nat.factorial]
  ring

end ABG4.EntropyTaylorRecurrence
