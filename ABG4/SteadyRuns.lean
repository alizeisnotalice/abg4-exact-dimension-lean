module

public import ABG4.Schedule
public import ABG4.EdgeTrapping
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
namespace ABG4
open Finset Filter
open scoped Topology

noncomputable def switchAt (p : ℝ) (j : ℕ) := j^2 + (quota p (j+1)-quota p j)
noncomputable def highLabel (p : ℝ) (n : ℕ) : Prop := n < switchAt p n.sqrt

/-- Starts whose next K positions might meet an epoch boundary or its single
interior change of symbol; an inclusive neighborhood simplifies the count. -/
noncomputable def transitionStarts (p : ℝ) (N K : ℕ) : Finset ℕ :=
  (range ((N+K).sqrt+2)).biUnion fun j =>
    Icc (j^2-K) (j^2) ∪ Icc (switchAt p j-K) (switchAt p j)

theorem transition_card (p : ℝ) (N K : ℕ) :
    (transitionStarts p N K).card ≤ ((N+K).sqrt+2)*(2*(K+1)) := by
  have hcap (s : ℕ) : (Icc (s-K) s).card ≤ K+1 := by rw [Nat.card_Icc]; omega
  calc
    _ ≤ ∑ j ∈ range ((N+K).sqrt+2), (Icc (j^2-K) (j^2) ∪
          Icc (switchAt p j-K) (switchAt p j)).card := card_biUnion_le
    _ ≤ ∑ _j ∈ range ((N+K).sqrt+2), 2*(K+1) := by
      apply sum_le_sum
      intro j _
      exact (card_union_le _ _).trans (by have := hcap (j^2); have := hcap (switchAt p j); omega)
    _ = _ := by simp

/-- Every window outside the counted set is monochromatic, including
windows near the ends of incomplete epochs. -/
theorem no_switch_in_window (p : ℝ) {N K n m : ℕ} (hn : n ≤ N)
    (h : n ∉ transitionStarts p N K) (hnm : n ≤ m) (hm : m ≤ n+K) :
    highLabel p m ↔ highLabel p n := by
  have base : n.sqrt^2 ≤ n := Nat.sqrt_le' _
  have next : n < (n.sqrt+1)^2 := Nat.lt_succ_sqrt' _
  have reaches : n.sqrt ≤ (N+K).sqrt := Nat.sqrt_le_sqrt (by omega)
  have miss (j : ℕ) (hj : j ≤ (N+K).sqrt+1) :
      (¬ (j^2-K ≤ n ∧ n ≤ j^2)) ∧ (¬ (switchAt p j-K ≤ n ∧ n ≤ switchAt p j)) := by
    have O : n ∉ Icc (j^2-K) (j^2) ∪ Icc (switchAt p j-K) (switchAt p j) := fun o =>
      h (mem_biUnion.mpr ⟨j, mem_range.mpr (by omega), o⟩)
    simpa only [mem_union, mem_Icc, not_or] using O
  have nextMiss := (miss (n.sqrt+1) (by omega)).1
  have eq : m.sqrt = n.sqrt := by
    apply le_antisymm _ (Nat.sqrt_le_sqrt hnm)
    apply Nat.le_of_lt_succ
    rw [Nat.sqrt_lt']
    change m < (n.sqrt+1)^2
    omega
  unfold highLabel
  rw [eq]
  have switchMiss := (miss n.sqrt (by omega)).2
  omega

theorem transition_density (p : ℝ) (K : ℕ) :
    Tendsto (fun N : ℕ => ((transitionStarts p N K).card:ℝ)/N) atTop (𝓝 0) := by
  have ch (N : ℕ) : ((N+K).sqrt:ℝ) ≤ √((N:ℝ)+K) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    exact_mod_cast Nat.sqrt_le' (N+K)
  have bound : ∀ᶠ N : ℕ in atTop, ((transitionStarts p N K).card:ℝ)/N ≤
      (√(N:ℝ)/N + (√(K:ℝ)+2)/N)*(2*((K:ℝ)+1)) := by
    filter_upwards [eventually_gt_atTop 0] with N hn
    have np : 0 < (N:ℝ) := by exact_mod_cast hn
    have h := transition_card p N K
    have h' : ((transitionStarts p N K).card:ℝ) ≤
        (((N+K).sqrt:ℝ)+2)*(2*((K:ℝ)+1)) := by exact_mod_cast h
    have hs : ((N+K).sqrt:ℝ) ≤ √(N:ℝ)+√(K:ℝ) :=
      (ch N).trans (by
        apply (Real.sqrt_le_iff).2
        refine ⟨by positivity, ?_⟩
        have n2 := Real.sq_sqrt (show (0:ℝ) ≤ N by positivity)
        have k2 := Real.sq_sqrt (show (0:ℝ) ≤ K by positivity)
        nlinarith [mul_nonneg (Real.sqrt_nonneg (N:ℝ)) (Real.sqrt_nonneg (K:ℝ))])
    rw [← add_div, div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right (h'.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) np.le)
  have Z : Tendsto (fun N : ℕ => (√(K:ℝ)+2)/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact squeeze_zero' (.of_forall fun _ => by positivity) bound
    (by simpa using (sqrt_clock_loss.add Z).mul_const (2*((K:ℝ)+1)))

end ABG4
