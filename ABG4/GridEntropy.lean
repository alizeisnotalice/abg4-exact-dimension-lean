module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic

@[expose] public section
namespace ABG4
open Finset Real

/-- Shannon entropy of the finite marginal, with the usual zero convention. -/
noncomputable def gridEntropy {I : Type*} [Fintype I] (r : I → ℝ) : ℝ :=
  -∑ i, r i*Real.log (r i)

private theorem coupling_atom {p r c s : ℝ} (p0 : 0 ≤ p) (_r0 : 0 ≤ r)
    (c0 : 0 ≤ c) (s0 : 0 < s) (pr : p ≤ r) (pc : p ≤ c) :
    p*(Real.log c-Real.log r+Real.log s) ≤ c*s-p := by
  by_cases hp : p=0
  · simp [hp, mul_nonneg c0 s0.le]
  have pp : 0 < p := lt_of_le_of_ne p0 (Ne.symm hp)
  have rr := pp.trans_le pr
  have cc := pp.trans_le pc
  have A := Real.log_le_sub_one_of_pos (div_pos (mul_pos cc s0) rr)
  rw [Real.log_div (mul_pos cc s0).ne' rr.ne', Real.log_mul cc.ne' s0.ne'] at A
  have B := mul_le_mul_of_nonneg_left A p0
  have D := mul_le_mul_of_nonneg_right ((div_le_one rr).2 pr) (mul_nonneg c0 s0.le)
  calc
    _ ≤ p*(c*s/r-1) := by linarith only [B]
    _ = p/r*(c*s)-p := by ring
    _ ≤ _ := by linarith only [D]

/-- A subprobability prediction in each terminal grid cell bounds the entropy
change for any coupling, including the actual stopped-path coupling. -/
theorem grid_coupling_cross_entropy {I J : Type*} [Fintype I] [Fintype J]
    (p : I → J → ℝ) (positive : ∀ i j, 0 ≤ p i j)
    (s : I → J → ℝ) (s0 : ∀ i j, 0 < s i j) (subprob : ∀ j, ∑ i, s i j ≤ 1) :
    gridEntropy (fun i => ∑ j, p i j) - gridEntropy (fun j => ∑ i, p i j)
      ≤ ∑ i, ∑ j, p i j*(-Real.log (s i j)) := by
  classical
  let r i := ∑ j, p i j
  let c j := ∑ i, p i j
  have atom (i : I) (j : J) :
      p i j*(Real.log (c j)-Real.log (r i)+Real.log (s i j)) ≤ c j*s i j-p i j :=
    coupling_atom (positive _ _) (sum_nonneg fun _ _ => positive _ _)
      (sum_nonneg fun _ _ => positive _ _) (s0 _ _)
      (single_le_sum (f := fun j => p i j) (fun a _ => positive _ a) (mem_univ j))
      (single_le_sum (f := fun i => p i j) (fun a _ => positive a _) (mem_univ i))
  have budget (j : J) : ∑ i, c j*s i j ≤ c j := by
    rw [← mul_sum]
    exact mul_le_of_le_one_right (sum_nonneg fun _ _ => positive _ _) (subprob j)
  have total := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => atom i j
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib] at total
  have F : (∑ i, ∑ j, p i j*Real.log (c j)) = ∑ j, c j*Real.log (c j) := by
    rw [sum_comm]
    simp only [c, sum_mul]
  have G : (∑ i, ∑ j, p i j*Real.log (r i)) = ∑ i, r i*Real.log (r i) := by
    simp only [r, sum_mul]
  have B : (∑ i, ∑ j, c j*s i j) ≤ ∑ i, ∑ j, p i j := by
    rw [sum_comm]
    calc
      _ ≤ ∑ j, c j := sum_le_sum fun j _ => budget j
      _ = _ := sum_comm
  rw [F,G] at total
  change -(∑ i, r i*Real.log (r i)) - (-(∑ j, c j*Real.log (c j))) ≤ _
  simp only [mul_neg, sum_neg_distrib]
  linarith only [total,B]

/-- If the two grid cells are close except for mass δ, their entropies differ
in this direction by at most log(2L)+δ log(2 card I). The allowed list in
each terminal cell may differ, and its cardinality is uniformly at most L. -/
theorem grid_transport_bound {I J : Type*} [Fintype I] [Fintype J] [Nonempty I]
    [DecidableEq I] (p : I → J → ℝ) (pos : ∀ i j, 0 ≤ p i j)
    (mass : ∑ i, ∑ j, p i j = 1) (nearby : J → Finset I)
    (L : ℕ) (hL : 0 < L) (lists : ∀ j, (nearby j).card ≤ L) :
    gridEntropy (fun i => ∑ j, p i j) - gridEntropy (fun j => ∑ i, p i j)
    ≤ Real.log (2*L) +
      (∑ i, ∑ j, if i ∈ nearby j then 0 else p i j)*Real.log (2*Fintype.card I) := by
  classical
  let N : ℝ := Fintype.card I
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (Fintype.card_pos (α := I))
  have hLr : 0 < (L:ℝ) := by exact_mod_cast hL
  let s (i : I) (j : J) := (if i ∈ nearby j then 1/(2*(L:ℝ)) else 0) + 1/(2*N)
  have s0 (i : I) (j : J) : 0 < s i j := by dsimp [s]; split_ifs <;> positivity
  have sumS (j : J) : ∑ i, s i j ≤ 1 := by
    simp only [s, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    have E : (∑ i, if i ∈ nearby j then 1/(2*(L:ℝ)) else 0) =
        ((nearby j).card:ℝ)*(1/(2*(L:ℝ))) := by
      rw [← sum_filter]; simp
    rw [E]
    change _ + N*(1/(2*N)) ≤ 1
    have hc : ((nearby j).card:ℝ) ≤ L := by exact_mod_cast lists j
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hc hN.le]
  have cross := grid_coupling_cross_entropy p pos s s0 sumS
  let b (i : I) (j : J) : ℝ := if i ∈ nearby j then 0 else p i j
  have lpos : 0 ≤ Real.log (2*(L:ℝ)) := Real.log_nonneg (by
    have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
    linarith)
  have point (i : I) (j : J) : p i j*(-Real.log (s i j)) ≤
      p i j*Real.log (2*(L:ℝ))+b i j*Real.log (2*N) := by
    by_cases h : i ∈ nearby j
    · have H : 1/(2*(L:ℝ)) ≤ s i j := by simp [s,h]; positivity
      have logBound := Real.log_le_log (by positivity : 0 < 1/(2*(L:ℝ))) H
      rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub] at logBound
      simpa only [b, ite_eq_left h, zero_mul, add_zero] using
        (mul_le_mul_of_nonneg_left (neg_le.mp logBound) (pos i j))
    · simp only [b, s, ite_eq_right h, zero_add, one_div, Real.log_inv, neg_neg]
      linarith [mul_nonneg (pos i j) lpos]
  have total := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => point i j
  simp only [sum_add_distrib, ← sum_mul, mass, one_mul] at total
  exact cross.trans total

end ABG4
