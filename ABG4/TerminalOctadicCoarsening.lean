module

public import ABG4.TerminalOctadicGrid
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-! Refinement fibers and exact coarsening for the centered octadic grid. -/

@[expose] public section
namespace ABG4.TerminalOctadicGrid

open MeasureTheory Set

/-- Number of fine intervals per coarse interval in one coordinate. -/
def refinement (n m : ℕ) : ℕ := 8 ^ (m - n)

theorem refinement_pos (n m : ℕ) : 0 < refinement n m := by
  unfold refinement
  positivity

theorem width_count_eq {n m : ℕ} (hnm : n ≤ m) :
    2 * 8 ^ m = (2 * 8 ^ n) * refinement n m := by
  rw [refinement, mul_assoc, ← pow_add, Nat.add_sub_of_le hnm]

/-- The coarse coordinate and the fine coordinate's remainder in its parent interval. -/
def splitIndex {n m : ℕ} (hnm : n ≤ m) :
    Fin (2 * 8 ^ m) ≃ Fin (2 * 8 ^ n) × Fin (refinement n m) :=
  (finCongr (width_count_eq hnm)).trans finProdFinEquiv.symm

/-- Coarsen a fine cell by dividing its coordinate indices by the refinement factor. -/
def coarsen {n m : ℕ} (hnm : n ≤ m) (a : Alphabet m) : Alphabet n := fun i =>
  (splitIndex hnm (a i)).1

@[simp] theorem coarsen_apply_val {n m : ℕ} (hnm : n ≤ m) (a : Alphabet m) (i : Fin 3) :
    (coarsen hnm a i).val = (a i).val / 8 ^ (m - n) := rfl

theorem radius_eq_refinement_mul {n m : ℕ} (hnm : n ≤ m) :
    radius n = (refinement n m : ℝ) * radius m := by
  have hpow : (8 : ℝ) ^ m = (8 : ℝ) ^ n * (8 : ℝ) ^ (m-n) := by
    rw [← pow_add, Nat.add_sub_of_le hnm]
  unfold radius refinement
  push_cast
  rw [hpow]
  field_simp

/-- In the half-open cube the label maps commute exactly at all nested levels. -/
theorem coarsen_label {n m : ℕ} (hnm : n ≤ m) {x : Point} (hx : x ∈ cube) :
    coarsen hnm (label m x) = label n x := by
  symm
  apply (label_eq_iff hx _).2
  intro i
  let q := refinement n m
  let j := (label m x i).val
  have hlo : j / q * q ≤ j := Nat.div_mul_le_self _ _
  have hhi : j + 1 ≤ (j / q + 1) * q :=
    Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (refinement_pos n m)).1 (Nat.lt_succ_self _))
  have hloR : ((j / q : ℕ) : ℝ) * (q : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlo
  have hhiR : (j : ℝ) + 1 ≤ (((j / q : ℕ) : ℝ) + 1) * (q : ℝ) := by exact_mod_cast hhi
  have hloR' := mul_le_mul_of_nonneg_right hloR (radius_pos m).le
  have hhiR' := mul_le_mul_of_nonneg_right hhiR (radius_pos m).le
  change ((j / q : ℕ) : ℝ) * radius n ≤ x.ofLp i + 1 ∧
    x.ofLp i + 1 < (((j / q : ℕ) : ℝ) + 1) * radius n
  rw [radius_eq_refinement_mul hnm, ← mul_assoc, ← mul_assoc]
  exact ⟨hloR'.trans (label_halfOpen (m := m) hx i).1,
    (label_halfOpen (m := m) hx i).2.trans_le hhiR'⟩

/-- The fine cells over a coarse cell correspond to independent remainders in three coordinates. -/
def coarsenFiberEquiv {n m : ℕ} (hnm : n ≤ m) (a : Alphabet n) :
    {b : Alphabet m // coarsen hnm b = a} ≃ (Fin 3 → Fin (refinement n m)) where
  toFun b i := (splitIndex hnm (b.val i)).2
  invFun r := ⟨fun i => (splitIndex hnm).symm (a i, r i), by
    funext i
    change (splitIndex hnm ((splitIndex hnm).symm (a i, r i))).1 = a i
    rw [Equiv.apply_symm_apply]⟩
  left_inv b := by
    apply Subtype.ext
    funext i
    apply (splitIndex hnm).injective
    change splitIndex hnm ((splitIndex hnm).symm (a i, _)) = splitIndex hnm (b.val i)
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (congrFun b.property i).symm rfl
  right_inv r := by
    funext i
    change (splitIndex hnm ((splitIndex hnm).symm (a i, r i))).2 = r i
    rw [Equiv.apply_symm_apply]

/-- Every coarse label has exactly `8^(3*(m-n))` fine labels. -/
theorem card_coarsenFiber {n m : ℕ} (hnm : n ≤ m) (a : Alphabet n) :
    Fintype.card {b : Alphabet m // coarsen hnm b = a} = 8 ^ (3 * (m-n)) := by
  rw [Fintype.card_congr (coarsenFiberEquiv hnm a), Fintype.card_pi_const, Fintype.card_fin,
    refinement, ← pow_mul, Nat.mul_comm (m-n) 3]

theorem card_coarsen_preimage {n m : ℕ} (hnm : n ≤ m) (a : Alphabet n) :
    (Finset.univ.filter (fun b => coarsen hnm b = a)).card = 8 ^ (3 * (m-n)) := by
  rw [← Fintype.card_subtype]
  exact card_coarsenFiber hnm a

/-- The spatial alphabet with one additional observation for the outside of an aperture. -/
abbrev ApertureAlphabet (m : ℕ) := Unit ⊕ Alphabet m

@[simp] theorem card_apertureAlphabet (m : ℕ) :
    Fintype.card (ApertureAlphabet m) = 1 + (2 * 8 ^ m) ^ 3 := by simp

/-- Use the same marked aperture at each level, with `Sum.inl ()` for its complement. -/
noncomputable def apertureLabel (aperture : Set Point) (m : ℕ) (x : Point) : ApertureAlphabet m :=
  open Classical in
  if x ∈ aperture then Sum.inr (label m x) else Sum.inl ()

@[simp] theorem apertureLabel_eq_outside_iff (aperture : Set Point) (m : ℕ) (x : Point) :
    apertureLabel aperture m x = Sum.inl () ↔ x ∉ aperture := by
  classical
  by_cases hx : x ∈ aperture <;> simp [apertureLabel, hx]

@[simp] theorem apertureLabel_eq_inside_iff (aperture : Set Point) (m : ℕ) (x : Point)
    (a : Alphabet m) : apertureLabel aperture m x = Sum.inr a ↔ x ∈ aperture ∧ label m x = a := by
  classical
  by_cases hx : x ∈ aperture <;> simp [apertureLabel, hx]

theorem measurable_apertureLabel {aperture : Set Point} (hA : MeasurableSet aperture) (m : ℕ) :
    Measurable (apertureLabel aperture m) := by
  classical
  exact Measurable.ite hA (measurable_inr.comp (measurable_label m)) measurable_const

/-- Coarsen only the spatial labels and preserve the outside label. -/
def coarsenAperture {n m : ℕ} (hnm : n ≤ m) : ApertureAlphabet m → ApertureAlphabet n :=
  Sum.map id (coarsen hnm)

@[simp] theorem coarsenAperture_outside {n m : ℕ} (hnm : n ≤ m) :
    coarsenAperture hnm (Sum.inl ()) = Sum.inl () := rfl

@[simp] theorem coarsenAperture_inside {n m : ℕ} (hnm : n ≤ m) (b : Alphabet m) :
    coarsenAperture hnm (Sum.inr b) = Sum.inr (coarsen hnm b) := rfl

theorem coarsen_apertureLabel {n m : ℕ} (hnm : n ≤ m) {aperture : Set Point}
    (hA : aperture ⊆ cube) (x : Point) :
    coarsenAperture hnm (apertureLabel aperture m x) = apertureLabel aperture n x := by
  classical
  by_cases hx : x ∈ aperture
  · simp [apertureLabel, hx, coarsen_label hnm (hA hx)]
  · simp [apertureLabel, hx]

/-- The coarse outside label has exactly one preimage. -/
theorem card_coarsenAperture_preimage_outside {n m : ℕ} (hnm : n ≤ m) :
    (Finset.univ.filter (fun b => coarsenAperture hnm b = Sum.inl ())).card = 1 := by
  have h : Finset.univ.filter (fun b => coarsenAperture hnm b = Sum.inl ()) = {Sum.inl ()} := by
    ext b
    cases b with
    | inl u => cases u; simp
    | inr a => simp
  rw [h, Finset.card_singleton]

/-- A coarse inside label has the same refinement count in the enlarged alphabet. -/
theorem card_coarsenAperture_preimage_inside {n m : ℕ} (hnm : n ≤ m) (a : Alphabet n) :
    (Finset.univ.filter (fun b => coarsenAperture hnm b = Sum.inr a)).card = 8 ^ (3 * (m-n)) := by
  let embed : Alphabet m ↪ ApertureAlphabet m := ⟨Sum.inr, Sum.inr_injective⟩
  have h : Finset.univ.filter (fun b => coarsenAperture hnm b = Sum.inr a) =
      (Finset.univ.filter (fun b => coarsen hnm b = a)).map embed := by
    ext b
    cases b with
    | inl u => cases u; simp [embed]
    | inr a => simp [embed]
  rw [h, Finset.card_map, card_coarsen_preimage]

theorem card_coarsenAperture_preimage_le {n m : ℕ} (hnm : n ≤ m) (a : ApertureAlphabet n) :
    (Finset.univ.filter (fun b => coarsenAperture hnm b = a)).card ≤ 8 ^ (3 * (m-n)) := by
  cases a with
  | inl u =>
    cases u
    rw [card_coarsenAperture_preimage_outside]
    exact Nat.succ_le_of_lt (by positivity)
  | inr a => rw [card_coarsenAperture_preimage_inside]

end ABG4.TerminalOctadicGrid
