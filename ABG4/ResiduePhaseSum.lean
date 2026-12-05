module

public import ABG4.PhaseTable
public import ABG4.ModalPartialJet
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

namespace ABG4.ResiduePhaseSum

open Finset ABG4.Periodic ABG4.ModalPartialJet

abbrev Frequency := ℤ × ℤ
abbrev Residue := ZMod 2048
abbrev Spectrum (R : Type*) [Semiring R] := AddMonoidAlgebra R Frequency
abbrev Kernel (R : Type*) [Semiring R] := AddMonoidAlgebra R Residue

noncomputable def angle (n : ℤ) : ℝ := (n : ℝ) * Real.pi / 1024

private theorem angle_add (a b : ℤ) : angle (a + b) = angle a + angle b := by
  simp only [angle, Int.cast_add]
  ring

private theorem angle_mod (n : ℤ) : angle n = angle (n % 2048) +
    (↑(n / 2048) : ℝ) * (2 * Real.pi) := by
  have h : (↑(n % 2048) : ℝ) + 2048 * (↑(n / 2048) : ℝ) = n := by
    exact_mod_cast (add_comm _ _).trans (Int.mul_ediv_add_emod n 2048)
  unfold angle
  conv_lhs => rw [← h]
  ring

/-- The grid midpoint phase is a homomorphism from frequencies to residues. -/
def phaseIndex (i j : ℕ) : Frequency →+ Residue where
  toFun k := (PhaseTable.rawIndex i j k : Residue)
  map_zero' := by norm_num [PhaseTable.rawIndex, Prod.fst_zero, Prod.snd_zero]
  map_add' a b := by
    have h : PhaseTable.rawIndex i j (a + b) =
        PhaseTable.rawIndex i j a + PhaseTable.rawIndex i j b := by
      simp only [PhaseTable.rawIndex, Prod.fst_add, Prod.snd_add]
      ring
    change (↑(PhaseTable.rawIndex i j (a + b)) : Residue) =
      ↑(PhaseTable.rawIndex i j a) + ↑(PhaseTable.rawIndex i j b)
    rw [h, Int.cast_add]

/-- The two real components of the character use the existing phase table. -/
noncomputable def character (r : Residue) : ℂ := Complex.exp (angle (r.val : ℤ) * Complex.I)

theorem character_intCast (n : ℤ) : character (n : Residue) = Complex.exp (angle n * Complex.I) := by
  rw [character, ZMod.val_intCast]
  change Complex.exp (angle (n % 2048) * Complex.I) = _
  apply Complex.ext
  · simp only [Complex.exp_ofReal_mul_I_re, angle_mod n, Real.cos_add_int_mul_two_pi]
  · simp only [Complex.exp_ofReal_mul_I_im, angle_mod n, Real.sin_add_int_mul_two_pi]

theorem character_add (r s : Residue) : character (r + s) = character r * character s := by
  have hr : (((r.val : ℤ) : Residue)) = r := by simp
  have hs : (((s.val : ℤ) : Residue)) = s := by simp
  rw [← hr, ← hs, ← Int.cast_add, character_intCast, character_intCast, character_intCast,
    angle_add, Complex.ofReal_add, add_mul, Complex.exp_add]

noncomputable def characterHom : Multiplicative Residue →* ℂ where
  toFun r := character r.toAdd
  map_one' := by
    change character ((0 : ℤ) : Residue) = 1
    rw [character_intCast]
    simp [angle]
  map_mul' r s := character_add r.toAdd s.toAdd

/-- Merge all Fourier coefficients with equal midpoint phase modulo 2048.
The ring homomorphism combines equal residues through multiplication as well as addition. -/
noncomputable def groupAt (R : Type*) [Semiring R] (i j : ℕ) : Spectrum R →+* Kernel R :=
  AddMonoidAlgebra.mapDomainRingHom R (phaseIndex i j)

theorem groupAt_coeff {R : Type*} [Semiring R] (i j : ℕ) (P : Spectrum R) (r : Residue) :
    (groupAt R i j P).coeff r = ∑ k ∈ P.coeff.support with phaseIndex i j k = r, P.coeff k := by
  classical
  simp only [groupAt, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.coeff_mapDomain,
    Finsupp.mapDomain_apply, Finsupp.sum, Finsupp.single_apply, Finset.sum_ite, Finset.sum_const_zero,
    add_zero]

@[simp] theorem groupAt_single {R : Type*} [Semiring R] (i j : ℕ) (k : Frequency) (c : R) :
    groupAt R i j (AddMonoidAlgebra.single k c) =
      AddMonoidAlgebra.single (phaseIndex i j k) c := by
  simp [groupAt]

/-- An arbitrary finite Fourier polynomial evaluates using the same 2048 characters.
Since the evaluation is a ring homomorphism, this identity also evaluates moments. -/
noncomputable def transform : Kernel ℂ →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ Residue characterHom

theorem transform_groupAt (i j : ℕ) (P : Spectrum ℂ) :
    transform (groupAt ℂ i j P) = P.coeff.sum fun k c =>
      c * Complex.exp ((((k.1 : ℝ) * (gridCenter i j).1 +
        (k.2 : ℝ) * (gridCenter i j).2) : ℝ) * Complex.I) := by
  rw [transform, AddMonoidAlgebra.lift_apply']
  simp only [Algebra.algebraMap_self, RingHom.id_apply, groupAt,
    AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.coeff_mapDomain]
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  apply Finsupp.sum_congr
  intro k _
  change P.coeff k * character (PhaseTable.rawIndex i j k : Residue) = _
  rw [character_intCast, angle, PhaseTable.gridAngle_eq]

theorem phaseTable_character_sound (p : ℕ) (r : Residue) :
    (PhaseTable.cosineAt p (r.val : ℤ)).Has (character r).re ∧
    (PhaseTable.sineAt p (r.val : ℤ)).Has (character r).im := by
  simp only [character, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  exact ⟨PhaseTable.cosineAt_sound _ _, PhaseTable.sineAt_sound _ _⟩

/-- Integer horizontal coefficients can be grouped before evaluating any of the
four derivative masks. The shell rate and exponential then multiply the sum. -/
noncomputable def maskedTransform (n : ℕ) : Kernel ℤ →+ ℝ where
  toFun K := K.coeff.sum fun r c => (c : ℝ) * cycle n (angle (r.val : ℤ))
  map_zero' := by simp
  map_add' P Q := by
    simp only [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun r => by simp) (fun r c d => by simp [add_mul])

private theorem cycle_grid (n i j : ℕ) (k : Frequency) :
    cycle n (angle (((phaseIndex i j k).val : ℕ) : ℤ)) =
      cycle n ((k.1 : ℝ) * (gridCenter i j).1 + (k.2 : ℝ) * (gridCenter i j).2) := by
  change cycle n (angle (((PhaseTable.rawIndex i j k : Residue).val : ℕ) : ℤ)) = _
  rw [ZMod.val_intCast, ← PhaseTable.gridAngle_eq]
  change cycle n (angle (PhaseTable.rawIndex i j k % 2048)) =
    cycle n (angle (PhaseTable.rawIndex i j k))
  rw [angle_mod (PhaseTable.rawIndex i j k)]
  unfold cycle
  split_ifs <;> simp only [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem maskedTransform_groupAt (n i j : ℕ) (P : Spectrum ℤ) :
    maskedTransform n (groupAt ℤ i j P) = P.coeff.sum fun k c =>
      (c : ℝ) * cycle n ((k.1 : ℝ) * (gridCenter i j).1 + (k.2 : ℝ) * (gridCenter i j).2) := by
  change (groupAt ℤ i j P).coeff.sum (fun r c => (c : ℝ) * cycle n (angle (r.val : ℤ))) = _
  simp only [groupAt, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.coeff_mapDomain]
  rw [Finsupp.sum_mapDomain_index (fun r => by simp) (fun r c d => by simp [add_mul])]
  exact Finsupp.sum_congr fun k _ => congrArg ((P.coeff k : ℝ) * ·) (cycle_grid n i j k)

def horizontalCoefficient (a : Index) (k : Frequency) : ℤ := k.1 ^ a.u * k.2 ^ a.v

/-- Derivative coefficients of a shell before multiplication by the common
height factor, with one representative of each opposite pair. -/
noncomputable def shellSpectrum (a : Index) (m : ℕ) : Spectrum ℤ :=
  ∑ k ∈ modes m, AddMonoidAlgebra.single k (horizontalCoefficient a k)

theorem maskedTransform_shell (a : Index) (m i j : ℕ) :
    maskedTransform (a.u + a.v) (groupAt ℤ i j (shellSpectrum a m)) =
      ∑ k ∈ modes m, (horizontalCoefficient a k : ℝ) *
        cycle (a.u + a.v) ((k.1 : ℝ) * (gridCenter i j).1 + (k.2 : ℝ) * (gridCenter i j).2) := by
  simp only [shellSpectrum, map_sum, groupAt_single]
  apply Finset.sum_congr rfl
  intro k _
  change (Finsupp.single (phaseIndex i j k) (horizontalCoefficient a k)).sum
    (fun r c => (c : ℝ) * cycle (a.u + a.v) (angle (r.val : ℤ))) = _
  rw [Finsupp.sum_single_index (by simp), cycle_grid]

/-- The per-cell grouped sum computes the actual source midpoint jet for every
mixed partial, including the affine term and the signed R42 shell weights. -/
theorem raw_grid_eq_grouped (a : Index) (i j : ℕ) (z : ℝ) :
    raw a (gridCenter i j) z = linearPart a z +
      ∑ m ∈ shells, (weight m * rate m ^ a.z * Real.exp (rate m * z)) *
        maskedTransform (a.u + a.v) (groupAt ℤ i j (shellSpectrum a m)) := by
  simp only [raw, maskedTransform_shell, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro k _
  simp only [mode, coefficient, horizontalCoefficient, Int.cast_mul, Int.cast_pow]
  ring

/-- An integer mask on grid cells pushes forward into the same residue space.
Take a mask supported on `[0,1024)²` to compute masked R42 grid moments. -/
noncomputable def gridKernel {R : Type*} [Semiring R] (k : Frequency)
    (M : (ℕ × ℕ) →₀ R) : Kernel R :=
  AddMonoidAlgebra.ofCoeff (M.mapDomain fun ij => phaseIndex ij.1 ij.2 k)

theorem maskedTransform_gridKernel (n : ℕ) (k : Frequency) (M : (ℕ × ℕ) →₀ ℤ) :
    maskedTransform n (gridKernel k M) = M.sum fun ij c =>
      (c : ℝ) * cycle n ((k.1 : ℝ) * (gridCenter ij.1 ij.2).1 +
        (k.2 : ℝ) * (gridCenter ij.1 ij.2).2) := by
  change (M.mapDomain (fun ij => phaseIndex ij.1 ij.2 k)).sum
    (fun r c => (c : ℝ) * cycle n (angle (r.val : ℤ))) = _
  rw [Finsupp.sum_mapDomain_index (fun r => by simp) (fun r c d => by simp [add_mul])]
  exact Finsupp.sum_congr fun ij _ =>
    congrArg ((M ij : ℝ) * ·) (cycle_grid n ij.1 ij.2 k)

theorem transform_gridKernel (k : Frequency) (M : (ℕ × ℕ) →₀ ℂ) :
    transform (gridKernel k M) = M.sum fun ij c =>
      c * Complex.exp ((((k.1 : ℝ) * (gridCenter ij.1 ij.2).1 +
        (k.2 : ℝ) * (gridCenter ij.1 ij.2).2) : ℝ) * Complex.I) := by
  rw [transform, AddMonoidAlgebra.lift_apply']
  simp only [Algebra.algebraMap_self, RingHom.id_apply, gridKernel, AddMonoidAlgebra.coeff_ofCoeff]
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  apply Finsupp.sum_congr
  intro ij _
  change M ij * character (PhaseTable.rawIndex ij.1 ij.2 k : Residue) = _
  rw [character_intCast, angle, PhaseTable.gridAngle_eq]

/-- The mask and the polynomial commute under finite evaluation. Fixed masks
can be pushed forward per frequency and reused for each polynomial, including
powers and products used as Fourier moments. -/
theorem masked_grid_transform (M : (ℕ × ℕ) →₀ ℂ) (P : Spectrum ℂ) :
    (M.sum fun ij c => c * transform (groupAt ℂ ij.1 ij.2 P)) =
      P.coeff.sum fun k c => c * transform (gridKernel k M) := by
  simp only [transform_groupAt, transform_gridKernel, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro _ _
  apply Finset.sum_congr rfl
  intro _ _
  ring

namespace Sparse

/-- Insert an exact contribution into an existing list of residue buckets.
The first equal key absorbs the contribution. -/
def insert {R : Type*} [Add R] (r : Residue) (c : R) :
    List (Residue × R) → List (Residue × R)
  | [] => [(r, c)]
  | (s, d) :: tail => if r = s then (s, c + d) :: tail else (s, d) :: insert r c tail

def group {R : Type*} [Add R] (entries : List (Residue × R)) : List (Residue × R) :=
  entries.foldr (fun entry => insert entry.1 entry.2) []

/-- Interpret the executable buckets as coefficients of a residue polynomial. -/
noncomputable def model {R : Type*} [Semiring R] (entries : List (Residue × R)) : Kernel R :=
  (entries.map fun entry => AddMonoidAlgebra.single entry.1 entry.2).sum

theorem model_insert {R : Type*} [Semiring R] (r : Residue) (c : R)
    (entries : List (Residue × R)) :
    model (insert r c entries) = AddMonoidAlgebra.single r c + model entries := by
  induction entries with
  | nil => simp [insert, model]
  | cons head tail ih =>
    obtain ⟨s, d⟩ := head
    by_cases h : r = s
    · subst s
      simp [insert, model, AddMonoidAlgebra.single_add, add_assoc]
    · simp only [insert, ite_eq_right h, model, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, add_left_comm]

theorem model_group {R : Type*} [Semiring R] (entries : List (Residue × R)) :
    model (group entries) = model entries := by
  induction entries with
  | nil => rfl
  | cons head tail ih =>
    change model (insert head.1 head.2 (group tail)) = _
    rw [model_insert, ih]
    rfl

/-- Exact masked evaluation in the executable list order. -/
noncomputable def maskedSum (n : ℕ) (entries : List (Residue × ℤ)) : ℝ :=
  (entries.map fun entry => (entry.2 : ℝ) * cycle n (angle (entry.1.val : ℤ))).sum

theorem maskedTransform_model (n : ℕ) (entries : List (Residue × ℤ)) :
    maskedTransform n (model entries) = maskedSum n entries := by
  induction entries with
  | nil => simp [model, maskedSum]
  | cons head tail ih =>
    obtain ⟨r, c⟩ := head
    change maskedTransform n (AddMonoidAlgebra.single r c + model tail) =
      (c : ℝ) * cycle n (angle (r.val : ℤ)) + maskedSum n tail
    rw [map_add, ih]
    congr 1
    change (Finsupp.single r c).sum (fun s d => (d : ℝ) * cycle n (angle (s.val : ℤ))) = _
    exact Finsupp.sum_single_index (by simp)

private theorem keys_insert {R : Type*} [Add R] (r t : Residue) (c : R)
    (entries : List (Residue × R)) :
    t ∈ (insert r c entries).map Prod.fst ↔ t = r ∨ t ∈ entries.map Prod.fst := by
  induction entries with
  | nil => simp [insert]
  | cons head tail ih =>
    obtain ⟨s, d⟩ := head
    by_cases h : r = s
    · subst s
      simp [insert]
    · simp only [insert, ite_eq_right h, List.map_cons, List.mem_cons, ih]
      tauto

private theorem nodup_insert {R : Type*} [Add R] (r : Residue) (c : R)
    (entries : List (Residue × R)) (h : (entries.map Prod.fst).Nodup) :
    ((insert r c entries).map Prod.fst).Nodup := by
  induction entries with
  | nil => simp [insert]
  | cons head tail ih =>
    obtain ⟨s, d⟩ := head
    by_cases hrs : r = s
    · simpa [insert, hrs] using h
    · simp only [insert, ite_eq_right hrs, List.map_cons, List.nodup_cons, keys_insert] at h ⊢
      exact ⟨fun hs => hs.elim (fun e => hrs e.symm) h.1, ih h.2⟩

theorem nodup_group {R : Type*} [Add R] (entries : List (Residue × R)) :
    ((group entries).map Prod.fst).Nodup := by
  induction entries with
  | nil => simp [group]
  | cons head tail ih => exact nodup_insert head.1 head.2 _ ih

private theorem length_insert_le {R : Type*} [Add R] (r : Residue) (c : R)
    (entries : List (Residue × R)) : (insert r c entries).length ≤ entries.length + 1 := by
  induction entries with
  | nil => simp [insert]
  | cons head tail ih =>
    obtain ⟨s, d⟩ := head
    by_cases h : r = s
    · simp [insert, h]
    · simpa [insert, h, Nat.add_assoc] using Nat.succ_le_succ ih

theorem length_group_le {R : Type*} [Add R] (entries : List (Residue × R)) :
    (group entries).length ≤ entries.length := by
  induction entries with
  | nil => rfl
  | cons head tail ih =>
    exact (length_insert_le head.1 head.2 _).trans (Nat.succ_le_succ ih)

/-- The modes can be sorted once per shell and reused at each grid cell. -/
def sortedModes (m : ℕ) : List Frequency :=
  (((modes m).map (toLex : Frequency ≃ (ℤ ×ₗ ℤ)).toEmbedding).sort).map ofLex

@[simp] theorem sortedModes_length (m : ℕ) : (sortedModes m).length = (modes m).card := by
  simp [sortedModes]

theorem sortedModes_sum {R : Type*} [AddCommMonoid R] (m : ℕ) (f : Frequency → R) :
    ((sortedModes m).map f).sum = ∑ k ∈ modes m, f k := by
  unfold sortedModes
  rw [List.map_map]
  change Multiset.sum (Multiset.map (f ∘ ofLex)
    ↑((Finset.map (toLex : Frequency ≃ (ℤ ×ₗ ℤ)).toEmbedding (modes m)).sort)) = _
  rw [Finset.sort_eq]
  change Multiset.sum (Multiset.map (f ∘ ofLex) ((modes m).val.map toLex)) = _
  rw [Multiset.map_map]
  rfl

/-- A shell contributes only its own modes to a grid cell. This list-based
version allocates one bucket per occupied residue and uses integer arithmetic. -/
def shell (a : Index) (m i j : ℕ) : List (Residue × ℤ) :=
  group ((sortedModes m).map fun k => (phaseIndex i j k, horizontalCoefficient a k))

theorem shell_length_le (a : Index) (m i j : ℕ) : (shell a m i j).length ≤ (modes m).card := by
  simpa only [shell, List.length_map, sortedModes_length] using
    length_group_le ((sortedModes m).map fun k => (phaseIndex i j k, horizontalCoefficient a k))

theorem shell_length_le_six (a : Index) (m i j : ℕ) (hm : m ∈ shells) :
    (shell a m i j).length ≤ 6 := by
  apply (shell_length_le a m i j).trans
  simp only [shells, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem model_shell (a : Index) (m i j : ℕ) :
    model (shell a m i j) = groupAt ℤ i j (shellSpectrum a m) := by
  rw [shell, model_group]
  simp only [model, List.map_map, Function.comp_def, sortedModes_sum, shellSpectrum, map_sum,
    groupAt_single]

end Sparse

theorem raw_grid_eq_sparse (a : Index) (i j : ℕ) (z : ℝ) :
    raw a (gridCenter i j) z = linearPart a z +
      ∑ m ∈ shells, (weight m * rate m ^ a.z * Real.exp (rate m * z)) *
        maskedTransform (a.u + a.v) (Sparse.model (Sparse.shell a m i j)) := by
  simp only [Sparse.model_shell, raw_grid_eq_grouped]

theorem raw_grid_eq_sparse_list (a : Index) (i j : ℕ) (z : ℝ) :
    raw a (gridCenter i j) z = linearPart a z +
      ∑ m ∈ shells, (weight m * rate m ^ a.z * Real.exp (rate m * z)) *
        Sparse.maskedSum (a.u + a.v) (Sparse.shell a m i j) := by
  simpa only [Sparse.maskedTransform_model] using raw_grid_eq_sparse a i j z

end ABG4.ResiduePhaseSum
