module

public import ABG4.R42FoldedParentEdges
public import Mathlib.Data.List.GetD

@[expose] public section
namespace ABG4.FoldedParent

open Finset ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42Parent ABG4.FixedR42RowCache
open scoped BigOperators

abbrev Entry := Candidate × (Fixed precision × Fixed precision)

def cost (e : Entry) : ℤ := absMax e.2.1 + absMax e.2.2

/-- The accepted leaf module owns its 16 entries and exports only exact
coverage, cell certificates and the aggregate integer budget. -/
structure Chunk (row block : ℕ) where
  entries : List Entry
  defaultEntry : Entry
  total : ℤ
  length : entries.length = 16
  indexed : ∀ j < 16, let e := entries.getD j defaultEntry
    e.1.cell.i = row ∧ e.1.cell.j = block*16+j
  checked : ∀ e ∈ entries, CheckedCell e.1 e.2
  budget : (entries.map cost).sum = total

abbrev Catalog := (row : Fin 64) → (block : Fin 8) → Chunk row block

def get (K : Catalog) (i j : ℕ) : Entry :=
  if hi : i < 64 then
    if hj : j < 128 then
      let c := K ⟨i,hi⟩ ⟨j/16,by omega⟩
      c.entries.getD (j%16) c.defaultEntry
    else (K 0 0).defaultEntry
  else (K 0 0).defaultEntry

theorem get_index (K : Catalog) {i j : ℕ} (hi : i < 64) (hj : j < 128) :
    (get K i j).1.cell.i = i ∧ (get K i j).1.cell.j = j := by
  simp only [get, dite_eq_left hi, dite_eq_left hj]
  have h := (K ⟨i,hi⟩ (⟨j/16,by omega⟩ : Fin 8)).indexed (j%16) (by omega)
  rw [show j/16*16+j%16 = j by omega] at h
  exact h

theorem get_checked (K : Catalog) {i j : ℕ} (hi : i < 64) (hj : j < 128) :
    CheckedCell (get K i j).1 (get K i j).2 := by
  simp only [get, dite_eq_left hi, dite_eq_left hj]
  let c := K ⟨i,hi⟩ (⟨j/16,by omega⟩ : Fin 8)
  apply c.checked
  have h : j%16 < c.entries.length := by rw [c.length]; omega
  change c.entries.getD (j%16) c.defaultEntry ∈ c.entries
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

private theorem sum_list_entry (f : Entry → ℤ) (l : List Entry) (d : Entry) :
    (∑ k ∈ range l.length, f (l.getD k d)) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons e rest ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simpa [ih, add_comm]

private theorem sum_split (f : ℕ → ℤ) (m : ℕ) :
    (∑ k ∈ range (m*16), f k) = ∑ b ∈ range m, ∑ j ∈ range 16, f (b*16+j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      _ = (∑ b ∈ range m, ∑ j ∈ range 16, f (b*16+j)) +
          ∑ j ∈ range 16, f (m*16+j) := by
            rw [Nat.succ_mul, Finset.sum_range_add, ih]
      _ = _ := (Finset.sum_range_succ (fun b => ∑ j ∈ range 16, f (b*16+j)) m).symm

def rowTotal (K : Catalog) (i : ℕ) : ℤ :=
  if hi : i < 64 then
    ∑ b : Fin 8, (K ⟨i,hi⟩ b).total
  else 0

theorem row_integer_budget (K : Catalog) {i : ℕ} (hi : i < 64) :
    (∑ j ∈ range 128, cost (get K i j)) = rowTotal K i := by
  change (∑ j ∈ range (8*16), cost (get K i j)) = _
  rw [sum_split, rowTotal, dite_eq_left hi, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro b _
  let c := K ⟨i,hi⟩ b
  rw [← c.budget, ← sum_list_entry cost c.entries c.defaultEntry, c.length]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hb := b.isLt
  have hbj : b.val*16+j < 128 := by omega
  have hdiv : (b.val*16+j)/16 = b.val := by omega
  have hrem : (b.val*16+j)%16 = j := by omega
  simp only [get, dite_eq_left hi, dite_eq_left hbj, hrem]
  have e : (⟨(b.val*16+j)/16, by omega⟩ : Fin 8) = b := Fin.ext hdiv
  exact congrArg (fun b : Fin 8 =>
    let c := K ⟨i,hi⟩ b
    cost (c.entries.getD j c.defaultEntry)) e

/-- A row viewer used by exact guard modules without importing the full catalogue. -/
def rowGet {i : ℕ} (K : (b : Fin 8) → Chunk i b) (j : ℕ) : Entry :=
  if hj : j < 128 then
    let c := K ⟨j/16,by omega⟩
    c.entries.getD (j%16) c.defaultEntry
  else (K 0).defaultEntry

theorem get_eq_rowGet (K : Catalog) (i : Fin 64) {j : ℕ} (hj : j < 128) :
    get K i j = rowGet (K i) j := by
  simp only [get, rowGet, dite_eq_left i.isLt, dite_eq_left hj]

#print axioms get_checked
#print axioms row_integer_budget

end ABG4.FoldedParent
