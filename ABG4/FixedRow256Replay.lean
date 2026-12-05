module

public import ABG4.FixedRow256Group0
public import ABG4.FixedRow256Group1
public import ABG4.FixedRow256Group2
public import ABG4.FixedRow256Group3

@[expose] public section
namespace ABG4.FixedRow256
open Set
open ABG4.FixedR42Row ABG4.FixedR42RowCache ABG4.FixedR42Cell ABG4.Periodic
  ABG4.RowReplay

def row : List Candidate := rowChunks.flatten

def adjacent : List (Candidate × Candidate) := row.zip (row.drop 1)

theorem each_chunk (L : List Candidate) (h : L ∈ rowChunks) :
    ∀ c ∈ L, DataGuard c ∧ GeometryGuard c := by
  simp only [rowChunks, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact verified0
  · exact verified1
  · exact verified2
  · exact verified3
  · exact verified4
  · exact verified5
  · exact verified6
  · exact verified7
  · exact verified8
  · exact verified9
  · exact verified10
  · exact verified11
  · exact verified12
  · exact verified13
  · exact verified14
  · exact verified15
  · exact verified16
  · exact verified17
  · exact verified18
  · exact verified19
  · exact verified20
  · exact verified21
  · exact verified22
  · exact verified23
  · exact verified24
  · exact verified25
  · exact verified26
  · exact verified27
  · exact verified28
  · exact verified29
  · exact verified30
  · exact verified31

theorem guards (c : Candidate) (hc : c ∈ row) : DataGuard c ∧ GeometryGuard c := by
  obtain ⟨l,hl,hc⟩ := List.mem_flatten.mp hc
  exact each_chunk l hl c hc

theorem row_index :
    (row.map fun c => (c.cell.i,c.cell.j)) = (List.range 256).map (0,·) := by
  decide +kernel

theorem neighbor_guards :
    ∀ t ∈ adjacent, NeighborGuard t.1.cell t.2.cell := by
  decide +kernel

theorem certified (c : Candidate) (hc : c ∈ row) :
    Proof c.cell (derivativeBound c.cell (jetAt c) (Lower c)) :=
  proved c (guards c hc).1 (guards c hc).2

theorem adjacent_crossing (t : Candidate × Candidate) (ht : t ∈ adjacent)
    {q : Phase}
    (hq : q ∈ FixedR42Cell.phaseCell t.1.cell)
    (hr : q ∈ FixedR42Cell.phaseCell t.2.cell) :
    ∃ z, z ∈ Icc (q48 t.1.cell.lo : ℝ) (q48 t.1.cell.hi) ∧
      z ∈ Icc (q48 t.2.cell.lo : ℝ) (q48 t.2.cell.hi) ∧ G q z = 0 := by
  rcases t with ⟨t,u⟩
  obtain ⟨h1,h2⟩ := List.of_mem_zip ht
  exact neighboring_roots (certified t h1) (certified u (List.mem_of_mem_drop h2))
    (neighbor_guards (t,u) ht) hq hr

end ABG4.FixedRow256
