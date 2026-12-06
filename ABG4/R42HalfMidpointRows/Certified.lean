module

public import ABG4.R42HalfMidpointRows.Block0
public import ABG4.R42HalfMidpointRows.Block1
public import ABG4.R42HalfMidpointRows.Block2
public import ABG4.R42HalfMidpointRows.Block3
public import ABG4.R42HalfMidpointRows.Block4
public import ABG4.R42HalfMidpointRows.Block5
public import ABG4.R42HalfMidpointRows.Block6
public import ABG4.R42HalfMidpointRows.Block7

@[expose] public section
namespace ABG4.R42HalfMidpointRows.Certified

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42PointRows ABG4.R42HalfMidpointBudget

def blocks : ℕ → ℕ → List Sample
  | 0 => Block0.rows
  | 1 => Block1.rows
  | 2 => Block2.rows
  | 3 => Block3.rows
  | 4 => Block4.rows
  | 5 => Block5.rows
  | 6 => Block6.rows
  | 7 => Block7.rows
  | _ => fun _ => []

def rows (i : ℕ) : List Sample := blocks (i/16) (i%16)

private theorem block_checked (b j : ℕ) (hb : b < 8) (hj : j < 16) :
    CheckedRow (b*16+j) (blocks b j) (totals (b*16+j)) := by
  interval_cases b
  · exact Block0.checked j hj
  · exact Block1.checked j hj
  · exact Block2.checked j hj
  · exact Block3.checked j hj
  · exact Block4.checked j hj
  · exact Block5.checked j hj
  · exact Block6.checked j hj
  · exact Block7.checked j hj

theorem checked (i : ℕ) (hi : i < 128) : CheckedRow i (rows i) (totals i) := by
  have h := block_checked (i/16) (i%16) (by omega) (Nat.mod_lt _ (by decide))
  rwa [show i/16*16+i%16 = i by omega] at h

#print axioms checked

end ABG4.R42HalfMidpointRows.Certified
