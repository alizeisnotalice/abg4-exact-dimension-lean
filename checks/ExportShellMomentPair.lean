import ABG4.ShellMomentPairModel

open ABG4.ShellMomentPairModel ABG4.Periodic

def shellList : List ℕ := (List.range 22).filter fun m => decide (m ∈ shells)

def orderList : List (ℕ × ℕ) :=
  (List.range 6).flatMap fun i => (List.range (6-i)).map fun j => (i,j)

def main : IO Unit := do
  for b in [false,true] do
    for m in shellList do
      for uv in orderList do
        let I := momentModel b (m,uv)
        IO.println s!"moment\t{b}\t{m}\t{uv.1}\t{uv.2}\t{I.lo}\t{I.hi}"
      for n in List.range 6 do
        let I := factorModel b (m,n)
        IO.println s!"factor\t{b}\t{m}\t{n}\t{I.lo}\t{I.hi}"
