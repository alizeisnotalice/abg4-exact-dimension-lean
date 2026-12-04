import ABG4.RowReplayPairData

open ABG4.RowReplayPair ABG4.RowReplay ABG4.RealInterval
  ABG4.ModalPartialJet ABG4.ImplicitJetInterval

def indexList (n : ℕ) : List Index :=
  (List.range (n+1)).flatMap fun i =>
    (List.range (n+1)).flatMap fun j =>
      (List.range (n+1)).map fun k => ⟨i,j,k⟩

def centerIndices : List Index :=
  (indexList 5).filter fun a => decide (a.u+a.v+a.z ≤ 5)

def tileIndices : List Index :=
  (indexList 3).filter fun a =>
    decide (a ∈ (hessianExpr .u).inputs ∪ (hessianExpr .v).inputs)

def tabulate (L : List Index) (f : Bool → Index → Box) : List String :=
  [false,true].flatMap fun b => L.map fun a =>
    let R := f b a
    s!"{b}\t{a.u}\t{a.v}\t{a.z}\t{⌊R.lo*scale 48⌋}\t{⌈R.hi*scale 48⌉}"

/- These evaluations produce proposals. Kernel comparison occurs in
   RowReplayPair and RowReplayPairProof. -/
def main : IO Unit := do
  IO.println (String.intercalate "\n" (tabulate centerIndices centerJet))
  IO.println "-- tile jets --"
  IO.println (String.intercalate "\n"
    (tabulate tileIndices fun b => (proposal b).tileRaw precision (jetCache b) (E b)))
