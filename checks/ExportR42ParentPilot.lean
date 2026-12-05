import ABG4.FixedR42ParentPilotProposals
import ABG4.FixedR42EntropyCells

open ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42Center ABG4.FixedR42RowCache
  ABG4.FixedR42Parent ABG4.FixedR42ParentPilot ABG4.FixedR42EntropyCells ABG4.ModalPartialJet
  ABG4.RowReplay ABG4.FixedExprCertificate ABG4.FixedR42EntropyStage

def render (x : Fixed precision) : String := s!"⟨{x.lo},{x.hi}⟩"
def renderIndex (a : Index) : String := s!"⟨{a.u},{a.v},{a.z}⟩"

def main : IO Unit := do
  IO.println "module\n\npublic import ABG4.FixedR42ParentPilotProposals\npublic import ABG4.FixedR42EntropyStage\n\n@[expose] public section"
  IO.println "namespace ABG4.FixedR42ParentPilot\nopen ABG4.FixedR42Parent ABG4.FixedR42RowCache ABG4.FixedR42EntropyStage\n  ABG4.DyadicInterval ABG4.FixedR42Inputs\n"
  let keys := (raw0_0.map Prod.fst)
  for d in proposals do
    let EC := shellList.map (fun m => decay d.z m)
    let EL := shellList.map (fun m => decay d.lo m)
    let c : Candidate := ⟨d,EC,EL,[]⟩
    let jetKeys := ((keys.flatMap geometryKeys) ++ rootKeys).eraseDups
    let J := jetKeys.map (fun a => (a,parentFallback c a))
    let c := { c with jet := J }
    let name := s!"{d.i}_{d.j}"
    let pair := fun (x : Index × Fixed precision) => s!"({renderIndex x.1},{render x.2})"
    let raw := keys.map (fun a => (a,parentRaw c a))
    if !(decide (ParentGeometry c)) then
      throw (IO.userError s!"parent geometry fails on {name}")
    let some (u,v) := fourthFixed precision (parentRaw c) |
      throw (IO.userError s!"parent fourth interval fails on {name}")
    IO.println s!"def c{name} : Candidate :=\n  ⟨⟨{d.i},{d.j},{d.z},{d.lo},{d.hi},0,0⟩,"
    IO.println s!"   [{String.intercalate "," (EC.map render)}],"
    IO.println s!"   [{String.intercalate "," (EL.map render)}],"
    IO.println s!"   [{String.intercalate ",\n    " (J.map pair)}]⟩"
    IO.println s!"\ndef raw{name} : RawTable := [\n  {String.intercalate ",\n  " (raw.map pair)}]"
    IO.println s!"\ndef fourth{name} : Fixed precision × Fixed precision := ({render u},{render v})\n"
  IO.println "end ABG4.FixedR42ParentPilot"
