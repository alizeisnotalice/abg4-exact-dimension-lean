module

public import ABG4.FixedR42EntropyBudget

@[expose] public section
namespace ABG4.FixedR42EntropyStage

open ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42RowCache ABG4.FixedR42Entropy
  ABG4.FixedR42EntropyBudget ABG4.FixedExprCertificate ABG4.ModalPartialJet

abbrev RawTable := List (Index × Fixed precision)

def RawGuard (c : Candidate) (T : RawTable) : Prop :=
  ∀ b ∈ T, slabRaw c b.1 = b.2

instance (c : Candidate) (T : RawTable) : Decidable (RawGuard c T) := by
  unfold RawGuard
  infer_instance

def cacheRaw (c : Candidate) (T : RawTable) (a : Index) : Fixed precision :=
  match T.find? (fun b => decide (b.1 = a)) with
  | some b => b.2
  | none => slabRaw c a

theorem cacheRaw_eq {c : Candidate} {T : RawTable} (h : RawGuard c T) :
    cacheRaw c T = slabRaw c := by
  funext a
  unfold cacheRaw
  split
  · rename_i b hb
    have ha : b.1 = a := of_decide_eq_true (List.find?_some (p := fun r : Index × Fixed precision => decide (r.1 = a)) hb)
    rw [← ha]
    exact (h b (List.mem_of_find?_eq_some hb)).symm
  · rfl

/-- The raw and nonlinear stages may be replayed separately on literal data.
No trace value is used until the corresponding equality has been verified. -/
theorem from_stages {c : Candidate} {B : CellBounds} {T : RawTable}
    (h : RawGuard c T) (hm : midpointDensity c = some B.midpoint)
    (hf : fourthFixed precision (cacheRaw c T) = some (B.u, B.v)) :
    EntropyGuard c B := ⟨hm, cacheRaw_eq h ▸ hf⟩

end ABG4.FixedR42EntropyStage
