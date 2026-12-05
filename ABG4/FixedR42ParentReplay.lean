module

public import ABG4.FixedR42Parent
public import ABG4.FixedR42EntropyStage

@[expose] public section
namespace ABG4.FixedR42Parent

open ABG4.FixedR42RowCache ABG4.FixedR42EntropyStage ABG4.ModalPartialJet
  ABG4.FixedR42Inputs ABG4.DyadicInterval

def ParentRawGuard (c : Candidate) (T : RawTable) : Prop :=
  ∀ b ∈ T, parentRaw c b.1 = b.2

instance (c : Candidate) (T : RawTable) : Decidable (ParentRawGuard c T) := by
  unfold ParentRawGuard
  infer_instance

def parentCache (c : Candidate) (T : RawTable) (a : Index) : Fixed precision :=
  match T.find? (fun b => decide (b.1 = a)) with
  | some b => b.2
  | none => parentRaw c a

theorem parentCache_eq {c : Candidate} {T : RawTable} (h : ParentRawGuard c T) :
    parentCache c T = parentRaw c := by
  funext a
  unfold parentCache
  split
  · rename_i b hb
    have ha : b.1 = a := of_decide_eq_true (List.find?_some (p := fun r : Index × Fixed precision => decide (r.1 = a)) hb)
    rw [← ha]
    exact (h b (List.mem_of_find?_eq_some hb)).symm
  · rfl

end ABG4.FixedR42Parent
