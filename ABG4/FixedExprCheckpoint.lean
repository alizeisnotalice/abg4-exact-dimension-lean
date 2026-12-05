module

public import ABG4.FixedExprCertificate

@[expose] public section
namespace ABG4.FixedExprCertificate

open ABG4.DyadicInterval ABG4.FixedExprLog ABG4.ModalPartialJet

/-- Optional cutpoints only replace a fresh value after its equality is checked.
The ordinary table owns every dependency, including the absent cutpoints. -/
def checkpoint {p : ℕ} (L : Fixed p) (R : Index → Fixed p)
    (W : ℕ → Option (Fixed p)) (T : Table (Fixed p)) (op : Instr) : Option (Fixed p) :=
  (enclose L R T op).bind fun v =>
    match W T.size with
    | none => some v
    | some w => if v = w then some w else none

theorem checkpoint_eq {p : ℕ} {L : Fixed p} {R : Index → Fixed p}
    {W : ℕ → Option (Fixed p)} {T : Table (Fixed p)} {op : Instr} {r : Fixed p}
    (h : checkpoint L R W T op = some r) : enclose L R T op = some r := by
  obtain ⟨v,hv,hr⟩ := Option.bind_eq_some_iff.mp h
  cases hW : W T.size with
  | none =>
    rw [hW] at hr
    exact hv.trans hr
  | some w =>
    rw [hW] at hr
    change (if v = w then some w else none) = some r at hr
    by_cases he : v = w
    · rw [if_pos he] at hr
      exact (hv.trans (congrArg some he)).trans hr
    · rw [if_neg he] at hr
      contradiction

theorem run_checkpoint {p : ℕ} {L : Fixed p} {R : Index → Fixed p}
    {W : ℕ → Option (Fixed p)} (C : List Instr) {A B : Table (Fixed p)}
    (h : run (checkpoint L R W) C A = some B) :
    run (enclose L R) C A = some B := by
  induction C generalizing A with
  | nil => exact h
  | cons op rest ih =>
    rw [run] at h ⊢
    obtain ⟨v,hv,hb⟩ := Option.bind_eq_some_iff.mp h
    rw [checkpoint_eq hv]
    exact ih hb

def Program.evalWithCheckpoints {p : ℕ} (P : Program) (R : Index → Fixed p)
    (W : ℕ → Option (Fixed p)) : Option (Fixed p × Fixed p) :=
  (run (checkpoint (logOfTwo p) R W) P.code Table.empty).bind P.outputs

theorem Program.evalWithCheckpoints_sound {p : ℕ} {P : Program} {R : Index → Fixed p}
    {W : ℕ → Option (Fixed p)} {B : Fixed p × Fixed p}
    (h : P.evalWithCheckpoints R W = some B) : P.eval R = some B := by
  obtain ⟨s,hs,hb⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨s,run_checkpoint P.code hs,hb⟩

end ABG4.FixedExprCertificate
