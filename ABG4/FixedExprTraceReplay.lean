module

public import ABG4.FixedExprCertificate

@[expose] public section
namespace ABG4.FixedExprCertificate

open ABG4.DyadicInterval ABG4.FixedExprLog ABG4.ModalPartialJet

/-- Expose only previously verified entries of a proposed instruction trace. -/
def tracePrefix {α : Type} (W : ℕ → Option α) (n i : ℕ) : Option α :=
  if i < n then W i else none

/-- Arithmetic at an instruction is checked directly on the literal operand
intervals. The claimed output is independently compared with the result. -/
def checkTraceStep {p : ℕ} (L : Fixed p) (R : Index → Fixed p)
    (W : ℕ → Option (Fixed p)) (n : ℕ) (op : Instr) : Bool :=
  match W n, encloseWith L R (tracePrefix W n) op with
  | some w, some v => decide (v = w)
  | _, _ => false

/-- The instruction list is shared by every cell and each cell supplies only its
trace values. No intermediate prefix table is constructed during the check. -/
def checkTrace {p : ℕ} (L : Fixed p) (R : Index → Fixed p)
    (W : ℕ → Option (Fixed p)) : List Instr → ℕ → Bool
  | [], _ => true
  | op :: ops, n => checkTraceStep L R W n op && checkTrace L R W ops (n + 1)

private theorem checkTraceStep_correct {p : ℕ} {L : Fixed p} {R : Index → Fixed p}
    {W : ℕ → Option (Fixed p)} {n : ℕ} {op : Instr}
    (h : checkTraceStep L R W n op = true) :
    ∃ w, W n = some w ∧ encloseWith L R (tracePrefix W n) op = some w := by
  unfold checkTraceStep at h
  split at h <;> rename_i hW hE <;> simp_all only [decide_eq_true_eq, Bool.false_eq_true]
  exact ⟨_, rfl, rfl⟩

private theorem run_trace {p : ℕ} {L : Fixed p} {R : Index → Fixed p}
    {W : ℕ → Option (Fixed p)} {T : Table (Fixed p)} {ops : List Instr}
    (hT : T.get? = tracePrefix W T.size) (h : checkTrace L R W ops T.size = true) :
    ∃ A, run (enclose L R) ops T = some A ∧ A.size = T.size + ops.length ∧
      A.get? = tracePrefix W A.size := by
  induction ops generalizing T with
  | nil => exact ⟨T, rfl, by simp, hT⟩
  | cons op ops ih =>
    obtain ⟨hOp, hRest⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨w,hW,hE⟩ := checkTraceStep_correct hOp
    have hstep : enclose L R T op = some w := by simpa only [enclose, hT] using hE
    have hpush : (T.push w).get? = tracePrefix W (T.push w).size := by
      funext i
      rw [Table.get?_push_eq]
      simp only [Table.push, tracePrefix, hT]
      by_cases hi : i = T.size
      · subst i
        simp [hW]
      · rw [ite_eq_right hi]
        have hh : i < T.size + 1 ↔ i < T.size := by omega
        simp only [hh]
    obtain ⟨A,hRun,hSize,hA⟩ := ih hpush hRest
    refine ⟨A, ?_, ?_, hA⟩
    · rw [run, hstep]
      exact hRun
    · simp only [Table.push, List.length_cons] at hSize ⊢
      omega

/-- Verify the trace and read both output intervals on the fixed dyadic mesh. -/
def Program.evalTrace {p : ℕ} (P : Program) (R : Index → Fixed p)
    (W : ℕ → Option (Fixed p)) : Option (Fixed p × Fixed p) :=
  if checkTrace (logOfTwo p) R W P.code 0 then
    P.outputsWith (tracePrefix W P.code.length)
  else none

theorem Program.evalTrace_sound {p : ℕ} {P : Program} {R : Index → Fixed p}
    {W : ℕ → Option (Fixed p)} {B : Fixed p × Fixed p}
    (h : P.evalTrace R W = some B) : P.eval R = some B := by
  unfold Program.evalTrace at h
  split at h
  · rename_i hCheck
    have hEmpty : (Table.empty : Table (Fixed p)).get? = tracePrefix W 0 := by
      funext i
      simp [Table.empty, Table.get?, Trie.get, tracePrefix]
    obtain ⟨A,hRun,hSize,hA⟩ := run_trace hEmpty hCheck
    unfold Program.eval
    rw [hRun]
    change P.outputs A = some B
    rw [Program.outputs, hA, hSize]
    simpa only [Table.empty, zero_add] using h
  · contradiction

#print axioms Program.evalTrace_sound

end ABG4.FixedExprCertificate
