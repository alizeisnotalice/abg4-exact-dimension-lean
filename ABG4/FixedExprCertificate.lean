module

public import ABG4.ExprAxisDerivative
public import ABG4.FixedExprLog
public import ABG4.FixedExprTrie

@[expose] public section

namespace ABG4.FixedExprCertificate

open scoped ContDiff
open ABG4.DyadicInterval ABG4.RealInterval ABG4.FixedExprLog
  ABG4.ImplicitJetInterval ABG4.ExprAxisDerivative ABG4.ModalPartialJet ABG4.Periodic

inductive Instr where
  | arg (index : Index)
  | rat (num : ℤ) (den : ℕ)
  | add (a b : ℕ)
  | mul (a b : ℕ)
  | neg (a : ℕ)
  | sq (a : ℕ)
  | inv (a : ℕ)
  | log (a : ℕ)

structure Program where
  code : List Instr
  u : ℕ
  v : ℕ

/-- Operands address the already processed prefix. The compiler check and
the interval run both use the same operand lookup and instruction order. -/
def Instr.visit {α : Type} (read : ℕ → Option α)
    (arg : Index → Option α) (rat : ℤ → ℕ → Option α)
    (add mul : α → α → Option α) (neg sq inv log : α → Option α) : Instr → Option α
  | .arg a => arg a
  | .rat n d => rat n d
  | .add a b => (read a).bind fun x => (read b).bind fun y => add x y
  | .mul a b => (read a).bind fun x => (read b).bind fun y => mul x y
  | .neg a => (read a).bind neg
  | .sq a => (read a).bind sq
  | .inv a => (read a).bind inv
  | .log a => (read a).bind log

def decodeRat (n : ℤ) (d : ℕ) : ℚ :=
  if d = 1 then (n : ℚ) else (n : ℚ)/d

theorem decodeRat_eq (n : ℤ) (d : ℕ) : decodeRat n d = (n : ℚ)/d := by
  unfold decodeRat
  split <;> simp_all

def expand (T : Table Expr) : Instr → Option Expr :=
  Instr.visit T.get? (some ∘ Expr.arg) (fun n d => some (.rat (decodeRat n d)))
    (fun a b => some (.add a b)) (fun a b => some (.mul a b))
    (some ∘ Expr.neg) (some ∘ Expr.sq) (some ∘ Expr.inv) (some ∘ Expr.log)

def square {p : ℕ} (I : Fixed p) : Fixed p :=
  let a := I.lo ^ 2
  let b := I.hi ^ 2
  let lo := if I.lo ≤ 0 ∧ 0 ≤ I.hi then 0 else min a b
  ⟨lo / denom p, ceilQuot (max a b) (denom p)⟩

theorem square_sound {p : ℕ} {I : Fixed p} {x : ℝ} (hx : I.Has x) :
    (square I).Has (x ^ 2) := by
  let low := if I.lo ≤ 0 ∧ 0 ≤ I.hi then 0 else min (I.lo ^ 2) (I.hi ^ 2)
  let high := max (I.lo ^ 2) (I.hi ^ 2)
  have hw := Box.sq_sound (I := I.raw) (x := x * (denom p : ℝ)) (by
    simpa only [Fixed.Has, Fixed.raw, Box.Has, Rat.cast_intCast] using hx)
  have hs : (low : ℝ) ≤ (x * (denom p : ℝ)) ^ 2 ∧
      (x * (denom p : ℝ)) ^ 2 ≤ (high : ℝ) := by
    simpa [low, high, Fixed.raw, Box.sq, Box.Has, apply_ite] using hw
  have hlo : ((low / denom p : ℤ) : ℝ)*(denom p : ℝ) ≤ (low : ℝ) := by
    exact_mod_cast Int.ediv_mul_le low (denom_pos p).ne'
  have hhi : (high : ℝ) ≤ (ceilQuot high (denom p) : ℝ)*(denom p : ℝ) := by
    exact_mod_cast le_ceilQuot_mul high (denom_pos p)
  rw [show (x * (denom p : ℝ)) ^ 2 = (x ^ 2 * (denom p : ℝ)) * (denom p : ℝ) by ring]
    at hs
  exact ⟨(mul_le_mul_iff_of_pos_right (denom_real_pos p)).mp (hlo.trans hs.1),
    (mul_le_mul_iff_of_pos_right (denom_real_pos p)).mp (hs.2.trans hhi)⟩

def reciprocal {p : ℕ} (I : Fixed p) : Option (Fixed p) :=
  if 0 < I.lo then some I.invPos
  else if I.hi < 0 then some I.neg.invPos.neg
  else none

theorem reciprocal_sound {p : ℕ} {I B : Fixed p} {x : ℝ} (hx : I.Has x)
    (h : reciprocal I = some B) : B.Has x⁻¹ := by
  unfold reciprocal at h
  split at h
  · rename_i hpos
    cases h
    exact Fixed.invPos_sound hx hpos
  · split at h
    · rename_i hneg
      cases h
      simpa only [inv_neg, neg_neg] using
        Fixed.neg_sound (Fixed.invPos_sound (Fixed.neg_sound hx) (by
          change 0 < -I.hi
          omega))
    · contradiction

def encloseWith {p : ℕ} (lnTwo : Fixed p) (R : Index → Fixed p)
    (read : ℕ → Option (Fixed p)) : Instr → Option (Fixed p) :=
  Instr.visit read (some ∘ R) (fun n d => if 0 < d then some (ratio p n d) else none)
    (fun a b => some (a.add b)) (fun a b => some (a.mul b))
    (some ∘ Fixed.neg) (some ∘ square) reciprocal (logFixed lnTwo)

def enclose {p : ℕ} (lnTwo : Fixed p) (R : Index → Fixed p)
    (T : Table (Fixed p)) : Instr → Option (Fixed p) :=
  encloseWith lnTwo R T.get?

def run {α : Type} (step : Table α → Instr → Option α) :
    List Instr → Table α → Option (Table α)
  | [], T => some T
  | i::is, T => (step T i).bind fun x => run step is (T.push x)

def Program.outputsWith {α : Type} (P : Program) (read : ℕ → Option α) : Option (α × α) :=
  (read P.u).bind fun u => (read P.v).map fun v => (u,v)

def Program.outputs {α : Type} (P : Program) (T : Table α) : Option (α × α) :=
  P.outputsWith T.get?

def Program.exprs (P : Program) : Option (Expr × Expr) :=
  (run expand P.code Table.empty).bind P.outputs

def Program.eval {p : ℕ} (P : Program) (R : Index → Fixed p) :
    Option (Fixed p × Fixed p) :=
  (run (enclose (logOfTwo p) R) P.code Table.empty).bind P.outputs

private structure Agreement {p : ℕ} (J : Index → ℝ) (A : Table Expr)
    (B : Table (Fixed p)) : Prop where
  size : A.size = B.size
  sound : ∀ (i : ℕ) (a : Expr) (b : Fixed p), A.get? i = some a → B.get? i = some b → b.Has (a.eval J)

private theorem Agreement.push {p : ℕ} {J : Index → ℝ} {A : Table Expr}
    {B : Table (Fixed p)} (h : Agreement J A B) {a : Expr} {b : Fixed p}
    (hab : b.Has (a.eval J)) :
    Agreement J (A.push a) (B.push b) := by
  refine ⟨by simp [Table.push, h.size], ?_⟩
  intro i e f he hf
  rw [Table.get?_push] at he hf
  by_cases hi : i.bits = A.size.bits
  · have hj : i.bits = B.size.bits := hi.trans (congrArg Nat.bits h.size)
    rw [ite_eq_left hi] at he
    rw [ite_eq_left hj] at hf
    cases he
    cases hf
    exact hab
  · have hj : i.bits ≠ B.size.bits := fun heq => hi (heq.trans (congrArg Nat.bits h.size.symm))
    rw [ite_eq_right hi] at he
    rw [ite_eq_right hj] at hf
    exact h.sound i e f he hf

private theorem enclose_sound {p : ℕ} {J : Index → ℝ} {R : Index → Fixed p}
    {lnTwo : Fixed p} (hln : lnTwo.Has (Real.log 2))
    (hR : ∀ a, (R a).Has (J a)) {A : Table Expr} {B : Table (Fixed p)}
    (h : Agreement J A B) (i : Instr) {a : Expr} {b : Fixed p}
    (ha : expand A i = some a) (hb : enclose lnTwo R B i = some b) :
    b.Has (a.eval J) := by
  cases i with
  | arg k =>
    simp only [expand, enclose, encloseWith, Instr.visit, Function.comp_apply, Option.some.injEq] at ha hb
    subst a b
    exact hR k
  | rat n d =>
    simp only [expand, Instr.visit, Option.some.injEq] at ha
    subst a
    simp only [enclose, encloseWith, Instr.visit] at hb
    split at hb
    · rename_i hd
      cases hb
      simpa only [Expr.eval, decodeRat_eq, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Int.cast_natCast] using
        ratio_sound p n (d := (d : ℤ)) (by exact_mod_cast hd)
    · contradiction
  | add i j =>
    simp only [expand, enclose, encloseWith, Instr.visit, Option.bind_eq_some_iff, Option.some.injEq] at ha hb
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := ha
    obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := hb
    exact Fixed.add_sound (h.sound i _ _ ha₁ hb₁) (h.sound j _ _ ha₂ hb₂)
  | mul i j =>
    simp only [expand, enclose, encloseWith, Instr.visit, Option.bind_eq_some_iff, Option.some.injEq] at ha hb
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := ha
    obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := hb
    exact Fixed.mul_sound (h.sound i _ _ ha₁ hb₁) (h.sound j _ _ ha₂ hb₂)
  | neg i =>
    simp only [expand, enclose, encloseWith, Instr.visit, Function.comp_apply, Option.bind_eq_some_iff,
      Option.some.injEq] at ha hb
    obtain ⟨a₁, ha₁, rfl⟩ := ha
    obtain ⟨b₁, hb₁, rfl⟩ := hb
    exact Fixed.neg_sound (h.sound i _ _ ha₁ hb₁)
  | sq i =>
    simp only [expand, enclose, encloseWith, Instr.visit, Function.comp_apply, Option.bind_eq_some_iff,
      Option.some.injEq] at ha hb
    obtain ⟨a₁, ha₁, rfl⟩ := ha
    obtain ⟨b₁, hb₁, rfl⟩ := hb
    exact square_sound (h.sound i _ _ ha₁ hb₁)
  | inv i =>
    simp only [expand, enclose, encloseWith, Instr.visit, Function.comp_apply, Option.bind_eq_some_iff,
      Option.some.injEq] at ha hb
    obtain ⟨a₁, ha₁, rfl⟩ := ha
    obtain ⟨b₁, hb₁, hb⟩ := hb
    exact reciprocal_sound (h.sound i _ _ ha₁ hb₁) hb
  | log i =>
    simp only [expand, enclose, encloseWith, Instr.visit, Function.comp_apply, Option.bind_eq_some_iff,
      Option.some.injEq] at ha hb
    obtain ⟨a₁, ha₁, rfl⟩ := ha
    obtain ⟨b₁, hb₁, hb⟩ := hb
    exact logFixed_sound hln (h.sound i _ _ ha₁ hb₁) hb

private theorem run_sound {p : ℕ} {J : Index → ℝ} {R : Index → Fixed p}
    {lnTwo : Fixed p} (hln : lnTwo.Has (Real.log 2)) (hR : ∀ a, (R a).Has (J a))
    (code : List Instr) {A A' : Table Expr} {B B' : Table (Fixed p)}
    (h : Agreement J A B) (ha : run expand code A = some A')
    (hb : run (enclose lnTwo R) code B = some B') : Agreement J A' B' := by
  induction code generalizing A B with
  | nil =>
    simp only [run, Option.some.injEq] at ha hb
    subst A B
    exact h
  | cons i rest ih =>
    simp only [run, Option.bind_eq_some_iff] at ha hb
    obtain ⟨a,h₁,ha⟩ := ha
    obtain ⟨b,h₂,hb⟩ := hb
    exact ih (h.push (enclose_sound hln hR h i h₁ h₂)) ha hb

/-- Program validation is independent of all boxes. A successful interval
run encloses the real evaluations of both expanded roots. -/
theorem Program.eval_sound {p : ℕ} {J : Index → ℝ} {R : Index → Fixed p}
    (hR : ∀ a, (R a).Has (J a)) {P : Program} {E : Expr × Expr}
    (he : P.exprs = some E) {W : Fixed p × Fixed p} (hw : P.eval R = some W) :
    W.1.Has (E.1.eval J) ∧ W.2.Has (E.2.eval J) := by
  obtain ⟨A, ha, h₁⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨B, hb, h₂⟩ := Option.bind_eq_some_iff.mp hw
  have h : Agreement J (Table.empty : Table Expr) (Table.empty : Table (Fixed p)) := by
    refine ⟨rfl, ?_⟩
    intro i a b ha _
    simp [Table.get?, Table.empty, Trie.get] at ha
  have hAB := run_sound (logOfTwo_sound p) hR P.code h ha hb
  obtain ⟨eu, heu, h₁⟩ := Option.bind_eq_some_iff.mp h₁
  obtain ⟨ev, hev, h₁⟩ := Option.map_eq_some_iff.mp h₁
  obtain ⟨wu, hwu, h₂⟩ := Option.bind_eq_some_iff.mp h₂
  obtain ⟨wv, hwv, h₂⟩ := Option.map_eq_some_iff.mp h₂
  subst E W
  exact ⟨hAB.sound P.u _ _ heu hwu, hAB.sound P.v _ _ hev hwv⟩

/-- An integer upper bound for the sum of the magnitudes of both outputs.
The result uses the same mesh as the per-cell intervals. -/
def Program.magnitude {p : ℕ} (P : Program) (R : Index → Fixed p) : Option ℤ :=
  (P.eval R).map fun W => absMax W.1 + absMax W.2

private theorem absMax_scaled {p : ℕ} {I : Fixed p} {x : ℝ} (h : I.Has x) :
    |x| *(denom p : ℝ) ≤ (absMax I : ℝ) := by
  have hx : I.raw.Has (x*(denom p : ℝ)) := by
    simpa only [Fixed.raw, Fixed.Has, Box.Has, Rat.cast_intCast] using h
  simpa only [Fixed.raw, absMax, Box.absMax, Rat.cast_max, Rat.cast_abs, Rat.cast_intCast,
    Int.cast_max, Int.cast_abs, abs_mul, abs_of_pos (denom_real_pos p)] using Box.absMax_sound hx

theorem Program.magnitude_sound {p : ℕ} {J : Index → ℝ} {R : Index → Fixed p}
    (hR : ∀ a, (R a).Has (J a)) {P : Program} {E : Expr × Expr}
    (he : P.exprs = some E) {m : ℤ} (hm : P.magnitude R = some m) :
    (|E.1.eval J| + |E.2.eval J|)*(denom p : ℝ) ≤ (m : ℝ) := by
  obtain ⟨W, hw, rfl⟩ := Option.map_eq_some_iff.mp hm
  have hh := P.eval_sound hR he hw
  simpa only [add_mul, Int.cast_add] using
    add_le_add (absMax_scaled hh.1) (absMax_scaled hh.2)

/-- Add local upper bounds as integers, without any further arithmetic rounding. -/
def Program.groupMagnitude {p : ℕ} {α : Type} (P : Program) (R : α → Index → Fixed p) :
    List α → Option ℤ
  | [] => some 0
  | a::as => (P.magnitude (R a)).bind fun x =>
    (P.groupMagnitude R as).map fun y => x+y

theorem Program.groupMagnitude_sound {p : ℕ} {α : Type} {J : α → Index → ℝ}
    {R : α → Index → Fixed p} (cells : List α) {P : Program} {E : Expr × Expr}
    (he : P.exprs = some E) (hR : ∀ c ∈ cells, ∀ a, (R c a).Has (J c a))
    {m : ℤ} (hm : P.groupMagnitude R cells = some m) :
    ((cells.map fun c => |E.1.eval (J c)| + |E.2.eval (J c)|).sum)*(denom p : ℝ) ≤ (m : ℝ) := by
  induction cells generalizing m with
  | nil => simp [Program.groupMagnitude] at hm; simp [← hm]
  | cons c rest ih =>
    rw [Program.groupMagnitude] at hm
    obtain ⟨u, hu, hm⟩ := Option.bind_eq_some_iff.mp hm
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hm
    have h₀ := P.magnitude_sound (hR c (by simp)) he hu
    have h₁ := ih (fun d hd => hR d (List.mem_cons_of_mem _ hd)) hv
    simpa only [List.map_cons, List.sum_cons, add_mul, Int.cast_add] using add_le_add h₀ h₁

end ABG4.FixedExprCertificate
