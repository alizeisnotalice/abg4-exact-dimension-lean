module

public import ABG4.ImplicitJetInterval

@[expose] public section

namespace ABG4.ExprAxisDerivative

open Filter
open scoped ContDiff Topology
open ABG4.ImplicitJetInterval ABG4.ModalPartialJet ABG4.Periodic ABG4.RealInterval

/-- An expression can be differentiated at these input values. The logarithm
uses a positive input, so its argument can also be inverted. -/
def Guarded (J : Index → ℝ) : Expr → Prop
  | .arg _ | .rat _ => True
  | .add A B | .mul A B => Guarded J A ∧ Guarded J B
  | .neg A | .sq A => Guarded J A
  | .inv A => Guarded J A ∧ A.eval J ≠ 0
  | .log A => Guarded J A ∧ 0 < A.eval J

@[simp] theorem guarded_add {J : Index → ℝ} {A B : Expr} :
    Guarded J (A + B) ↔ Guarded J A ∧ Guarded J B := Iff.rfl

@[simp] theorem guarded_mul {J : Index → ℝ} {A B : Expr} :
    Guarded J (A * B) ↔ Guarded J A ∧ Guarded J B := Iff.rfl

@[simp] theorem guarded_sub {J : Index → ℝ} {A B : Expr} :
    Guarded J (A - B) ↔ Guarded J A ∧ Guarded J B := Iff.rfl

@[simp] theorem guarded_neg {J : Index → ℝ} {A : Expr} :
    Guarded J (-A) ↔ Guarded J A := Iff.rfl

@[simp] theorem guarded_div {J : Index → ℝ} {A B : Expr} :
    Guarded J (A / B) ↔ Guarded J A ∧ Guarded J B ∧ B.eval J ≠ 0 := Iff.rfl

@[simp] theorem guarded_nat {J : Index → ℝ} {n : ℕ} :
    Guarded J (OfNat.ofNat n) := trivial

def heightSlope (e : Axis) : Expr := -Expr.arg (e.step zero) / Expr.arg eZ

theorem heightSlope_eval (e : Axis) (J : Index → ℝ) :
    (heightSlope e).eval J = heightFirst e J := rfl

theorem heightSlope_guarded (e : Axis) (J : Index → ℝ) (h : J eZ ≠ 0) :
    Guarded J (heightSlope e) :=
  ⟨trivial, trivial, h⟩

/-- Differentiate a raw-jet expression along the chosen coordinate of the
implicit zero graph. A raw argument is differentiated through the height. -/
def axisDerivative (e : Axis) : Expr → Expr
  | .arg i => Expr.arg (e.step i) + Expr.arg i.upZ * heightSlope e
  | .rat _ => 0
  | .add A B => axisDerivative e A + axisDerivative e B
  | .mul A B => axisDerivative e A * B + A * axisDerivative e B
  | .neg A => -axisDerivative e A
  | .sq A => 2 * A * axisDerivative e A
  | .inv A => -axisDerivative e A / A.sq
  | .log A => axisDerivative e A / A

theorem axisDerivative_guarded (e : Axis) {J : Index → ℝ} (hZ : J eZ ≠ 0)
    (A : Expr) (hA : Guarded J A) : Guarded J (axisDerivative e A) := by
  induction A with
  | arg i => exact ⟨trivial, trivial, heightSlope_guarded e J hZ⟩
  | rat c => trivial
  | add A B ihA ihB => exact ⟨ihA hA.1, ihB hA.2⟩
  | mul A B ihA ihB => exact ⟨⟨ihA hA.1, hA.2⟩, hA.1, ihB hA.2⟩
  | neg A ih => exact ih hA
  | sq A ih => exact ⟨⟨trivial, hA⟩, ih hA⟩
  | inv A ih => exact ⟨ih hA.1, hA.1, pow_ne_zero _ hA.2⟩
  | log A ih => exact ⟨ih hA.1, hA.1, hA.2.ne'⟩

/-- The structural chain rule for a family of raw-jet arguments. -/
theorem axisDerivative_hasDerivAt (e : Axis) {J : ℝ → Index → ℝ} {t : ℝ}
    (hJ : ∀ i, HasDerivAt (fun s => J s i)
      ((axisDerivative e (.arg i)).eval (J t)) t)
    (A : Expr) (hA : Guarded (J t) A) :
    HasDerivAt (fun s => A.eval (J s)) ((axisDerivative e A).eval (J t)) t := by
  induction A with
  | arg i => exact hJ i
  | rat c =>
    rw [axisDerivative, Expr.eval_ofNat, Nat.cast_zero]
    exact hasDerivAt_const t (c : ℝ)
  | add A B ihA ihB => exact (ihA hA.1).add (ihB hA.2)
  | mul A B ihA ihB => exact (ihA hA.1).mul (ihB hA.2)
  | neg A ih => exact (ih hA).neg
  | sq A ih =>
    rw [axisDerivative, Expr.eval_mul, Expr.eval_mul, Expr.eval_ofNat]
    have hSq : ((fun s => A.eval (J s)) ^ 2) = (fun s => A.sq.eval (J s)) := by
      funext s
      simp only [Pi.pow_apply, Expr.eval]
    simpa only [hSq, show (2 : ℕ) - 1 = 1 by decide, pow_one, Nat.cast_ofNat] using
      (ih hA).pow 2
  | inv A ih => exact (ih hA.1).inv hA.2
  | log A ih => exact (ih hA.1).log hA.2.ne'

def GuardedValues (J : Index → ℝ) (V : ExprValues) : Prop :=
  Guarded J V.val ∧ Guarded J V.d₁ ∧ Guarded J V.d₂

theorem alongExpr_guarded (e : Axis) (a : Index) (J : Index → ℝ) (hZ : J eZ ≠ 0) :
    GuardedValues J (alongExpr e a) := by
  simp [GuardedValues, alongExpr, Guarded, Expr.eval, hZ]

theorem powerExpr_guarded (J : Index → ℝ) (P U V : ExprValues)
    (hP : GuardedValues J P) (hU : GuardedValues J U) (hV : GuardedValues J V) :
    GuardedValues J (powerExpr P U V) := by
  rcases hP with ⟨hP, hP₁, hP₂⟩
  rcases hU with ⟨hU, hU₁, hU₂⟩
  rcases hV with ⟨hV, hV₁, hV₂⟩
  simp [GuardedValues, powerExpr, Guarded, *]

theorem entropyExpr_guarded (J : Index → ℝ) (P W : ExprValues)
    (hP : GuardedValues J P) (hW : GuardedValues J W)
    (hP₀ : (P.val.eval J) ≠ 0) (hW₀ : 0 < W.val.eval J) :
    Guarded J (entropyExpr P W) := by
  rcases hP with ⟨hP, hP₁, hP₂⟩
  rcases hW with ⟨hW, hW₁, hW₂⟩
  simp [entropyExpr, Guarded, Expr.eval, hW₀.ne', *]

theorem hessianExpr_guarded (e : Axis) (J : Index → ℝ) (hZ : 0 < J eZ) :
    Guarded J (hessianExpr e) := by
  let P := alongExpr e eZ
  let U := alongExpr e eU
  let V := alongExpr e eV
  let W := powerExpr P U V
  have hP := alongExpr_guarded e eZ J hZ.ne'
  have hU := alongExpr_guarded e eU J hZ.ne'
  have hV := alongExpr_guarded e eV J hZ.ne'
  have hW := powerExpr_guarded J P U V hP hU hV
  have hP₀ : P.val.eval J ≠ 0 := hZ.ne'
  have hW₀ : 0 < W.val.eval J := by
    change 0 < ((powerExpr P U V).eval J).val
    rw [powerExpr_eval]
    change 0 < (J eZ)^2 + (J eU - J eV/2)^2 + (3/4)*(J eV)^2
    positivity
  exact entropyExpr_guarded J P W hP hW hP₀ hW₀

def thirdExpr (e : Axis) : Expr := axisDerivative e (hessianExpr e)

def fourthExpr (e : Axis) : Expr := axisDerivative e (thirdExpr e)

/-- Raw partials restricted to one coordinate line on the zero graph. -/
noncomputable def zeroJet (T : Phase → ℝ) (e : Axis) (q : Phase) (s : ℝ) (a : Index) : ℝ :=
  raw a (e.line q s) (T (e.line q s))

theorem zeroJet_hasDerivAt {T : Phase → ℝ} (hT : ContDiff ℝ 2 T)
    (hzero : ∀ q, G q (T q) = 0) (e : Axis) (q : Phase) (t : ℝ)
    (hp : vertical (e.line q t) (T (e.line q t)) ≠ 0) (a : Index) :
    HasDerivAt (fun s => zeroJet T e q s a)
      ((axisDerivative e (.arg a)).eval (zeroJet T e q t)) t := by
  have h := ((hT.comp (e.line_smooth q)).differentiable (by norm_num) t).hasDerivAt
  rw [(implicit_derivatives hT hzero e q t hp).1] at h
  rw [axisDerivative, Expr.eval_add, Expr.eval_mul, heightSlope_eval]
  exact along_first e q a h

/-- The actual fourth phase derivative along a smooth zero graph. Local
positivity ensures the Hessian identity and its differentiated form hold
throughout a neighborhood of the evaluation point. -/
theorem H_line_fourth {T : Phase → ℝ} (hT : ContDiff ℝ 2 T)
    (hzero : ∀ q, G q (T q) = 0) (e : Axis) (q : Phase) (t : ℝ)
    (hp : 0 < vertical (e.line q t) (T (e.line q t))) :
    iteratedDeriv 4 (fun s => H T (e.line q s)) t = (fourthExpr e).eval (zeroJet T e q t) := by
  let J := zeroJet T e q
  have hZ (s : ℝ) : J s eZ = vertical (e.line q s) (T (e.line q s)) :=
    (raw_first_coordinates _ _).1
  have hp' : 0 < J t eZ := (hZ t).symm ▸ hp
  have hpos : ∀ᶠ s in 𝓝 t, 0 < J s eZ :=
    (zeroJet_hasDerivAt hT hzero e q t hp.ne' eZ).continuousAt.eventually
      (lt_mem_nhds hp')
  have h₂ (s : ℝ) (hs : 0 < J s eZ) :
      iteratedDeriv 2 (fun v => H T (e.line q v)) s = (hessianExpr e).eval (J s) := by
    rw [H_line_second hT hzero e q s (hZ s ▸ hs), hessianExpr_eval]
    rfl
  have h₃ (s : ℝ) (hs : 0 < J s eZ)
      (hnear : ∀ᶠ v in 𝓝 s, 0 < J v eZ) :
      iteratedDeriv 3 (fun v => H T (e.line q v)) s = (thirdExpr e).eval (J s) := by
    have hd := axisDerivative_hasDerivAt e
      (zeroJet_hasDerivAt hT hzero e q s (hZ s ▸ hs).ne') _ (hessianExpr_guarded e (J s) hs)
    have heq : (fun v => (hessianExpr e).eval (J v)) =ᶠ[𝓝 s]
        iteratedDeriv 2 (fun v => H T (e.line q v)) := by
      filter_upwards [hnear] with v hv using (h₂ v hv).symm
    rw [iteratedDeriv_succ]
    exact (hd.congr_of_eventuallyEq heq.symm).deriv
  have hnear₃ : iteratedDeriv 3 (fun v => H T (e.line q v)) =ᶠ[𝓝 t]
        (fun v => (thirdExpr e).eval (J v)) := by
    filter_upwards [hpos, eventually_eventually_nhds.mpr hpos] with s hs hnear using h₃ s hs hnear
  have hguard₃ : Guarded (J t) (thirdExpr e) :=
    axisDerivative_guarded e hp'.ne' _ (hessianExpr_guarded e (J t) hp')
  have hd := axisDerivative_hasDerivAt e
    (zeroJet_hasDerivAt hT hzero e q t hp.ne') _ hguard₃
  rw [iteratedDeriv_succ]
  exact (hd.congr_of_eventuallyEq hnear₃).deriv

/-- A successful fourth-expression replay encloses the actual fourth
phase derivative at the chosen point of the implicit zero graph. -/
theorem H_line_fourth_box {T : Phase → ℝ} (hT : ContDiff ℝ 2 T)
    (hzero : ∀ q, G q (T q) = 0) (e : Axis) (q : Phase) (t : ℝ)
    (hp : 0 < vertical (e.line q t) (T (e.line q t)))
    (p : ℕ) (l u : ℤ) (R : Index → Box)
    (hR : ∀ a ∈ (fourthExpr e).inputs, (R a).Has (zeroJet T e q t a))
    {B : Box} (hB : (fourthExpr e).evalBox p l u R = some B) :
    B.Has (iteratedDeriv 4 (fun s => H T (e.line q s)) t) := by
  rw [H_line_fourth hT hzero e q t hp]
  exact (fourthExpr e).evalBox_sound p l u R _ hR hB

end ABG4.ExprAxisDerivative
