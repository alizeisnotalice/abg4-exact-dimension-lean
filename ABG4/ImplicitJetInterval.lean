module

public import ABG4.ModalPartialJet
public import ABG4.PhaseTable

@[expose] public section

namespace ABG4.ImplicitJetInterval

open Filter Set
open scoped ContDiff Topology
open ABG4.Periodic
open ABG4.ModalPartialJet

/-- The value, first derivative and second derivative use ordinary real
derivatives, with just local differentiability needed for the calculus. -/
structure Jet (f : ℝ → ℝ) (t x u v : ℝ) : Prop where
  value : f t = x
  near : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f s
  first : HasDerivAt f u t
  second : HasDerivAt (deriv f) v t

theorem Jet.constant (t c : ℝ) : Jet (fun _ : ℝ => c) t c 0 0 := by
  exact ⟨rfl, .of_forall (fun _ => differentiableAt_const _),
    hasDerivAt_const t c, by simpa using hasDerivAt_const t (0:ℝ)⟩

theorem Jet.add {f g : ℝ → ℝ} {t x y a b c d : ℝ} (F : Jet f t x a b) (G : Jet g t y c d) :
    Jet (fun s => f s+g s) t (x+y) (a+c) (b+d) := by
  refine ⟨by rw [F.value,G.value], ?_, F.first.add G.first, ?_⟩
  · filter_upwards [F.near,G.near] with s fs gs using fs.add gs
  apply (F.second.add G.second).congr_of_eventuallyEq
  filter_upwards [F.near,G.near] with s fs gs using (fs.hasDerivAt.add gs.hasDerivAt).deriv

theorem Jet.scaled {f : ℝ → ℝ} {t x a b : ℝ} (F : Jet f t x a b) (k : ℝ) :
    Jet (fun s => k*f s) t (k*x) (k*a) (k*b) := by
  refine ⟨by rw [F.value], ?_, F.first.const_mul k, ?_⟩
  · filter_upwards [F.near] with s fs using fs.const_mul k
  apply (F.second.const_mul k).congr_of_eventuallyEq
  filter_upwards [F.near] with s fs using (fs.hasDerivAt.const_mul k).deriv

theorem Jet.mul {f g : ℝ → ℝ} {t x y a b c d : ℝ} (F : Jet f t x a b) (G : Jet g t y c d) :
    Jet (fun s => f s*g s) t (x*y) (a*y+x*c) (b*y+2*a*c+x*d) := by
  refine ⟨by rw [F.value,G.value], ?_, ?_, ?_⟩
  · filter_upwards [F.near,G.near] with s fs gs using fs.mul gs
  · change HasDerivAt (f*g) (a*y+x*c) t
    simpa only [F.value,G.value] using F.first.mul G.first
  have h := (F.second.mul G.first).add (F.first.mul G.second)
  apply HasDerivAt.congr_of_eventuallyEq (f := fun s => deriv f s*g s + f s*deriv g s)
  · convert h using 1
    rw [F.first.deriv, G.first.deriv, F.value, G.value]
    ring
  · filter_upwards [F.near,G.near] with s fs gs using deriv_fun_mul fs gs

theorem Jet.inv {f : ℝ → ℝ} {t x a b : ℝ} (F : Jet f t x a b) (hx : x ≠ 0) :
    Jet (fun s => (f s)⁻¹) t x⁻¹ (-a/x^2) (-b/x^2+2*a^2/x^3) := by
  have hn : f t ≠ 0 := F.value ▸ hx
  have nearNe := F.first.continuousAt.eventually_ne hn
  refine ⟨by rw [F.value], ?_, ?_, ?_⟩
  · filter_upwards [F.near,nearNe] with s fs hs using fs.inv hs
  · change HasDerivAt (f⁻¹) (-a/x^2) t
    simpa only [F.value] using F.first.inv hn
  apply HasDerivAt.congr_of_eventuallyEq (f := fun s => -(deriv f s)/(f s)^2)
  · convert F.second.neg.div (F.first.pow 2) (pow_ne_zero _ hn) using 1
    simp only [Pi.pow_apply, Pi.neg_apply, F.first.deriv, F.value]
    field_simp
    ring
  · filter_upwards [F.near,nearNe] with s fs hs using (fs.hasDerivAt.inv hs).deriv

theorem Jet.log {f : ℝ → ℝ} {t x a b : ℝ} (F : Jet f t x a b) (hx : x ≠ 0) :
    Jet (fun s => Real.log (f s)) t (Real.log x) (a/x) (b/x-a^2/x^2) := by
  have hn : f t ≠ 0 := F.value ▸ hx
  have nearNe := F.first.continuousAt.eventually_ne hn
  refine ⟨by rw [F.value], ?_, by simpa only [F.value] using F.first.log hn, ?_⟩
  · filter_upwards [F.near,nearNe] with s fs hs using fs.log hs
  apply HasDerivAt.congr_of_eventuallyEq (f := fun s => deriv f s/f s)
  · convert F.second.div F.first hn using 1
    simp only [F.first.deriv,F.value]
    field_simp
  · filter_upwards [F.near,nearNe] with s fs hs using (fs.hasDerivAt.log hs).deriv

theorem Jet.second_eq {f : ℝ → ℝ} {t x a b : ℝ} (F : Jet f t x a b) :
    iteratedDeriv 2 f t = b := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, F.second.deriv]

inductive Axis where
  | u
  | v
deriving DecidableEq, Repr

def Axis.step (e : Axis) (a : Index) : Index :=
  match e with
  | .u => a.upU
  | .v => a.upV

theorem Axis.step_upZ (e : Axis) (a : Index) : (e.step a).upZ = e.step a.upZ := by
  cases e <;> rfl

def Axis.line (e : Axis) (q : Phase) (t : ℝ) : Phase :=
  match e with
  | .u => (q.1+t,q.2)
  | .v => (q.1,q.2+t)

theorem Axis.line_zero (e : Axis) (q : Phase) : e.line q 0 = q := by
  cases e <;> simp [Axis.line]

theorem Axis.line_smooth (e : Axis) (q : Phase) {n : ℕ∞ω} :
    ContDiff ℝ n (e.line q) := by
  cases e <;> unfold Axis.line <;> fun_prop

/-- The mixed derivative data after moving in one phase variable and allowing
the height to vary with that variable. -/
noncomputable def along (e : Axis) (q : Phase) (h : ℝ → ℝ) (a : Index) (t : ℝ) : ℝ :=
  raw a (e.line q t) (h t)

theorem along_first (e : Axis) (q : Phase) (a : Index) {h : ℝ → ℝ} {t d : ℝ}
    (hh : HasDerivAt h d t) :
    HasDerivAt (along e q h a)
      (along e q h (e.step a) t + along e q h a.upZ t*d) t := by
  have A (b : ℝ) : HasDerivAt (fun s : ℝ => b+s) 1 t := by
    simpa using (hasDerivAt_id t).const_add b
  unfold along
  cases e
  · simpa [Axis.line, Axis.step] using
      raw_deriv a (A q.1) (hasDerivAt_const t q.2) hh
  · simpa [Axis.line, Axis.step] using
      raw_deriv a (hasDerivAt_const t q.1) (A q.2) hh

theorem along_second (e : Axis) (q : Phase) (a : Index) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (t : ℝ) :
    Jet (along e q h a) t (along e q h a t)
      (along e q h (e.step a) t + along e q h a.upZ t*deriv h t)
      (along e q h (e.step (e.step a)) t +
        2*along e q h (e.step a.upZ) t*deriv h t +
        along e q h a.upZ.upZ t*(deriv h t)^2 +
        along e q h a.upZ t*deriv (deriv h) t) := by
  have hd (s : ℝ) : HasDerivAt h (deriv h s) s :=
    (hh.differentiable (by norm_num) s).hasDerivAt
  have hdd : HasDerivAt (deriv h) (deriv (deriv h) t) t :=
    (hh.differentiable_deriv_two t).hasDerivAt
  refine ⟨rfl, .of_forall (fun s => (along_first e q a (hd s)).differentiableAt),
    along_first e q a (hd t), ?_⟩
  have hS := (along_first e q (e.step a) (hd t)).add
    ((along_first e q a.upZ (hd t)).mul hdd)
  apply HasDerivAt.congr_of_eventuallyEq
    (f := fun s => along e q h (e.step a) s + along e q h a.upZ s*deriv h s)
  · convert hS using 1
    rw [e.step_upZ a]
    ring
  · exact .of_forall fun s => (along_first e q a (hd s)).deriv

/-- The analytic implicit height slopes used by the interval evaluator. -/
noncomputable def heightFirst (e : Axis) (jet : Index → ℝ) : ℝ :=
  -jet (e.step zero) / jet eZ

noncomputable def heightSecond (e : Axis) (jet : Index → ℝ) : ℝ :=
  let d := heightFirst e jet
  show ℝ from -(jet (e.step (e.step zero)) + 2*jet (e.step eZ)*d + jet eZ.upZ*d^2) / jet eZ

theorem implicit_derivatives {T : Phase → ℝ} (hT : ContDiff ℝ 2 T)
    (hzero : ∀ q, G q (T q) = 0) (e : Axis) (q : Phase) (t : ℝ)
    (hn : vertical (e.line q t) (T (e.line q t)) ≠ 0) :
    let f : ℝ → ℝ := T ∘ e.line q
    let J (a : Index) := along e q f a t
    deriv f t = heightFirst e J ∧ deriv (deriv f) t = heightSecond e J := by
  dsimp only
  let f := T ∘ e.line q
  let J (a : Index) := along e q f a t
  have hf := hT.comp (e.line_smooth q)
  have hZ : along e q f zero = fun _ => 0 := funext fun s => by
    rw [along, raw_zero]
    exact hzero _
  have hD := along_second e q zero hf t
  have H₁ : J (e.step zero) + J eZ*deriv f t = 0 := by
    apply hD.first.unique
    rw [hZ]
    exact hasDerivAt_const t 0
  have H₂ : J (e.step (e.step zero)) + 2*J (e.step eZ)*deriv f t +
        J eZ.upZ*(deriv f t)^2 + J eZ*deriv (deriv f) t = 0 := by
    apply hD.second.unique
    rw [hZ]
    simpa using hasDerivAt_const t (0:ℝ)
  have hP : J eZ ≠ 0 := by
    unfold J along
    rw [(raw_first_coordinates _ _).1]
    exact hn
  have H₁' : deriv f t = heightFirst e J := by
    apply (eq_div_iff hP).mpr
    linarith
  refine ⟨H₁', ?_⟩
  unfold heightSecond
  apply (eq_div_iff hP).mpr
  rw [← H₁']
  linarith

/-- An evaluated jet, used equally for slopes, gradient components and power. -/
structure Values where
  val : ℝ
  d₁ : ℝ
  d₂ : ℝ

noncomputable def alongValues (e : Axis) (J : Index → ℝ) (a : Index) : Values :=
  let r := heightFirst e J
  let rr := heightSecond e J
  ⟨J a, J (e.step a)+J a.upZ*r,
    J (e.step (e.step a))+2*J (e.step a.upZ)*r+J a.upZ.upZ*r^2+J a.upZ*rr⟩

theorem alongValues_sound {T : Phase → ℝ} (hT : ContDiff ℝ 2 T) (hzero : ∀ q, G q (T q) = 0)
    (e : Axis) (q : Phase) (t : ℝ) (hn : vertical (e.line q t) (T (e.line q t)) ≠ 0)
    (a : Index) :
    let f := T ∘ e.line q
    let J (i : Index) := along e q f i t
    let V := alongValues e J a
    Jet (along e q f a) t V.val V.d₁ V.d₂ := by
  dsimp [alongValues]
  have H := implicit_derivatives hT hzero e q t hn
  rw [← H.1, ← H.2]
  exact along_second e q a (hT.comp (e.line_smooth q)) t

noncomputable def horizontalX (U V : Values) : Values :=
  ⟨U.val - V.val/2,U.d₁ - V.d₁/2,U.d₂ - V.d₂/2⟩

noncomputable def powerValues (P U V : Values) : Values :=
  let X := horizontalX U V
  ⟨P.val^2+X.val^2+(3/4)*V.val^2,
    2*(P.val*P.d₁+X.val*X.d₁+(3/4)*V.val*V.d₁),
    2*(P.d₁^2+P.val*P.d₂+X.d₁^2+X.val*X.d₂+(3/4)*(V.d₁^2+V.val*V.d₂))⟩

private theorem powerJet {p u v : ℝ → ℝ} {t : ℝ} {P U V : Values}
    (hp : Jet p t P.val P.d₁ P.d₂) (hu : Jet u t U.val U.d₁ U.d₂)
    (hv : Jet v t V.val V.d₁ V.d₂) :
    let W := powerValues P U V
    Jet (fun s => p s^2+(u s-v s/2)^2+(3/4)*v s^2) t W.val W.d₁ W.d₂ := by
  have X := hu.add (hv.scaled (-1/2))
  have H := ((hp.mul hp).add (X.mul X)).add ((hv.mul hv).scaled (3/4))
  convert H using 1
  · funext s
    ring
  · unfold powerValues horizontalX
    ring
  · unfold powerValues horizontalX
    ring
  · unfold powerValues horizontalX
    ring

noncomputable def entropyFirst (P W : Values) : ℝ :=
  let a₀ := W.val * Real.log W.val/2
  let a₁ := (1+Real.log W.val)/2
  (a₁/P.val-1/2)*W.d₁-a₀*P.d₁/P.val^2

/-- The signed second derivative formula used in the interval engine. -/
noncomputable def entropySecond (P W : Values) : ℝ :=
  let a₀ := W.val * Real.log W.val/2
  let a₁ := (1+Real.log W.val)/2
  let a₂ := 1/(2*W.val)
  (a₁/P.val-1/2)*W.d₂ + a₂*W.d₁^2/P.val - 2*a₁*W.d₁*P.d₁/P.val^2
    - a₀*P.d₂/P.val^2 + 2*a₀*P.d₁^2/P.val^3

private theorem densityJet {p w : ℝ → ℝ} {t : ℝ} {P W : Values}
    (hp : Jet p t P.val P.d₁ P.d₂) (hw : Jet w t W.val W.d₁ W.d₂)
    (hP : P.val ≠ 0) (hW : W.val ≠ 0) :
    Jet (fun s => (w s*Real.log (w s)/p s-w s+1)/2) t
      ((W.val*Real.log W.val/P.val-W.val+1)/2) (entropyFirst P W) (entropySecond P W) := by
  have H₀ := (hw.mul (hw.log hW)).mul (hp.inv hP)
  have H := ((H₀.add (hw.scaled (-1))).add (Jet.constant t 1)).scaled (1/2)
  convert H using 1
  · funext s
    simp only [div_eq_mul_inv]
    ring
  · simp only [div_eq_mul_inv]
    ring
  · unfold entropyFirst
    field_simp
    ring
  · unfold entropySecond
    field_simp
    ring

/-- This is the actual second derivative of H along either coordinate of the
selected C² zero graph, expressed in the modal partials through order three. -/
theorem H_line_jet {T : Phase → ℝ} (hT : ContDiff ℝ 2 T) (hzero : ∀ q, G q (T q) = 0)
    (e : Axis) (q : Phase) (t : ℝ) (hp : 0 < vertical (e.line q t) (T (e.line q t))) :
    let J (a : Index) := raw a (e.line q t) (T (e.line q t))
    let P := alongValues e J eZ
    let U := alongValues e J eU
    let V := alongValues e J eV
    let W := powerValues P U V
    Jet (fun s => H T (e.line q s)) t (H T (e.line q t))
      (entropyFirst P W) (entropySecond P W) := by
  dsimp only
  let f := T ∘ e.line q
  let J (a : Index) := along e q f a t
  let P := alongValues e J eZ
  let U := alongValues e J eU
  let V := alongValues e J eV
  let W := powerValues P U V
  have hJP : Jet (fun s => vertical (e.line q s) (f s)) t P.val P.d₁ P.d₂ := by
    have E : along e q f eZ = fun s => vertical (e.line q s) (f s) :=
      funext fun s => (raw_first_coordinates _ _).1
    exact E ▸ alongValues_sound hT hzero e q t hp.ne' eZ
  have hJU : Jet (fun s => phaseU (e.line q s) (f s)) t U.val U.d₁ U.d₂ := by
    have E : along e q f eU = fun s => phaseU (e.line q s) (f s) :=
      funext fun s => (raw_first_coordinates _ _).2.1
    exact E ▸ alongValues_sound hT hzero e q t hp.ne' eU
  have hJV : Jet (fun s => phaseV (e.line q s) (f s)) t V.val V.d₁ V.d₂ := by
    have E : along e q f eV = fun s => phaseV (e.line q s) (f s) :=
      funext fun s => (raw_first_coordinates _ _).2.2
    exact E ▸ alongValues_sound hT hzero e q t hp.ne' eV
  have hJW : Jet (fun s => Q (e.line q s) (f s)) t W.val W.d₁ W.d₂ :=
    powerJet hJP hJU hJV
  have hPn : P.val ≠ 0 := by rw [← hJP.value]; exact hp.ne'
  have hWn : W.val ≠ 0 := by rw [← hJW.value]; exact (Q_pos hp).ne'
  have hD := densityJet hJP hJW hPn hWn
  change Jet _ _ _ (entropyFirst P W) (entropySecond P W)
  convert hD using 1
  · rfl
  · change (Q (e.line q t) (f t)*Real.log (Q (e.line q t) (f t))/
      vertical (e.line q t) (f t)-Q (e.line q t) (f t)+1)/2 = _
    rw [hJP.value,hJW.value]

theorem H_line_second {T : Phase → ℝ} (hT : ContDiff ℝ 2 T) (hzero : ∀ q, G q (T q) = 0)
    (e : Axis) (q : Phase) (t : ℝ) (hp : 0 < vertical (e.line q t) (T (e.line q t))) :
    let J (a : Index) := raw a (e.line q t) (T (e.line q t))
    let P := alongValues e J eZ
    let U := alongValues e J eU
    let V := alongValues e J eV
    iteratedDeriv 2 (fun s => H T (e.line q s)) t = entropySecond P (powerValues P U V) :=
  (H_line_jet hT hzero e q t hp).second_eq

open ABG4.RealInterval

/-- The certificate only supplies boxes for the finitely many raw derivatives
that appear in the scalar Hessian expression. -/
inductive Expr where
  | arg (a : Index)
  | rat (q : ℚ)
  | add (a b : Expr)
  | mul (a b : Expr)
  | neg (a : Expr)
  | sq (a : Expr)
  | inv (a : Expr)
  | log (a : Expr)
deriving Repr

instance : Add Expr := ⟨Expr.add⟩
instance : Mul Expr := ⟨Expr.mul⟩
instance : Neg Expr := ⟨Expr.neg⟩
instance : Sub Expr := ⟨fun a b => a+(-b)⟩
instance : Div Expr := ⟨fun a b => a*Expr.inv b⟩
instance (n : ℕ) : OfNat Expr n := ⟨Expr.rat n⟩

def Expr.inputs : Expr → Finset Index
  | .arg i => {i}
  | .rat _ => ∅
  | .add a b | .mul a b => a.inputs ∪ b.inputs
  | .neg a | .sq a | .inv a | .log a => a.inputs

noncomputable def Expr.eval (J : Index → ℝ) : Expr → ℝ
  | .arg i => J i
  | .rat q => q
  | .add a b => a.eval J+b.eval J
  | .mul a b => a.eval J*b.eval J
  | .neg a => -a.eval J
  | .sq a => (a.eval J)^2
  | .inv a => (a.eval J)⁻¹
  | .log a => Real.log (a.eval J)

@[simp] theorem Expr.eval_add (J : Index → ℝ) (a b : Expr) :
    (a+b).eval J = a.eval J+b.eval J := rfl
@[simp] theorem Expr.eval_mul (J : Index → ℝ) (a b : Expr) :
    (a*b).eval J = a.eval J*b.eval J := rfl
@[simp] theorem Expr.eval_neg (J : Index → ℝ) (a : Expr) :
    (-a).eval J = -a.eval J := rfl
@[simp] theorem Expr.eval_sub (J : Index → ℝ) (a b : Expr) :
    (a-b).eval J = a.eval J-b.eval J := rfl
@[simp] theorem Expr.eval_div (J : Index → ℝ) (a b : Expr) :
    (a/b).eval J = a.eval J/b.eval J := rfl
@[simp] theorem Expr.eval_ofNat (J : Index → ℝ) (n : ℕ) :
    (OfNat.ofNat n : Expr).eval J = (n:ℝ) := by
  change ((n:ℚ):ℝ) = (n:ℝ)
  norm_cast

def Expr.evalBox (p : ℕ) (l u : ℤ) (R : Index → Box) : Expr → Option Box
  | .arg i => some (R i)
  | .rat q => some ((point q).round p)
  | .add a b => (a.evalBox p l u R).bind fun A =>
    (b.evalBox p l u R).bind fun B => some ((A.add B).round p)
  | .mul a b => (a.evalBox p l u R).bind fun A =>
    (b.evalBox p l u R).bind fun B => some ((A.mul B).round p)
  | .neg a => (a.evalBox p l u R).bind fun A => some A.neg
  | .sq a => (a.evalBox p l u R).bind fun A => some (A.sq.round p)
  | .inv a => (a.evalBox p l u R).bind fun A =>
    if 0 < A.lo ∨ A.hi < 0 then some (A.inv.round p) else none
  | .log a => (a.evalBox p l u R).bind fun A =>
    if 1 ≤ mantissa A.lo l ∧ mantissa A.lo l ≤ 2 ∧
        1 ≤ mantissa A.hi u ∧ mantissa A.hi u ≤ 2 then
      some (logBox p 22 A l u)
    else none

theorem Expr.evalBox_sound (p : ℕ) (l u : ℤ) (R : Index → Box) (J : Index → ℝ) (e : Expr)
    (hR : ∀ i ∈ e.inputs, (R i).Has (J i)) {B : Box} (hB : e.evalBox p l u R = some B) :
    B.Has (e.eval J) := by
  induction e generalizing B with
  | arg i =>
    simp only [evalBox, Option.some.injEq] at hB
    exact hB ▸ hR i (by simp [inputs])
  | rat c =>
    simp only [evalBox, Option.some.injEq] at hB
    exact hB ▸ Box.round_sound (point_sound c) p
  | add a b ha hb =>
    simp only [evalBox, Option.bind_eq_some_iff, Option.some.injEq] at hB
    obtain ⟨A,hA,C,hC,rfl⟩ := hB
    exact Box.round_sound (Box.add_sound
      (ha (fun i hi => hR i (Finset.mem_union_left _ hi)) hA)
      (hb (fun i hi => hR i (Finset.mem_union_right _ hi)) hC)) p
  | mul a b ha hb =>
    simp only [evalBox, Option.bind_eq_some_iff, Option.some.injEq] at hB
    obtain ⟨A,hA,C,hC,rfl⟩ := hB
    exact Box.round_sound (Box.mul_sound
      (ha (fun i hi => hR i (Finset.mem_union_left _ hi)) hA)
      (hb (fun i hi => hR i (Finset.mem_union_right _ hi)) hC)) p
  | neg a ha =>
    simp only [evalBox, Option.bind_eq_some_iff, Option.some.injEq] at hB
    obtain ⟨A,hA,rfl⟩ := hB
    exact Box.neg_sound (ha hR hA)
  | sq a ha =>
    simp only [evalBox, Option.bind_eq_some_iff, Option.some.injEq] at hB
    obtain ⟨A,hA,rfl⟩ := hB
    exact Box.round_sound (Box.sq_sound (ha hR hA)) p
  | inv a ha =>
    simp only [evalBox, Option.bind_eq_some_iff] at hB
    obtain ⟨A,hA,hB⟩ := hB
    split at hB
    · rename_i hn
      cases hB
      exact Box.round_sound (Box.inv_sound (ha hR hA) hn) p
    · contradiction
  | log a ha =>
    simp only [evalBox, Option.bind_eq_some_iff] at hB
    obtain ⟨A,hA,hB⟩ := hB
    split at hB
    · rename_i hb
      cases hB
      exact logBox_sound (ha hR hA) p 22 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
    · contradiction

structure ExprValues where
  val : Expr
  d₁ : Expr
  d₂ : Expr
deriving Repr

noncomputable def ExprValues.eval (J : Index → ℝ) (V : ExprValues) : Values :=
  ⟨V.val.eval J,V.d₁.eval J,V.d₂.eval J⟩

def alongExpr (e : Axis) (a : Index) : ExprValues :=
  let J := Expr.arg
  let P := J eZ
  let r := -J (e.step zero)/P
  let rr := (-(J (e.step (e.step zero))+2*J (e.step eZ)*r+J eZ.upZ*r.sq))/P
  ⟨J a,J (e.step a)+J a.upZ*r,
    J (e.step (e.step a))+2*J (e.step a.upZ)*r+J a.upZ.upZ*r.sq+J a.upZ*rr⟩

theorem alongExpr_eval (e : Axis) (a : Index) (J : Index → ℝ) :
    (alongExpr e a).eval J = alongValues e J a := by
  simp only [alongExpr, ExprValues.eval, alongValues, heightFirst, heightSecond]
  rfl

def powerExpr (P U V : ExprValues) : ExprValues :=
  let half := Expr.rat (1/2)
  let w := Expr.rat (3/4)
  let X : ExprValues := ⟨U.val-V.val*half,U.d₁-V.d₁*half,U.d₂-V.d₂*half⟩
  ⟨P.val.sq+X.val.sq+w*V.val.sq,
    2*(P.val*P.d₁+X.val*X.d₁+w*V.val*V.d₁),
    2*(P.d₁.sq+P.val*P.d₂+X.d₁.sq+X.val*X.d₂+w*(V.d₁.sq+V.val*V.d₂))⟩

theorem powerExpr_eval (P U V : ExprValues) (J : Index → ℝ) :
    (powerExpr P U V).eval J = powerValues (P.eval J) (U.eval J) (V.eval J) := by
  simp [powerExpr, ExprValues.eval, powerValues, horizontalX, Expr.eval, div_eq_mul_inv]

def entropyExpr (P W : ExprValues) : Expr :=
  let logW := W.val.log
  let half := Expr.rat (1/2)
  let a₀ := W.val*logW*half
  let a₁ := (1+logW)*half
  let a₂ := 1/(2*W.val)
  (a₁/P.val-half)*W.d₂+a₂*W.d₁.sq/P.val-2*a₁*W.d₁*P.d₁/P.val.sq
    -a₀*P.d₂/P.val.sq+2*a₀*P.d₁.sq/(P.val.sq*P.val)

theorem entropyExpr_eval (P W : ExprValues) (J : Index → ℝ) :
    (entropyExpr P W).eval J = entropySecond (P.eval J) (W.eval J) := by
  simp [entropyExpr, ExprValues.eval, entropySecond, Expr.eval, div_eq_mul_inv, pow_succ]

def hessianExpr (e : Axis) : Expr :=
  let P := alongExpr e eZ
  let U := alongExpr e eU
  let V := alongExpr e eV
  entropyExpr P (powerExpr P U V)

theorem hessianExpr_eval (e : Axis) (J : Index → ℝ) :
    (hessianExpr e).eval J =
      entropySecond (alongValues e J eZ)
        (powerValues (alongValues e J eZ) (alongValues e J eU) (alongValues e J eV)) := by
  simp only [hessianExpr, entropyExpr_eval, powerExpr_eval, alongExpr_eval]

/-- A successful arithmetic replay encloses the actual second phase derivative
of H along the branch, using only boxes for the referenced raw partials. -/
theorem H_line_box {T : Phase → ℝ} (hT : ContDiff ℝ 2 T) (hzero : ∀ q, G q (T q) = 0)
    (e : Axis) (q : Phase) (t : ℝ) (hp : 0 < vertical (e.line q t) (T (e.line q t)))
    (p : ℕ) (l u : ℤ) (R : Index → Box)
    (hR : ∀ a ∈ (hessianExpr e).inputs, (R a).Has (raw a (e.line q t) (T (e.line q t))))
    {B : Box} (hB : (hessianExpr e).evalBox p l u R = some B) :
    B.Has (iteratedDeriv 2 (fun s => H T (e.line q s)) t) := by
  rw [H_line_second hT hzero e q t hp, ← hessianExpr_eval]
  exact (hessianExpr e).evalBox_sound p l u R _ hR hB

/-- A midpoint bracket inside the slab isolates the quadrature's own root. -/
theorem midpoint_same_slab {cell : Set Phase} {lo hi d a b t : ℝ} {q : Phase}
    (S : Slab cell lo hi d) (hq : q ∈ cell) (ht : t ∈ Icc lo hi) (hz : G q t = 0)
    (ha : a ∈ Icc lo hi) (hb : b ∈ Icc lo hi) (h₀ : G q a < 0) (h₁ : 0 < G q b) :
    t ∈ Ioo a b := by
  refine ⟨?_, ?_⟩
  · by_contra! h
    have hm := (S.mono hq).monotoneOn ht ha h
    rw [hz] at hm
    exact (not_le_of_gt h₀) hm
  · by_contra! h
    have hm := (S.mono hq).monotoneOn hb ht h
    rw [hz] at hm
    exact (not_le_of_gt h₁) hm

end ABG4.ImplicitJetInterval
