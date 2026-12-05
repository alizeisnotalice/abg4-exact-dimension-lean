module

public import ABG4.DyadicInterval
public import ABG4.ImplicitJetInterval

@[expose] public section

namespace ABG4.FixedHessianReplay

open scoped ContDiff
open ABG4.DyadicInterval ABG4.RealInterval ABG4.ImplicitJetInterval
  ABG4.ModalPartialJet ABG4.Periodic

def sq {p : ℕ} (I : Fixed p) : Fixed p :=
  let a := I.lo ^ 2
  let b := I.hi ^ 2
  let low := if I.lo ≤ 0 ∧ 0 ≤ I.hi then 0 else min a b
  ⟨low / denom p, ceilQuot (max a b) (denom p)⟩

private theorem sq_sound {p : ℕ} {I : Fixed p} {x : ℝ} (hx : I.Has x) :
    (sq I).Has (x ^ 2) := by
  let lo := if I.lo ≤ 0 ∧ 0 ≤ I.hi then 0 else min (I.lo ^ 2) (I.hi ^ 2)
  let hi := max (I.lo ^ 2) (I.hi ^ 2)
  have hw := Box.sq_sound (I := I.raw) (x := x * (denom p : ℝ)) (by
    simpa only [Fixed.Has, Fixed.raw, Box.Has, Rat.cast_intCast] using hx)
  have hsq : (lo : ℝ) ≤ (x * (denom p : ℝ)) ^ 2 ∧
      (x * (denom p : ℝ)) ^ 2 ≤ (hi : ℝ) := by
    simpa [lo, hi, Fixed.raw, Box.sq, Box.Has, apply_ite] using hw
  have h₀ : ((lo / denom p : ℤ) : ℝ) * (denom p : ℝ) ≤ (lo : ℝ) := by
    exact_mod_cast Int.ediv_mul_le lo (denom_pos p).ne'
  have h₁ : (hi : ℝ) ≤ (ceilQuot hi (denom p) : ℝ) * (denom p : ℝ) := by
    exact_mod_cast le_ceilQuot_mul hi (denom_pos p)
  rw [show (x * (denom p : ℝ)) ^ 2 = (x ^ 2 * (denom p : ℝ)) * (denom p : ℝ) by ring]
    at hsq
  exact ⟨(mul_le_mul_iff_of_pos_right (denom_real_pos p)).mp (h₀.trans hsq.1),
    (mul_le_mul_iff_of_pos_right (denom_real_pos p)).mp (hsq.2.trans h₁)⟩

def two {p : ℕ} (I : Fixed p) : Fixed p := I.add I
private theorem two_sound {p : ℕ} {I : Fixed p} {x : ℝ} (hx : I.Has x) :
    (two I).Has (2 * x) := by
  simpa only [two, two_mul] using Fixed.add_sound hx hx

def half (p : ℕ) := fixedPoint p (1/2)
def threeQuarters (p : ℕ) := fixedPoint p (3/4)

private theorem half_sound (p : ℕ) : (half p).Has (1/2) := by
  simpa [half] using fixedPoint_sound p (1/2)
private theorem threeQuarters_sound (p : ℕ) : (threeQuarters p).Has (3/4) := by
  simpa [threeQuarters] using fixedPoint_sound p (3/4)

def logReady (I : Box) (l u : ℤ) : Prop :=
  1 ≤ mantissa I.lo l ∧ mantissa I.lo l ≤ 2 ∧
    1 ≤ mantissa I.hi u ∧ mantissa I.hi u ≤ 2

instance (I : Box) (l u : ℤ) : Decidable (logReady I l u) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Quantities common to both second phase derivatives. -/
structure Shared (p : ℕ) where
  P : Fixed p
  V : Fixed p
  X : Fixed p
  invP : Fixed p
  invP2 : Fixed p
  invP3 : Fixed p
  a₀ : Fixed p
  a₁ : Fixed p
  a₂ : Fixed p

private noncomputable def qValue (J : Index → ℝ) : ℝ :=
  (J eZ)^2 + (J eU - J eV/2)^2 + (3/4)*(J eV)^2

private structure Shared.Has {p : ℕ} (S : Shared p) (J : Index → ℝ) : Prop where
  P : S.P.Has (J eZ)
  V : S.V.Has (J eV)
  X : S.X.Has (J eU - J eV/2)
  invP : S.invP.Has ((J eZ)⁻¹)
  invP2 : S.invP2.Has (((J eZ)⁻¹)^2)
  invP3 : S.invP3.Has (((J eZ)⁻¹)^3)
  a₀ : S.a₀.Has (qValue J * Real.log (qValue J) / 2)
  a₁ : S.a₁.Has ((1 + Real.log (qValue J)) / 2)
  a₂ : S.a₂.Has ((qValue J)⁻¹ / 2)

def shared {p : ℕ} (l u : ℤ) (R : Index → Fixed p) : Option (Shared p) :=
  let P := R eZ
  let V := R eV
  let X := (R eU).sub (V.mul (half p))
  let Q := ((sq P).add (sq X)).add ((threeQuarters p).mul (sq V))
  let B := Q.toBox
  if 0 < P.lo ∧ 0 < Q.lo ∧ logReady B l u then
    let L := fromBox p (logBox p 22 B l u)
    let invP := P.invPos
    let invP2 := sq invP
    let invP3 := invP2.mul invP
    some ⟨P, V, X, invP, invP2, invP3, (Q.mul L).mul (half p),
      ((fixedPoint p 1).add L).mul (half p), Q.invPos.mul (half p)⟩
  else none

private theorem shared_sound {p : ℕ} {l u : ℤ} {R : Index → Fixed p} {J : Index → ℝ}
    (hR : ∀ a, (R a).Has (J a)) {S : Shared p}
    (h : shared l u R = some S) : S.Has J := by
  unfold shared at h
  dsimp only at h
  split at h
  · rename_i hc
    cases h
    have hQ : (((sq (R eZ)).add (sq ((R eU).sub ((R eV).mul (half p))))).add
        ((threeQuarters p).mul (sq (R eV)))).Has (qValue J) := by
      unfold qValue
      apply Fixed.add_sound
      · apply Fixed.add_sound (sq_sound (hR eZ))
        rw [div_eq_mul_inv]
        exact sq_sound (Fixed.sub_sound (hR eU)
          (Fixed.mul_sound (hR eV) (by simpa only [one_div] using half_sound p)))
      · exact Fixed.mul_sound (threeQuarters_sound p) (sq_sound (hR eV))
    have hL := fromBox_sound p (logBox_sound (Fixed.toBox_sound hQ) p 22
      hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2)
    have hInv := Fixed.invPos_sound (hR eZ) hc.1
    refine ⟨hR eZ, hR eV, ?_, hInv, sq_sound hInv, ?_, ?_, ?_, ?_⟩
    · rw [div_eq_mul_inv]
      exact Fixed.sub_sound (hR eU)
        (Fixed.mul_sound (hR eV) (by simpa only [one_div] using half_sound p))
    · rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ]
      exact Fixed.mul_sound (sq_sound hInv) hInv
    · rw [div_eq_mul_inv]
      exact Fixed.mul_sound (Fixed.mul_sound hQ hL)
        (by simpa only [one_div] using half_sound p)
    · rw [div_eq_mul_inv]
      exact Fixed.mul_sound
        (Fixed.add_sound (by simpa using fixedPoint_sound p 1) hL)
        (by simpa only [one_div] using half_sound p)
    · rw [div_eq_mul_inv]
      exact Fixed.mul_sound (Fixed.invPos_sound hQ hc.2.1)
        (by simpa only [one_div] using half_sound p)
  · contradiction

structure Derivatives (p : ℕ) where
  d₁ : Fixed p
  d₂ : Fixed p

def derivatives {p : ℕ} (e : Axis) (R : Index → Fixed p)
    (r rr r2 : Fixed p) (a : Index) : Derivatives p :=
  let Az := R a.upZ
  ⟨(R (e.step a)).add (Az.mul r),
    (((R (e.step (e.step a))).add (two ((R (e.step a.upZ)).mul r))).add
      ((R a.upZ.upZ).mul r2)).add (Az.mul rr)⟩

private theorem derivatives_sound {p : ℕ} (e : Axis) {R : Index → Fixed p} {J : Index → ℝ}
    (hR : ∀ a, (R a).Has (J a)) {r rr r2 : Fixed p} (hr : r.Has (heightFirst e J))
    (hrr : rr.Has (heightSecond e J)) (hr2 : r2.Has ((heightFirst e J)^2)) (a : Index) :
    let D := derivatives e R r rr r2 a
    D.d₁.Has (alongValues e J a).d₁ ∧ D.d₂.Has (alongValues e J a).d₂ := by
  refine ⟨Fixed.add_sound (hR _) (Fixed.mul_sound (hR _) hr), ?_⟩
  have h := Fixed.add_sound (Fixed.add_sound (Fixed.add_sound (hR (e.step (e.step a)))
    (two_sound (Fixed.mul_sound (hR (e.step a.upZ)) hr)))
    (Fixed.mul_sound (hR a.upZ.upZ) hr2)) (Fixed.mul_sound (hR a.upZ) hrr)
  simpa only [derivatives, alongValues, mul_assoc] using h

def powerDerivatives {p : ℕ} (S : Shared p) (P U V : Derivatives p) : Derivatives p :=
  let X1 := U.d₁.sub (V.d₁.mul (half p))
  let X2 := U.d₂.sub (V.d₂.mul (half p))
  let w := threeQuarters p
  ⟨two (((S.P.mul P.d₁).add (S.X.mul X1)).add ((w.mul S.V).mul V.d₁)),
    two (((((sq P.d₁).add (S.P.mul P.d₂)).add (sq X1)).add (S.X.mul X2)).add
      (w.mul ((sq V.d₁).add (S.V.mul V.d₂))))⟩

private theorem powerDerivatives_sound {p : ℕ} {S : Shared p} {J : Index → ℝ}
    (hS : S.Has J) (e : Axis) {P U V : Derivatives p}
    (hP : P.d₁.Has (alongValues e J eZ).d₁ ∧ P.d₂.Has (alongValues e J eZ).d₂)
    (hU : U.d₁.Has (alongValues e J eU).d₁ ∧ U.d₂.Has (alongValues e J eU).d₂)
    (hV : V.d₁.Has (alongValues e J eV).d₁ ∧ V.d₂.Has (alongValues e J eV).d₂) :
    let W := powerValues (alongValues e J eZ) (alongValues e J eU) (alongValues e J eV)
    let D := powerDerivatives S P U V
    D.d₁.Has W.d₁ ∧ D.d₂.Has W.d₂ := by
  have hHalf : (half p).Has (2 : ℝ)⁻¹ := by simpa only [one_div] using half_sound p
  have hx₁ := Fixed.sub_sound hU.1 (Fixed.mul_sound hV.1 hHalf)
  have hx₂ := Fixed.sub_sound hU.2 (Fixed.mul_sound hV.2 hHalf)
  have hw := threeQuarters_sound p
  have h₁ := two_sound (Fixed.add_sound
    (Fixed.add_sound (Fixed.mul_sound hS.P hP.1) (Fixed.mul_sound hS.X hx₁))
    (Fixed.mul_sound (Fixed.mul_sound hw hS.V) hV.1))
  have h₂ := two_sound (Fixed.add_sound (Fixed.add_sound (Fixed.add_sound
    (Fixed.add_sound (sq_sound hP.1) (Fixed.mul_sound hS.P hP.2)) (sq_sound hx₁))
    (Fixed.mul_sound hS.X hx₂))
    (Fixed.mul_sound hw (Fixed.add_sound (sq_sound hV.1) (Fixed.mul_sound hS.V hV.2))))
  simpa only [powerDerivatives, powerValues, horizontalX, alongValues, div_eq_mul_inv]
    using And.intro h₁ h₂

/-- The integer interval for one axis, given the quantities shared by both axes.
The implicit slopes and all three gradient jets are computed once per axis. -/
def axis {p : ℕ} (S : Shared p) (e : Axis) (R : Index → Fixed p) : Fixed p :=
  let r := (R (e.step zero)).neg.mul S.invP
  let r2 := sq r
  let rr := (((R (e.step (e.step zero))).add (two ((R (e.step eZ)).mul r))).add
    ((R eZ.upZ).mul r2)).neg.mul S.invP
  let P := derivatives e R r rr r2 eZ
  let U := derivatives e R r rr r2 eU
  let V := derivatives e R r rr r2 eV
  let W := powerDerivatives S P U V
  let t₁ := ((S.a₁.mul S.invP).sub (half p)).mul W.d₂
  let t₂ := (S.a₂.mul (sq W.d₁)).mul S.invP
  let t₃ := (two (((S.a₁.mul W.d₁).mul P.d₁))).mul S.invP2
  let t₄ := (S.a₀.mul P.d₂).mul S.invP2
  let t₅ := (two (S.a₀.mul (sq P.d₁))).mul S.invP3
  (((t₁.add t₂).sub t₃).sub t₄).add t₅

private theorem axis_sound {p : ℕ} {S : Shared p} {R : Index → Fixed p} {J : Index → ℝ}
    (hS : S.Has J) (e : Axis) (hR : ∀ a, (R a).Has (J a)) :
    let P := alongValues e J eZ
    let W := powerValues P (alongValues e J eU) (alongValues e J eV)
    (axis S e R).Has (entropySecond P W) := by
  let r := (R (e.step zero)).neg.mul S.invP
  let r2 := sq r
  let rr := (((R (e.step (e.step zero))).add (two ((R (e.step eZ)).mul r))).add
    ((R eZ.upZ).mul r2)).neg.mul S.invP
  have hr : r.Has (heightFirst e J) := by
    rw [heightFirst, div_eq_mul_inv]
    exact Fixed.mul_sound (Fixed.neg_sound (hR _)) hS.invP
  have hrr : rr.Has (heightSecond e J) := by
    simp only [heightSecond, div_eq_mul_inv, mul_assoc]
    simpa only [mul_assoc] using Fixed.mul_sound (Fixed.neg_sound (Fixed.add_sound
      (Fixed.add_sound (hR (e.step (e.step zero))) (two_sound (Fixed.mul_sound (hR _) hr)))
      (Fixed.mul_sound (hR _) (sq_sound hr)))) hS.invP
  have hP := derivatives_sound e hR hr hrr (sq_sound hr) eZ
  have hU := derivatives_sound e hR hr hrr (sq_sound hr) eU
  have hV := derivatives_sound e hR hr hrr (sq_sound hr) eV
  have hW := powerDerivatives_sound hS e hP hU hV
  have h₁ := Fixed.mul_sound (Fixed.sub_sound (Fixed.mul_sound hS.a₁ hS.invP)
    (half_sound p)) hW.2
  have h₂ := Fixed.mul_sound (Fixed.mul_sound hS.a₂ (sq_sound hW.1)) hS.invP
  have h₃ := Fixed.mul_sound (two_sound (Fixed.mul_sound
    (Fixed.mul_sound hS.a₁ hW.1) hP.1)) hS.invP2
  have h₄ := Fixed.mul_sound (Fixed.mul_sound hS.a₀ hP.2) hS.invP2
  have h₅ := Fixed.mul_sound (two_sound (Fixed.mul_sound hS.a₀ (sq_sound hP.1))) hS.invP3
  have H := Fixed.add_sound (Fixed.sub_sound (Fixed.sub_sound (Fixed.add_sound h₁ h₂) h₃) h₄) h₅
  let P₀ := alongValues e J eZ
  let W₀ := powerValues P₀ (alongValues e J eU) (alongValues e J eV)
  have EP : P₀.val = J eZ := rfl
  have EW : W₀.val = qValue J := rfl
  change (axis S e R).Has (entropySecond P₀ W₀)
  unfold axis
  convert H using 2
  unfold entropySecond
  rw [EP, EW]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
  ring

/-- A single replay returns the two signed coordinate Hessians, with the
rational logarithm and its conversion performed once per cell. -/
def hessians (p : ℕ) (l u : ℤ) (R : Index → Box) : Option (Fixed p × Fixed p) :=
  let J := fun a => fromBox p (R a)
  (shared l u J).map fun S => (axis S .u J, axis S .v J)

/-- Select one component from the joint replay at the requested axis. -/
def selectAxis {p : ℕ} (A : Fixed p × Fixed p) : Axis → Fixed p
  | .u => A.1
  | .v => A.2

/-- The fixed-point bounds enclose the actual derivative of the R42 entropy
density along the chosen C² zero graph. -/
theorem H_line_fixed {T : Phase → ℝ} (hT : ContDiff ℝ 2 T) (hzero : ∀ q, G q (T q) = 0)
    (e : Axis) (q : Phase) (t : ℝ) (hp : 0 < vertical (e.line q t) (T (e.line q t)))
    (p : ℕ) (l u : ℤ) (R : Index → Box)
    (hR : ∀ a, (R a).Has (raw a (e.line q t) (T (e.line q t))))
    {A : Fixed p × Fixed p} (hA : hessians p l u R = some A) :
    (selectAxis A e).Has (iteratedDeriv 2 (fun s => H T (e.line q s)) t) := by
  unfold hessians at hA
  obtain ⟨S, hS, h⟩ := Option.map_eq_some_iff.mp hA
  subst A
  rw [H_line_second hT hzero e q t hp]
  have hi := fun a => fromBox_sound p (hR a)
  have hh := axis_sound (shared_sound hi hS) e hi
  cases e <;> exact hh

end ABG4.FixedHessianReplay
