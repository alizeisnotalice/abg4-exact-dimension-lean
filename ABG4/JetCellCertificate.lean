module

public import ABG4.ImplicitJetInterval
public import ABG4.CenteredModeTaylor

@[expose] public section
namespace ABG4.JetCellCertificate

open Set Finset
open scoped ContDiff
open ABG4.Periodic ABG4.RealInterval ABG4.ModalPartialJet
  ABG4.CenteredModeTaylor ABG4.ImplicitJetInterval

def powBox (p : ℕ) (I : Box) : ℕ → Box
  | 0 => point 1
  | n+1 => ((powBox p I n).mul I).round p

theorem powBox_sound {I : Box} {x : ℝ} (hx : I.Has x) (p n : ℕ) :
    (powBox p I n).Has (x^n) := by
  induction n with
  | zero => simpa only [powBox, pow_zero, Rat.cast_one] using point_sound 1
  | succ n ih =>
    rw [powBox,pow_succ]
    exact Box.round_sound (Box.mul_sound ih hx) p

def maskBox (n : ℕ) (C S : Box) : Box :=
  if n%4=0 then C else if n%4=1 then S.neg else if n%4=2 then C.neg else S

theorem maskBox_sound (n : ℕ) {C S : Box} {x : ℝ} (hc : C.Has (Real.cos x))
    (hs : S.Has (Real.sin x)) : (maskBox n C S).Has (cycle n x) := by
  unfold maskBox cycle
  split_ifs <;> first | exact hc | exact hs | exact Box.neg_sound hc | exact Box.neg_sound hs

def coefficientBox (p : ℕ) (a : Index) (m : ℕ) (k : ℤ × ℤ) : Box :=
  let I := point (↑(k.1^a.u * k.2^a.v) : ℚ)
  (I.mul (powBox p (sqrtNatBox p m).neg a.z)).round p

theorem coefficientBox_sound (p : ℕ) (a : Index) (m : ℕ) (k : ℤ × ℤ) :
    (coefficientBox p a m k).Has (coefficient a m k) := by
  have h := Box.round_sound (Box.mul_sound (point_sound (↑(k.1^a.u*k.2^a.v):ℚ))
    (powBox_sound (Box.neg_sound (sqrtNatBox_sound p m)) p a.z)) p
  simpa only [coefficientBox, coefficient, rate, Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow, Int.cast_mul, Int.cast_pow] using h

def linearPartBox (a : Index) (Z : Box) : Box :=
  if a.u+a.v=0 then
    match a.z with
    | 0 => Z.sub (point (523/500))
    | 1 => point 1
    | _ => point 0
  else point 0

theorem linearPartBox_sound (a : Index) {Z : Box} {z : ℝ} (hz : Z.Has z) :
    (linearPartBox a Z).Has (linearPart a z) := by
  unfold linearPartBox linearPart
  split_ifs
  · cases h : a.z with
    | zero =>
      exact Box.sub_sound hz (by
        simpa only [Rat.cast_div, Rat.cast_ofNat] using point_sound (523/500:ℚ))
    | succ n =>
      cases n with
      | zero => simpa only [Rat.cast_one] using point_sound 1
      | succ n => simpa only [Rat.cast_zero] using point_sound 0
  · simpa only [Rat.cast_zero] using point_sound 0

/-- All marked center partials share cached cosine and sine enclosures,
and the ten cached shellwise exponential enclosures. -/
def centerRawBoxWith (p : ℕ) (Z : Box) (E : ℕ → Box)
    (C S : (ℤ × ℤ) → Box) (a : Index) : Box :=
  (linearPartBox a Z).add (sumBox shells fun m => sumBox (modes m) fun k =>
    let X := maskBox (a.u+a.v) (C k) (S k)
    let coeff := (point (ABG4.PeriodicInterval.weightQ m)).mul (coefficientBox p a m k)
    (coeff.mul ((E m).mul X)).round p)

theorem centerRawBoxWith_sound (p : ℕ) {Z : Box} {z : ℝ} (hz : Z.Has z) (E : ℕ → Box)
    (hE : ∀ m ∈ shells, (E m).Has (Real.exp (rate m*z))) (C S : (ℤ × ℤ) → Box)
    (q : Phase)
    (hTrig : ∀ m ∈ shells, ∀ k ∈ modes m,
      (C k).Has (Real.cos ((k.1:ℝ)*q.1+(k.2:ℝ)*q.2)) ∧
      (S k).Has (Real.sin ((k.1:ℝ)*q.1+(k.2:ℝ)*q.2))) (a : Index) :
    (centerRawBoxWith p Z E C S a).Has (raw a q z) := by
  unfold centerRawBoxWith raw
  apply Box.add_sound (linearPartBox_sound a hz)
  refine sumBox_sound fun m hm => sumBox_sound fun k hk => ?_
  have h := hTrig m hm k hk
  have hMask := maskBox_sound (a.u+a.v) h.1 h.2
  have h := Box.round_sound (Box.mul_sound
    (Box.mul_sound (point_sound (ABG4.PeriodicInterval.weightQ m)) (coefficientBox_sound p a m k))
    (Box.mul_sound (hE m hm) hMask)) p
  simpa only [mode, ABG4.PeriodicInterval.weightQ_eq, mul_assoc] using h

def centerRawBox (p i j : ℕ) (Z : Box) (E : ℕ → Box) (a : Index) : Box :=
  centerRawBoxWith p Z E (fun k => (PhaseTable.cosineAt p (PhaseTable.rawIndex i j k)).toBox)
    (fun k => (PhaseTable.sineAt p (PhaseTable.rawIndex i j k)).toBox) a

theorem centerRawBox_sound (p i j : ℕ) {Z : Box} {z : ℝ} (hz : Z.Has z) (E : ℕ → Box)
    (hE : ∀ m ∈ shells, (E m).Has (Real.exp (rate m*z))) (a : Index) :
    (centerRawBox p i j Z E a).Has (raw a (gridCenter i j) z) := by
  unfold centerRawBox
  refine centerRawBoxWith_sound p hz E hE _ _ _ (fun _ _ k _ => ?_) a
  have H := PhaseTable.gridTrig_sound p i j k
  exact ⟨ABG4.DyadicInterval.Fixed.toBox_sound H.1, ABG4.DyadicInterval.Fixed.toBox_sound H.2⟩

def centeredPolyBox (p : ℕ) (C : Index → Box) (a : Index) (U V Z : Box) : Box :=
  let half := point (1/2)
  let r := (C a).add (U.mul (C a.upU))
  let r := r.add (V.mul (C a.upV))
  let r := r.add (Z.mul (C a.upZ))
  let r := r.add ((U.sq.mul (C a.upU.upU)).mul half)
  let r := r.add ((V.sq.mul (C a.upV.upV)).mul half)
  let r := r.add ((Z.sq.mul (C a.upZ.upZ)).mul half)
  let r := r.add ((U.mul V).mul (C a.upU.upV))
  let r := r.add ((U.mul Z).mul (C a.upU.upZ))
  let r := r.add ((V.mul Z).mul (C a.upV.upZ))
  r.round p

theorem centeredPolyBox_sound (p : ℕ) {C : Index → Box} {F : Index → ℝ}
    (hC : ∀ a, (C a).Has (F a)) (a : Index)
    {U V Z : Box} {du dv dz : ℝ} (hU : U.Has du) (hV : V.Has dv) (hZ : Z.Has dz) :
    (centeredPolyBox p C a U V Z).Has (centeredPoly F a du dv dz) := by
  have hhalf : (point (1/2:ℚ)).Has (1/2:ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using point_sound (1/2:ℚ)
  have A := Box.add_sound (hC a) (Box.mul_sound hU (hC a.upU))
  have B := Box.add_sound A (Box.mul_sound hV (hC a.upV))
  have D := Box.add_sound B (Box.mul_sound hZ (hC a.upZ))
  have E := Box.add_sound D (Box.mul_sound (Box.mul_sound (Box.sq_sound hU) (hC a.upU.upU)) hhalf)
  have F' := Box.add_sound E (Box.mul_sound (Box.mul_sound (Box.sq_sound hV) (hC a.upV.upV)) hhalf)
  have P := Box.add_sound F' (Box.mul_sound (Box.mul_sound (Box.sq_sound hZ) (hC a.upZ.upZ)) hhalf)
  have Q' := Box.add_sound P (Box.mul_sound (Box.mul_sound hU hV) (hC a.upU.upV))
  have R := Box.add_sound Q' (Box.mul_sound (Box.mul_sound hU hZ) (hC a.upU.upZ))
  have S := Box.add_sound R (Box.mul_sound (Box.mul_sound hV hZ) (hC a.upV.upZ))
  simpa only [centeredPolyBox, centeredPoly, div_eq_mul_inv, one_mul] using Box.round_sound S p

/-- A checked centered Taylor majorant turns the reusable center coefficients
into enclosures for every real point in the increment boxes. -/
theorem centeredRawBox_sound (p : ℕ) {C : Index → Box} {q : Phase} {z : ℝ}
    (hC : ∀ a, (C a).Has (raw a q z)) (a : Index)
    {U V Z : Box} {du dv dz : ℝ} (hU : U.Has du) (hV : V.Has dv) (hZ : Z.Has dz)
    (E : ℕ → ℝ)
    (hE : ∀ m ∈ shells, ∀ t ∈ Icc (0:ℝ) 1, Real.exp (rate m*z+(rate m*dz)*t) ≤ E m)
    {err : ℚ} (he : rawTail a du dv dz E ≤ (err:ℝ)) :
    ((centeredPolyBox p C a U V Z).widen err).Has (raw a (q.1+du,q.2+dv) (z+dz)) :=
  Box.widen_sound (centeredPolyBox_sound p hC a hU hV hZ)
    ((raw_centered_bound a q z du dv dz E hE).trans he)

/-- Build the actual midpoint quadrature inequality directly from two
successful Hessian replays on the selected cell. -/
theorem cellAverage_upper_of_jet_boxes {T : Phase → ℝ} (hT : ContDiff ℝ 2 T)
    (hzero : ∀ q, G q (T q) = 0) (hpos : ∀ q, 0 < vertical q (T q))
    {a : ℝ} (ha : 0 < a) (c : Phase) (p : ℕ) (l u : ℤ) (R : Index → Box)
    (hRaw : ∀ y ∈ Icc (-a) a, ∀ x ∈ Icc (-a) a, ∀ i ∈
      (hessianExpr .u).inputs ∪ (hessianExpr .v).inputs,
      (R i).Has (raw i (c.1+x,c.2+y) (T (c.1+x,c.2+y))))
    {BU BV : Box} (hU : (hessianExpr .u).evalBox p l u R = some BU)
    (hV : (hessianExpr .v).evalBox p l u R = some BV) :
    cellAverage T a c ≤ H T c + ((BU.hi:ℝ)+(BV.hi:ℝ))*a^2/6 := by
  apply ABG4.Periodic.cellAverage_upper hT hpos ha
  · intro y hy x hx
    exact (H_line_box hT hzero .u (c.1,c.2+y) x (hpos _) p l u R
      (fun i hi => hRaw y hy x hx i (Finset.mem_union_left _ hi)) hU).2
  · intro y hy
    have h0 : (0:ℝ) ∈ Icc (-a) a := ⟨by linarith,ha.le⟩
    have hR (i : Index) (hi : i ∈ (hessianExpr .v).inputs) :
        (R i).Has (raw i (Axis.v.line c y) (T (Axis.v.line c y))) := by
      simpa only [Axis.line, add_zero] using hRaw y hy 0 h0 i (Finset.mem_union_right _ hi)
    simpa only [Axis.line, centeredDensity, add_zero] using
      (H_line_box hT hzero .v c y (hpos _) p l u R hR hV).2

/-- Rational upper bound on the third-order remainder for a given raw partial.
Each shell's E is an upward bound for the exponential throughout the slab. -/
def tailBudget (p : ℕ) (a : Index) (U V Z : Box) (E : ℕ → ℚ) : ℚ :=
  ∑ m ∈ shells, ∑ k ∈ modes m,
    |ABG4.PeriodicInterval.weightQ m| * (coefficientBox p a m k).absMax *
      (((sqrtNatBox p m).absMax * Z.absMax+|(k.1:ℚ)| * U.absMax+|(k.2:ℚ)| * V.absMax)^3*E m/6)

theorem rawTail_le_budget (p : ℕ) (a : Index) {U V Z : Box} {du dv dz : ℝ}
    (hU : U.Has du) (hV : V.Has dv) (hZ : Z.Has dz)
    (E : ℕ → ℚ) (hE : ∀ m ∈ shells, 0 ≤ E m) :
    rawTail a du dv dz (fun m => E m) ≤ (tailBudget p a U V Z E : ℝ) := by
  simp only [rawTail, tailBudget, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
    Rat.cast_abs, Rat.cast_ofNat, Rat.cast_add, Rat.cast_intCast, ABG4.PeriodicInterval.weightQ_eq]
  apply sum_le_sum
  intro m hm
  apply sum_le_sum
  intro k _
  have hc := (coefficientBox p a m k).absMax_sound (coefficientBox_sound p a m k)
  have hr : |rate m| ≤ ((sqrtNatBox p m).absMax:ℝ) := by
    simpa only [rate, abs_neg] using (sqrtNatBox p m).absMax_sound (sqrtNatBox_sound p m)
  have hdZ : |rate m*dz| ≤ ((sqrtNatBox p m).absMax:ℝ)*Z.absMax := by
    rw [abs_mul]
    exact mul_le_mul hr (Z.absMax_sound hZ) (abs_nonneg _) ((abs_nonneg _).trans hr)
  have hdUV : |(k.1:ℝ)*du+(k.2:ℝ)*dv| ≤ |(k.1:ℝ)| *(U.absMax:ℝ)+|(k.2:ℝ)| *(V.absMax:ℝ) := by
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (U.absMax_sound hU) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (V.absMax_sound hV) (abs_nonneg _))
  have ht := add_le_add hdZ hdUV
  rw [← add_assoc] at ht
  have hEm : 0 ≤ (E m:ℝ) := by exact_mod_cast hE m hm
  have hC0 : 0 ≤ ((coefficientBox p a m k).absMax:ℝ) := (abs_nonneg _).trans hc
  gcongr

/-- The complete interval path from center enclosures and shell exponential
bounds to an enclosed raw partial at a point of the slab. -/
theorem centeredGridRawBox_sound (p i j : ℕ) {Z₀ : Box} {z : ℝ} (hz : Z₀.Has z)
    (E₀ : ℕ → Box) (hE₀ : ∀ m ∈ shells, (E₀ m).Has (Real.exp (rate m*z)))
    (a : Index) {U V Z : Box} {du dv dz : ℝ} (hU : U.Has du) (hV : V.Has dv) (hZ : Z.Has dz)
    (E : ℕ → ℚ)
    (hE : ∀ m ∈ shells, ∀ t ∈ Icc (0:ℝ) 1, Real.exp (rate m*z+(rate m*dz)*t) ≤ (E m:ℝ)) :
    ((centeredPolyBox p (centerRawBox p i j Z₀ E₀) a U V Z).widen (tailBudget p a U V Z E)).Has
      (raw a ((gridCenter i j).1+du,(gridCenter i j).2+dv) (z+dz)) := by
  apply centeredRawBox_sound p (centerRawBox_sound p i j hz E₀ hE₀) a hU hV hZ
    (fun m => E m) hE
  apply rawTail_le_budget p a hU hV hZ E
  intro m hm
  have h := (Real.exp_pos _).le.trans (hE m hm 0 (by norm_num))
  exact_mod_cast h

/-- A verified exponential at the slab's lower height also bounds the
exponential on every centered segment inside the slab. -/
theorem shellBound_of_lower (m : ℕ) {lo z dz : ℝ} (h₀ : lo ≤ z) (h₁ : lo ≤ z+dz)
    {B : Box} (hB : B.Has (Real.exp (rate m*lo))) :
    ∀ t ∈ Icc (0:ℝ) 1, Real.exp (rate m*z+(rate m*dz)*t) ≤ (B.hi:ℝ) := by
  intro t ht
  have ht₀ : 0 ≤ t := ht.1
  have ht₁ : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have h : lo ≤ z+dz*t := by
    nlinarith only [mul_nonneg ht₀ (sub_nonneg.mpr h₁), mul_nonneg ht₁ (sub_nonneg.mpr h₀)]
  have hr : rate m ≤ 0 := neg_nonpos.mpr (Real.sqrt_nonneg _)
  refine (Real.exp_le_exp.mpr ?_).trans hB.2
  convert mul_le_mul_of_nonpos_left h hr using 1
  ring

/-- The sign and slope comparisons on centered raw boxes give a real slab for
the unchanged potential, regardless of how the proposals were located. -/
theorem slab_of_centered_raw_enclosures {cell : Set Phase} {a b d : ℚ}
    {L U P : Box} (hab : a < b) (hd : 0 < d)
    (hL : ∀ q ∈ cell, L.Has (raw zero q (a:ℝ)))
    (hU : ∀ q ∈ cell, U.Has (raw zero q (b:ℝ)))
    (hP : ∀ q ∈ cell, ∀ z ∈ Icc (a:ℝ) (b:ℝ), P.Has (raw eZ q z))
    (h₀ : L.hi < 0) (h₁ : 0 < U.lo) (hs : d ≤ P.lo) :
    Slab cell (a:ℝ) (b:ℝ) (d:ℝ) := by
  refine ⟨by exact_mod_cast hab, by exact_mod_cast hd, ?_, ?_, ?_⟩
  · intro q hq
    rw [← raw_zero]
    exact (hL q hq).2.trans_lt (by exact_mod_cast h₀)
  · intro q hq
    rw [← raw_zero]
    exact (show (0:ℝ) < (U.lo:ℝ) by exact_mod_cast h₁).trans_le (hU q hq).1
  · intro q hq z hz
    rw [← (raw_first_coordinates q z).1]
    exact (show (d:ℝ) ≤ (P.lo:ℝ) by exact_mod_cast hs).trans (hP q hq z hz).1

end ABG4.JetCellCertificate
