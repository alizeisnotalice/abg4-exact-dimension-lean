module

public import ABG4.RealInterval
public import ABG4.PeriodicGenerator

@[expose] public section

namespace ABG4.PeriodicInterval
open Finset Set
open scoped ContDiff
open ABG4.RealInterval
open ABG4.Periodic (Phase G vertical Slab shells modes weight phaseMode)

def weightQ (m : ℕ) : ℚ := ((ABG4.Periodic.numerator m : ℚ) / 10000000) / (modes m).card

theorem weightQ_eq (m : ℕ) : (weightQ m : ℝ) = weight m := by
  simp only [weightQ, weight, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat, Rat.cast_natCast]

/-- Reduce a full phase-cell angle by a proposed integer multiple of 2π.
The range check below verifies that the chosen shift is valid. -/
def angleArg (U V : Box) (k : ℤ × ℤ) (shift : ℤ) : Box :=
  (((point k.1).mul U).add ((point k.2).mul V)).sub ((point (2*(shift:ℚ))).mul piBox)

def expArg (p : ℕ) (Z : Box) (m : ℕ) : Box := (sqrtNatBox p m).neg.mul Z

theorem expArg_sound {Z : Box} {z : ℝ} (hz : Z.Has z) (p m : ℕ) :
    (expArg p Z m).Has (-Real.sqrt (m:ℝ)*z) :=
  Box.mul_sound (Box.neg_sound (sqrtNatBox_sound p m)) hz

theorem angleArg_sound {U V : Box} {q : Phase} (hu : U.Has q.1) (hv : V.Has q.2)
    (k : ℤ × ℤ) (s : ℤ) :
    (angleArg U V k s).Has ((k.1:ℝ)*q.1+(k.2:ℝ)*q.2-(s:ℝ)*(2*Real.pi)) := by
  have h := Box.sub_sound
    (Box.add_sound (Box.mul_sound (point_sound (k.1:ℚ)) hu)
      (Box.mul_sound (point_sound (k.2:ℚ)) hv))
    (Box.mul_sound (point_sound (2*(s:ℚ))) piBox_sound)
  have E : (↑(k.1:ℚ):ℝ)*q.1+(↑(k.2:ℚ):ℝ)*q.2-(↑(2*(s:ℚ)):ℝ)*Real.pi =
      (k.1:ℝ)*q.1+(k.2:ℝ)*q.2-(s:ℝ)*(2*Real.pi) := by push_cast; ring
  rw [← E]
  exact h

/-- The periodic trigonometric factor admits the enclosure after any shifts
that pass the rational range check. -/
theorem cosine_mode_sound {U V : Box} {q : Phase} (hu : U.Has q.1) (hv : V.Has q.2)
    (p : ℕ) (k : ℤ × ℤ) (s : ℤ) (h : (angleArg U V k s).absMax ≤ 4) :
    (cosBox p (angleArg U V k s)).Has (Real.cos ((k.1:ℝ)*q.1+(k.2:ℝ)*q.2)) := by
  have H := cosBox_sound (angleArg_sound hu hv k s) p h
  rw [Real.cos_sub_int_mul_two_pi] at H
  exact H

theorem sine_mode_sound {U V : Box} {q : Phase} (hu : U.Has q.1) (hv : V.Has q.2)
    (p : ℕ) (k : ℤ × ℤ) (s : ℤ) (h : (angleArg U V k s).absMax ≤ 4) :
    (sinBox p (angleArg U V k s)).Has (Real.sin ((k.1:ℝ)*q.1+(k.2:ℝ)*q.2)) := by
  have H := sinBox_sound (angleArg_sound hu hv k s) p h
  rw [Real.sin_sub_int_mul_two_pi] at H
  exact H

def ExponentsOK (p : ℕ) (Z : Box) : Prop :=
  ∀ m ∈ shells, (expArg p Z m).absMax ≤ 32

def AnglesOK (U V : Box) (shift : (ℤ × ℤ) → ℤ) : Prop :=
  ∀ m ∈ shells, ∀ k ∈ modes m, (angleArg U V k (shift k)).absMax ≤ 4

instance (p : ℕ) (Z : Box) : Decidable (ExponentsOK p Z) :=
  inferInstanceAs (Decidable (∀ m ∈ shells, (expArg p Z m).absMax ≤ 32))

instance (U V : Box) (shift : (ℤ × ℤ) → ℤ) : Decidable (AnglesOK U V shift) :=
  inferInstanceAs (Decidable (∀ m ∈ shells, ∀ k ∈ modes m,
    (angleArg U V k (shift k)).absMax ≤ 4))

def shellModes (p : ℕ) (U V Z : Box) (shift : (ℤ × ℤ) → ℤ) (m : ℕ) : (ℤ × ℤ) → Box :=
  let E := expBox p (expArg p Z m)
  fun k => (E.mul (cosBox p (angleArg U V k (shift k)))).round p

theorem shellModes_sound {U V Z : Box} {q : Phase} {z : ℝ}
    (hu : U.Has q.1) (hv : V.Has q.2) (hz : Z.Has z)
    {p : ℕ} {s : (ℤ × ℤ) → ℤ} (hE : ExponentsOK p Z) (hA : AnglesOK U V s)
    {m : ℕ} (hm : m ∈ shells) {k : ℤ × ℤ} (hk : k ∈ modes m) :
    (shellModes p U V Z s m k).Has (phaseMode k m q z) :=
  Box.round_sound (Box.mul_sound (expBox_sound (expArg_sound hz p m) p (hE m hm))
    (cosine_mode_sound hu hv p k (s k) (hA m hm k hk))) p

def potentialBox (p : ℕ) (U V Z : Box) (s : (ℤ × ℤ) → ℤ) : Box :=
  let osc := sumBox shells fun m =>
    let modesBox := shellModes p U V Z s m
    sumBox (modes m) fun k => ((point (weightQ m)).mul (modesBox k)).round p
  ((Z.sub (point (523/500))).add osc).round p

theorem potentialBox_sound {U V Z : Box} {q : Phase} {z : ℝ}
    (hu : U.Has q.1) (hv : V.Has q.2) (hz : Z.Has z)
    {p : ℕ} {s : (ℤ × ℤ) → ℤ} (hE : ExponentsOK p Z) (hA : AnglesOK U V s) :
    (potentialBox p U V Z s).Has (G q z) := by
  unfold potentialBox G
  apply Box.round_sound
  refine Box.add_sound ?_ (sumBox_sound fun m hm => sumBox_sound fun k hk => ?_)
  · exact Box.sub_sound hz (by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using point_sound (523/500:ℚ))
  · rw [← weightQ_eq]
    exact Box.round_sound (Box.mul_sound (point_sound (weightQ m))
      (shellModes_sound hu hv hz hE hA hm hk)) p

def verticalBox (p : ℕ) (U V Z : Box) (s : (ℤ × ℤ) → ℤ) : Box :=
  let osc := sumBox shells fun m =>
    let modesBox := shellModes p U V Z s m
    let negRate := (sqrtNatBox p m).neg
    sumBox (modes m) fun k => ((point (weightQ m)).mul (negRate.mul (modesBox k))).round p
  ((point 1).add osc).round p

theorem verticalBox_sound {U V Z : Box} {q : Phase} {z : ℝ}
    (hu : U.Has q.1) (hv : V.Has q.2) (hz : Z.Has z)
    {p : ℕ} {s : (ℤ × ℤ) → ℤ} (hE : ExponentsOK p Z) (hA : AnglesOK U V s) :
    (verticalBox p U V Z s).Has (vertical q z) := by
  rw [ABG4.Periodic.vertical_eq_sum]
  unfold verticalBox
  apply Box.round_sound
  refine Box.add_sound (by exact_mod_cast point_sound 1) (sumBox_sound fun m hm => sumBox_sound fun k hk => ?_)
  rw [← weightQ_eq]
  exact Box.round_sound (Box.mul_sound (point_sound (weightQ m))
    (Box.mul_sound (Box.neg_sound (sqrtNatBox_sound p m))
      (shellModes_sound hu hv hz hE hA hm hk))) p

/-- Direct but potentially wide first-jet certificate on a phase rectangle.
The only certificate inputs are proposed rational bounds and integer shifts. -/
theorem slab_of_boxes {p : ℕ} {U V : Box} {a b d : ℚ} {s : (ℤ × ℤ) → ℤ}
    (hab : a < b) (hd : 0 < d)
    (hA : AnglesOK U V s)
    (hE₀ : ExponentsOK p (point a)) (hE₁ : ExponentsOK p (point b))
    (hEZ : ExponentsOK p ⟨a,b⟩)
    (h₀ : (potentialBox p U V (point a) s).hi < 0)
    (h₁ : 0 < (potentialBox p U V (point b) s).lo)
    (hD : d ≤ (verticalBox p U V ⟨a,b⟩ s).lo) :
    Slab {q : Phase | U.Has q.1 ∧ V.Has q.2} (a:ℝ) (b:ℝ) (d:ℝ) := by
  refine ⟨by exact_mod_cast hab, by exact_mod_cast hd, ?_, ?_, ?_⟩
  · rintro q ⟨hu,hv⟩
    exact (potentialBox_sound hu hv (point_sound a) hE₀ hA).2.trans_lt (by exact_mod_cast h₀)
  · rintro q ⟨hu,hv⟩
    exact (show (0:ℝ) < ((potentialBox p U V (point b) s).lo:ℝ) by exact_mod_cast h₁).trans_le
      (potentialBox_sound hu hv (point_sound b) hE₁ hA).1
  · rintro q ⟨hu,hv⟩ z hz
    exact (show (d:ℝ) ≤ ((verticalBox p U V ⟨a,b⟩ s).lo:ℝ) by exact_mod_cast hD).trans
      (verticalBox_sound hu hv (show (⟨a,b⟩ : Box).Has z from ⟨hz.1,hz.2⟩) hEZ hA).1

/-- Rational enlargement of the first phase-coordinate interval in R42. -/
def firstPhase : Box := ⟨0,piBox.hi/512⟩

theorem firstPhase_sound {x : ℝ} (hx : x ∈ Icc 0 (2*ABG4.Periodic.halfWidth)) :
    firstPhase.Has x := by
  refine ⟨by simpa [firstPhase] using hx.1, hx.2.trans ?_⟩
  have h := piBox_sound.2
  change 2*(Real.pi/1024) ≤ (↑(piBox.hi/512 : ℚ) : ℝ)
  push_cast
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 12000 in
/-- A full first-cell slab for the R42 seed, including the sides and corners.
The comparisons are evaluated on the exact rational boxes by the kernel. -/
theorem firstCell_slab :
    Slab (Icc 0 (2*ABG4.Periodic.halfWidth) ×ˢ Icc 0 (2*ABG4.Periodic.halfWidth))
      (1/200) (1/50) (1/4) := by
  have h := slab_of_boxes (p := 48) (U := firstPhase) (V := firstPhase)
    (a := 1/200) (b := 1/50) (d := 1/4) (s := fun _ => 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hcell (q : Phase) :
      q ∈ Icc 0 (2*ABG4.Periodic.halfWidth) ×ˢ Icc 0 (2*ABG4.Periodic.halfWidth) →
        firstPhase.Has q.1 ∧ firstPhase.Has q.2 :=
    fun hq => ⟨firstPhase_sound hq.1, firstPhase_sound hq.2⟩
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro q hq
    simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using h.lower q (hcell q hq)
  · intro q hq
    simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using h.upper q (hcell q hq)
  · intro q hq z hz
    simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using
      h.slope q (hcell q hq) z (by simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using hz)

theorem firstCell_exists_unique (q : Phase)
    (hq : q ∈ Icc 0 (2*ABG4.Periodic.halfWidth) ×ˢ Icc 0 (2*ABG4.Periodic.halfWidth)) :
    ∃! z, z ∈ Ioo (1/200 : ℝ) (1/50) ∧ G q z = 0 := by
  obtain ⟨z, hz, hG⟩ := firstCell_slab.exists_root hq
  refine ⟨z, ⟨hz,hG⟩, ?_⟩
  intro y hy
  exact (firstCell_slab.mono hq).injOn (Ioo_subset_Icc_self hy.1) (Ioo_subset_Icc_self hz)
    (hy.2.trans hG.symm)

/-- Exact horizontal directional derivative needed by the physical Q formula. -/
theorem horizontal_eq_sum (q v : Phase) (z : ℝ) :
    ABG4.Periodic.directional (v,0) q z = ∑ m ∈ shells, ∑ k ∈ modes m,
      weight m * (Real.exp (-Real.sqrt (m:ℝ)*z) *
        (-((k.1:ℝ)*v.1+(k.2:ℝ)*v.2) * Real.sin ((k.1:ℝ)*q.1+(k.2:ℝ)*q.2))) := by
  let f (t : ℝ) : Phase × ℝ := ((q.1+v.1*t,q.2+v.2*t),z)
  have ha (a b : ℝ) : HasDerivAt (fun t : ℝ => a+b*t) b 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul b).const_add a
  have hf : HasDerivAt f (v,0) 0 :=
    ((ha q.1 v.1).prodMk (ha q.2 v.2)).prodMk (hasDerivAt_const 0 z)
  have hf₀ : f 0 = (q,z) := by simp [f]
  have hG : HasDerivAt (fun t : ℝ => G (f t).1 z)
      (ABG4.Periodic.directional (v,0) q z) 0 := by
    have hd := (ABG4.Periodic.G_smooth (n := 1)).differentiable (by norm_num) (f 0)
    simpa only [f, hf₀, Function.comp_def, ABG4.Periodic.directional] using
      hd.hasFDerivAt.comp_hasDerivAt 0 hf
  apply hG.unique
  unfold G
  apply HasDerivAt.const_add (z - 523/500 : ℝ)
  refine HasDerivAt.fun_sum fun m _ => HasDerivAt.fun_sum fun k _ => ?_
  have H := (((ha q.1 v.1).const_mul (k.1:ℝ)).add ((ha q.2 v.2).const_mul (k.2:ℝ))).cos
  convert (H.const_mul (Real.exp (-Real.sqrt (m:ℝ)*z))).const_mul (weight m) using 1
  · rfl
  · simp only [Pi.add_apply, mul_zero, add_zero]
    ring

/-- For integer coordinate directions the exact modal multipliers are
rational integers, and the sine table is shared with the cosine table. -/
def horizontalBox (p : ℕ) (U V Z : Box) (s : (ℤ × ℤ) → ℤ) (direction : ℤ × ℤ) : Box :=
  (sumBox shells fun m =>
    let E := expBox p (expArg p Z m)
    sumBox (modes m) fun k =>
      let d : ℤ := -(k.1*direction.1+k.2*direction.2)
      let S := sinBox p (angleArg U V k (s k))
      (((point (weightQ m)).mul (E.mul ((point d).mul S)))).round p).round p

theorem horizontalBox_sound {U V Z : Box} {q : Phase} {z : ℝ}
    (hu : U.Has q.1) (hv : V.Has q.2) (hz : Z.Has z)
    {p : ℕ} {s : (ℤ × ℤ) → ℤ} (hE : ExponentsOK p Z) (hA : AnglesOK U V s)
    (v : ℤ × ℤ) :
    (horizontalBox p U V Z s v).Has
      (ABG4.Periodic.directional (((v.1:ℝ),(v.2:ℝ)),0) q z) := by
  rw [horizontal_eq_sum]
  unfold horizontalBox
  apply Box.round_sound
  refine sumBox_sound fun m hm => sumBox_sound fun k hk => ?_
  rw [← weightQ_eq]
  have h := Box.round_sound (Box.mul_sound (point_sound (weightQ m))
    (Box.mul_sound (expBox_sound (expArg_sound hz p m) p (hE m hm))
      (Box.mul_sound (point_sound (↑(-(k.1*v.1+k.2*v.2)):ℚ))
        (sine_mode_sound hu hv p k (s k) (hA m hm k hk))))) p
  simpa only [Rat.cast_intCast, Rat.cast_neg, Rat.cast_add, Rat.cast_mul,
    Int.cast_neg, Int.cast_add, Int.cast_mul] using h

def powerBox (p : ℕ) (U V Z : Box) (s : (ℤ × ℤ) → ℤ) : Box :=
  let D := verticalBox p U V Z s
  let X := horizontalBox p U V Z s (1,0)
  let Y := horizontalBox p U V Z s (0,1)
  ((D.sq.add (X.sub (Y.mul (point (1/2)))).sq).add
    ((point (3/4)).mul Y.sq)).round p

theorem powerBox_sound {U V Z : Box} {q : Phase} {z : ℝ}
    (hu : U.Has q.1) (hv : V.Has q.2) (hz : Z.Has z)
    {p : ℕ} {s : (ℤ × ℤ) → ℤ} (hE : ExponentsOK p Z) (hA : AnglesOK U V s) :
    (powerBox p U V Z s).Has (ABG4.Periodic.Q q z) := by
  unfold powerBox ABG4.Periodic.Q
  apply Box.round_sound
  have hD := Box.sq_sound (verticalBox_sound hu hv hz hE hA)
  have hX : (horizontalBox p U V Z s (1,0)).Has (ABG4.Periodic.phaseU q z) := by
    simpa only [ABG4.Periodic.phaseU, Int.cast_one, Int.cast_zero] using
      horizontalBox_sound hu hv hz hE hA (1,0)
  have hY : (horizontalBox p U V Z s (0,1)).Has (ABG4.Periodic.phaseV q z) := by
    simpa only [ABG4.Periodic.phaseV, Int.cast_one, Int.cast_zero] using
      horizontalBox_sound hu hv hz hE hA (0,1)
  have hHalf : ((point (1/2:ℚ))).Has (1/2 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using point_sound (1/2:ℚ)
  have h34 : ((point (3/4:ℚ))).Has (3/4 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using point_sound (3/4:ℚ)
  rw [div_eq_mul_one_div (ABG4.Periodic.phaseV q z) 2]
  exact Box.add_sound (Box.add_sound hD (Box.sq_sound (Box.sub_sound hX
    (Box.mul_sound hY hHalf)))) (Box.mul_sound h34 (Box.sq_sound hY))

def densityBox (p : ℕ) (U V Z : Box) (s : (ℤ × ℤ) → ℤ) (loExp hiExp : ℤ) : Box :=
  let D := verticalBox p U V Z s
  let W := powerBox p U V Z s
  let L := logBox p 22 W loExp hiExp
  (((((W.mul L).div D).sub W).add (point 1)).mul (point (1/2))).round p

/-- A midpoint height enclosure may come from any certified root solver.
This theorem encloses exactly the compensated density integrated by Lean. -/
theorem densityBox_sound {U V Z : Box} {T : Phase → ℝ} {q : Phase}
    (hu : U.Has q.1) (hv : V.Has q.2) (hz : Z.Has (T q))
    {p : ℕ} {s : (ℤ × ℤ) → ℤ} (hE : ExponentsOK p Z) (hA : AnglesOK U V s)
    (hD : 0 < (verticalBox p U V Z s).lo)
    {l u : ℤ} (hl₀ : 1 ≤ mantissa (powerBox p U V Z s).lo l)
    (hl₁ : mantissa (powerBox p U V Z s).lo l ≤ 2)
    (hu₀ : 1 ≤ mantissa (powerBox p U V Z s).hi u)
    (hu₁ : mantissa (powerBox p U V Z s).hi u ≤ 2) :
    (densityBox p U V Z s l u).Has (ABG4.Periodic.H T q) := by
  unfold densityBox ABG4.Periodic.H
  have hW := powerBox_sound hu hv hz hE hA
  have hL := logBox_sound hW p 22 hl₀ hl₁ hu₀ hu₁
  have hDiv := Box.div_sound (Box.mul_sound hW hL) (verticalBox_sound hu hv hz hE hA)
    (Or.inl hD)
  have hOne : (point 1).Has (1:ℝ) := by exact_mod_cast point_sound 1
  have hHalf : (point (1/2:ℚ)).Has (1/2 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using point_sound (1/2:ℚ)
  dsimp only
  simp only [div_eq_mul_inv, one_mul] at hHalf ⊢
  rw [div_eq_mul_inv] at hDiv
  exact Box.round_sound (Box.mul_sound (Box.add_sound (Box.sub_sound hDiv hW) hOne) hHalf) p

end ABG4.PeriodicInterval
