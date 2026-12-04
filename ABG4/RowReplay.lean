module

public import ABG4.JetCellCertificate

@[expose] public section
namespace ABG4.RowReplay

open Set Finset
open scoped ContDiff
open ABG4.RealInterval ABG4.Periodic ABG4.ModalPartialJet ABG4.ImplicitJetInterval
  ABG4.JetCellCertificate

def q48 (n : ℤ) : ℚ := n/2^48

def dy (l u : ℤ) : Box := ⟨q48 l,q48 u⟩

def covers (A B : Box) : Prop := A.lo ≤ B.lo ∧ B.hi ≤ A.hi

instance (A B : Box) : Decidable (covers A B) :=
  inferInstanceAs (Decidable (A.lo ≤ B.lo ∧ B.hi ≤ A.hi))

theorem covers_sound {A B : Box} {x : ℝ} (h : covers A B) (hx : B.Has x) :
    A.Has x := hx.of_le h.1 h.2

structure Proposal where
  i : ℕ
  j : ℕ
  z : ℤ
  lo : ℤ
  hi : ℤ
  mlo : ℤ
  mhi : ℤ
deriving Repr

def Proposal.phaseCell (d : Proposal) : Set Phase :=
  {q | q.1-(gridCenter d.i d.j).1 ∈ Icc (-halfWidth) halfWidth ∧
    q.2-(gridCenter d.i d.j).2 ∈ Icc (-halfWidth) halfWidth}

def phaseIncrement : Box :=
  (⟨-(piBox.hi/1024),piBox.hi/1024⟩ : Box).round 48

theorem phaseIncrement_sound {x : ℝ} (h : x ∈ Icc (-halfWidth) halfWidth) :
    phaseIncrement.Has x := by
  apply Box.round_sound
  have hπ : halfWidth ≤ (piBox.hi/1024:ℚ) := by
    simpa only [halfWidth, Rat.cast_div, Rat.cast_ofNat] using
      div_le_div_of_nonneg_right piBox_sound.2 (by norm_num : (0:ℝ) ≤ 1024)
  refine ⟨?_,h.2.trans hπ⟩
  simpa only [Rat.cast_neg] using (neg_le_neg hπ).trans h.1

def Proposal.height (d : Proposal) : Box := dy d.lo d.hi

def Proposal.midpoint (d : Proposal) : Box := dy d.mlo d.mhi

def Proposal.deltaZ (d : Proposal) (Z : Box) : Box := Z.sub (point (q48 d.z))

def Proposal.rawBox (d : Proposal) (p : ℕ) (J : Index → Box) (E : ℕ → ℚ)
    (a : Index) (U V Z : Box) : Box :=
  let Z' := d.deltaZ Z
  ((centeredPolyBox p J a U V Z').widen (tailBudget p a U V Z' E)).round p

def Proposal.tileRaw (d : Proposal) (p : ℕ) (J : Index → Box) (E : ℕ → ℚ) (a : Index) : Box :=
  d.rawBox p J E a phaseIncrement phaseIncrement d.height

theorem Proposal.rawBox_sound (d : Proposal) (p : ℕ) (J : Index → Box)
    (hJ : ∀ a, (J a).Has (raw a (gridCenter d.i d.j) (q48 d.z))) (E : ℕ → ℚ)
    (hE : ∀ m ∈ shells, Real.exp (rate m*(q48 d.lo : ℝ)) ≤ (E m : ℝ))
    (hz₀ : (q48 d.lo:ℝ) ≤ q48 d.z)
    (a : Index) {U V Z : Box} {du dv z : ℝ} (hU : U.Has du) (hV : V.Has dv)
    (hZ : Z.Has z) (hz : (q48 d.lo:ℝ) ≤ z) :
    (d.rawBox p J E a U V Z).Has
      (raw a ((gridCenter d.i d.j).1+du,(gridCenter d.i d.j).2+dv) z) := by
  let dz : ℝ := z-(q48 d.z:ℝ)
  have hz' : (d.deltaZ Z).Has dz := Box.sub_sound hZ (point_sound (q48 d.z))
  have hEq : (q48 d.z:ℝ)+dz = z := by dsimp [dz]; ring
  have he (m : ℕ) (hm : m ∈ shells) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      Real.exp (rate m*(q48 d.z:ℝ)+(rate m*dz)*t) ≤ (E m:ℝ) := by
    have hB : (⟨0,E m⟩ : Box).Has (Real.exp (rate m*(q48 d.lo:ℝ))) :=
      ⟨by simpa only [Rat.cast_zero] using (Real.exp_pos _).le, hE m hm⟩
    exact shellBound_of_lower m hz₀ (hEq.symm ▸ hz) hB t ht
  have hb := centeredRawBox_sound p hJ a hU hV hz' (fun m => E m) he
    (rawTail_le_budget p a hU hV hz' E fun m hm => by
      exact_mod_cast (Real.exp_pos _).le.trans (hE m hm))
  rw [hEq] at hb
  exact Box.round_sound hb p

theorem Proposal.tileRaw_sound (d : Proposal) (p : ℕ) (J : Index → Box)
    (hJ : ∀ a, (J a).Has (raw a (gridCenter d.i d.j) (q48 d.z))) (E : ℕ → ℚ)
    (hE : ∀ m ∈ shells, Real.exp (rate m*(q48 d.lo : ℝ)) ≤ (E m : ℝ))
    (hz₀ : (q48 d.lo:ℝ) ≤ q48 d.z)
    (a : Index) {q : Phase} {z : ℝ} (hq : q ∈ d.phaseCell) (hz : d.height.Has z) :
    (d.tileRaw p J E a).Has (raw a q z) := by
  have h := d.rawBox_sound p J hJ E hE hz₀ a (phaseIncrement_sound hq.1)
    (phaseIncrement_sound hq.2) hz hz.1
  have eq : ((gridCenter d.i d.j).1+(q.1-(gridCenter d.i d.j).1),
      (gridCenter d.i d.j).2+(q.2-(gridCenter d.i d.j).2)) = q := by ext <;> ring
  rw [eq] at h
  exact h

/-- Replay the two slab endpoint checks and the lower vertical derivative
comparison from the shared center jets. -/
theorem Proposal.checkedSlab (d : Proposal) (p : ℕ) (J : Index → Box)
    (hJ : ∀ a, (J a).Has (raw a (gridCenter d.i d.j) (q48 d.z))) (E : ℕ → ℚ)
    (hE : ∀ m ∈ shells, Real.exp (rate m*(q48 d.lo : ℝ)) ≤ (E m : ℝ))
    (hCenter : d.lo ≤ d.z) (hwidth : d.lo < d.hi) (D : ℚ) (hD : 0 < D)
    (hL : (d.rawBox p J E zero phaseIncrement phaseIncrement (point (q48 d.lo))).hi < 0)
    (hU : 0 < (d.rawBox p J E zero phaseIncrement phaseIncrement (point (q48 d.hi))).lo)
    (hs : D ≤ (d.tileRaw p J E eZ).lo) :
    Slab d.phaseCell (q48 d.lo) (q48 d.hi) (D:ℝ) := by
  have h₀ : (q48 d.lo:ℝ) ≤ q48 d.z := by
    unfold q48
    push_cast
    gcongr
  have hW : q48 d.lo < q48 d.hi := by
    unfold q48
    gcongr
  apply slab_of_centered_raw_enclosures hW hD _ _ _ hL hU hs
  · intro q hq
    have h := d.rawBox_sound p J hJ E hE h₀ zero (phaseIncrement_sound hq.1)
      (phaseIncrement_sound hq.2) (point_sound (q48 d.lo)) le_rfl
    have eq : ((gridCenter d.i d.j).1+(q.1-(gridCenter d.i d.j).1),
        (gridCenter d.i d.j).2+(q.2-(gridCenter d.i d.j).2)) = q := by ext <;> ring
    simpa only [eq] using h
  · intro q hq
    have h := d.rawBox_sound p J hJ E hE h₀ zero (phaseIncrement_sound hq.1)
      (phaseIncrement_sound hq.2) (point_sound (q48 d.hi)) (Rat.cast_le.mpr hW.le)
    have eq : ((gridCenter d.i d.j).1+(q.1-(gridCenter d.i d.j).1),
        (gridCenter d.i d.j).2+(q.2-(gridCenter d.i d.j).2)) = q := by ext <;> ring
    simpa only [eq] using h
  · intro q hq z hz
    exact d.tileRaw_sound p J hJ E hE h₀ eZ hq (show d.height.Has z from ⟨hz.1,hz.2⟩)

/-- The midpoint bracket certifies the root of the very same slab, rather
than an independently selected crossing. -/
theorem Proposal.checkedMidpoint (d : Proposal) (p : ℕ) (J : Index → Box)
    (hJ : ∀ a, (J a).Has (raw a (gridCenter d.i d.j) (q48 d.z))) (E : ℕ → ℚ)
    (hE : ∀ m ∈ shells, Real.exp (rate m*(q48 d.lo : ℝ)) ≤ (E m : ℝ))
    (hCenter : (q48 d.lo:ℝ) ≤ q48 d.z)
    {slope t : ℝ} (S : Slab d.phaseCell (q48 d.lo) (q48 d.hi) slope)
    (ht : d.height.Has t) (hz : G (gridCenter d.i d.j) t = 0)
    (hL : d.height.Has (q48 d.mlo)) (hU : d.height.Has (q48 d.mhi))
    (hGL : (d.rawBox p J E zero (point 0) (point 0) (point (q48 d.mlo))).hi < 0)
    (hGU : 0 < (d.rawBox p J E zero (point 0) (point 0) (point (q48 d.mhi))).lo) :
    d.midpoint.Has t := by
  have hq : gridCenter d.i d.j ∈ d.phaseCell := by
    have h : (0:ℝ) ∈ Icc (-halfWidth) halfWidth := ⟨by linarith [halfWidth_pos],halfWidth_pos.le⟩
    simpa [Proposal.phaseCell] using And.intro h h
  have ho : (point 0).Has (0:ℝ) := by simpa only [Rat.cast_zero] using point_sound 0
  have hGLbox := d.rawBox_sound p J hJ E hE hCenter zero ho ho (point_sound (q48 d.mlo)) hL.1
  have hGUbox := d.rawBox_sound p J hJ E hE hCenter zero ho ho (point_sound (q48 d.mhi)) hU.1
  simp only [add_zero, Prod.mk.eta, raw_zero] at hGLbox
  simp only [add_zero, Prod.mk.eta, raw_zero] at hGUbox
  have h₀ : G (gridCenter d.i d.j) (q48 d.mlo) < 0 := hGLbox.2.trans_lt (by exact_mod_cast hGL)
  have h₁ := (show (0:ℝ) < ((d.rawBox p J E zero (point 0) (point 0)
    (point (q48 d.mhi))).lo : ℝ) by exact_mod_cast hGU).trans_le hGUbox.1
  exact Ioo_subset_Icc_self (midpoint_same_slab S hq ht hz hL hU h₀ h₁)

end ABG4.RowReplay
