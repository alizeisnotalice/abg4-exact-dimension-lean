module

public import ABG4.FixedCharacterGrid
public import ABG4.QuantizedHeightExpPair
public import ABG4.FixedHessianReplay

@[expose] public section
namespace ABG4.SlopeBlockReplay
open Set
open ABG4.RealInterval ABG4.DyadicInterval ABG4.QuantizedHeightExp
  ABG4.FixedCharacterPair ABG4.FixedCharacterTable ABG4.SparseShellMoment
  ABG4.ShellMomentReplay ABG4.Periodic ABG4.ModalPartialJet ABG4.PeriodicInterval
  ABG4.RowReplay ABG4.ResiduePhaseSum

abbrev p : ℕ := 80

def modalCharacter (i j : ℕ) (k : ℤ × ℤ) : FixedComplex p :=
  characterBox anchor (PhaseTable.rawIndex i j k : Residue)

def angleMoment (m : ℕ) (uv : HorizontalOrder) (i j : ℕ) : Fixed p :=
  fixedMoment (fun k => (modalCharacter i j k).re) (fun k => (modalCharacter i j k).im) m uv

theorem angleMoment_sound (m : ℕ) (uv : HorizontalOrder) (i j : ℕ) :
    (angleMoment m uv i j).Has (moment m uv (gridCenter i j)) := by
  apply fixedMoment_sound
  intro k _
  have h := characterBox_sound anchor_sound (PhaseTable.rawIndex i j k : Residue)
  simp only [character_intCast, FixedComplex.Has, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] at h
  simpa only [← PhaseTable.gridAngle_eq, modalCharacter, angle] using h

def rateBox (m : ℕ) : Fixed p := fromBox p (sqrtNatBox p m).neg

theorem rateBox_sound (m : ℕ) : (rateBox m).Has (rate m) :=
  fromBox_sound p (Box.neg_sound (sqrtNatBox_sound p m))

theorem shell_rate_bound {m : ℕ} (hm : m ∈ shells) : |rate m| ≤ 8 :=
  rate_abs_le_eight m (by
    have h : ∀ n ∈ shells, n ≤ 64 := by decide +kernel
    exact h m hm)

def decay (h : ℤ) (m : ℕ) : Fixed p := quantizedExp (rateBox m) (q48 h)

theorem decay_sound {h : ℤ} (hh : 0 ≤ h) {m : ℕ} (hm : m ∈ shells) :
    (decay h m).Has (Real.exp (rate m*(q48 h : ℝ))) := by
  apply quantizedExp_sound (rateBox_sound m) (shell_rate_bound hm)
  unfold q48
  exact div_nonneg (by exact_mod_cast hh) (by positivity)

def centerModel (d : Proposal) (a : Index) : Fixed p :=
  fixedJoin (point (q48 d.z)) (fun m uv => angleMoment m uv d.i d.j)
    (fixedHeightFactor (fun m => fixedPoint p (weightQ m)) (decay d.z) rateBox) a

theorem centerModel_sound (d : Proposal) (hz : 0 ≤ d.z) (a : Index) :
    (centerModel d a).Has (raw a (gridCenter d.i d.j) (q48 d.z : ℝ)) :=
  fixedJoin_sound (point_sound (q48 d.z)) _ _ a
    (fun m _ => angleMoment_sound m (a.u,a.v) d.i d.j)
    (fun m hm => fixedHeightFactor_sound _ _ _ m a.z
      (by simpa only [weightQ_eq] using fixedPoint_sound p (weightQ m))
      (decay_sound hz hm) (rateBox_sound m))

def lowerModel (d : Proposal) (m : ℕ) : ℚ := (decay d.lo m).toBox.hi

theorem lowerModel_sound (d : Proposal) (hl : 0 ≤ d.lo) (m : ℕ) (hm : m ∈ shells) :
    Real.exp (rate m*(q48 d.lo : ℝ)) ≤ (lowerModel d m : ℝ) :=
  (Fixed.toBox_sound (decay_sound hl hm)).2

def horizontalSquared (U V : Box) : Box :=
  (U.sub ((point (1/2)).mul V)).sq.add ((point (3/4)).mul V.sq)

theorem horizontalSquared_sound {U V : Box} {u v : ℝ} (hU : U.Has u) (hV : V.Has v) :
    (horizontalSquared U V).Has ((u-v/2)^2 + (3/4)*v^2) := by
  have h := Box.add_sound
    (Box.sq_sound (Box.sub_sound hU (Box.mul_sound (point_sound (1/2)) hV)))
    (Box.mul_sound (point_sound (3/4)) (Box.sq_sound hV))
  unfold horizontalSquared
  convert h using 2 <;> push_cast <;> ring

/-- A certificate has a centered residual, a positive vertical lower
bound on the full slab, and a strict bound on the Euclidean graph slope. -/
structure Result (d : Proposal) (D : ℚ) : Prop where
  positive_height : 0 < (q48 d.lo : ℝ)
  slab : Slab d.phaseCell (q48 d.lo) (q48 d.hi) (D : ℝ)
  slope : ∀ q ∈ d.phaseCell, ∀ z, d.height.Has z →
    ((phaseU q z-phaseV q z/2)^2+(3/4)*phaseV q z^2)/(vertical q z)^2 < (79/100 : ℝ)^2

def residual (d : Proposal) (J : Index → Box) (E : ℕ → ℚ) : ℚ :=
  (d.rawBox p J E zero phaseIncrement phaseIncrement (point (q48 d.z))).absMax

def verticalLo (d : Proposal) (J : Index → Box) (E : ℕ → ℚ) : ℚ :=
  (d.tileRaw p J E eZ).lo

def horizontalHi (d : Proposal) (J : Index → Box) (E : ℕ → ℚ) : ℚ :=
  (horizontalSquared (d.tileRaw p J E eU) (d.tileRaw p J E eV)).hi

def Accepts (d : Proposal) (J : Index → Box) (E : ℕ → ℚ) : Prop :=
  let v := verticalLo d J E
  let r := residual d J E
  0 < d.lo ∧ d.lo < d.z ∧ d.z < d.hi ∧
    0 < v ∧ r < v * (q48 d.z-q48 d.lo) ∧ r < v * (q48 d.hi-q48 d.z) ∧
    horizontalHi d J E < (79/100 : ℚ)^2*v^2

instance (d : Proposal) (J : Index → Box) (E : ℕ → ℚ) : Decidable (Accepts d J E) := by
  unfold Accepts
  infer_instance

theorem accepts_sound (d : Proposal) (J : Index → Box) (E : ℕ → ℚ)
    (hJ : ∀ a, (J a).Has (raw a (gridCenter d.i d.j) (q48 d.z)))
    (hE : ∀ m ∈ shells, Real.exp (rate m*(q48 d.lo : ℝ)) ≤ (E m : ℝ))
    (h : Accepts d J E) : Result d (verticalLo d J E) := by
  rcases h with ⟨hl,hC,hH,hv,hlo,hhi,hs⟩
  have hl' : 0 < (q48 d.lo : ℝ) := by
    unfold q48
    push_cast
    exact div_pos (by exact_mod_cast hl) (by positivity)
  have hC' : (q48 d.lo : ℝ) < q48 d.z := by
    unfold q48
    push_cast
    gcongr
  have hH' : (q48 d.z : ℝ) < q48 d.hi := by
    unfold q48
    push_cast
    gcongr
  have hv' : 0 < (verticalLo d J E : ℝ) := by exact_mod_cast hv
  have lowerV {q : Phase} {z : ℝ} (hq : q ∈ d.phaseCell) (hz : d.height.Has z) :
      (verticalLo d J E : ℝ) ≤ vertical q z := by
    simpa only [verticalLo, (raw_first_coordinates q z).1] using
      (d.tileRaw_sound p J hJ E hE hC'.le eZ hq hz).1
  refine ⟨hl', ?_, ?_⟩
  · apply slab_of_residual hC' hH' hv' (e := (residual d J E : ℝ))
    · intro q hq
      have hb := d.rawBox_sound p J hJ E hE hC'.le zero (phaseIncrement_sound hq.1)
        (phaseIncrement_sound hq.2) (point_sound (q48 d.z)) hC'.le
      have eq : ((gridCenter d.i d.j).1+(q.1-(gridCenter d.i d.j).1),
          (gridCenter d.i d.j).2+(q.2-(gridCenter d.i d.j).2)) = q := by ext <;> ring
      rw [eq, raw_zero] at hb
      exact Box.absMax_sound hb
    · exact_mod_cast hlo
    · exact_mod_cast hhi
    · exact fun q hq z hz => lowerV hq hz
  · intro q hq z hz
    have hU := d.tileRaw_sound p J hJ E hE hC'.le eU hq hz
    have hV := d.tileRaw_sound p J hJ E hE hC'.le eV hq hz
    have hN : (phaseU q z-phaseV q z/2)^2+(3/4)*phaseV q z^2 ≤ (horizontalHi d J E : ℝ) :=
      by simpa only [horizontalHi, (raw_first_coordinates q z).2.1,
        (raw_first_coordinates q z).2.2] using (horizontalSquared_sound hU hV).2
    have hS : (horizontalHi d J E : ℝ) < (79/100 : ℝ)^2*(verticalLo d J E : ℝ)^2 := by
      simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using
        (Rat.cast_lt (K := ℝ).mpr hs)
    have hD := lowerV hq hz
    apply (div_lt_iff₀ (sq_pos_of_pos (hv'.trans_le hD))).2
    calc
      _ ≤ (horizontalHi d J E : ℝ) := hN
      _ < (79/100 : ℝ)^2*(verticalLo d J E : ℝ)^2 := hS
      _ ≤ (79/100 : ℝ)^2*(vertical q z)^2 := by gcongr

end ABG4.SlopeBlockReplay
