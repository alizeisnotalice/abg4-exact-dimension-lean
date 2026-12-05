module

public import ABG4.FixedR42Center
public import ABG4.FixedCenteredRaw
public import ABG4.R42FourthQuadrature

@[expose] public section
namespace ABG4.FixedR42Cell
open Set
open ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42Center ABG4.FixedCenteredRaw
  ABG4.ModalPartialJet ABG4.MaterializedPhase256 ABG4.Periodic ABG4.RowReplay
  ABG4.R42FourthQuadrature ABG4.JetCellCertificate

noncomputable def phaseCell (d : Proposal) : Set Phase :=
  {q | q.1-(center d.i d.j).1 ∈ Icc (-radius) radius ∧
    q.2-(center d.i d.j).2 ∈ Icc (-radius) radius}

def offset : Fixed precision := ⟨-14835751850141947581238,14835751850141947581238⟩

theorem offset_sound {x : ℝ} (hx : x ∈ Icc (-radius) radius) : offset.Has x := by
  have hπ := Real.pi_lt_d20.le
  change (-(Real.pi/256)) ≤ x ∧ x ≤ Real.pi/256 at hx
  norm_num [offset, Fixed.Has, denom]
  constructor <;> linarith [hx.1,hx.2]

def wholeDepth (d : Proposal) : Fixed precision :=
  ⟨(exact48 (d.lo-d.z)).lo,(exact48 (d.hi-d.z)).hi⟩

theorem exact48_eq (z : ℤ) : ((exact48 z).lo : ℝ) = (q48 z : ℝ)*(denom precision : ℝ) :=
  le_antisymm (exact48_sound z).1 (exact48_sound z).2

theorem q48_difference (a b : ℤ) : (q48 (a-b) : ℝ) = (q48 a : ℝ) - (q48 b : ℝ) := by
  simp only [q48, Rat.cast_div, Rat.cast_sub, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat, Int.cast_sub]
  ring

theorem wholeDepth_sound (d : Proposal) {z : ℝ} (hz : z ∈ Icc (q48 d.lo : ℝ) (q48 d.hi)) :
    (wholeDepth d).Has (z-(q48 d.z : ℝ)) := by
  unfold wholeDepth DyadicInterval.Fixed.Has
  change ((exact48 (d.lo-d.z)).lo : ℝ) ≤ _ ∧ _ ≤ ((exact48 (d.hi-d.z)).lo : ℝ)
  simp only [exact48_eq, q48_difference]
  exact ⟨mul_le_mul_of_nonneg_right (sub_le_sub_right hz.1 _) (denom_real_pos _).le,
    mul_le_mul_of_nonneg_right (sub_le_sub_right hz.2 _) (denom_real_pos _).le⟩

def rawFixed (J : Index → Fixed precision) (E : ℕ → Fixed precision)
    (a : Index) (U V Z : Fixed precision) : Fixed precision :=
  enclosure J (prepareTail rateInput weightInput E U V Z) a U V Z

theorem rawFixed_sound (d : Proposal) (J : Index → Fixed precision) (E : ℕ → Fixed precision)
    (hc : ∀ a, (J a).Has (raw a (center d.i d.j) (q48 d.z : ℝ)))
    (he : ∀ m ∈ shellList, (E m).Has (Real.exp (rate m*(q48 d.lo : ℝ))))
    (hl : (q48 d.lo : ℝ) ≤ q48 d.z)
    (a : Index) {U V Z : Fixed precision} {du dv z : ℝ}
    (hU : U.Has du) (hV : V.Has dv) (hZ : Z.Has (z-(q48 d.z : ℝ)))
    (hz : (q48 d.lo : ℝ) ≤ z) :
    (rawFixed J E a U V Z).Has (raw a ((center d.i d.j).1+du,(center d.i d.j).2+dv) z) := by
  have hEq : (q48 d.z : ℝ) + (z-(q48 d.z : ℝ)) = z := by ring
  have hex (m : ℕ) (hm : m ∈ shells) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      Real.exp (rate m*(q48 d.z : ℝ)+(rate m*(z-(q48 d.z : ℝ)))*t) ≤ expUpper (E m) := by
    exact expUpper_of_floor m (he m (mem_shellList.mpr hm)) hl (hEq.symm ▸ hz) t ht
  have R := enclosure_sound hc a hU hV hZ rateInput weightInput E
    (fun m hm => rate_sound (mem_shellList.mpr hm))
    (fun m hm => weight_sound (mem_shellList.mpr hm)) hex
  simpa only [rawFixed, hEq] using R

def residual (J : Index → Fixed precision) (E : ℕ → Fixed precision) : ℤ :=
  absMax (rawFixed J E zero offset offset zeroFixed)

def derivative (d : Proposal) (J : Index → Fixed precision) (E : ℕ → Fixed precision) :
    Fixed precision := rawFixed J E eZ offset offset (wholeDepth d)

noncomputable def derivativeBound (d : Proposal) (J : Index → Fixed precision)
    (E : ℕ → Fixed precision) : ℝ :=
  ((derivative d J E).lo : ℝ)/(denom precision : ℝ)

def endpointValue (d : Proposal) (J : Index → Fixed precision)
    (E : ℕ → Fixed precision) (z : ℤ) : Fixed precision :=
  rawFixed J E zero zeroFixed zeroFixed (exact48 (z-d.z))

def SlabGuard (d : Proposal) (J : Index → Fixed precision) (E : ℕ → Fixed precision) : Prop :=
  let lo := (derivative d J E).lo
  let residue := residual J E
  0 < d.lo ∧ d.lo < d.z ∧ d.z < d.hi ∧ 0 < lo ∧
    residue*denom precision < lo*(exact48 (d.z-d.lo)).lo ∧
    residue*denom precision < lo*(exact48 (d.hi-d.z)).lo

instance (d : Proposal) (J : Index → Fixed precision) (E : ℕ → Fixed precision) :
    Decidable (SlabGuard d J E) := by unfold SlabGuard; infer_instance

def MidGuard (d : Proposal) (J : Index → Fixed precision) (E : ℕ → Fixed precision) : Prop :=
  d.lo ≤ d.mlo ∧ d.mlo ≤ d.mhi ∧ d.mhi ≤ d.hi ∧
    (endpointValue d J E d.mlo).hi < 0 ∧ 0 < (endpointValue d J E d.mhi).lo

instance (d : Proposal) (J : Index → Fixed precision) (E : ℕ → Fixed precision) :
    Decidable (MidGuard d J E) := by unfold MidGuard; infer_instance

theorem q48_strictMono : StrictMono (fun n : ℤ => (q48 n : ℝ)) := by
  intro a b h
  simp only [q48, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]
  exact div_lt_div_of_pos_right (by exact_mod_cast h) (by positivity)

theorem residual_guard {r v g : ℤ}
    (h : r*denom precision < v*(exact48 g).lo) :
    (r:ℝ)/(denom precision : ℝ) <
      (v:ℝ)/(denom precision : ℝ)*(q48 g : ℝ) := by
  have hd := denom_real_pos precision
  have h1 : (r:ℝ)*(denom precision : ℝ) <
      (v:ℝ)*((exact48 g).lo : ℝ) := by exact_mod_cast h
  rw [exact48_eq, ← mul_assoc] at h1
  have h2 := (mul_lt_mul_iff_of_pos_right hd).mp h1
  rw [div_mul_eq_mul_div]
  exact div_lt_div_of_pos_right h2 hd

theorem slabGuard_sound (d : Proposal) (J : Index → Fixed precision) (E : ℕ → Fixed precision)
    (hc : ∀ a, (J a).Has (raw a (center d.i d.j) (q48 d.z : ℝ)))
    (he : ∀ m ∈ shellList, (E m).Has (Real.exp (rate m*(q48 d.lo : ℝ))))
    (h : SlabGuard d J E) :
    Slab (phaseCell d) (q48 d.lo) (q48 d.hi) (derivativeBound d J E) := by
  rcases h with ⟨hp,hl,hh,hv,hL,hU⟩
  have hleft := q48_strictMono hl
  have hright := q48_strictMono hh
  have hposit : 0 < derivativeBound d J E := by
    unfold derivativeBound
    exact div_pos (by exact_mod_cast hv) (denom_real_pos _)
  have hs {q : Phase} (hq : q ∈ phaseCell d) {z : ℝ} (hz : z ∈ Icc (q48 d.lo : ℝ) (q48 d.hi)) :
      (derivative d J E).Has (vertical q z) := by
    have H := rawFixed_sound d J E hc he hleft.le eZ (offset_sound hq.1) (offset_sound hq.2)
      (wholeDepth_sound d hz) hz.1
    have eq : ((center d.i d.j).1+(q.1-(center d.i d.j).1),
      (center d.i d.j).2+(q.2-(center d.i d.j).2)) = q := by ext <;> ring
    rwa [eq, (raw_first_coordinates q z).1] at H
  apply slab_of_residual hleft hright hposit (e := (residual J E : ℝ)/(denom precision : ℝ))
  · intro q hq
    have H := rawFixed_sound d J E hc he hleft.le zero (offset_sound hq.1) (offset_sound hq.2)
      (by simpa only [sub_self] using zeroFixed_sound) hleft.le
    have eq : ((center d.i d.j).1+(q.1-(center d.i d.j).1),
      (center d.i d.j).2+(q.2-(center d.i d.j).2)) = q := by ext <;> ring
    rw [eq,raw_zero] at H
    exact absUnits_sound H
  · exact q48_difference d.z d.lo ▸ residual_guard hL
  · exact q48_difference d.hi d.z ▸ residual_guard hU
  · intro q hq z hz
    exact (div_le_iff₀ (denom_real_pos _)).mpr (hs hq hz).1

theorem midGuard_sound (d : Proposal) (J : Index → Fixed precision) (E : ℕ → Fixed precision)
    (hc : ∀ a, (J a).Has (raw a (center d.i d.j) (q48 d.z : ℝ)))
    (he : ∀ m ∈ shellList, (E m).Has (Real.exp (rate m*(q48 d.lo : ℝ))))
    (h : SlabGuard d J E) (hm : MidGuard d J E) :
    ∃ t, t ∈ Icc (q48 d.mlo : ℝ) (q48 d.mhi) ∧ G (center d.i d.j) t = 0 := by
  rcases hm with ⟨ml,mm,mh,hL,hU⟩
  have hleft := (q48_strictMono h.2.1).le
  have mono := q48_strictMono.monotone
  have H (z : ℤ) (hz : d.lo ≤ z) : (endpointValue d J E z).Has (G (center d.i d.j) (q48 z : ℝ)) := by
    have hZ : (exact48 (z-d.z)).Has ((q48 z : ℝ)-q48 d.z) := by
      rw [← q48_difference]
      exact exact48_sound _
    simpa only [endpointValue, add_zero, Prod.mk.eta, raw_zero] using
      rawFixed_sound d J E hc he hleft zero zeroFixed_sound zeroFixed_sound hZ (mono hz)
  have Glo : G (center d.i d.j) (q48 d.mlo : ℝ) < 0 := by
    have hg := (H _ ml).2.trans_lt (show ((endpointValue d J E d.mlo).hi : ℝ) < 0 by exact_mod_cast hL)
    exact (mul_lt_mul_iff_of_pos_right (denom_real_pos _)).mp (by simpa only [zero_mul] using hg)
  have Ghi : 0 < G (center d.i d.j) (q48 d.mhi : ℝ) := by
    have hg := (show (0:ℝ) < ((endpointValue d J E d.mhi).lo : ℝ) by exact_mod_cast hU).trans_le
      (H _ (ml.trans mm)).1
    exact (mul_pos_iff_of_pos_right (denom_real_pos _)).mp hg
  have hcont := continuous_iff_continuousAt.mpr (fun z => (vertical_deriv (center d.i d.j) z).continuousAt)
  exact intermediate_value_Icc (mono mm) hcont.continuousOn ⟨Glo.le,Ghi.le⟩

end ABG4.FixedR42Cell
