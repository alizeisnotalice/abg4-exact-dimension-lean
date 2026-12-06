module

public import ABG4.R42SlopeCorners
public import ABG4.R42SharedCharacters
public import ABG4.FixedR42Center
public import SlopeAcceleration.ModeTail

@[expose] public section
namespace ABG4.R42FastQuarterSlope

open Set
open ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42Center ABG4.FixedR42Cell
  ABG4.FixedR42RowCache ABG4.FixedCenteredRaw ABG4.IntBilinearReplay
  ABG4.ModalPartialJet ABG4.Periodic ABG4.PeriodicTensorPeano4 ABG4.RealInterval
  ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42CatalogAssembly
  ABG4.R42SlopeCorners ABG4.R42SharedCharacters ABG4.ResiduePhaseSum
  ABG4.FixedCharacterTable ABG4.PhaseTable

def scaledCharacter (n i j : ℕ) (k : ℤ × ℤ) : FixedComplex precision :=
  sharedEntry (((n : ℤ) * rawIndex i j k : ℤ) : Residue)

theorem scaledCharacter_sound (n i j : ℕ) (k : ℤ × ℤ) :
    let θ := (k.1 : ℝ)*(leafCenter n i j).1 + (k.2 : ℝ)*(leafCenter n i j).2
    (scaledCharacter n i j k).re.Has (Real.cos θ) ∧
      (scaledCharacter n i j k).im.Has (Real.sin θ) := by
  have h := sharedEntry_sound (((n : ℤ)*rawIndex i j k : ℤ) : Residue)
  rw [character_intCast] at h
  have hAngle : angle ((n : ℤ)*rawIndex i j k) =
      (k.1 : ℝ)*(leafCenter n i j).1+(k.2 : ℝ)*(leafCenter n i j).2 := by
    unfold angle leafCenter
    push_cast
    have he := gridAngle_eq i j k
    linear_combination (n : ℝ) * he
  simpa only [scaledCharacter, FixedComplex.Has, hAngle,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using h

def jetWith (C : PhaseInput) (z : ℤ) (E : ℕ → Fixed precision) (a : Index) : Fixed precision :=
  IntBilinearReplay.round (linearProductSum shellList (linearFixed z a)
    (fun m => heightFixed E m a.z) (fun m => momentFixed C m (a.u,a.v)))

def jet (n : ℕ) (d : Proposal) : Index → Fixed precision :=
  jetWith (scaledCharacter n d.i d.j) d.z (decay d.z)

theorem jet_sound (n : ℕ) (d : Proposal) (hz : 0 ≤ d.z) (a : Index) :
    (jet n d a).Has (raw a (leafCenter n d.i d.j) (q48 d.z : ℝ)) :=
  suggested_sound (round_covers shellList _ _ _)
    (fun _ hm => momentFixed_sound hm (fun k _ => scaledCharacter_sound n d.i d.j k) (a.u,a.v))
    (fun _ hm => heightFixed_sound hm (decay_sound hz hm) a.z)

def phaseFixed (n : ℕ) : Fixed precision := integerScale n (fromBox precision phaseIncrement)
  where integerScale := ABG4.FixedCenterReplay.integerScale

private theorem phaseFixed_sound (n l : ℕ) (hn : 0 < n) (x : ℝ)
    (hx : x ∈ tile (n*halfWidth) l) :
    (phaseFixed n).Has (x-(n : ℝ)*(gridCut l+halfWidth)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have ht : x/(n : ℝ)-(gridCut l+halfWidth) ∈ Icc (-halfWidth) halfWidth := by
    simp only [tile,cut,gridCut,mem_Icc,Nat.cast_add,Nat.cast_one] at hx ⊢
    have hLo : 2*halfWidth*l ≤ x/(n : ℝ) :=
      (le_div_iff₀ hn').2 (by linear_combination hx.1)
    have hHi : x/(n : ℝ) ≤ 2*halfWidth*((l:ℝ)+1) :=
      (div_le_iff₀ hn').2 (by linear_combination hx.2)
    exact ⟨by linarith only [hLo],by linarith only [hHi]⟩
  have H := ABG4.FixedCenterReplay.integerScale_sound
    (fromBox_sound precision (phaseIncrement_sound ht)) (n : ℤ)
  have he : (n : ℝ)*(x/(n : ℝ)-(gridCut l+halfWidth)) =
      x-(n : ℝ)*(gridCut l+halfWidth) := by field_simp [hn'.ne']
  simpa only [phaseFixed, phaseFixed.integerScale, Int.cast_natCast, he] using H

def rawBounds (n : ℕ) (J : Index → Fixed precision) (E : ℕ → Fixed precision)
    (a : Index) (Z : Fixed precision) : Fixed precision :=
  ABG4.R42QuarterModeTail.enclosure J a (phaseFixed n) (phaseFixed n) Z rateInput weightInput E

theorem rawBounds_sound (n : ℕ) (d : Proposal) (hn : 0 < n) (hlz : d.lo ≤ d.z)
    (J : Index → Fixed precision) (E : ℕ → Fixed precision)
    (hJ : ∀ a, (J a).Has (raw a (leafCenter n d.i d.j) (q48 d.z : ℝ)))
    (hE : ∀ m ∈ shellList, (E m).Has (Real.exp (rate m*(q48 d.lo : ℝ))))
    (a : Index) {q : Phase} (hq : q ∈ tileAt n d.i d.j)
    {z : ℝ} {Z : Fixed precision} (hz : (q48 d.lo : ℝ) ≤ z)
    (hZ : Z.Has (z-(q48 d.z : ℝ))) : (rawBounds n J E a Z).Has (raw a q z) := by
  let c := leafCenter n d.i d.j
  have hU : (phaseFixed n).Has (q.1-c.1) := phaseFixed_sound n d.j hn q.1 hq.1
  have hV : (phaseFixed n).Has (q.2-c.2) := phaseFixed_sound n d.i hn q.2 hq.2
  have he : (q48 d.z : ℝ)+(z-(q48 d.z : ℝ)) = z := by ring
  have hq' : (c.1+(q.1-c.1),c.2+(q.2-c.2)) = q := by ext <;> ring
  have hex (m : ℕ) (hm : m ∈ shells) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      Real.exp (rate m*(q48 d.z : ℝ)+(rate m*(z-(q48 d.z : ℝ)))*t) ≤ expUpper (E m) :=
    expUpper_of_floor m (hE m (mem_shellList.mpr hm))
      (q48_strictMono.monotone hlz) (he.symm ▸ hz) t ht
  have h := ABG4.R42QuarterModeTail.enclosure_sound hJ a hU hV hZ rateInput weightInput E
    (fun m hm => rate_sound (mem_shellList.mpr hm))
    (fun m hm => weight_sound (mem_shellList.mpr hm)) hex
  rw [he,hq'] at h
  exact h

def quadInt (u v : ℤ) : ℤ := u^2-u*v+v^2

def cornerInt (U V : Fixed precision) : ℤ :=
  max (max (quadInt U.lo V.lo) (quadInt U.lo V.hi))
    (max (quadInt U.hi V.lo) (quadInt U.hi V.hi))

theorem cornerInt_sound {U V : Fixed precision} {u v : ℝ} (hU : U.Has u) (hV : V.Has v) :
    ((u-v/2)^2+(3/4)*v^2)*(denom precision : ℝ)^2 ≤ (cornerInt U V : ℝ) := by
  have hU' : U.raw.Has (u*(denom precision : ℝ)) := by
    simpa only [Fixed.raw, Fixed.Has, Box.Has, Rat.cast_intCast] using hU
  have hV' : V.raw.Has (v*(denom precision : ℝ)) := by
    simpa only [Fixed.raw, Fixed.Has, Box.Has, Rat.cast_intCast] using hV
  have hEq : ((u*(denom precision : ℝ)-v*(denom precision : ℝ)/2)^2+
      (3/4)*(v*(denom precision : ℝ))^2) = ((u-v/2)^2+(3/4)*v^2)*(denom precision : ℝ)^2 := by ring
  simpa only [cornerUpper, cornerInt, Fixed.raw, quadInt, quad, Rat.cast_max, Int.cast_max,
    Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast,
    Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, hEq] using cornerUpper_sound hU' hV'

def Guard (d : Proposal) (r v U V : Fixed precision) : Prop :=
  0 < d.lo ∧ d.lo < d.z ∧ d.z < d.hi ∧ 0 < v.lo ∧
    absMax r * denom precision < v.lo * (exact48 (d.z-d.lo)).lo ∧
    absMax r * denom precision < v.lo * (exact48 (d.hi-d.z)).lo ∧
    10000 * cornerInt U V < 6241 * v.lo^2

instance (d : Proposal) (r v U V : Fixed precision) : Decidable (Guard d r v U V) := by
  unfold Guard
  infer_instance

def AcceptsWith (n : ℕ) (d : Proposal) (J : Index → Fixed precision) (E : ℕ → Fixed precision) : Prop :=
  let slab (a : Index) := rawBounds n J E a (wholeDepth d)
  Guard d (rawBounds n J E zero zeroFixed) (slab eZ) (slab eU) (slab eV)

instance (n : ℕ) (d : Proposal) (J : Index → Fixed precision) (E : ℕ → Fixed precision) :
    Decidable (AcceptsWith n d J E) := by
  unfold AcceptsWith
  infer_instance

def Accepts (n : ℕ) (d : Proposal) : Prop := AcceptsWith n d (jet n d) (decay d.lo)

instance (n : ℕ) (d : Proposal) : Decidable (Accepts n d) := by unfold Accepts; infer_instance

noncomputable def leafWith (n : ℕ) (d : Proposal) (hn : 0 < n)
    (J : Index → Fixed precision) (E : ℕ → Fixed precision)
    (hJ : 0 ≤ d.z → ∀ a, (J a).Has (raw a (leafCenter n d.i d.j) (q48 d.z : ℝ)))
    (hE : 0 ≤ d.lo → ∀ m ∈ shellList, (E m).Has (Real.exp (rate m*(q48 d.lo : ℝ))))
    (h : AcceptsWith n d J E) : SlopeLeaf n d.i d.j := by
  let r := rawBounds n J E zero zeroFixed
  let v := rawBounds n J E eZ (wholeDepth d)
  let D : ℝ := denom precision
  let f := (v.lo : ℝ)/D
  have hD : 0 < D := denom_real_pos precision
  rcases h with ⟨hl,hlz,hzh,hv,hL,hU,hS⟩
  have hsub (a : Index) {q : Phase} (hq : q ∈ tileAt n d.i d.j)
      {z : ℝ} (hz : z ∈ Icc (q48 d.lo : ℝ) (q48 d.hi)) :
      (rawBounds n J E a (wholeDepth d)).Has (raw a q z) :=
    rawBounds_sound n d hn hlz.le J E (hJ (hl.trans hlz).le) (hE hl.le) a hq hz.1 (wholeDepth_sound d hz)
  have hV {q : Phase} (hq : q ∈ tileAt n d.i d.j)
      {z : ℝ} (hz : z ∈ Icc (q48 d.lo : ℝ) (q48 d.hi)) : f ≤ vertical q z :=
    (div_le_iff₀ hD).mpr (by simpa only [(raw_first_coordinates q z).1] using (hsub eZ hq hz).1)
  have hf : 0 < f := div_pos (by exact_mod_cast hv) hD
  refine ⟨d.lo,d.hi,f,?_,?_⟩
  · apply slab_of_residual (q48_strictMono hlz) (q48_strictMono hzh) hf
      (e := (absMax r : ℝ)/D)
    · intro q hq
      have hz0 : zeroFixed.Has ((q48 d.z : ℝ)-(q48 d.z : ℝ)) := by
        simpa only [sub_self] using zeroFixed_sound
      have hB := rawBounds_sound n d hn hlz.le J E (hJ (hl.trans hlz).le) (hE hl.le)
        zero hq (q48_strictMono hlz).le hz0
      rw [raw_zero] at hB
      exact absUnits_sound hB
    · exact q48_difference d.z d.lo ▸ residual_guard hL
    · exact q48_difference d.hi d.z ▸ residual_guard hU
    · exact fun _ hq _ hz => hV hq hz
  · intro q hq z hz
    have hU' := hsub eU hq hz
    have hV' := hsub eV hq hz
    rw [(raw_first_coordinates q z).2.1] at hU'
    rw [(raw_first_coordinates q z).2.2] at hV'
    have hN := cornerInt_sound hU' hV'
    have hS' : 10000*(cornerInt (rawBounds n J E eU (wholeDepth d))
        (rawBounds n J E eV (wholeDepth d)) : ℝ) < 6241*(v.lo : ℝ)^2 := by exact_mod_cast hS
    have hEq : (79/100 : ℝ)^2*f^2*D^2 = (6241/10000 : ℝ)*(v.lo : ℝ)^2 := by
      dsimp [f]
      field_simp
      ring
    have hSlope : (phaseU q z-phaseV q z/2)^2+(3/4)*phaseV q z^2 < (79/100 : ℝ)^2*f^2 := by
      apply (mul_lt_mul_iff_of_pos_right (sq_pos_of_pos hD)).mp
      rw [hEq]
      exact hN.trans_lt (by linarith only [hS'])
    have hvReal := hf.trans_le (hV hq hz)
    apply (div_lt_iff₀ (sq_pos_of_pos hvReal)).mpr
    exact hSlope.trans_le (by gcongr; exact hV hq hz)

noncomputable def leaf (n : ℕ) (d : Proposal) (hn : 0 < n) (h : Accepts n d) : SlopeLeaf n d.i d.j :=
  leafWith n d hn (jet n d) (decay d.lo) (jet_sound n d)
    (fun hh _ hm => decay_sound hh hm) h

#print axioms leaf

end ABG4.R42FastQuarterSlope
