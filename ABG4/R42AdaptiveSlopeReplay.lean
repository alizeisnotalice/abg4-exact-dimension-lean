module

public import ABG4.R42CatalogAssembly
public import ABG4.SlopeBlockReplay

@[expose] public section
namespace ABG4.R42AdaptiveSlopeReplay

open Set
set_option maxRecDepth 3000
open ABG4.DyadicInterval ABG4.FixedCharacterPair ABG4.FixedCharacterTable
  ABG4.JetCellCertificate ABG4.ModalPartialJet ABG4.Periodic ABG4.PeriodicInterval
  ABG4.RealInterval ABG4.ResiduePhaseSum ABG4.RowReplay ABG4.R42CatalogAssembly
  ABG4.ShellMomentReplay ABG4.SparseShellMoment ABG4.SlopeBlockReplay ABG4.PeriodicTensorPeano4

noncomputable def leafCenter (n i j : ℕ) : Phase :=
  ((n : ℝ)*(gridCenter i j).1,(n : ℝ)*(gridCenter i j).2)

/-- The real character identity is certified once for any shared table. -/
structure CharacterModel where
  entry : Residue → FixedComplex p
  sound : ∀ r, (entry r).Has (character r)

def directCharacters : CharacterModel where
  entry := characterBox anchor
  sound := characterBox_sound anchor_sound

def scaledCharacterWith (C : CharacterModel) (n i j : ℕ) (k : ℤ × ℤ) : FixedComplex p :=
  C.entry (n * (ABG4.PhaseTable.rawIndex i j k : Residue))

def scaledMomentWith (C : CharacterModel) (n m : ℕ) (uv : HorizontalOrder) (i j : ℕ) : Fixed p :=
  fixedMoment (fun k => (scaledCharacterWith C n i j k).re)
    (fun k => (scaledCharacterWith C n i j k).im) m uv

theorem scaledMomentWith_sound (C : CharacterModel) (n m : ℕ) (uv : HorizontalOrder) (i j : ℕ) :
    (scaledMomentWith C n m uv i j).Has (moment m uv (leafCenter n i j)) := by
  apply fixedMoment_sound
  intro k _
  have h := C.sound (n * (ABG4.PhaseTable.rawIndex i j k : Residue))
  have hk : (((n : ℤ)*ABG4.PhaseTable.rawIndex i j k : ℤ) : Residue) =
      n * (ABG4.PhaseTable.rawIndex i j k : Residue) := by push_cast; rfl
  rw [← hk, character_intCast] at h
  have hAngle : angle ((n : ℤ)*ABG4.PhaseTable.rawIndex i j k) =
      (k.1 : ℝ)*(leafCenter n i j).1+(k.2 : ℝ)*(leafCenter n i j).2 := by
    unfold angle leafCenter
    push_cast
    have he := ABG4.PhaseTable.gridAngle_eq i j k
    linear_combination (n : ℝ) * he
  simpa only [scaledCharacterWith, hk, FixedComplex.Has, hAngle,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using h

def scaledCenterWith (C : CharacterModel) (n : ℕ) (d : Proposal) (a : Index) : Fixed p :=
  fixedJoin (point (q48 d.z)) (fun m uv => scaledMomentWith C n m uv d.i d.j)
    (fixedHeightFactor (fun m => fixedPoint p (weightQ m)) (decay d.z) rateBox) a

theorem scaledCenterWith_sound (C : CharacterModel) (n : ℕ) (d : Proposal) (hz : 0 ≤ d.z)
    (a : Index) : (scaledCenterWith C n d a).Has (raw a (leafCenter n d.i d.j) (q48 d.z : ℝ)) :=
  fixedJoin_sound (point_sound (q48 d.z)) _ _ a
    (fun m _ => scaledMomentWith_sound C n m (a.u,a.v) d.i d.j)
    (fun m hm => fixedHeightFactor_sound _ _ _ m a.z
      (by simpa only [weightQ_eq] using fixedPoint_sound p (weightQ m))
      (decay_sound hz hm) (rateBox_sound m))

def phaseOffset (n : ℕ) : Box := (point (n : ℚ)).mul phaseIncrement

private theorem offset_sound (n l : ℕ) (hn : 0 < n) (x : ℝ)
    (hx : x ∈ tile (n*halfWidth) l) :
    (phaseOffset n).Has (x-(n : ℝ)*(gridCut l+halfWidth)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have ht : x/(n : ℝ)-(gridCut l+halfWidth) ∈ Icc (-halfWidth) halfWidth := by
    simp only [tile,cut,gridCut,mem_Icc,Nat.cast_add,Nat.cast_one] at hx ⊢
    have hLo : 2*halfWidth*l ≤ x/(n : ℝ) :=
      (le_div_iff₀ hn').2 (by linear_combination hx.1)
    have hHi : x/(n : ℝ) ≤ 2*halfWidth*((l:ℝ)+1) :=
      (div_le_iff₀ hn').2 (by linear_combination hx.2)
    exact ⟨by linarith only [hLo],by linarith only [hHi]⟩
  have H := Box.mul_sound (point_sound (n : ℚ)) (phaseIncrement_sound ht)
  have he : (n : ℝ)*(x/(n : ℝ)-(gridCut l+halfWidth)) =
      x-(n : ℝ)*(gridCut l+halfWidth) := by field_simp [hn'.ne']
  simpa only [Rat.cast_natCast,phaseOffset,he] using H

def rawAtWith (C : CharacterModel) (n : ℕ) (d : Proposal) (a : Index) (z : Box) : Box :=
  d.rawBox p (fun a => (scaledCenterWith C n d a).toBox) (lowerModel d) a (phaseOffset n) (phaseOffset n) z

def signedResidualWith (C : CharacterModel) (n : ℕ) (d : Proposal) : ℚ :=
  (rawAtWith C n d zero (point (q48 d.z))).absMax

def derivativeLowerWith (C : CharacterModel) (n : ℕ) (d : Proposal) : ℚ := (rawAtWith C n d eZ d.height).lo

structure HorizontalModel where
  upper : Box → Box → ℚ
  sound {U V : Box} {u v : ℝ} (hU : U.Has u) (hV : V.Has v) :
    (u-v/2)^2+(3/4)*v^2 ≤ (upper U V : ℝ)

def intervalHorizontal : HorizontalModel where
  upper U V := (horizontalSquared U V).hi
  sound hU hV := (horizontalSquared_sound hU hV).2

def horizontalUpperUsing (M : HorizontalModel) (C : CharacterModel) (n : ℕ) (d : Proposal) : ℚ :=
  M.upper (rawAtWith C n d eU d.height) (rawAtWith C n d eV d.height)

abbrev horizontalUpperWith := horizontalUpperUsing intervalHorizontal

def AcceptsUsing (M : HorizontalModel) (C : CharacterModel) (n : ℕ) (d : Proposal) : Prop :=
  let v := derivativeLowerWith C n d
  let r := signedResidualWith C n d
  0 < d.lo ∧ d.lo < d.z ∧ d.z < d.hi ∧
    0 < v ∧ r < v*(q48 d.z-q48 d.lo) ∧ r < v*(q48 d.hi-q48 d.z) ∧
    horizontalUpperUsing M C n d < (79/100 : ℚ)^2*v^2

instance (M : HorizontalModel) (C : CharacterModel) (n : ℕ) (d : Proposal) :
    Decidable (AcceptsUsing M C n d) := by
  unfold AcceptsUsing
  infer_instance

theorem rawAtWith_sound (C : CharacterModel) (n : ℕ) (d : Proposal) (hn : 0 < n) (hl : 0 ≤ d.lo) (hz : d.lo ≤ d.z)
    (a : Index) {q : Phase} (hq : q ∈ tileAt n d.i d.j)
    {z : ℝ} {Z : Box} (hZ : Z.Has z) (hz' : (q48 d.lo : ℝ) ≤ z) :
    (rawAtWith C n d a Z).Has (raw a q z) := by
  let c := leafCenter n d.i d.j
  let dz := z-(q48 d.z : ℝ)
  have hdz : (d.deltaZ Z).Has dz := Box.sub_sound hZ (point_sound (q48 d.z))
  have he : (q48 d.z : ℝ)+dz = z := by dsimp [dz]; ring
  have hc := ABG4.FixedR42Cell.q48_strictMono.monotone hz
  have hex (m : ℕ) (hm : m ∈ shells) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      Real.exp (rate m*(q48 d.z:ℝ)+(rate m*dz)*t) ≤ (lowerModel d m:ℝ) := by
    have hb : (⟨0,lowerModel d m⟩ : Box).Has (Real.exp (rate m*(q48 d.lo:ℝ))) :=
      ⟨by simpa only [Rat.cast_zero] using (Real.exp_pos _).le, lowerModel_sound d hl m hm⟩
    exact shellBound_of_lower m hc (he.symm ▸ hz') hb t ht
  have hU : (phaseOffset n).Has (q.1-c.1) := offset_sound n d.j hn q.1 hq.1
  have hV : (phaseOffset n).Has (q.2-c.2) := offset_sound n d.i hn q.2 hq.2
  have hb := centeredRawBox_sound p (fun a => Fixed.toBox_sound (scaledCenterWith_sound C n d (hl.trans hz) a))
    a hU hV hdz (fun m => (lowerModel d m : ℝ)) hex
    (rawTail_le_budget p a hU hV hdz (lowerModel d) fun m hm => by
      exact_mod_cast (Real.exp_pos _).le.trans (lowerModel_sound d hl m hm))
  have hq' : (c.1+(q.1-c.1),c.2+(q.2-c.2)) = q := by ext <;> ring
  rw [he,hq'] at hb
  exact Box.round_sound hb p

/-- Any exact successful replay at a scaled dyadic radius supplies the
corresponding closed adaptive slope leaf required by the catalogue. -/
noncomputable def checkedLeafUsing (M : HorizontalModel) (C : CharacterModel) (n : ℕ) (d : Proposal)
    (hn : 0 < n) (h : AcceptsUsing M C n d) :
    SlopeLeaf n d.i d.j := by
  have hl := h.1
  have hC := h.2.1
  have hH := h.2.2.1
  have hv := h.2.2.2.1
  have hlo := h.2.2.2.2.1
  have hhi := h.2.2.2.2.2.1
  have hS := h.2.2.2.2.2.2
  have cast := ABG4.FixedR42Cell.q48_strictMono
  have hv' : 0 < (derivativeLowerWith C n d : ℝ) := by exact_mod_cast hv
  have lowerV {q : Phase} {z : ℝ} (hq : q ∈ tileAt n d.i d.j) (hz : d.height.Has z) :
      (derivativeLowerWith C n d : ℝ) ≤ vertical q z := by
    simpa only [derivativeLowerWith, (raw_first_coordinates q z).1] using
      (rawAtWith_sound C n d hn hl.le hC.le eZ hq hz hz.1).1
  refine ⟨d.lo,d.hi,derivativeLowerWith C n d,?_,?_⟩
  · apply slab_of_residual (cast hC) (cast hH) hv' (e := (signedResidualWith C n d : ℝ))
    · intro q hq
      simpa only [signedResidualWith,raw_zero] using
        Box.absMax_sound (rawAtWith_sound C n d hn hl.le hC.le zero hq (point_sound (q48 d.z)) (cast hC).le)
    · change (signedResidualWith C n d : ℝ) < (derivativeLowerWith C n d : ℝ)*((q48 d.z : ℝ)-q48 d.lo)
      exact_mod_cast hlo
    · change (signedResidualWith C n d : ℝ) < (derivativeLowerWith C n d : ℝ)*((q48 d.hi : ℝ)-q48 d.z)
      exact_mod_cast hhi
    · exact fun _ hq _ hz => lowerV hq hz
  · intro q hq z hz
    have hzBox : d.height.Has z := hz
    have hU := rawAtWith_sound C n d hn hl.le hC.le eU hq hzBox hz.1
    have hV := rawAtWith_sound C n d hn hl.le hC.le eV hq hzBox hz.1
    have hn : (phaseU q z-phaseV q z/2)^2+(3/4)*phaseV q z^2 ≤ (horizontalUpperUsing M C n d : ℝ) := by
      simpa only [horizontalUpperUsing,(raw_first_coordinates q z).2.1,
        (raw_first_coordinates q z).2.2] using M.sound hU hV
    have hs : (horizontalUpperUsing M C n d : ℝ) < (79/100 : ℝ)^2*(derivativeLowerWith C n d : ℝ)^2 := by
      simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat] using
        (Rat.cast_lt (K := ℝ).mpr hS)
    have hVreal := lowerV hq hz
    apply (div_lt_iff₀ (sq_pos_of_pos (hv'.trans_le hVreal))).2
    exact (hn.trans_lt hs).trans_le (by gcongr)

abbrev AcceptsWith := AcceptsUsing intervalHorizontal

noncomputable def checkedLeafWith (C : CharacterModel) (n : ℕ) (d : Proposal)
    (hn : 0 < n) (h : AcceptsWith C n d) :
    SlopeLeaf n d.i d.j := checkedLeafUsing intervalHorizontal C n d hn h

abbrev Accepts := AcceptsWith directCharacters

noncomputable def checkedLeaf (n : ℕ) (d : Proposal) (hn : 0 < n) (h : Accepts n d) :
    SlopeLeaf n d.i d.j := checkedLeafWith directCharacters n d hn h

#print axioms scaledCenterWith_sound
#print axioms checkedLeafUsing
#print axioms checkedLeafWith
#print axioms checkedLeaf

end ABG4.R42AdaptiveSlopeReplay
