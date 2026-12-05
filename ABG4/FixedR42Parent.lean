module

public import ABG4.FixedR42EntropyBudget
public import ABG4.R42MixedQuadrature

@[expose] public section
namespace ABG4.FixedR42Parent

open Set
open scoped ContDiff
open ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42Center ABG4.FixedR42RowCache
  ABG4.FixedR42Cell ABG4.FixedCenteredRaw ABG4.Periodic ABG4.PeriodicTensorPeano4
  ABG4.R42FourthQuadrature ABG4.MaterializedPhase256 ABG4.ModalPartialJet ABG4.RowReplay
  ABG4.IntBilinearReplay ABG4.FixedExprCertificate ABG4.ImplicitJetInterval

noncomputable def parentCenter (i j : ℕ) : Phase :=
  (middle (2*radius) j, middle (2*radius) i)

def parentModes (i j : ℕ) (k : ℤ × ℤ) : ABG4.FixedCharacterTable.FixedComplex precision :=
  entry (2 * ABG4.PhaseTable.rawIndex i j k)

theorem parentModes_sound (i j : ℕ) (k : ℤ × ℤ) :
    let θ := (k.1 : ℝ)*(parentCenter i j).1 + (k.2 : ℝ)*(parentCenter i j).2
    (parentModes i j k).re.Has (Real.cos θ) ∧ (parentModes i j k).im.Has (Real.sin θ) := by
  open ABG4.ResiduePhaseSum ABG4.FixedCharacterTable in
  have h := entry_sound (2 * ABG4.PhaseTable.rawIndex i j k)
  rw [character_intCast] at h
  have ha : angle (4 * (2 * ABG4.PhaseTable.rawIndex i j k)) =
      (k.1 : ℝ)*(parentCenter i j).1 + (k.2 : ℝ)*(parentCenter i j).2 := by
    simp only [angle, ABG4.PhaseTable.rawIndex, parentCenter, middle, cut, radius,
      Int.cast_mul, Int.cast_add, Int.cast_ofNat, Int.cast_one, Int.cast_natCast]
    ring
  simpa only [parentModes, ABG4.FixedCharacterTable.FixedComplex.Has, ha,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using h

def parentFallback (c : Candidate) (a : Index) : Fixed precision :=
  IntBilinearReplay.round (linearProductSum shellList (linearFixed c.cell.z a)
    (fun m => heightFixed (shellAt c.centerExp) m a.z)
    (fun m => momentFixed (parentModes c.cell.i c.cell.j) m (a.u,a.v)))

def parentJet (c : Candidate) (a : Index) : Fixed precision :=
  match c.jet.find? (fun row => decide (row.1 = a)) with
  | some row => row.2
  | none => parentFallback c a

def ParentData (c : Candidate) : Prop :=
  ExpGuard c.centerExp c.cell.z ∧ ExpGuard c.lowerExp c.cell.lo ∧
  ∀ t ∈ c.jet, Suggested c.cell.z t.1
      (fun m => momentFixed (parentModes c.cell.i c.cell.j) m (t.1.u,t.1.v))
      (fun m => heightFixed (shellAt c.centerExp) m t.1.z) t.2

instance (c : Candidate) : Decidable (ParentData c) := by unfold ParentData; infer_instance

theorem parentJet_sound (c : Candidate) (hz : 0 ≤ c.cell.z) (hc : ParentData c) (a : Index) :
    (parentJet c a).Has (raw a (parentCenter c.cell.i c.cell.j) (q48 c.cell.z : ℝ)) := by
  have hM (a : Index) (m : ℕ) (hm : m ∈ shellList) :=
    momentFixed_sound hm (fun k _ => parentModes_sound c.cell.i c.cell.j k) (a.u,a.v)
  have hF (a : Index) (m : ℕ) (hm : m ∈ shellList) :=
    heightFixed_sound hm (expGuard_sound hz hc.1 m hm) a.z
  unfold parentJet
  split
  · rename_i t ht
    have hkey : t.1 = a := of_decide_eq_true
      (List.find?_some (p := fun r : Index × Fixed precision => decide (r.1=a)) ht)
    rw [← hkey]
    exact suggested_sound (hc.2.2 t (List.mem_of_find?_eq_some ht)) (hM t.1) (hF t.1)
  · exact suggested_sound (round_covers shellList _ _ _) (hM a) (hF a)

def parentOffset : Fixed precision := offset.add offset

theorem parentOffset_sound {x : ℝ} (hx : x ∈ Icc (-(2*radius)) (2*radius)) : parentOffset.Has x := by
  have h : x/2 ∈ Icc (-radius) radius := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  simpa only [parentOffset, show x/2+x/2 = x by ring] using
    (Fixed.add_sound (offset_sound h) (offset_sound h))

noncomputable def parentCell (d : Proposal) : Set Phase :=
  {q | q.1 ∈ tile (2*radius) d.j ∧ q.2 ∈ tile (2*radius) d.i}

private theorem parentOffset_of_mem (d : Proposal) {q : Phase} (hq : q ∈ parentCell d) :
    parentOffset.Has (q.1-(parentCenter d.i d.j).1) ∧
    parentOffset.Has (q.2-(parentCenter d.i d.j).2) := by
  have H (j : ℕ) (x : ℝ) (hx : x ∈ tile (2*radius) j) :
      parentOffset.Has (x-middle (2*radius) j) := by
    simp only [tile, cut, Set.mem_Icc, Nat.cast_add, Nat.cast_one] at hx
    apply parentOffset_sound
    simp only [Set.mem_Icc, middle, cut]
    constructor <;> linarith [hx.1,hx.2]
  exact ⟨H _ _ hq.1, H _ _ hq.2⟩

def parentResidual (c : Candidate) : ℤ :=
  absMax (rawFixed (parentJet c) (ABG4.FixedR42Row.Lower c) zero parentOffset parentOffset zeroFixed)

def parentRaw (c : Candidate) (a : Index) : Fixed precision :=
  rawFixed (parentJet c) (ABG4.FixedR42Row.Lower c) a parentOffset parentOffset (wholeDepth c.cell)

def ParentGeometry (c : Candidate) : Prop :=
  let d := c.cell
  let lo := (parentRaw c eZ).lo
  let r := parentResidual c
  0 < d.lo ∧ d.lo < d.z ∧ d.z < d.hi ∧ 0 < lo ∧
    r*denom precision < lo*(exact48 (d.z-d.lo)).lo ∧
    r*denom precision < lo*(exact48 (d.hi-d.z)).lo

instance (c : Candidate) : Decidable (ParentGeometry c) := by unfold ParentGeometry; infer_instance

private theorem parentRaw_sound_aux (c : Candidate) (hd : ParentData c)
    (hlo : 0 < c.cell.lo) (hlz : c.cell.lo ≤ c.cell.z)
    {q : Phase} (hq : q ∈ parentCell c.cell) {z : ℝ} {Z : Fixed precision}
    (hz : (q48 c.cell.lo : ℝ) ≤ z) (hZ : Z.Has (z-(q48 c.cell.z : ℝ))) (a : Index) :
    (rawFixed (parentJet c) (ABG4.FixedR42Row.Lower c) a parentOffset parentOffset Z).Has
      (raw a q z) := by
  have hel : ∀ m ∈ shellList, (ABG4.FixedR42Row.Lower c m).Has
      (Real.exp (rate m*(q48 c.cell.lo : ℝ))) := expGuard_sound hlo.le hd.2.1
  have hcenter := parentJet_sound c (hlo.le.trans hlz) hd
  have hP := (q48_strictMono.monotone hlz)
  have hEq : (q48 c.cell.z : ℝ) + (z-(q48 c.cell.z : ℝ)) = z := by ring
  have hex (m : ℕ) (hm : m ∈ shells) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      Real.exp (rate m*(q48 c.cell.z : ℝ)+(rate m*(z-(q48 c.cell.z : ℝ)))*t) ≤
        expUpper (ABG4.FixedR42Row.Lower c m) :=
    expUpper_of_floor m (hel m (mem_shellList.mpr hm)) hP (hEq.symm ▸ hz) t ht
  have h := enclosure_sound hcenter a (parentOffset_of_mem c.cell hq).1
    (parentOffset_of_mem c.cell hq).2 hZ rateInput weightInput (ABG4.FixedR42Row.Lower c)
    (fun m hm => rate_sound (mem_shellList.mpr hm))
    (fun m hm => weight_sound (mem_shellList.mpr hm)) hex
  have eq : ((parentCenter c.cell.i c.cell.j).1+(q.1-(parentCenter c.cell.i c.cell.j).1),
      (parentCenter c.cell.i c.cell.j).2+(q.2-(parentCenter c.cell.i c.cell.j).2)) = q := by
    ext <;> ring
  simpa only [rawFixed, hEq, eq] using h

theorem parentRaw_sound (c : Candidate) (hd : ParentData c) (hg : ParentGeometry c)
    {q : Phase} (hq : q ∈ parentCell c.cell) {z : ℝ}
    (hz : z ∈ Icc (q48 c.cell.lo : ℝ) (q48 c.cell.hi)) (a : Index) :
    (parentRaw c a).Has (raw a q z) :=
  parentRaw_sound_aux c hd hg.1 hg.2.1.le hq hz.1 (wholeDepth_sound c.cell hz) a

theorem parentSlab (c : Candidate) (hd : ParentData c) (hg : ParentGeometry c) :
    Slab (parentCell c.cell) (q48 c.cell.lo) (q48 c.cell.hi)
      (((parentRaw c eZ).lo : ℝ)/(denom precision : ℝ)) := by
  rcases hg with ⟨hl,hcz,hzh,hv,hL,hU⟩
  have hleft := q48_strictMono hcz
  have hright := q48_strictMono hzh
  have hposit : 0 < ((parentRaw c eZ).lo : ℝ)/(denom precision : ℝ) :=
    div_pos (by exact_mod_cast hv) (denom_real_pos _)
  have hgeom : ParentGeometry c := ⟨hl,hcz,hzh,hv,hL,hU⟩
  apply slab_of_residual hleft hright hposit
    (e := (parentResidual c : ℝ)/(denom precision : ℝ))
  · intro q hq
    have H := parentRaw_sound_aux c hd hl hcz.le hq hleft.le
      (by simpa only [sub_self] using zeroFixed_sound) zero
    rw [raw_zero] at H
    exact absUnits_sound H
  · exact q48_difference c.cell.z c.cell.lo ▸ residual_guard hL
  · exact q48_difference c.cell.hi c.cell.z ▸ residual_guard hU
  · intro q hq z hz
    have H := parentRaw_sound c hd hgeom hq hz eZ
    rw [(raw_first_coordinates q z).1] at H
    exact (div_le_iff₀ (denom_real_pos _)).mpr H.1

theorem actual_parent_fourth (c : Candidate) (hd : ParentData c) (hg : ParentGeometry c)
    {T : Phase → ℝ} (hT : ContDiff ℝ 2 T) (hz : ∀ q, G q (T q) = 0)
    {q : Phase} (hq : q ∈ parentCell c.cell)
    (hqz : T q ∈ Icc (q48 c.cell.lo : ℝ) (q48 c.cell.hi)) {W : Fixed precision × Fixed precision}
    (hw : fourthFixed precision (parentRaw c) = some W) :
    W.1.Has (iteratedDeriv 4 (fun x => H T (x,q.2)) q.1) ∧
      W.2.Has (iteratedDeriv 4 (fun y => H T (q.1,y)) q.2) := by
  have s := parentSlab c hd hg
  have hpos := s.slope_pos.trans_le (s.slope q hq _ hqz)
  have hW := fourthFixed_sound hT hz hpos (parentRaw_sound c hd hg hq hqz) hw
  have hu := congrFun (iteratedDeriv_comp_const_add 4 (fun x : ℝ => H T (x,q.2)) q.1) (0:ℝ)
  have hv := congrFun (iteratedDeriv_comp_const_add 4 (fun y : ℝ => H T (q.1,y)) q.2) (0:ℝ)
  simp only [add_zero] at hu hv
  dsimp only [Axis.line] at hW
  rw [hu,hv] at hW
  exact hW

end ABG4.FixedR42Parent
