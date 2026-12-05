module

public import ABG4.FixedR42Row
public import ABG4.FixedFourthExprProgram

@[expose] public section
namespace ABG4.FixedR42Entropy
open Set
open scoped ContDiff
open ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42Center ABG4.FixedR42Cell
  ABG4.FixedR42RowCache ABG4.FixedR42Row ABG4.ModalPartialJet ABG4.MaterializedPhase256
  ABG4.Periodic ABG4.RowReplay ABG4.FixedExprCertificate ABG4.FixedExprLog
  ABG4.ImplicitJetInterval

def slabRaw (c : Candidate) (a : Index) : Fixed precision :=
  rawFixed (jetAt c) (Lower c) a offset offset (wholeDepth c.cell)

theorem slabRaw_sound (c : Candidate) (hd : DataGuard c) (hg : GeometryGuard c)
    {q : Phase} (hq : q ∈ FixedR42Cell.phaseCell c.cell)
    {z : ℝ} (hz : z ∈ Icc (q48 c.cell.lo : ℝ) (q48 c.cell.hi)) (a : Index) :
    (slabRaw c a).Has (raw a q z) := by
  have hsl := hg.1.2.1
  have hlo := hg.1.1
  have hz₀ := hlo.trans hsl
  have hp := rawFixed_sound c.cell (jetAt c) (Lower c)
    (jetGuard_sound c hz₀.le hd.1 hd.2.2)
    (expGuard_sound hlo.le hd.2.1)
    (q48_strictMono.monotone hsl.le) a (offset_sound hq.1) (offset_sound hq.2)
    (wholeDepth_sound c.cell hz) hz.1
  have eq : ((center c.cell.i c.cell.j).1+(q.1-(center c.cell.i c.cell.j).1),
      (center c.cell.i c.cell.j).2+(q.2-(center c.cell.i c.cell.j).2)) = q := by ext <;> ring
  rwa [eq] at hp

theorem actual_fourth_on_slab (c : Candidate) (hd : DataGuard c) (hg : GeometryGuard c)
    {T : Phase → ℝ} (hT : ContDiff ℝ 2 T) (hz : ∀ q, G q (T q) = 0)
    {q : Phase} (hq : q ∈ FixedR42Cell.phaseCell c.cell)
    (hqz : T q ∈ Icc (q48 c.cell.lo : ℝ) (q48 c.cell.hi)) {W : Fixed precision × Fixed precision}
    (hw : fourthFixed precision (slabRaw c) = some W) :
    W.1.Has (iteratedDeriv 4 (fun x => H T (x,q.2)) q.1) ∧
      W.2.Has (iteratedDeriv 4 (fun y => H T (q.1,y)) q.2) := by
  have s := (proved c hd hg).slab
  have hpos := s.slope_pos.trans_le (s.slope q hq _ hqz)
  have hW := fourthFixed_sound hT hz hpos (slabRaw_sound c hd hg hq hqz) hw
  have hu := congrFun (iteratedDeriv_comp_const_add 4 (fun x : ℝ => H T (x,q.2)) q.1) (0:ℝ)
  have hv := congrFun (iteratedDeriv_comp_const_add 4 (fun y : ℝ => H T (q.1,y)) q.2) (0:ℝ)
  simp only [add_zero] at hu hv
  dsimp only [Axis.line] at hW
  rw [hu,hv] at hW
  exact hW

def midpointRaw (c : Candidate) (a : Index) : Fixed precision :=
  rawFixed (jetAt c) (Lower c) a zeroFixed zeroFixed
    (wholeDepth {c.cell with lo := c.cell.mlo, hi := c.cell.mhi})

theorem midpointRaw_sound (c : Candidate) (hd : DataGuard c) (hg : GeometryGuard c)
    {t : ℝ} (ht : t ∈ Icc (q48 c.cell.lo : ℝ) (q48 c.cell.hi))
    (hzero : G (center c.cell.i c.cell.j) t = 0) (a : Index) :
    (midpointRaw c a).Has (raw a (center c.cell.i c.cell.j) t) := by
  have hm := exactMidpoint_in_slab c hd hg ht hzero
  have hl := hg.1.1
  have hc := hl.trans hg.1.2.1
  have hh := rawFixed_sound c.cell (jetAt c) (Lower c)
    (jetGuard_sound c hc.le hd.1 hd.2.2) (expGuard_sound hl.le hd.2.1)
    (q48_strictMono.monotone hg.1.2.1.le) a zeroFixed_sound zeroFixed_sound
    (wholeDepth_sound {c.cell with lo := c.cell.mlo, hi := c.cell.mhi} hm) ht.1
  simpa only [midpointRaw, add_zero, Prod.mk.eta] using hh

def powerFixed (U V P : Fixed precision) : Fixed precision :=
  let half := ratio precision 1 2
  let threeQuarters := ratio precision 3 4
  (square P).add ((square (U.sub (half.mul V))).add (threeQuarters.mul (square V)))

theorem powerFixed_sound {U V P : Fixed precision} {q : Phase} {z : ℝ}
    (hu : U.Has (phaseU q z)) (hv : V.Has (phaseV q z)) (hp : P.Has (vertical q z)) :
    (powerFixed U V P).Has (Q q z) := by
  have half := ratio_sound precision 1 (d := 2) (by norm_num)
  have threeQuarters := ratio_sound precision 3 (d := 4) (by norm_num)
  have h := Fixed.add_sound (square_sound hp)
    (Fixed.add_sound (square_sound (Fixed.sub_sound hu (Fixed.mul_sound half hv)))
      (Fixed.mul_sound threeQuarters (square_sound hv)))
  convert h using 2 <;> simp [powerFixed,Q] <;> ring

def fixedDensity (U V P : Fixed precision) : Option (Fixed precision) :=
  if 0 < P.lo then
    let Q := powerFixed U V P
    (logFixed (logOfTwo precision) Q).map fun L =>
      (ratio precision 1 2).mul (((Q.mul L).mul P.invPos).sub Q |>.add oneFixed)
  else none

theorem fixedDensity_sound {T : Phase → ℝ} {q : Phase} {U V P I : Fixed precision}
    (hu : U.Has (phaseU q (T q))) (hv : V.Has (phaseV q (T q))) (hp : P.Has (vertical q (T q)))
    (hI : fixedDensity U V P = some I) : I.Has (H T q) := by
  unfold fixedDensity at hI
  split at hI
  · rename_i hpos
    obtain ⟨L,hL,rfl⟩ := Option.map_eq_some_iff.mp hI
    have hQ := powerFixed_sound hu hv hp
    have hlog := logFixed_sound (logOfTwo_sound precision) hQ hL
    have hcore := Fixed.sub_sound (Fixed.mul_sound (Fixed.mul_sound hQ hlog)
      (Fixed.invPos_sound hp hpos)) hQ
    have h := Fixed.mul_sound (ratio_sound precision 1 (d := 2) (by norm_num))
      (Fixed.add_sound hcore oneFixed_sound)
    convert h using 2
    unfold H
    push_cast
    ring
  · contradiction

def midpointDensity (c : Candidate) : Option (Fixed precision) :=
  fixedDensity (midpointRaw c eU) (midpointRaw c eV) (midpointRaw c eZ)

theorem midpointDensity_sound (c : Candidate) (hd : DataGuard c) (hg : GeometryGuard c)
    {T : Phase → ℝ} (hzero : ∀ q, G q (T q) = 0)
    (ht : T (center c.cell.i c.cell.j) ∈ Icc (q48 c.cell.lo : ℝ) (q48 c.cell.hi))
    {I : Fixed precision} (hI : midpointDensity c = some I) :
    I.Has (H T (center c.cell.i c.cell.j)) := by
  let q := center c.cell.i c.cell.j
  have h (a : Index) := midpointRaw_sound c hd hg ht (hzero q) a
  have hf := raw_first_coordinates q (T q)
  exact fixedDensity_sound (T := T) (q := q)
    (hf.2.1 ▸ h eU) (hf.2.2 ▸ h eV) (hf.1 ▸ h eZ) hI

end ABG4.FixedR42Entropy
