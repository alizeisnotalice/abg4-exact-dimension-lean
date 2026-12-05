module

public import ABG4.FixedR42ParentReplay
public import ABG4.FixedR42ParentSlope
public import ABG4.FixedExprTraceReplay

@[expose] public section
namespace ABG4.FixedR42Parent

open ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42Center ABG4.FixedR42RowCache
  ABG4.FixedR42Cell ABG4.FixedCenteredRaw ABG4.FixedExprCertificate ABG4.FixedR42EntropyStage
  ABG4.ModalPartialJet ABG4.Periodic ABG4.RowReplay Set
open scoped ContDiff

/-- Literal cache of the nine center partials used in each Taylor enclosure.
The keyed read may default only at indices unused by the checked enclosure. -/
def parentJetKey (a : Index) : ℕ := a.u + 8*a.v + 64*a.z

def parentFastJet (J : Trie (Fixed precision)) (a : Index) : Fixed precision :=
  ((J.get (parentJetKey a).bits).getD zeroFixed)

def parentTailTable (c : Candidate) (Z : Fixed precision) : TailData precision :=
  prepareTail rateInput weightInput (ABG4.FixedR42Row.Lower c) parentOffset parentOffset Z

/-- A guard can check the shared cache entries once per cell, instead of
recomputing the center lookup for each parent partial that uses them. -/
def ParentJetAgreement (c : Candidate) (J : Trie (Fixed precision)) (keys : List Index) : Prop :=
  ∀ a ∈ keys, parentFastJet J a = parentJet c a

instance (c : Candidate) (J : Trie (Fixed precision)) (keys : List Index) :
    Decidable (ParentJetAgreement c J keys) := by
  unfold ParentJetAgreement
  infer_instance

def rawKeys (R : RawTable) : List Index := (R.flatMap (fun b => geometryKeys b.1)).eraseDups

private theorem parentPoly_congr {J K : Index → Fixed precision} (a : Index)
    (h : ∀ b ∈ geometryKeys a, J b = K b) (U V Z : Fixed precision) :
    poly J a U V Z = poly K a U V Z := by
  unfold poly
  have h0 := h a (by simp [geometryKeys])
  have h1 := h a.upU (by simp [geometryKeys])
  have h2 := h a.upV (by simp [geometryKeys])
  have h3 := h a.upZ (by simp [geometryKeys])
  have h4 := h a.upU.upU (by simp [geometryKeys])
  have h5 := h a.upV.upV (by simp [geometryKeys])
  have h6 := h a.upZ.upZ (by simp [geometryKeys])
  have h7 := h a.upU.upV (by simp [geometryKeys])
  have h8 := h a.upU.upZ (by simp [geometryKeys])
  have h9 := h a.upV.upZ (by simp [geometryKeys])
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]

/-- Compare the literal raw enclosure from the literal center and tail caches. -/
def ParentCachedRawGuard (c : Candidate) (J : Trie (Fixed precision))
    (C : TailData precision) (R : RawTable) : Prop :=
  ∀ b ∈ R, enclosure (parentFastJet J) C b.1 parentOffset parentOffset (wholeDepth c.cell) = b.2

instance (c : Candidate) (J : Trie (Fixed precision)) (C : TailData precision) (R : RawTable) :
    Decidable (ParentCachedRawGuard c J C R) := by
  unfold ParentCachedRawGuard
  infer_instance

theorem parentRawGuard_of_cache {c : Candidate} {J : Trie (Fixed precision)}
    {C : TailData precision} {R : RawTable} (hJ : ParentJetAgreement c J (rawKeys R))
    (hC : parentTailTable c (wholeDepth c.cell) = C) (hR : ParentCachedRawGuard c J C R) :
    ParentRawGuard c R := by
  intro b hb
  rw [parentRaw, rawFixed]
  change enclosure (parentJet c) (parentTailTable c (wholeDepth c.cell)) b.1
    parentOffset parentOffset (wholeDepth c.cell) = b.2
  rw [hC, enclosure, ← parentPoly_congr b.1 (J := parentFastJet J)]
  · exact hR b hb
  · intro a ha
    exact hJ a (by simpa only [rawKeys, List.mem_eraseDups, List.mem_flatMap] using ⟨b,hb,ha⟩)

/-- Geometry receives its certified vertical enclosure from the same raw table
as the nonlinear fourth check. The remaining comparisons use literal inputs. -/
def ParentGeometryNumbers (d : Proposal) (lo r : ℤ) : Prop :=
  0 < d.lo ∧ d.lo < d.z ∧ d.z < d.hi ∧ 0 < lo ∧
    r*denom precision < lo*(exact48 (d.z-d.lo)).lo ∧
    r*denom precision < lo*(exact48 (d.hi-d.z)).lo

instance (d : Proposal) (lo r : ℤ) : Decidable (ParentGeometryNumbers d lo r) := by
  unfold ParentGeometryNumbers
  infer_instance

theorem parentGeometry_of_numbers {c : Candidate} {V : Fixed precision} {r : ℤ}
    (hV : parentRaw c eZ = V) (hr : parentResidual c = r)
    (h : ParentGeometryNumbers c.cell V.lo r) : ParentGeometry c := by
  unfold ParentGeometry
  rw [hV, hr]
  exact h

/-- The independently checked components needed by graph gluing and quadrature. -/
structure CheckedCell (c : Candidate) (W : Fixed precision × Fixed precision) : Prop where
  data : ParentData c
  geometry : ParentGeometry c
  fourth : fourthFixed precision (parentRaw c) = some W

/-- A checked cell supplies the geometry of the actual zero slab and the actual
pure fourth derivatives along the selected branch. -/
theorem CheckedCell.real_bounds {c : Candidate} {W : Fixed precision × Fixed precision}
    (h : CheckedCell c W) {T : Phase → ℝ} (hT : ContDiff ℝ 2 T)
    (hz : ∀ q, G q (T q) = 0) {q : Phase} (hq : q ∈ parentCell c.cell)
    (ht : T q ∈ Icc (q48 c.cell.lo : ℝ) (q48 c.cell.hi)) :
    0 < vertical q (T q) ∧
    W.1.Has (iteratedDeriv 4 (fun x => H T (x,q.2)) q.1) ∧
    W.2.Has (iteratedDeriv 4 (fun y => H T (q.1,y)) q.2) := by
  have hs := parentSlab c h.data h.geometry
  exact ⟨hs.slope_pos.trans_le (hs.slope q hq _ ht),
    actual_parent_fourth c h.data h.geometry hT hz hq ht h.fourth⟩

/-- The separately checked broad-leaf slope applies to the same branch as
this cell's fourth intervals when the two height slabs overlap. -/
theorem CheckedCell.slope_bound {c : Candidate} {W : Fixed precision × Fixed precision}
    (h : CheckedCell c W) (d : Proposal) {D : ℚ} (hl : ABG4.SlopeBlockReplay.Result d D)
    {q : Phase} {t : ℝ} (hq : q ∈ parentCell c.cell) (hleaf : q ∈ d.phaseCell)
    (hi : max c.cell.lo d.lo ≤ min c.cell.hi d.hi)
    (ht : t ∈ Icc (q48 c.cell.lo : ℝ) (q48 c.cell.hi)) (hz : G q t = 0) :
    ((phaseU q t-phaseV q t/2)^2+(3/4)*phaseV q t^2)/(vertical q t)^2 < (79/100 : ℝ)^2 :=
  ABG4.FixedR42ParentSlope.slope_on_selected_root c h.data h.geometry d hl hq hleaf hi ht hz

#print axioms parentRawGuard_of_cache
#print axioms parentGeometry_of_numbers
#print axioms CheckedCell.real_bounds
#print axioms CheckedCell.slope_bound

end ABG4.FixedR42Parent
