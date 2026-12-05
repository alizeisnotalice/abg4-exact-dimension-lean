module

public import ABG4.FixedR42RowCache
public import ABG4.FixedR42Cell

@[expose] public section
namespace ABG4.FixedR42Row
open Set
open ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42RowCache ABG4.FixedR42Cell
  ABG4.ModalPartialJet ABG4.MaterializedPhase256 ABG4.Periodic ABG4.RowReplay

def Lower (c : Candidate) : ℕ → Fixed precision := shellAt c.lowerExp

def DataGuard (c : Candidate) : Prop :=
  ExpGuard c.centerExp c.cell.z ∧ ExpGuard c.lowerExp c.cell.lo ∧ JetGuard c

instance (c : Candidate) : Decidable (DataGuard c) := by unfold DataGuard; infer_instance

def GeometryGuard (c : Candidate) : Prop :=
  SlabGuard c.cell (jetAt c) (Lower c) ∧ MidGuard c.cell (jetAt c) (Lower c)

instance (c : Candidate) : Decidable (GeometryGuard c) := by unfold GeometryGuard; infer_instance

structure Proof (d : Proposal) (L : ℝ) : Prop where
  positive : 0 < (q48 d.lo : ℝ)
  slab : Slab (FixedR42Cell.phaseCell d) (q48 d.lo) (q48 d.hi) L
  midpoint : ∃ t, t ∈ Icc (q48 d.mlo : ℝ) (q48 d.mhi) ∧ G (center d.i d.j) t = 0

theorem proved (c : Candidate) (hd : DataGuard c) (hg : GeometryGuard c) :
    Proof c.cell (derivativeBound c.cell (jetAt c) (Lower c)) := by
  have hl := hg.1.1
  have hz := hl.trans hg.1.2.1
  have hj := jetGuard_sound c hz.le hd.1 hd.2.2
  have he := expGuard_sound hl.le hd.2.1
  have hpos : 0 < (q48 c.cell.lo : ℝ) := by
    simpa only [q48, Int.cast_zero, zero_div, Rat.cast_zero] using q48_strictMono hl
  exact ⟨hpos, slabGuard_sound c.cell _ _ hj he hg.1, midGuard_sound c.cell _ _ hj he hg.1 hg.2⟩

theorem exactMidpoint_in_slab (c : Candidate) (hd : DataGuard c) (hg : GeometryGuard c)
    {t : ℝ} (hT : t ∈ Icc (q48 c.cell.lo : ℝ) (q48 c.cell.hi))
    (hG : G (center c.cell.i c.cell.j) t = 0) :
    t ∈ Icc (q48 c.cell.mlo : ℝ) (q48 c.cell.mhi) := by
  have h := proved c hd hg
  have hcenter : center c.cell.i c.cell.j ∈ FixedR42Cell.phaseCell c.cell := by
    have h0 : (0:ℝ) ∈ Icc (-ABG4.R42FourthQuadrature.radius) ABG4.R42FourthQuadrature.radius :=
      ⟨by linarith [ABG4.R42FourthQuadrature.radius_pos],ABG4.R42FourthQuadrature.radius_pos.le⟩
    simpa only [FixedR42Cell.phaseCell, mem_setOf_eq, sub_self] using And.intro h0 h0
  obtain ⟨s,hs,hS⟩ := h.midpoint
  have hm := q48_strictMono.monotone
  have hs' : s ∈ Icc (q48 c.cell.lo : ℝ) (q48 c.cell.hi) :=
    ⟨(hm hg.2.1).trans hs.1, hs.2.trans (hm hg.2.2.2.1)⟩
  have ht := (h.slab.mono hcenter).injOn hT hs' (hG.trans hS.symm)
  exact ht.symm ▸ hs

def NeighborGuard (d e : Proposal) : Prop :=
  d.i = e.i ∧ d.j+1 = e.j ∧ max d.lo e.lo ≤ min d.hi e.hi

instance (d e : Proposal) : Decidable (NeighborGuard d e) := by unfold NeighborGuard; infer_instance

theorem neighboring_roots {d e : Proposal} {Ld Le : ℝ} (hd : Proof d Ld) (he : Proof e Le)
    (h : NeighborGuard d e) {q : Phase}
    (hq : q ∈ FixedR42Cell.phaseCell d) (hr : q ∈ FixedR42Cell.phaseCell e) :
    ∃ t, t ∈ Icc (q48 d.lo : ℝ) (q48 d.hi) ∧ t ∈ Icc (q48 e.lo : ℝ) (q48 e.hi) ∧ G q t = 0 := by
  obtain ⟨t,ht,hT⟩ := hd.slab.exists_root hq
  obtain ⟨u,hu,hU⟩ := he.slab.exists_root hr
  have hm := q48_strictMono.monotone
  have hL := h.2.2
  have hov : (Icc (q48 d.lo : ℝ) (q48 d.hi) ∩ Icc (q48 e.lo : ℝ) (q48 e.hi)).Nonempty :=
    ⟨q48 (max d.lo e.lo), ⟨hm (le_max_left _ _),hm (hL.trans (min_le_left _ _))⟩,
      ⟨hm (le_max_right _ _),hm (hL.trans (min_le_right _ _))⟩⟩
  have hu' := Ioo_subset_Icc_self hu
  have ht' := Ioo_subset_Icc_self ht
  have heq := hd.slab.agree he.slab hq hr hov ht' hu' hT hU
  exact ⟨t,ht',heq.symm ▸ hu',hT⟩

end ABG4.FixedR42Row
