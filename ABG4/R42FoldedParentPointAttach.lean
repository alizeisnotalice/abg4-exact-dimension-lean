module

public import ABG4.R42FoldedParentEdges
public import ABG4.R42PointRows

@[expose] public section
namespace ABG4.R42FoldedParentPointAttach

open Set Finset
open scoped BigOperators ContDiff
open ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42RowCache ABG4.FixedR42Row
  ABG4.FixedR42Center ABG4.FixedR42Cell ABG4.FixedR42Entropy ABG4.FixedR42EntropyBudget
  ABG4.FixedR42Parent ABG4.FixedExprCertificate ABG4.FixedR42MixedBudget
  ABG4.FixedR42ParentGraph ABG4.Periodic ABG4.PeriodicTensorPeano4 ABG4.R42FourthQuadrature ABG4.R42MixedQuadrature
  ABG4.MaterializedPhase256 ABG4.ModalPartialJet ABG4.RowReplay ABG4.R42PointRows
  ABG4.IntegerRectSlabs

private theorem pointRoot (c : Candidate) (hd : DataGuard c)
    (hl : 0 < c.cell.lo) (hz : c.cell.lo < c.cell.z)
    (hm : MidGuard c.cell (jetAt c) (Lower c)) :
    ∃ s ∈ Icc (q48 c.cell.mlo : ℝ) (q48 c.cell.mhi), G (center c.cell.i c.cell.j) s = 0 := by
  rcases hm with ⟨ml,mm,_mh,hL,hU⟩
  have H (z : ℤ) (hlo : c.cell.lo ≤ z) :
      (endpointValue c.cell (jetAt c) (Lower c) z).Has (G (center c.cell.i c.cell.j) (q48 z : ℝ)) := by
    have hZ : (exact48 (z-c.cell.z)).Has ((q48 z : ℝ)-q48 c.cell.z) := by
      rw [← q48_difference]
      exact exact48_sound _
    simpa only [endpointValue, add_zero, Prod.mk.eta, raw_zero] using
      rawFixed_sound c.cell (jetAt c) (Lower c) (jetGuard_sound c (hl.trans hz).le hd.1 hd.2.2)
        (expGuard_sound hl.le hd.2.1) (q48_strictMono.monotone hz.le) zero
        zeroFixed_sound zeroFixed_sound hZ (q48_strictMono.monotone hlo)
  have Glo : G (center c.cell.i c.cell.j) (q48 c.cell.mlo : ℝ) < 0 := by
    have h := (H _ ml).2.trans_lt (show ((endpointValue c.cell (jetAt c) (Lower c) c.cell.mlo).hi : ℝ) < 0
      by exact_mod_cast hL)
    exact (mul_lt_mul_iff_of_pos_right (denom_real_pos _)).mp (by simpa only [zero_mul] using h)
  have Ghi : 0 < G (center c.cell.i c.cell.j) (q48 c.cell.mhi : ℝ) := by
    have h := (show (0:ℝ) < ((endpointValue c.cell (jetAt c) (Lower c) c.cell.mhi).lo : ℝ)
      by exact_mod_cast hU).trans_le (H _ (ml.trans mm)).1
    exact (mul_pos_iff_of_pos_right (denom_real_pos _)).mp h
  have hc := continuous_iff_continuousAt.mpr (fun z => (vertical_deriv (center c.cell.i c.cell.j) z).continuousAt)
  exact intermediate_value_Icc (q48_strictMono.monotone mm) hc.continuousOn ⟨Glo.le,Ghi.le⟩

/-- The signed root bracket is contained in the parent slab at the fine
center. Its root is therefore the same as the root defining the density. -/
theorem point_sound_in_slab (c p : Candidate) {B : Fixed precision} (h : PointGuard c p B)
    {C : Set Phase} {m : ℝ} (hSlab : Slab C (q48 p.cell.lo) (q48 p.cell.hi) m)
    {T : Phase → ℝ} (hzero : ∀ q, G q (T q) = 0)
    (hphase : center c.cell.i c.cell.j ∈ C)
    (ht : T (center c.cell.i c.cell.j) ∈ Icc (q48 p.cell.lo : ℝ) (q48 p.cell.hi)) :
    B.Has (H T (center c.cell.i c.cell.j)) := by
  obtain ⟨hd, hlo, hcz, hm, hml, hmh, hB⟩ := h
  let q := center c.cell.i c.cell.j
  obtain ⟨s,hs,hzs⟩ := pointRoot c hd hlo hcz hm
  have hs' : s ∈ Icc (q48 p.cell.lo : ℝ) (q48 p.cell.hi) :=
    ⟨(q48_strictMono.monotone hml).trans hs.1, hs.2.trans (q48_strictMono.monotone hmh)⟩
  have heq : T q = s := (hSlab.mono hphase).injOn ht hs' ((hzero q).trans hzs.symm)
  have b (a : Index) : (midpointRaw c a).Has (raw a q (T q)) := by
    have h := rawFixed_sound c.cell (jetAt c) (Lower c)
      (jetGuard_sound c (hlo.trans hcz).le hd.1 hd.2.2) (expGuard_sound hlo.le hd.2.1)
      (q48_strictMono.monotone hcz.le) a zeroFixed_sound zeroFixed_sound
      (wholeDepth_sound {c.cell with lo:=c.cell.mlo,hi:=c.cell.mhi} (heq.symm ▸ hs))
      ((q48_strictMono.monotone hm.1).trans (heq.symm ▸ hs.1))
    simpa only [midpointRaw, add_zero, Prod.mk.eta] using h
  have hcoord := raw_first_coordinates q (T q)
  rw [midpointDensityFast_eq] at hB
  exact fixedDensity_sound (T := T)
    (hcoord.2.1 ▸ b eU) (hcoord.2.2 ▸ b eV) (hcoord.1 ▸ b eZ) hB

private theorem node_mem_parentTile (i j : ℕ) : center i j ∈ parentTile (i/2) (j/2) := by
  have mid (k : ℕ) : middle radius k ∈ tile radius k := by
    simp only [tile,cut,middle,Set.mem_Icc,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith [radius_pos]
  rw [center_eq_middle]
  exact ⟨tile_subset_parent _ (mid _),tile_subset_parent _ (mid _)⟩

/-- A checked fine row attaches to the real folded graph through bracket containment
and the analytically transported positive-slope slab at each fine center. -/
theorem actual_sum_folded {i : ℕ} {samples : List Sample} {total : ℤ}
    (h : CheckedRow i samples total) (hi : i < 256) (parent : ℕ → ℕ → Candidate)
    {T : Phase → ℝ} (hz : ∀ q, G q (T q) = 0)
    (hidx : ∀ u < 64, ∀ v < 128, (parent u v).cell.i = u ∧ (parent u v).cell.j = v)
    (hg : ∀ u < 64, ∀ v < 128, ParentData (parent u v) ∧ ParentGeometry (parent u v))
    (ht : ∀ u < 128, ∀ v < 128, ∀ q ∈ parentTile u v,
      let p := foldedCandidate parent u v
      T q ∈ Icc (q48 p.cell.lo : ℝ) (q48 p.cell.hi))
    (hc : ∀ s ∈ samples, let p := foldedCandidate parent (i/2) (s.input.cell.j/2)
      p.cell.lo ≤ s.input.cell.mlo ∧ s.input.cell.mhi ≤ p.cell.hi) :
    (∑ j ∈ range 256, H T (center i j)) * (denom precision : ℝ) ≤ (total : ℝ) := by
  have node (s : Sample) (hs : s ∈ samples) :
      H T (center s.input.cell.i s.input.cell.j) * (denom precision : ℝ) ≤ (upper s : ℝ) := by
    have hm : index s ∈ samples.map index := List.mem_map.mpr ⟨s,hs,rfl⟩
    rw [h.indices] at hm
    obtain ⟨j,hj,he⟩ := List.mem_map.mp hm
    have hsi : s.input.cell.i = i := (congrArg Prod.fst he).symm
    have hsj_eq : j = s.input.cell.j := congrArg Prod.snd he
    have hsj : s.input.cell.j < 256 := hsj_eq ▸ List.mem_range.mp hj
    have hI : i/2 < 128 := by omega
    have hJ : s.input.cell.j/2 < 128 := by omega
    have hP : center s.input.cell.i s.input.cell.j ∈ parentTile (i/2) (s.input.cell.j/2) := by
      rw [hsi]
      exact node_mem_parentTile _ _
    have hS := folded_parent_slab parent hidx hg hI hJ
    obtain ⟨hlo,hhi⟩ := hc s hs
    exact (point_sound_in_slab s.input _
      (pointGuard_of_fast s _ (h.data s hs) (h.points s hs) hlo hhi)
      hS hz hP (ht _ hI _ hJ _ hP)).2
  have hadd (xs : List Sample) (hx : ∀ s ∈ xs, s ∈ samples) :
      (xs.map (fun s => H T (center s.input.cell.i s.input.cell.j))).sum * (denom precision : ℝ) ≤
        ((xs.map upper).sum : ℤ) := by
    induction xs with
    | nil => simp
    | cons s ys ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul]
      exact add_le_add (node s (hx s List.mem_cons_self)) (ih fun t ht => hx t (List.mem_cons_of_mem _ ht))
  have ht := hadd samples (fun _ hs => hs)
  have he : (samples.map fun s => H T (center s.input.cell.i s.input.cell.j)).sum =
      ∑ j ∈ range 256, H T (center i j) := by
    have hl := congrArg (fun xs : List (ℕ × ℕ) => (xs.map fun r => H T (center r.1 r.2)).sum) h.indices
    simp only [List.map_map, Function.comp_def, index] at hl
    have erange (n : ℕ) : (List.range n).toFinset = range n := by
      ext j
      simp
    rw [hl, list_sum_eq_finset _ List.nodup_range, erange]
  rwa [he, h.sum] at ht

/-- Combine the existing exact fine-row budgets after attaching each sample
to the selected graph on its actual reflected parent slab. -/
theorem midpoint_of_folded_rows {T : Phase → ℝ} (rows : ℕ → List Sample) (totals : ℕ → ℤ)
    (hrows : ∀ i < 256, CheckedRow i (rows i) (totals i))
    (hbudget : (∑ i ∈ range 256, totals i)*10^7 ≤ (-35503 : ℤ)*256^2*denom precision)
    (hz : ∀ q, G q (T q) = 0) (parent : ℕ → ℕ → Candidate)
    (hidx : ∀ i < 64, ∀ j < 128, (parent i j).cell.i = i ∧ (parent i j).cell.j = j)
    (hg : ∀ i < 64, ∀ j < 128, ParentData (parent i j) ∧ ParentGeometry (parent i j))
    (ht : ∀ i < 128, ∀ j < 128, ∀ q ∈ parentTile i j,
      let p := foldedCandidate parent i j
      T q ∈ Icc (q48 p.cell.lo : ℝ) (q48 p.cell.hi))
    (hc : ∀ i < 256, ∀ s ∈ rows i, let p := foldedCandidate parent (i/2) (s.input.cell.j/2)
      p.cell.lo ≤ s.input.cell.mlo ∧ s.input.cell.mhi ≤ p.cell.hi) :
    (∑ i ∈ range 256, ∑ j ∈ range 256, H T (middle radius i,middle radius j)) /
      (256 : ℝ)^2 ≤ -35503/10^7 := by
  have hs : (∑ i ∈ range 256, (∑ j ∈ range 256, H T (center i j)) * (denom precision : ℝ)) ≤
      ∑ i ∈ range 256, (totals i : ℝ) := by
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    exact actual_sum_folded (hrows i hi') hi' parent hz hidx hg ht (hc i hi')
  rw [← sum_mul, ← Int.cast_sum] at hs
  have hR : ((∑ i ∈ range 256, totals i : ℤ) : ℝ)*10^7 ≤
      (-35503 : ℝ)*256^2*(denom precision : ℝ) := by exact_mod_cast hbudget
  simp only [center_eq_middle, ← (show radius = Real.pi/256 from rfl)] at hs
  rw [sum_comm (s := range 256) (t := range 256)] at hs
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 256^2)).2
  apply (mul_le_mul_iff_of_pos_right (denom_real_pos precision)).mp
  nlinarith only [hs,hR]

/-- End-to-end exact implication with a half-grid parent ledger and the frozen
fine midpoint rows. No parent premise is required on the reflected half. -/
theorem periodic_entropy_of_folded_certificates (parent : ℕ → ℕ → Candidate)
    (W : ℕ → ℕ → Fixed precision × Fixed precision)
    (rows : ℕ → List Sample) (totals : ℕ → ℤ)
    (hidx : ∀ i < 64, ∀ j < 128, (parent i j).cell.i = i ∧ (parent i j).cell.j = j)
    (hc : ∀ i < 64, ∀ j < 128, CheckedCell (parent i j) (W i j))
    (hh : ∀ i < 64, ∀ j < 128, ShareGuard (parent i j) (parent i ((j+1)%128)))
    (hv : ∀ i < 63, ∀ j < 128, ShareGuard (parent i j) (parent (i+1) j))
    (hfirst : ∀ j < 128, ShareGuard (parent 0 j) (parent 0 (127-j)))
    (hlast : ∀ j < 128, ShareGuard (parent 63 j) (parent 63 (127-j)))
    (hr : ∀ i < 256, CheckedRow i (rows i) (totals i))
    (ha : ∀ i < 256, ∀ s ∈ rows i, let p := foldedCandidate parent (i/2) (s.input.cell.j/2)
      p.cell.lo ≤ s.input.cell.mlo ∧ s.input.cell.mhi ≤ p.cell.hi)
    (hm : (∑ i ∈ range 256, totals i)*10^7 ≤ (-35503 : ℤ)*256^2*denom precision)
    (hf : (∑ i ∈ range 64, ∑ j ∈ range 128, (absMax (W i j).1+absMax (W i j).2)) ≤
      (2500 : ℤ)*64*128*denom precision) :
    ∃ T : Phase → ℝ, ContDiff ℝ 4 T ∧ (∀ q, 0 < T q) ∧
      (∀ q, G q (T q) = 0) ∧ (∀ q, 0 < vertical q (T q)) ∧
      (∀ q i j, T (phaseShift q i j) = T q) ∧
      (∀ q, T (mirrorPhase q) = T q) ∧ periodMean T < -(3549/1000000 : ℝ) ∧
      (∀ i < 128, ∀ j < 128, ∀ q ∈ parentTile i j,
        let p := foldedCandidate parent i j
        T q ∈ Icc (q48 p.cell.lo : ℝ) (q48 p.cell.hi)) := by
  obtain ⟨hH,hV⟩ := folded_edges_of_half parent hh hv hfirst hlast
  have hg i hi j hj := And.intro (hc i hi j hj).data (hc i hi j hj).geometry
  obtain ⟨T,hT,hpos,hz,hvert,hper,href,ht⟩ := periodic_folded_parent_graph parent hidx hg hH hV
  have hM := midpoint_of_folded_rows rows totals hr hm hz parent hidx hg ht ha
  exact ⟨T,hT,hpos,hz,hvert,hper,href,
    entropy_of_folded_parent_graph hT hz hvert hper href parent W hidx hc ht hM hf,ht⟩

#print axioms point_sound_in_slab
#print axioms actual_sum_folded
#print axioms midpoint_of_folded_rows
#print axioms periodic_entropy_of_folded_certificates

end ABG4.R42FoldedParentPointAttach
