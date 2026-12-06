module

public import ABG4.R42HalfMidpointCertified
public import ABG4.R42QuarterParent
public import SlopeAcceleration.HybridSlopeLedger

@[expose] public section

namespace ABG4.R42QuarterPhysicalEndpoint

open Filter Finset Harmonic MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Topology
open ABG4.DyadicInterval ABG4.FixedR42Cell ABG4.FixedR42Inputs ABG4.FixedR42Parent ABG4.FixedR42RowCache
  ABG4.IntegerRectSlabs ABG4.MaterializedPhase256 ABG4.MixedSignedEndpoint ABG4.Periodic
  ABG4.PeriodicTensorPeano4 ABG4.PhysicalMixedLayout ABG4.R42CatalogAssembly
  ABG4.R42FourthQuadrature ABG4.R42MixedQuadrature ABG4.R42PhysicalEndpoint ABG4.R42PointRows
  ABG4.R42QuarterParent ABG4.R42QuarterSlope ABG4.R42HybridSlopeLedger ABG4.RowReplay
  ABG4.TaperedGenerator

abbrev samples := ABG4.R42HalfMidpointRows.Certified.rows

/-- The arithmetic guards can be checked as soon as the representative
table is available. -/
def candidateAt (p : ParentIndex → Candidate) (i j : ℕ) : Candidate :=
  p (representative (i,j))

def midpointAttachedRow (p : ParentIndex → Candidate) (i : ℕ) : Bool :=
  (samples i).all fun s => decide (FineContainment (candidateAt p (i/2) (s.input.cell.j/2)) s)

def slopeAttachedRow (p : ParentIndex → Candidate) (L : Ledger) (i : ℕ) : Bool :=
  (List.range 1024).all fun j =>
    if canonical i j then decide (routeGuard L (candidateAt p (i/8) (j/8)) i j) else true

theorem midpoint_attachment_of_rows (P : ParentGuards)
    (h : ∀ i < 128, midpointAttachedRow P.candidate i = true) :
    ∀ i < 128, ∀ s ∈ samples i,
      FineContainment (actualCandidate P (i/2) (s.input.cell.j/2)) s := by
  intro i hi s hs
  exact of_decide_eq_true (List.all_eq_true.mp (h i hi) s hs)

theorem slope_attachment_of_rows (P : ParentGuards) (L : Ledger)
    (h : ∀ i < 512, slopeAttachedRow P.candidate L i = true) :
    ∀ i j, canonical i j → routeGuard L (actualCandidate P (i/8) (j/8)) i j := by
  intro i j hij
  obtain ⟨hi,hj⟩ := canonical_indices hij
  have h' := List.all_eq_true.mp (h i hi) j (List.mem_range.mpr hj)
  simp only [ite_eq_left hij] at h'
  have hc := of_decide_eq_true h'
  exact hc

private theorem center_in_parent (i j : ℕ) : center i j ∈ parentTile (i/2) (j/2) := by
  have mid (k : ℕ) : middle radius k ∈ tile radius k := by
    simp only [tile,cut,middle,Set.mem_Icc,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith [radius_pos]
  rw [center_eq_middle]
  exact ⟨tile_subset_parent _ (mid _), tile_subset_parent _ (mid _)⟩

/-- The original half of the fine midpoint grid is attached to the actual
quarter graph via the slabs on its physical phase tiles. -/
theorem midpoint_of_quarter_graph {P : ParentGuards} {T : Phase → ℝ} (hT : SelectedGraph P T)
    (hfit : ∀ i < 128, ∀ s ∈ samples i,
      FineContainment (actualCandidate P (i/2) (s.input.cell.j/2)) s) :
    (∑ i ∈ range 256, ∑ j ∈ range 256, H T (middle radius i,middle radius j)) /
      (256 : ℝ)^2 ≤ -35503/10^7 := by
  apply R42HalfMidpointCertified.midpoint_of_slabs hT.zero hT.mirror
  intro i hi s hs
  have h := ABG4.R42HalfMidpointRows.Certified.checked i hi
  have hm : index s ∈ (samples i).map index := List.mem_map.mpr ⟨s,hs,rfl⟩
  rw [h.indices] at hm
  obtain ⟨j,hj,he⟩ := List.mem_map.mp hm
  have hrow : s.input.cell.i = i := (congrArg Prod.fst he).symm
  have hcol : j = s.input.cell.j := congrArg Prod.snd he
  have hj' : s.input.cell.j < 256 := hcol ▸ List.mem_range.mp hj
  have hi₂ : i/2 < 128 := by omega
  have hj₂ : s.input.cell.j/2 < 128 := by omega
  have hmem : center s.input.cell.i s.input.cell.j ∈ parentTile (i/2) (s.input.cell.j/2) := by
    rw [hrow]
    exact center_in_parent _ _
  exact ⟨actualCandidate P (i/2) (s.input.cell.j/2), _, _, hfit i hi s hs,
    actualSlab P hi₂ hj₂, hmem, hT.bracket _ hi₂ _ hj₂ _ hmem⟩

private theorem slope_on_representative {P : ParentGuards} {T : Phase → ℝ}
    (hT : SelectedGraph P T) (L : Ledger)
    (hRoute : ∀ i j, canonical i j → routeGuard L (actualCandidate P (i/8) (j/8)) i j)
    {i j : ℕ} (hij : canonical i j) {q : Phase} (hq : q ∈ tileAt 1 i j) :
    slopeSq q (T q) < (79/100 : ℝ)^2 := by
  obtain ⟨hi,hj⟩ := canonical_indices hij
  have hi' : i/8 < 128 := by omega
  have hj' : j/8 < 128 := by omega
  let p := actualCandidate P (i/8) (j/8)
  have hguard : routeGuard L p i j := hRoute i j hij
  cases hr : route L i j with
  | none => simp [routeGuard,hr] at hguard
  | some d =>
      have ho : max p.cell.lo d.2.proposal.lo ≤ min p.cell.hi d.2.proposal.hi := by
        simpa only [routeGuard,hr] using hguard
      let leaf := d.2.leaf
      have hEnd := d.2.leaf_endpoints
      have hOverlap : max p.cell.lo leaf.lo ≤ min p.cell.hi leaf.hi := by
        simpa only [leaf,hEnd.1,hEnd.2] using ho
      let m := max p.cell.lo leaf.lo
      have mono := q48_strictMono.monotone
      have hI : (Icc (q48 p.cell.lo : ℝ) (q48 p.cell.hi) ∩
          Icc (q48 leaf.lo : ℝ) (q48 leaf.hi)).Nonempty :=
        ⟨q48 m,⟨mono (le_max_left _ _),mono (hOverlap.trans (min_le_left _ _))⟩,
          ⟨mono (le_max_right _ _),mono (hOverlap.trans (min_le_right _ _))⟩⟩
      have hs : q ∈ tileAt (factor d.1) (i/factor d.1) (j/factor d.1) :=
        tileAt_div _ (ABG4.R42SlopeLedger.factor_pos _) _ _ hq
      have hp := parent_mem_of_finest hq
      obtain ⟨u,hu,hzu⟩ := leaf.slab.exists_root hs
      have hu' := Ioo_subset_Icc_self hu
      have he := (actualSlab P hi' hj').agree leaf.slab hp hs hI
        (hT.bracket _ hi' _ hj' _ hp) hu' (hT.zero q) hzu
      rw [he]
      exact leaf.slope q hs u hu'

/-- Each slope root agrees with the quarter-selected parent root on a
common real slab. The same selected root supplies the spatial symmetries. -/
theorem slope_of_quarter_graph {P : ParentGuards} {T : Phase → ℝ} (hT : SelectedGraph P T)
    (L : Ledger)
    (hRoute : ∀ i j, canonical i j → routeGuard L (actualCandidate P (i/8) (j/8)) i j) :
    ∀ q, slopeSq q (T q) < (79/100 : ℝ)^2 := by
  have lower (i j : ℕ) (h : i+j ≤ 1023) (r : Phase) (hr : r ∈ tileAt 1 i j) :
      slopeSq r (T r) < (79/100 : ℝ)^2 := by
    by_cases hij : i ≤ j
    · exact slope_on_representative hT L hRoute ⟨hij,h⟩ hr
    · have hs : swapPhase r ∈ tileAt 1 j i := ⟨hr.2,hr.1⟩
      have hb := slope_on_representative hT L hRoute
        ⟨show j ≤ i by omega,show j+i ≤ 1023 by omega⟩ hs
      simpa only [hT.swap,slopeSq_swapPhase] using hb
  intro q
  obtain ⟨i,j,a,b,hi,hj,hq⟩ := finite_tile_shift q
  let r := phaseShift q a b
  have hs : slopeSq r (T r) < (79/100 : ℝ)^2 := by
    by_cases h : i+j ≤ 1023
    · exact lower i j h r hq
    · have hmr : mirrorPhase r ∈ tileAt 1 (1023-i) (1023-j) := by
        exact ⟨by simpa only [mirrorPhase,Nat.cast_one,one_mul] using
          coordinate_mirror hj (by simpa only [Nat.cast_one,one_mul] using hq.1),
          by simpa only [mirrorPhase,Nat.cast_one,one_mul] using
          coordinate_mirror hi (by simpa only [Nat.cast_one,one_mul] using hq.2)⟩
      have hb := lower (1023-i) (1023-j) (by omega) (mirrorPhase r) hmr
      simpa only [slopeSq,hT.mirror,slopeSq_mirrorPhase] using hb
  change slopeSq (phaseShift q a b) (T (phaseShift q a b)) < _ at hs
  rw [hT.periodic] at hs
  simpa only [slopeSq,phaseShift,phaseU_translate,phaseV_translate,vertical_translate] using hs

structure NumericalGuards (P : ParentGuards) (L : Ledger) : Prop where
  vertical : ∀ r, Canonical r → (denom precision : ℤ) ≤ 8*(parentRaw (P.candidate r) ModalPartialJet.eZ).lo
  fourth : FourthBudget P
  midpoint : ∀ i < 128, midpointAttachedRow P.candidate i = true
  slope : ∀ i < 512, slopeAttachedRow P.candidate L i = true

/-- One selected height supplies the tapered generator, strict signed
entropy bound, and actual site estimates used by the physical construction. -/
structure PhysicalWitness (P : ParentGuards) where
  T : Phase → ℝ
  selected : SelectedGraph P T
  mean : periodMean T < -(3549/1000000 : ℝ)
  data : PeriodicGraphData T
  generator : GeneratorBounds (taperRoot data)
  phase : R42PhaseGuards T
  high : HighSiteEstimates generator

theorem physical_witness (P : ParentGuards) (L : Ledger) (N : NumericalGuards P L) :
    Nonempty (PhysicalWitness P) := by
  obtain ⟨T,hT⟩ := periodic_quarter_parent_graph P
  have hM := midpoint_of_quarter_graph hT (midpoint_attachment_of_rows P N.midpoint)
  have hMean := entropy_of_quarter_parent_graph hT hM N.fourth
  have hV := vertical_one_eighth hT N.vertical
  have hS := slope_of_quarter_graph hT L (slope_attachment_of_rows P L N.slope)
  have hPhase : R42PhaseGuards T :=
    { smooth := hT.smooth.of_le (by norm_num)
      periodic := hT.periodic
      vertical_floor := hV
      slope_ratio := fun q => by
        have h := (div_lt_iff₀ (sq_pos_of_pos (hT.vertical_pos q))).mp (hS q)
        rw [mul_pow]
        exact h.le
      mean := by simpa only [Certificate.periodGain, Rat.cast_div, Rat.cast_ofNat] using hMean.le }
  obtain ⟨d,B⟩ := generator_of_graph hT.smooth.continuous hT.periodic hT.pos hT.zero hV hS
  obtain ⟨high⟩ := exists_r42_actual_high_site_estimates d B hPhase
  exact ⟨⟨T,hT,hMean,d,B,hPhase,high⟩⟩

theorem generator_and_high_sites (P : ParentGuards) (L : Ledger) (N : NumericalGuards P L) :
    ∃ (t : Ambient 2 → ℝ) (B : GeneratorBounds t), Nonempty (HighSiteEstimates B) := by
  obtain ⟨w⟩ := physical_witness P L N
  exact ⟨taperRoot w.data,w.generator,⟨w.high⟩⟩

theorem exact_dimension (P : ParentGuards) (L : Ledger) (N : NumericalGuards P L) :
    ∃ (D : Set (Ambient 3)), IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧
      (0 : Ambient 3) ∈ D ∧
      let μ := harmonicMeasure D 0
      μ (frontier D)ᶜ = 0 ∧
      (∀ᵐ x ∂μ, Tendsto (localDimensionQuotient μ x) (𝓝[>] 0)
        (𝓝 (2+21667200125/953884995657993))) ∧
      upperHausdorffDimension μ = ENNReal.ofReal (2+21667200125/953884995657993) := by
  obtain ⟨w⟩ := physical_witness P L N
  exact actual_exact_dimension_of_site_estimates w.generator w.high

#print axioms midpoint_attachment_of_rows
#print axioms slope_attachment_of_rows
#print axioms midpoint_of_quarter_graph
#print axioms slope_of_quarter_graph
#print axioms physical_witness
#print axioms generator_and_high_sites
#print axioms exact_dimension

end ABG4.R42QuarterPhysicalEndpoint
