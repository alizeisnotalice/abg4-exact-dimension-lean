module

public import ABG4.R42SlopeLedger
public import ABG4.R42PhysicalEndpoint

@[expose] public section

namespace ABG4.R42CataloguePhysical

open Filter Finset Harmonic MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Topology
open ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42Parent
  ABG4.FixedR42ParentGraph ABG4.FoldedParent ABG4.IntegerRectSlabs
  ABG4.MixedSignedEndpoint ABG4.Periodic ABG4.PeriodicPropagation
  ABG4.PhysicalMixedLayout ABG4.R42CatalogAssembly ABG4.R42PhysicalEndpoint
  ABG4.R42PointRows ABG4.R42QuarterSlope ABG4.R42SlopeLedger ABG4.RowReplay
  ABG4.TaperedGenerator

/-- Exact comparisons on the checked half-grid parent catalogue. -/
structure ParentGuards (K : Catalog) : Prop where
  derivative : ParentVertical K
  horizontal : ∀ i < 64, ∀ j < 128,
    ShareGuard (candidate K i j) (candidate K i ((j+1)%128))
  vertical : ∀ i < 63, ∀ j < 128,
    ShareGuard (candidate K i j) (candidate K (i+1) j)
  lowerSeam : ∀ j < 128, ShareGuard (candidate K 0 j) (candidate K 0 (127-j))
  upperSeam : ∀ j < 128, ShareGuard (candidate K 63 j) (candidate K 63 (127-j))
  fourthBudget : (∑ i ∈ range 64, ∑ j ∈ range 128, cost (get K i j)) ≤
    (2500 : ℤ)*64*128*denom precision

/-- The finalized parent atlas can supply its combined full-edge theorem.
The two seam guards are the vertical edges at rows 127 and 63. -/
theorem parentGuards_of_full_edges (K : Catalog) (hV : ParentVertical K)
    (hEdges :
      (∀ i < 128, ∀ j < 128,
        ShareGuard (foldedCandidate (candidate K) i j)
          (foldedCandidate (candidate K) i ((j+1)%128))) ∧
      (∀ i < 128, ∀ j < 128,
        ShareGuard (foldedCandidate (candidate K) i j)
          (foldedCandidate (candidate K) ((i+1)%128) j)))
    (hBudget : (∑ i ∈ range 64, ∑ j ∈ range 128, cost (get K i j)) ≤
      (2500 : ℤ)*64*128*denom precision) : ParentGuards K := by
  refine ⟨hV,?_,?_,?_,?_,hBudget⟩
  · intro i hi j hj
    simpa only [foldedCandidate,foldParentRow,ite_eq_left hi] using hEdges.1 i (by omega) j hj
  · intro i hi j hj
    have h0 : i < 64 := by omega
    have h1 : i+1 < 64 := by omega
    have he : (i+1)%128 = i+1 := Nat.mod_eq_of_lt (by omega)
    simpa only [he,foldedCandidate,foldParentRow,ite_eq_left h0,ite_eq_left h1] using
      hEdges.2 i (by omega) j hj
  · intro j hj
    have hRef : 127-(127-j) = j := by omega
    have h := hEdges.2 127 (by decide) (127-j) (by omega)
    simpa only [foldedCandidate,foldParentRow,show ¬ (127:ℕ) < 64 by decide, ite_false,
      show ((127+1)%128:ℕ)=0 by decide,show (0:ℕ) < 64 by decide, ite_true,
      show (127-127:ℕ)=0 by decide,hRef] using h
  · intro j hj
    have h := hEdges.2 63 (by decide) j hj
    simpa only [foldedCandidate,foldParentRow,show (63:ℕ) < 64 by decide, ite_true,
      show ((63+1)%128:ℕ)=64 by decide, show ¬ (64:ℕ) < 64 by decide, ite_false,
      show (127-64:ℕ)=63 by decide] using h

/-- The checked fine points are attached to the same parent catalogue used
to select the periodic zero. -/
structure MidpointGuards (K : Catalog) (rows : ℕ → List Sample) (totals : ℕ → ℤ) : Prop where
  checked : ∀ i < 256, CheckedRow i (rows i) (totals i)
  attached : ∀ i < 256, ∀ s ∈ rows i,
    FineContainment (foldedCandidate (candidate K) (i/2) (s.input.cell.j/2)) s
  midpointBudget : (∑ i ∈ range 256, totals i)*10^7 ≤
    (-35503 : ℤ)*256^2*denom precision

theorem midpointGuards_of_indexed (K : Catalog) (rows : ℕ → List Sample) (totals : ℕ → ℤ)
    (fallback : Sample) (checked : ∀ i < 256, CheckedRow i (rows i) (totals i))
    (attached : ∀ i < 256, ∀ j < 256,
      FineContainment (foldedCandidate (candidate K) (i/2) (j/2)) ((rows i).getD j fallback))
    (budget : (∑ i ∈ range 256, totals i)*10^7 ≤
      (-35503 : ℤ)*256^2*denom precision) :
    MidpointGuards K rows totals :=
  ⟨checked, fine_containment_of_indexed K rows totals fallback checked attached, budget⟩

/-- The exact phase data and physical generator are built on a single real
height function. The finite brackets refer to this same selected branch. -/
structure PhaseWitness (K : Catalog) (rows : ℕ → List Sample) where
  T : Phase → ℝ
  boundary : PeriodicGraphData T
  generator : GeneratorBounds (taperRoot boundary)
  guards : R42PhaseGuards T
  smooth4 : ContDiff ℝ 4 T
  strictMean : periodMean T < -(3549/1000000 : ℝ)
  parentHeight : FoldedHeight K T
  midpointBrackets : ∀ i < 256, ∀ s ∈ rows i,
    T (ABG4.MaterializedPhase256.center s.input.cell.i s.input.cell.j) ∈
      Icc (q48 s.input.cell.mlo : ℝ) (q48 s.input.cell.mhi)

theorem phaseGuards_of_quarter_catalogue
    (K : Catalog) (Q : QuarterCover K) (p : ParentGuards K)
    (rows : ℕ → List Sample) (totals : ℕ → ℤ) (m : MidpointGuards K rows totals) :
    Nonempty (PhaseWitness K rows) := by
  obtain ⟨T,hT,hpos,hzero,_,hper,hm,hmean,ht⟩ :=
    ABG4.R42FoldedParentPointAttach.periodic_entropy_of_folded_certificates (candidate K)
      (fun i j => (get K i j).2) rows totals (fun _ hi _ hj => get_index K hi hj)
      (fun _ hi _ hj => get_checked K hi hj)
      p.horizontal p.vertical p.lowerSeam p.upperSeam
      m.checked m.attached m.midpointBudget p.fourthBudget
  have hPer : PhasePeriodic T := hper
  have hV : ∀ q, (1/8 : ℝ) ≤ vertical q (T q) := vertical_from_catalog K p.derivative hper ht
  have hS := slope_from_quarter K Q hT.continuous (fun q => (hpos q).le)
    hzero hper hm ht p.derivative
  have hSlope (q : Phase) :
      (phaseU q (T q)-phaseV q (T q)/2)^2+(3/4:ℝ)*phaseV q (T q)^2 ≤
        ((79/100:ℝ)*vertical q (T q))^2 := by
    have hp : 0 < vertical q (T q) := (by norm_num : (0:ℝ) < 1/8).trans_le (hV q)
    have hs := (div_lt_iff₀ (sq_pos_of_pos hp)).mp (hS q)
    rw [mul_pow]
    exact hs.le
  have hPhase : R42PhaseGuards T :=
    { smooth := hT.of_le (by norm_num)
      periodic := hPer
      vertical_floor := hV
      slope_ratio := hSlope
      mean := by simpa only [Certificate.periodGain, Rat.cast_div, Rat.cast_ofNat] using hmean.le }
  obtain ⟨d,B⟩ := generator_of_graph hT.continuous hPer hpos hzero hV hS
  exact ⟨⟨T,d,B,hPhase,hT,hmean,ht,fun i hi s hmem =>
    midpoint_bracket_from_catalog K hzero ht hi (m.checked i hi) (m.attached i hi) s hmem⟩⟩

/-- The future typed slope atlas supplies the quarter cover through its
finite, exact per-row attachment checks. -/
theorem phaseGuards_of_indexed_catalogue
    (K : Catalog) (L : Ledger) (Lrows : ∀ i < 512, attachedRow K L i = true)
    (p : ParentGuards K) (rows : ℕ → List Sample) (totals : ℕ → ℤ)
    (m : MidpointGuards K rows totals) : Nonempty (PhaseWitness K rows) :=
  phaseGuards_of_quarter_catalogue K (quarterOfLedger K L (guards_of_rows K L Lrows))
    p rows totals m

/-- The analytic physical endpoint supplies its actual fine charge on
the same generator selected by the complete numerical catalogue. -/
theorem exact_dimension_of_indexed_catalogue
    (K : Catalog) (L : Ledger) (Lrows : ∀ i < 512, attachedRow K L i = true)
    (p : ParentGuards K) (rows : ℕ → List Sample) (totals : ℕ → ℤ)
    (m : MidpointGuards K rows totals) :
    ∃ (D : Set (Ambient 3)), IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧
      (0 : Ambient 3) ∈ D ∧
      let μ := harmonicMeasure D 0
      μ (frontier D)ᶜ = 0 ∧
      (∀ᵐ x ∂μ, Tendsto (localDimensionQuotient μ x) (𝓝[>] 0)
        (𝓝 (2+21667200125/953884995657993))) ∧
      upperHausdorffDimension μ = ENNReal.ofReal (2+21667200125/953884995657993) := by
  obtain ⟨w⟩ := phaseGuards_of_indexed_catalogue K L Lrows p rows totals m
  exact exact_dimension_from_r42_guards w.boundary w.generator w.guards

#print axioms parentGuards_of_full_edges
#print axioms midpointGuards_of_indexed
#print axioms phaseGuards_of_quarter_catalogue
#print axioms phaseGuards_of_indexed_catalogue
#print axioms R42PhysicalEndpoint.exact_dimension_from_r42_guards
#print axioms exact_dimension_of_indexed_catalogue

end ABG4.R42CataloguePhysical
