module

public import ABG4.R42CataloguePhysical

@[expose] public section

namespace ABG4.R42HalfMidpointFold

open Filter Finset Harmonic MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Topology
open ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42Parent
  ABG4.FixedR42ParentGraph ABG4.FixedR42RowCache ABG4.FoldedParent ABG4.IntegerRectSlabs
  ABG4.MaterializedPhase256 ABG4.MixedSignedEndpoint ABG4.Periodic
  ABG4.PeriodicPropagation ABG4.PeriodicTensorPeano4 ABG4.PhysicalMixedLayout
  ABG4.R42CatalogAssembly ABG4.R42CataloguePhysical ABG4.R42FourthQuadrature
  ABG4.R42PhysicalEndpoint ABG4.R42PointRows ABG4.R42QuarterSlope
  ABG4.R42SlopeLedger ABG4.RowReplay ABG4.TaperedGenerator

private theorem middle_reflect {i : ℕ} (hi : i < 256) :
    middle radius (255-i) = 2 * Real.pi - middle radius i := by
  unfold middle cut radius
  rw [Nat.cast_sub (show i ≤ 255 by omega)]
  push_cast
  ring

theorem center_reflect {i j : ℕ} (hi : i < 256) (hj : j < 256) :
    center (255-i) (255-j) = mirrorPhase (center i j) := by
  rw [center_eq_middle, center_eq_middle]
  change (middle radius (255-j), middle radius (255-i)) =
    (2 * Real.pi - middle radius j, 2 * Real.pi - middle radius i)
  rw [middle_reflect hi, middle_reflect hj]

/-- The original 256-square midpoint set pairs into orbits of size two. -/
theorem midpoint_sum_of_half {T : Phase → ℝ} (href : ∀ q, T (mirrorPhase q) = T q) :
    (∑ i ∈ range 256, ∑ j ∈ range 256, H T (center i j)) =
      2 * ∑ i ∈ range 128, ∑ j ∈ range 256, H T (center i j) := by
  let row (i : ℕ) := ∑ j ∈ range 256, H T (center i j)
  change (∑ i ∈ range 256, row i) = 2 * ∑ i ∈ range 128, row i
  have hrow (i : ℕ) (hi : i < 256) : row (255-i) = row i := by
    calc
      _ = ∑ j ∈ range 256, H T (center (255-i) (255-j)) :=
        (Finset.sum_range_reflect (fun j => H T (center (255-i) j)) 256).symm
      _ = _ := by
        apply sum_congr rfl
        intro j hj
        rw [center_reflect hi (mem_range.mp hj), H_mirrorPhase href]
  have hUpper : (∑ i ∈ range 128, row (128+i)) = ∑ i ∈ range 128, row i := by
    calc
      _ = ∑ i ∈ range 128, row (127-i) := by
        apply sum_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        rw [← hrow (128+i) (by omega), show 255-(128+i) = 127-i by omega]
      _ = _ := Finset.sum_range_reflect row 128
  rw [show (256 : ℕ) = 128+128 by decide, Finset.sum_range_add, hUpper, two_mul]

/-- The premise is the numerical conclusion of a single exact row attachment. -/
theorem midpoint_of_half_real_rows {T : Phase → ℝ} (totals : ℕ → ℤ)
    (href : ∀ q, T (mirrorPhase q) = T q)
    (hrows : ∀ i < 128, (∑ j ∈ range 256, H T (center i j)) *
      (denom precision : ℝ) ≤ (totals i : ℝ))
    (hbudget : (2 * ∑ i ∈ range 128, totals i)*10^7 ≤
      (-35503 : ℤ)*256^2*denom precision) :
    (∑ i ∈ range 256, ∑ j ∈ range 256, H T (middle radius i,middle radius j)) /
      (256 : ℝ)^2 ≤ -35503/10^7 := by
  have hs : (∑ i ∈ range 128, (∑ j ∈ range 256, H T (center i j)) *
      (denom precision : ℝ)) ≤ ∑ i ∈ range 128, (totals i : ℝ) :=
    sum_le_sum (fun i hi => hrows i (mem_range.mp hi))
  rw [← sum_mul, ← Int.cast_sum] at hs
  have hb : (2 * ((∑ i ∈ range 128, totals i : ℤ) : ℝ))*10^7 ≤
      (-35503 : ℝ)*256^2*(denom precision : ℝ) := by exact_mod_cast hbudget
  have hfold := midpoint_sum_of_half href
  simp only [center_eq_middle, ← (show radius = Real.pi/256 from rfl)] at hs hfold
  rw [sum_comm (s := range 256) (t := range 256)] at hfold
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 256^2)).2
  apply (mul_le_mul_iff_of_pos_right (denom_real_pos precision)).mp
  rw [hfold]
  nlinarith only [hs,hb]

/-- Exact receipts and parent containment are required only on rows 0 to 127. -/
structure HalfMidpointGuards (K : Catalog) (rows : ℕ → List Sample)
    (totals : ℕ → ℤ) : Prop where
  checked : ∀ i < 128, CheckedRow i (rows i) (totals i)
  attached : ∀ i < 128, ∀ s ∈ rows i,
    FineContainment (foldedCandidate (candidate K) (i/2) (s.input.cell.j/2)) s
  midpointBudget : (2 * ∑ i ∈ range 128, totals i)*10^7 ≤
    (-35503 : ℤ)*256^2*denom precision

/-- The local attachment uses one certified parent row and its point samples. -/
theorem attached_of_parent_row (K : Catalog) {i : ℕ} (hi : i < 128)
    {samples : List Sample} {total : ℤ} (h : CheckedRow i samples total)
    (parts : (b : Fin 8) → Chunk (i/2) b)
    (hparts : K ⟨i/2, by omega⟩ = parts)
    (ha : ∀ s ∈ samples, FineContainment (rowGet parts (s.input.cell.j/2)).1 s) :
    ∀ s ∈ samples, FineContainment
      (foldedCandidate (candidate K) (i/2) (s.input.cell.j/2)) s := by
  intro s hs
  have hm : index s ∈ samples.map index := List.mem_map.mpr ⟨s,hs,rfl⟩
  rw [h.indices] at hm
  obtain ⟨j,hj,hindex⟩ := List.mem_map.mp hm
  have he : j = s.input.cell.j := congrArg Prod.snd hindex
  have hcol : s.input.cell.j < 256 := he ▸ List.mem_range.mp hj
  have hr : i/2 < 64 := by omega
  have hc : s.input.cell.j/2 < 128 := by omega
  simp only [foldedCandidate, foldParentRow, ite_eq_left hr, candidate,
    get_eq_rowGet K ⟨i/2,hr⟩ hc, hparts]
  exact ha s hs

theorem half_row_real_sum (K : Catalog) (rows : ℕ → List Sample) (totals : ℕ → ℤ)
    (h : HalfMidpointGuards K rows totals) {T : Phase → ℝ} (hz : ∀ q, G q (T q) = 0)
    (ht : FoldedHeight K T) (i : ℕ) (hi : i < 128) :
    (∑ j ∈ range 256, H T (center i j)) * (denom precision : ℝ) ≤ (totals i : ℝ) :=
  R42FoldedParentPointAttach.actual_sum_folded (h.checked i hi) (by omega) (candidate K) hz
    (fun _ hx _ hy => get_index K hx hy)
    (fun _ hx _ hy => ⟨(get_checked K hx hy).data, (get_checked K hx hy).geometry⟩)
    ht (h.attached i hi)

/-- Real slabs also attach the unchanged point receipts when the graph is
selected by an analytically reconstructed parent atlas. -/
theorem row_real_sum_of_local_slabs {i : ℕ} {samples : List Sample} {total : ℤ}
    (h : CheckedRow i samples total) {T : Phase → ℝ} (hz : ∀ q, G q (T q) = 0)
    (hslab : ∀ s ∈ samples, ∃ (p : Candidate) (C : Set Phase) (d : ℝ),
      FineContainment p s ∧
      Slab C (q48 p.cell.lo) (q48 p.cell.hi) d ∧
      center s.input.cell.i s.input.cell.j ∈ C ∧
      T (center s.input.cell.i s.input.cell.j) ∈ Icc (q48 p.cell.lo : ℝ) (q48 p.cell.hi)) :
    (∑ j ∈ range 256, H T (center i j)) * (denom precision : ℝ) ≤ (total : ℝ) := by
  have hpoint (s : Sample) (hs : s ∈ samples) :
      H T (center s.input.cell.i s.input.cell.j) * (denom precision : ℝ) ≤ (upper s : ℝ) := by
    obtain ⟨p,C,d,hfit,hS,hC,hT⟩ := hslab s hs
    exact (R42FoldedParentPointAttach.point_sound_in_slab s.input p
      (pointGuard_of_fast s p (h.data s hs) (h.points s hs) hfit.1 hfit.2)
      hS hz hC hT).2
  have hadd (xs : List Sample) (hx : ∀ s ∈ xs, s ∈ samples) :
      (xs.map (fun s => H T (center s.input.cell.i s.input.cell.j))).sum * (denom precision : ℝ) ≤
        ((xs.map upper).sum : ℤ) := by
    induction xs with
    | nil => simp
    | cons s ys ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul]
      exact add_le_add (hpoint s (hx s List.mem_cons_self))
        (ih fun t ht => hx t (List.mem_cons_of_mem _ ht))
  have ht := hadd samples (fun _ hs => hs)
  have he : (samples.map fun s => H T (center s.input.cell.i s.input.cell.j)).sum =
      ∑ j ∈ range 256, H T (center i j) := by
    have hl := congrArg (fun xs : List (ℕ × ℕ) =>
      (xs.map fun r => H T (center r.1 r.2)).sum) h.indices
    simp only [List.map_map, Function.comp_def, index] at hl
    have erange : (List.range 256).toFinset = range 256 := by
      ext j
      simp
    rw [hl, list_sum_eq_finset _ List.nodup_range, erange]
  rwa [he, h.sum] at ht

/-- The analytic graph is selected by the verified parent atlas; its own
central reflection is used to complete the midpoint quadrature. -/
theorem phaseGuards_of_half_catalogue
    (K : Catalog) (Q : QuarterCover K) (p : ParentGuards K)
    (rows : ℕ → List Sample) (totals : ℕ → ℤ) (m : HalfMidpointGuards K rows totals) :
    ∃ (T : Phase → ℝ) (d : PeriodicGraphData T),
      ∃ _ : GeneratorBounds (taperRoot d), R42PhaseGuards T := by
  obtain ⟨hH,hV⟩ := folded_edges_of_half (candidate K)
    p.horizontal p.vertical p.lowerSeam p.upperSeam
  have hidx i hi j hj := get_index K (i := i) (j := j) hi hj
  have hcheck i hi j hj := get_checked K (i := i) (j := j) hi hj
  have hg i hi j hj := And.intro (hcheck i hi j hj).data (hcheck i hi j hj).geometry
  obtain ⟨T,hT,hpos,hzero,hvert,hper,hm,ht⟩ :=
    periodic_folded_parent_graph (candidate K) hidx hg hH hV
  have hM := midpoint_of_half_real_rows totals hm
    (half_row_real_sum K rows totals m hzero ht) m.midpointBudget
  have hmean := entropy_of_folded_parent_graph hT hzero hvert hper hm (candidate K)
    (fun i j => (get K i j).2) hidx hcheck ht hM p.fourthBudget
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
  exact ⟨T,d,B,hPhase⟩

theorem exact_dimension_of_half_catalogue
    (K : Catalog) (L : Ledger) (Lrows : ∀ i < 512, attachedRow K L i = true)
    (p : ParentGuards K) (rows : ℕ → List Sample) (totals : ℕ → ℤ)
    (m : HalfMidpointGuards K rows totals) :
    ∃ (D : Set (Ambient 3)), IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧
      (0 : Ambient 3) ∈ D ∧
      let μ := harmonicMeasure D 0
      μ (frontier D)ᶜ = 0 ∧
      (∀ᵐ x ∂μ, Tendsto (localDimensionQuotient μ x) (𝓝[>] 0)
        (𝓝 (2+21667200125/953884995657993))) ∧
      upperHausdorffDimension μ = ENNReal.ofReal (2+21667200125/953884995657993) := by
  obtain ⟨T,d,B,hPhase⟩ := phaseGuards_of_half_catalogue K
    (quarterOfLedger K L (guards_of_rows K L Lrows)) p rows totals m
  exact exact_dimension_from_r42_guards d B hPhase

#print axioms center_reflect
#print axioms midpoint_sum_of_half
#print axioms midpoint_of_half_real_rows
#print axioms attached_of_parent_row
#print axioms half_row_real_sum
#print axioms row_real_sum_of_local_slabs
#print axioms phaseGuards_of_half_catalogue
#print axioms exact_dimension_of_half_catalogue

end ABG4.R42HalfMidpointFold
