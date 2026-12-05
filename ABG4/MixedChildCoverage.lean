module

public import ABG4.ChildCoverageGeometry
public import ABG4.ConcreteChildSeams
public import ABG4.MixedPrefixGeometry
public import ABG4.PhysicalChildFlux

@[expose] public section

namespace ABG4.PhysicalMixedLayout

open Harmonic MeasureTheory Metric MixedPrefixGeometry OrganizedSites PhysicalStage RoundedGenerator Set SixFaces
open scoped ENNReal Topology

theorem suffixRoot_zero_eq_mixedRoot {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) :
    suffixRoot B p 0 = horizontalRoot (mixedGraft B p) := by
  unfold suffixRoot
  congr 1
  rw [mixedGraft_eq_address_union]
  let h := roundedNodeHeight t
  let a := (rules h p).root
  have hv (w : Word (count h)) :
      Valid (rules h p).allowed w ↔ Valid (suffixRules h p 0).allowed w :=
    append_valid_iff_suffix h p a w
  ext x
  constructor
  · intro hx
    obtain ⟨w, hw⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨w.val,(hv w.val).mpr w.property⟩,by simpa only [addressCap,Nat.zero_add] using hw⟩
  · intro hx
    obtain ⟨w, hw⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨w.val,(hv w.val).mp w.property⟩,by simpa only [addressCap,Nat.zero_add] using hw⟩

/-- The open root footprint and the geometric root pyramid select the same frontier. -/
theorem mixed_frontier_footprint_subset_rootWindow {t : Ambient 2 → ℝ} (B : GeneratorBounds t)
    (p : ℝ) :
    frontier (horizontalRoot (mixedGraft B p)) ∩ openFootprintWindow ⊆
      (layout (roundedNodeHeight t) p).window (rules (roundedNodeHeight t) p).root := by
  rintro x ⟨hx,hfoot⟩
  have hthin := suffix_frontier_thin_projection B p 0
    ((suffixRoot_zero_eq_mixedRoot B p).symm ▸ hx) hfoot
  rw [originalWindow_eq_wordWindow]
  change x ∈ OctadicPlacement.unit.chart '' horizontalPyramid
  refine ⟨x,?_,OctadicPlacement.unit_chart_apply x⟩
  intro j
  have hp : 0 < 1/2 - |x.ofLp j.castSucc| := sub_pos.mpr (hfoot j)
  have hj := hthin j
  change |x.ofLp 2| < (1/5:ℝ)*(1/2-|x.ofLp j.castSucc|)
  linarith only [hp,hj]

/-- On the actual frontier inside each parent, failure of coverage by
its immediate children has zero planar entrance mass. -/
theorem mixed_uncovered_children_flux_zero {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ)
    (w : (rules (roundedNodeHeight t) p).Address) :
    let R := rules (roundedNodeHeight t) p
    let L := layout (roundedNodeHeight t) p
    let D := horizontalRoot (mixedGraft B p)
    planarEntranceMeasure (mixedGraft_topology B p).2.2.2.1
      {x | (x ∈ frontier D ∧ x ∈ L.window w) ∧
        ∀ a (ha : R.allowed w.val a), x ∉ L.window (R.extend w ha)} = 0 := by
  dsimp only
  refine planarEntranceMeasure_null_of_lineCover (mixedGraft_topology B p).2.2.2.1
    subset_union_left (horizontalRoot_bounded_below (mixedGraft_topology B p).1) ?_
  exact (uncovered_parentGraph_lineCover B p w).mono fun _ hx =>
    ⟨ChildCoverageGeometry.mixed_frontier_outside_children B p w hx.1.1 hx.1.2 hx.2,hx.2⟩

/-- The real Brownian root law has a valid physical window at every generation. -/
theorem mixed_ae_addressCoverage {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) :
    ∀ᵐ x ∂physicalRootProbability (mixedGraft B p),
      x ∈ (layout (roundedNodeHeight t) p).addressCoverage := by
  let R := rules (roundedNodeHeight t) p
  let L := layout (roundedNodeHeight t) p
  let D := horizontalRoot (mixedGraft B p)
  let hD := (mixedGraft_topology B p).2.2.2.1
  let μ := planarEntranceMeasure hD
  have hV := (mixedGraft_topology B p).1
  have hFront : ∀ᵐ x ∂μ, x ∈ frontier D := ae_iff.mpr
    (outward_planarEntranceMeasure_frontier_compl hD subset_union_left (horizontalRoot_bounded_below hV))
  have hGood : ∀ᵐ x ∂μ, ∀ w : R.Address, x ∈ frontier D → x ∈ L.window w →
      ∃ (a : Label (count (roundedNodeHeight t))) (ha : R.allowed w.val a), x ∈ L.window (R.extend w ha) := by
    apply ae_all_iff.mpr
    intro w
    have h := measure_eq_zero_iff_ae_notMem.mp (mixed_uncovered_children_flux_zero B p w)
    filter_upwards [h] with x hx hxD hxW
    by_contra! hNo
    exact hx ⟨⟨hxD,hxW⟩,hNo⟩
  rw [physicalRootProbability_ae, horizontalRootMeasure_eq_planarEntranceRestriction hV hD]
  have hFoot : ∀ᵐ x ∂μ.restrict openFootprintWindow, x ∈ openFootprintWindow :=
    ae_restrict_mem isOpen_openFootprintWindow.measurableSet
  filter_upwards [hFoot,ae_restrict_of_ae hFront,ae_restrict_of_ae hGood] with x hfoot hxD hg
  intro n
  induction n with
  | zero => exact ⟨R.root,rfl,mixed_frontier_footprint_subset_rootWindow B p ⟨hxD,hfoot⟩⟩
  | succ n ih =>
    obtain ⟨w,hw,hxW⟩ := ih
    obtain ⟨a,ha,hxa⟩ := hg w hxD hxW
    exact ⟨R.extend w ha,by simp [Rules.extend,hw],hxa⟩

/-- Coverage enters the code through the geometric address selector. -/
theorem mixed_ae_coded_window {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) :
    ∀ᵐ x ∂physicalRootProbability (mixedGraft B p), ∀ n,
      x ∈ (layout (roundedNodeHeight t) p).window
        ((PhysicalAddressCode.ofGeometry (geometry B p)).atDepth n x) :=
  (mixed_ae_addressCoverage B p).mono fun _ hx n => (geometry B p).addressAt_mem_window hx n

end ABG4.PhysicalMixedLayout
