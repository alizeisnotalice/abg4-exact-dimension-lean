module

public import ABG4.PhysicalMixedLongWidth
public import ABG4.MixedWindowTrapping
public import ABG4.PhysicalEdgeFlux

@[expose] public section
namespace ABG4.PhysicalMixedAgePartition
open Set Filter Metric MeasureTheory Harmonic OrganizedSites PhysicalStage PhysicalAge
  PhysicalMixedLayout PhysicalMixedLongWidth WidthAgeGeometry SixFaces RoundedGenerator
open scoped ENNReal

/-- The exponent of the actual numbered placement at a coded depth. -/
noncomputable def codedWidthExponent {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (z : Ambient 3) (d : ℕ) : ℕ :=
  OrganizedSites.level ((geometry B p).addressAt d z).val

theorem codedWidthExponent_zero {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (z : Ambient 3) :
    codedWidthExponent B p z 0 = 0 := by
  have h := (geometry B p).addressAt_length 0 z
  unfold codedWidthExponent
  rw [List.length_eq_zero_iff.mp h]
  rfl

theorem codedWidthExponent_strictMono {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (z : Ambient 3) :
    StrictMono (codedWidthExponent B p z) := by
  intro d e hde
  apply level_lt_of_proper_prefix ((geometry B p).addressAt_prefix hde.le z)
  intro h
  have he := congrArg List.length h
  rw [(geometry B p).addressAt_length,(geometry B p).addressAt_length] at he
  exact hde.ne he

private theorem code_parent_next {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (z : Ambient 3) (d : ℕ) :
    (rules (roundedNodeHeight tapered) p).parent ((geometry B p).addressAt (d+1) z) =
      (geometry B p).addressAt d z := by
  let a := (geometry B p).addressAt
  have h := (geometry B p).truncate_addressAt (Nat.le_succ d) z
  apply Subtype.ext
  change (a (d+1) z).val.dropLast = (a d z).val
  have hl : (a (d+1) z).val.length = d+1 := (geometry B p).addressAt_length (d+1) z
  rw [List.dropLast_eq_take, hl, Nat.add_sub_cancel]
  exact congrArg Subtype.val h

/-- On the physical coverage set, a numbered long-lag event is exactly the
age gap in the address selected by the physical windows. -/
theorem actualMixedWidthLag_iff_coded {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) {z : Ambient 3}
    (hz : z ∈ (layout (roundedNodeHeight tapered) p).addressCoverage)
    (hFront : z ∈ frontier (horizontalRoot (mixedGraft B p))) (k j : ℕ) :
    z ∈ actualMixedWidthLag B p k j ↔
      ∃ d, codedWidthExponent B p z d = k ∧ k+j < codedWidthExponent B p z (d+1) := by
  let R := rules (roundedNodeHeight tapered) p
  let L := layout (roundedNodeHeight tapered) p
  let T := tree tapered p
  let A := (geometry B p).addressAt
  change z ∈ ⋃ n ∈ widthSites L k, mixedTerminalLagAt B p n j ↔ _
  constructor
  · intro h
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    obtain ⟨hnk,⟨⟨_,hnWin⟩,i,hi,hParent,hLate,hiWin⟩⟩ := mem_iUnion.mp hn
    have hnExp : (T.site n).placement.exponent = k := (mem_widthSites_iff L k n).mp hnk
    let a := R.enumeration n
    let b := R.enumeration i
    have hpar : R.parent b = a := by
      change R.index (R.parent b) = n at hParent
      change R.parent b = R.enumeration n
      rw [← hParent,R.enumeration_index]
    have hne : b ≠ R.root := R.enumeration_ne_root hi
    have hLen : a.val.length + 1 = b.val.length := by
      have h0 : b.val.length ≠ 0 := by
        intro he
        exact hne (Subtype.ext (List.length_eq_zero_iff.mp he))
      have he := congrArg (fun w : R.Address => w.val.length) hpar
      change b.val.dropLast.length = a.val.length at he
      rw [List.length_dropLast] at he
      omega
    have hA : A a.val.length z = a := by
      apply ((geometry B p).addressAt_eq_iff hz _ _).mpr
      refine ⟨rfl,?_⟩
      change z ∈ siteWindow (T.site (R.index a))
      rwa [show R.index a = n from R.index_enumeration n]
    have hB : A (a.val.length+1) z = b := by
      apply ((geometry B p).addressAt_eq_iff hz _ _).mpr
      refine ⟨hLen.symm,?_⟩
      change z ∈ siteWindow (T.site (R.index b))
      rwa [show R.index b = i from R.index_enumeration i]
    have hn' := (L.site_metrics a).1
    have hi' := (L.site_metrics b).1
    change (T.site (R.index a)).placement.exponent = _ at hn'
    change (T.site (R.index b)).placement.exponent = _ at hi'
    rw [show R.index a = n from R.index_enumeration n] at hn'
    rw [show R.index b = i from R.index_enumeration i] at hi'
    refine ⟨a.val.length, ?_, ?_⟩
    · change OrganizedSites.level (A a.val.length z).val = k
      rw [hA,← hn',hnExp]
    · change k+j < OrganizedSites.level (A (a.val.length+1) z).val
      rwa [hB,← hi',← hnExp]
  · rintro ⟨d,hd,hd'⟩
    let a := A d z
    let b := A (d+1) z
    let n := R.index a
    let i := R.index b
    have hn' : (T.site n).placement.exponent = codedWidthExponent B p z d :=
      (L.site_metrics a).1
    have hi' : (T.site i).placement.exponent = codedWidthExponent B p z (d+1) :=
      (L.site_metrics b).1
    apply mem_iUnion.mpr
    refine ⟨n, mem_iUnion.mpr ⟨(mem_widthSites_iff L k n).mpr (hn'.trans hd),?_⟩⟩
    have hh : b ≠ R.root := by
      have hlen := (geometry B p).addressAt_length (d+1) z
      change b.val.length = d+1 at hlen
      intro he
      rw [he] at hlen
      change 0 = d+1 at hlen
      omega
    refine ⟨⟨hFront,(geometry B p).addressAt_mem_window hz d⟩,i,R.index_pos hh,?_,?_,
      (geometry B p).addressAt_mem_window hz (d+1)⟩
    · change R.index (R.parent (R.enumeration i)) = n
      rw [show R.enumeration i = b from R.enumeration_index b,code_parent_next B p z d]
    · rwa [hn',hi',hd]

private theorem mixedRoot_ae_frontier {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) :
    ∀ᵐ z ∂horizontalRootMeasure (mixedGraft B p),
      z ∈ frontier (horizontalRoot (mixedGraft B p)) := by
  let G := mixedGraft B p
  let D := horizontalRoot G
  have hD : IsOpen D := (mixedGraft_topology B p).2.2.2.1
  have hBelow := horizontalRoot_bounded_below (mixedGraft_topology B p).1
  have hStart : ∀ᵐ w ∂rootExperiment, w.2 0 = 0 := by
    have hM := (ContinuousMap.measurable_eval (0 : Time)).comp
      (measurable_snd : Measurable (fun w : Ambient 2 × Path (Ambient 3) => w.2))
    apply (Measure.ae_prod_iff_ae_ae (hM (measurableSet_singleton 0))).2
    exact Eventually.of_forall fun _ => euclideanWiener_ae_start (0 : Ambient 3)
  have hx : ∀ᵐ z ∂rootExperiment.map (rootObservation D), z ∈ frontier D := by
    apply (ae_map_iff (measurable_rootObservation hD).aemeasurable isClosed_frontier.measurableSet).2
    filter_upwards [hStart,rootExit_finite hD hBelow] with w h0 hf
    exact rootObservation_frontier hD subset_union_left h0 hf
  exact ae_restrict_of_ae hx

/-- The Brownian exit law identifies the physical and coded age events
simultaneously for all width exponents and ages. -/
theorem ae_actualMixedWidthLag_iff_coded {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) :
    ∀ᵐ z ∂horizontalRootMeasure (mixedGraft B p), ∀ k j,
      z ∈ actualMixedWidthLag B p k j ↔
        ∃ d, codedWidthExponent B p z d = k ∧ k+j < codedWidthExponent B p z (d+1) := by
  have hc := (layout (roundedNodeHeight tapered) p).ae_mem_addressCoverage
    (horizontalRootMeasure (mixedGraft B p)) (mixed_root_generation_coverage B p)
  filter_upwards [hc,mixedRoot_ae_frontier B p] with z hz hFront
  exact actualMixedWidthLag_iff_coded B p hz hFront

private theorem existsUnique_lastWidth {u : ℕ → ℕ}
    (h0 : u 0 = 0) (hmono : StrictMono u) (m : ℕ) :
    ∃! k, k ≤ m ∧ ∃ d, u d = k ∧ m < u (d+1) := by
  have hu (d : ℕ) : d ≤ u d := by
    induction d with
    | zero => exact bot_le
    | succ d ih =>
      have hl := hmono (Nat.lt_succ_self d)
      change u d < u (d+1) at hl
      exact (Nat.succ_le_succ ih).trans (Nat.succ_le_of_lt hl)
  have he : ∃ d, m < u d := ⟨m+1,by have h := hu (m+1); omega⟩
  have hd : 0 < Nat.find he := by
    by_contra! hh
    have hf := Nat.find_spec he
    rw [Nat.le_zero.mp hh,h0] at hf
    omega
  let d := Nat.find he-1
  have hd₁ : d+1 = Nat.find he := by dsimp [d]; omega
  have hLate : m < u (d+1) := by rw [hd₁]; exact Nat.find_spec he
  have hLe : u d ≤ m := by
    apply Nat.le_of_not_gt
    exact Nat.find_min he (by dsimp [d]; omega)
  refine ⟨u d,⟨hLe,d,rfl,hLate⟩,?_⟩
  rintro k ⟨hk,e,rfl,hNext⟩
  have he₁ : e = d := by
    rcases lt_trichotomy e d with h|h|h
    · exact False.elim ((not_lt_of_ge ((hmono.monotone (Nat.succ_le_of_lt h)).trans hLe)) hNext)
    · exact h
    · exact False.elim ((not_lt_of_ge ((hmono.monotone (Nat.succ_le_of_lt h)).trans hk)) hLate)
  rw [he₁]

/-- Every coded terminal observation has exactly one last activated width
at any finite cutoff. Its actual next site lies beyond the cutoff. -/
theorem ae_actualMixedWidthLag_unique {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) :
    ∀ᵐ z ∂horizontalRootMeasure (mixedGraft B p), ∀ m,
      ∃! k, k ≤ m ∧ z ∈ actualMixedWidthLag B p k (m-k) := by
  filter_upwards [ae_actualMixedWidthLag_iff_coded B p] with z hz m
  have hEq (k : ℕ) : (k ≤ m ∧ z ∈ actualMixedWidthLag B p k (m-k)) ↔
      (k ≤ m ∧ ∃ d, codedWidthExponent B p z d = k ∧ m < codedWidthExponent B p z (d+1)) := by
    apply and_congr_right
    intro hkm
    rw [hz,Nat.add_sub_of_le hkm]
  simpa only [hEq] using existsUnique_lastWidth (codedWidthExponent_zero B p z)
    (codedWidthExponent_strictMono B p z) m

/-- The finite age decomposition of the actual terminal mass. The cutoff
is arbitrary and the underlying address can have unbounded depth. -/
theorem actual_mixed_age_partition {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (m : ℕ) :
    horizontalRootMeasure (mixedGraft B p) univ =
      ∑ k ∈ Finset.range (m+1), horizontalRootMeasure (mixedGraft B p)
        (actualMixedWidthLag B p k (m-k)) := by
  let μ := horizontalRootMeasure (mixedGraft B p)
  let S (k : ℕ) := actualMixedWidthLag B p k (m-k)
  have hUnique := ae_actualMixedWidthLag_unique B p
  have hm (k : ℕ) : MeasurableSet (S k) := by
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion
      fun _ => mixedTerminalLagAt_measurableSet B p i _
  have hCover : (⋃ k ∈ Finset.range (m+1), S k) =ᵐ[μ] univ := by
    filter_upwards [hUnique] with x hx
    obtain ⟨k,⟨hk,hx⟩,_⟩ := hx m
    exact iff_of_true (mem_iUnion.mpr ⟨k,mem_iUnion.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk),hx⟩⟩) (mem_univ x)
  calc
    μ univ = μ (⋃ k ∈ Finset.range (m+1), S k) := measure_congr hCover.symm
    _ = ∑ k ∈ Finset.range (m+1), μ (S k) := by
      apply measure_biUnion_finset₀
      · intro a ha b hb hne
        change μ (S a ∩ S b) = 0
        apply measure_eq_zero_iff_ae_notMem.mpr
        filter_upwards [hUnique] with x hx hx'
        obtain ⟨k,_,hK⟩ := hx m
        have hA := hK a ⟨Nat.le_of_lt_succ (Finset.mem_range.mp ha),hx'.1⟩
        have hB := hK b ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hb),hx'.2⟩
        exact hne (hA.trans hB.symm)
      · exact fun b _ => (hm b).nullMeasurableSet

theorem actual_mixed_long_age_tail_sum {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (k : ℕ) :
    (∑' j : ℕ, horizontalRootMeasure (mixedGraft B p)
      (actualMixedWidthLag B p k (8192+j))) ≤
        horizontalRootMeasure (mixedGraft B p) univ * ENNReal.ofReal (Certificate.tail : ℝ) := by
  refine (tsum_le_tsum fun j => actual_mixed_long_width_charge B p k (by omega : 4 ≤ 8192+j)).trans ?_
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_right PhysicalEdgeFlux.long_age_majorant_sum _

end ABG4.PhysicalMixedAgePartition
