module

public import ABG4.FlatRate
public import ABG4.MixedChildCoverage
public import ABG4.MixedMatchedReturn
public import ABG4.PhysicalLongShellGeometry
public import ABG4.PhysicalPrefixLaws

@[expose] public section

namespace ABG4.MixedLongRunTransfer

open Filter Harmonic MeasureTheory Metric MixedMatchedReturn MixedPrefixGeometry
open MixedPhaseGeometry OrganizedSites PhysicalMixedLayout PhysicalStage RoundedGenerator Set SixFaces
open scoped ENNReal Topology

noncomputable section

variable {t : Ambient 2 → ℝ}

abbrev Alphabet (t : Ambient 2 → ℝ) := count (roundedNodeHeight t)

local instance wordMeasurableSpace {count : ℕ → ℕ} : MeasurableSpace (Word count) := ⊤

local instance wordMeasurableSingletonClass {count : ℕ → ℕ} :
    MeasurableSingletonClass (Word count) := ⟨fun _ => trivial⟩

abbrev ShiftedAddress (t : Ambient 2 → ℝ) (p : ℝ) (i : ℕ) :=
  (suffixRules (roundedNodeHeight t) p i).Address

/-- The physical constant schedule corresponding to the selected mark. -/
def homogeneousParameter (label : Bool) : ℝ := if label then 1 else 0

theorem homogeneous_label (label : Bool) (n : ℕ) :
    highLabel (homogeneousParameter label) n ↔ label = true := by
  cases label
  · simpa [homogeneousParameter] using FlatRate.not_highLabel_zero n
  · simpa [homogeneousParameter] using highLabel_one n

private theorem cap_eq_of_matching (B : GeneratorBounds t) {p q : ℝ} {i j : ℕ}
    (w : Word (Alphabet t)) (h : highLabel p (i+w.length) ↔ highLabel q (j+w.length)) :
    addressCap B p i w = addressCap B q j w := by
  classical
  by_cases hp : highLabel p (i+w.length)
  · simp only [addressCap, profileAt, ite_eq_left hp, ite_eq_left (h.mp hp)]
  · simp only [addressCap, profileAt, ite_eq_right hp, ite_eq_right (mt h.mpr hp)]

private def graftAddress {p : ℝ} {i : ℕ} (a : (rules (roundedNodeHeight t) p).Address)
    (ha : a.val.length = i) (w : ShiftedAddress t p i) : (rules (roundedNodeHeight t) p).Address :=
  ⟨a.val ++ w.val, (append_valid_iff_suffix _ p a _).mpr (ha.symm ▸ w.property)⟩

private theorem graftAddress_window {p : ℝ} {i : ℕ} (a : (rules (roundedNodeHeight t) p).Address)
    (ha : a.val.length = i) (w : ShiftedAddress t p i) :
    (layout (roundedNodeHeight t) p).window (graftAddress a ha w) =
      prefixChart p a '' wordWindow (roundedNodeHeight t) w.val := by
  rw [originalWindow_eq_wordWindow]
  exact chart_append_image _ _ _ _

private theorem shifted_windows_nested (B : GeneratorBounds t) (p : ℝ) (i : ℕ)
    {u v : ShiftedAddress t p i} (hpre : u.val <+: v.val) :
    wordWindow (roundedNodeHeight t) v.val ⊆ wordWindow (roundedNodeHeight t) u.val := by
  let a := (rules (roundedNodeHeight t) p).defaultAddress i
  have ha : a.val.length = i := (rules (roundedNodeHeight t) p).defaultAddress_length i
  have hv : (graftAddress a ha u).val <+: (graftAddress a ha v).val := by
    obtain ⟨s, hs⟩ := hpre
    exact ⟨s, by simp only [graftAddress, List.append_assoc, hs]⟩
  have h := (geometry B p).windows.nested_of_prefix hv
  change (layout _ p).window (graftAddress a ha v) ⊆ (layout _ p).window (graftAddress a ha u) at h
  rw [graftAddress_window, graftAddress_window] at h
  intro x hx
  obtain ⟨y, hy, he⟩ := h (mem_image_of_mem _ hx)
  exact (prefixChart p a).injective he ▸ hy

private def retainedStage (B : GeneratorBounds t) (p : ℝ) (i N : ℕ) : Set (Ambient 3) :=
  upperHalfSpace 2 ∪ ⋃ w : ShiftedAddress t p i, ⋃ (_ : w.val.length ≤ N),
    addressCap B p i w.val

private theorem retainedStage_open (B : GeneratorBounds t) (p : ℝ) (i N : ℕ) :
    IsOpen (retainedStage B p i N) :=
  (isOpen_upperHalfSpace 2).union <| isOpen_iUnion fun w => isOpen_iUnion fun _ =>
    (wordPlacement (roundedNodeHeight t) w.val).chart.isOpenMap _
      (graphCap_open (profileAt p (positiveProfile B) (i+w.val.length)))

private theorem retainedStage_mono (B : GeneratorBounds t) (p : ℝ) (i : ℕ) :
    Monotone (retainedStage B p i) := by
  rintro m n hmn x (hx | hx)
  · exact Or.inl hx
  · obtain ⟨w, hw, hx⟩ := mem_iUnion₂.mp hx
    exact Or.inr (mem_iUnion₂.mpr ⟨w, hw.trans hmn, hx⟩)

private theorem retainedStage_union (B : GeneratorBounds t) (p : ℝ) (i : ℕ) :
    (⋃ n, retainedStage B p i n) = suffixRoot B p i := by
  apply le_antisymm
  · refine iUnion_subset fun n x hx => ?_
    rcases hx with hu | hg
    · exact Or.inl hu
    · obtain ⟨w, _, hw⟩ := mem_iUnion₂.mp hg
      exact Or.inr (mem_iUnion.mpr ⟨w, hw⟩)
  · intro x hx
    rcases hx with hu | hg
    · exact mem_iUnion.mpr ⟨0, Or.inl hu⟩
    · obtain ⟨w, hw⟩ := mem_iUnion.mp hg
      exact mem_iUnion.mpr ⟨w.val.length, Or.inr (mem_iUnion₂.mpr ⟨w, le_rfl, hw⟩)⟩

private theorem retainedStage_subset_of_match (B : GeneratorBounds t)
    {p q : ℝ} {i j N : ℕ}
    (hmatch : ∀ k ≤ N, highLabel p (i+k) ↔ highLabel q (j+k)) :
    retainedStage B p i N ⊆ suffixRoot B q j := by
  rintro x (hx | hx)
  · exact Or.inl hx
  · obtain ⟨w, hwN, hx⟩ := mem_iUnion₂.mp hx
    have hv := (suffix_valid_iff _ w.val (fun k hk => hmatch k (hk.le.trans hwN))).mp w.property
    exact Or.inr (mem_iUnion.mpr ⟨⟨w.val, hv⟩, cap_eq_of_matching B w.val (hmatch _ hwN) ▸ hx⟩)

private theorem suffixRoot_subset_thickening_of_match (B : GeneratorBounds t)
    {p q : ℝ} {i j N : ℕ}
    (hmatch : ∀ k ≤ N, highLabel p (i+k) ↔ highLabel q (j+k)) :
    suffixRoot B p i ⊆ Metric.cthickening (2 * octadicScale N) (suffixRoot B q j) := by
  rintro x (hx | hx)
  · exact Metric.self_subset_cthickening _ (Or.inl hx)
  · obtain ⟨w, hx⟩ := mem_iUnion.mp hx
    by_cases hdepth : w.val.length ≤ N
    · exact Metric.self_subset_cthickening _ (retainedStage_subset_of_match B hmatch
        (Or.inr (mem_iUnion₂.mpr ⟨w, hdepth, hx⟩)))
    · let R := suffixRules (roundedNodeHeight t) p i
      let u := R.truncate N w
      have hu : u.val.length = N := by
        change (w.val.take N).length = N
        rw [List.length_take, min_eq_left (le_of_not_ge hdepth)]
      let s : Site := ⟨wordPlacement (roundedNodeHeight t) u.val, i+u.val.length⟩
      have hxW : x ∈ siteWindow s :=
        shifted_windows_nested B p i (List.take_prefix N w.val) (image_mono inter_subset_left hx)
      obtain ⟨y, hy⟩ := siteOldFluid_nonempty s
      have hyCap : y ∈ addressCap B p i u.val := siteOldFluid_subset_cap p (positiveProfile B) s hy
      have hyD := retainedStage_subset_of_match B hmatch
        (show y ∈ retainedStage B p i N from Or.inr (mem_iUnion₂.mpr ⟨u, hu.le, hyCap⟩))
      have hexp : s.placement.exponent = level u.val := by
        dsimp [s]
        rw [← suffixPlacement_eq_wordPlacement (roundedNodeHeight t) p i u]
        exact ((suffixLayout (roundedNodeHeight t) p i).site_metrics u).1
      have hlev : N ≤ level u.val := hu ▸ length_le_level u.val
      have hs : octadicScale s.placement.exponent ≤ octadicScale N := by
        rw [hexp, octadicScale, octadicScale]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hlev)
      exact physical_mem_cthickening_of_shared_window s hxW hy hyD (by nlinarith only [hs])

/-- Exact matching through depth N leaves every omitted point within
twice the depth-N octadic width of a shared ancestor cap. -/
theorem suffixRoot_two_sided_thickening (B : GeneratorBounds t) {p q : ℝ} {i j N : ℕ}
    (hmatch : ∀ k ≤ N, highLabel p (i+k) ↔ highLabel q (j+k)) :
    suffixRoot B p i ⊆ Metric.cthickening (2 * octadicScale N) (suffixRoot B q j) ∧
    suffixRoot B q j ⊆ Metric.cthickening (2 * octadicScale N) (suffixRoot B p i) :=
  ⟨suffixRoot_subset_thickening_of_match B hmatch,
    suffixRoot_subset_thickening_of_match B (fun k hk => (hmatch k hk).symm)⟩

/-- The actual shifted physical roots have compact-side convergence
along arbitrary futures with growing homogeneous initial runs. -/
theorem suffixRoot_compactSideConvergence (B : GeneratorBounds t) {p : ℝ} (label : Bool)
    (future : ℕ → LabelRun p label)
    (hRun : Tendsto (fun j => (future j).val.2) atTop atTop) :
    CompactSideConvergence (fun j => suffixRoot B p (future j).val.1)
      (suffixRoot B (homogeneousParameter label) 0) := by
  apply compactSideConvergence_of_shared_stages
    (retainedStage_open B _ 0) (retainedStage_mono B _ 0) (retainedStage_union B _ 0)
  · intro m
    filter_upwards [hRun.eventually_ge_atTop (m+1)] with j hj
    apply retainedStage_subset_of_match B
    intro k hk
    rw [Nat.zero_add]
    exact (homogeneous_label label k).trans ((future j).property k (by omega)).symm
  · intro ε hε
    have ht : Tendsto (fun n => 2 * octadicScale n) atTop (𝓝 0) := by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (8:ℝ)⁻¹ by norm_num)
        (show (8:ℝ)⁻¹ < 1 by norm_num)
      simpa only [octadicScale, inv_pow, mul_zero] using h.const_mul (2:ℝ)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
    filter_upwards [hRun.eventually_ge_atTop (N+1)] with j hj
    refine (suffixRoot_subset_thickening_of_match B (N := N) ?_).trans
      (Metric.cthickening_mono (hN N le_rfl).le _)
    intro k hk
    rw [Nat.zero_add]
    exact ((future j).property k (by omega)).trans (homogeneous_label label k).symm

private theorem shifted_frontier_mem_pyramid (B : GeneratorBounds t) (p : ℝ) (i : ℕ)
    {z : Ambient 3} (hz : z ∈ frontier (suffixRoot B p i)) (hf : z ∈ openFootprintWindow) :
    z ∈ horizontalPyramid := by
  intro j
  have ht := suffix_frontier_thin_projection B p i hz hf j
  have hp : 0 < 1/2 - |z.ofLp j.castSucc| := sub_pos.mpr (hf j)
  change |z.ofLp 2| < (1/5:ℝ)*(1/2-|z.ofLp j.castSucc|)
  linarith only [hp, ht]

private theorem shifted_windows_incomparable_disjoint (B : GeneratorBounds t) (p : ℝ) (i : ℕ)
    {u v : ShiftedAddress t p i} (hu : ¬ u.val <+: v.val) (hv : ¬ v.val <+: u.val) :
    Disjoint (wordWindow (roundedNodeHeight t) u.val) (wordWindow (roundedNodeHeight t) v.val) := by
  let a := (rules (roundedNodeHeight t) p).defaultAddress i
  have ha := (rules (roundedNodeHeight t) p).defaultAddress_length i
  have h₁ : ¬ (graftAddress a ha u).val <+: (graftAddress a ha v).val := by
    simpa only [graftAddress, List.prefix_append_right_inj] using hu
  have h₂ : ¬ (graftAddress a ha v).val <+: (graftAddress a ha u).val := by
    simpa only [graftAddress, List.prefix_append_right_inj] using hv
  have hd := (geometry B p).windows.incomparable_disjoint h₁ h₂
  change Disjoint ((layout _ p).window (graftAddress a ha u))
    ((layout _ p).window (graftAddress a ha v)) at hd
  rw [graftAddress_window, graftAddress_window] at hd
  exact disjoint_left.mpr fun _ hx hy => disjoint_left.mp hd (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

private theorem uncovered_shifted_lineCover (B : GeneratorBounds t) (p : ℝ) (i : ℕ) :
    CountableLineCover {z | z ∈ frontier (suffixRoot B p i) ∧ z ∈ openFootprintWindow ∧
      z ∉ (suffixLayout (roundedNodeHeight t) p i).addressCoverage} := by
  let h := roundedNodeHeight t
  let R := rules h p
  let S := suffixRules h p i
  let L := layout h p
  let a := R.defaultAddress i
  have ha : a.val.length = i := R.defaultAddress_length i
  let D := horizontalRoot (mixedGraft B p)
  let E (w : R.Address) := { y | y ∈ frontier D ∧ y ∈ L.window w ∧
    ∀ b (hb : R.allowed w.val b), y ∉ L.window (R.extend w hb)}
  have he (w : R.Address) : CountableLineCover (E w) :=
    (uncovered_parentGraph_lineCover B p w).mono fun _ hy =>
      ⟨ChildCoverageGeometry.mixed_frontier_outside_children B p w hy.1 hy.2.1 hy.2.2, hy.2.2⟩
  let e := prefixChart p a
  let f := chartAffine (wordPlacement h a.val)
  have hf : ∀ z, f z = e z := fun _ => rfl
  let A : Ambient 3 ≃ᵃ[ℝ] Ambient 3 := AffineEquiv.ofBijective
    (show Function.Bijective f from e.bijective)
  have hAe (z : Ambient 3) : A z = e z := hf z
  apply ((CountableLineCover.iUnion he).image A.symm.toAffineMap).mono
  rintro z ⟨hz, hzF, hzBad⟩
  have hpyr := shifted_frontier_mem_pyramid B p i hz hzF
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_horizontalPyramid z hpyr
  have hz' : z ∈ frontier (suffixRoot B p a.val.length) := ha.symm ▸ hz
  have hyD : e z ∈ frontier D := (genuine_return_window B p a hz' hr hball).1
  refine ⟨e z, ?_, ?_⟩
  · by_contra hy
    apply hzBad
    intro n
    suffices allDepth : ∃ w : S.Address, w.val.length = n ∧ z ∈ wordWindow h w.val by
      obtain ⟨w, hw⟩ := allDepth
      exact ⟨w, hw.1, suffixWindow_eq_wordWindow h p i w ▸ hw.2⟩
    induction n with
    | zero =>
      refine ⟨S.root, rfl, z, hpyr, ?_⟩
      exact OctadicPlacement.unit_chart_apply _
    | succ n ih =>
      obtain ⟨w, hlen, hw⟩ := ih
      have hyW : e z ∈ L.window (graftAddress a ha w) := by
        rw [graftAddress_window]
        exact mem_image_of_mem _ hw
      have hyE : e z ∉ E (graftAddress a ha w) := fun hh => hy (mem_iUnion.mpr ⟨_, hh⟩)
      have hex : ∃ (b : Label (count h)) (hb : R.allowed (graftAddress a ha w).val b),
          e z ∈ L.window (R.extend (graftAddress a ha w) hb) := by
        by_contra! hNo
        exact hyE ⟨hyD, hyW, hNo⟩
      obtain ⟨b, hb, hyb⟩ := hex
      have hb' : S.allowed w.val b := by
        change (mark h b).high ↔ highLabel p (a.val ++ w.val).length at hb
        change (mark h b).high ↔ highLabel p (i+w.val.length)
        simpa only [List.length_append, ha] using hb
      have hext : graftAddress a ha (S.extend w hb') = R.extend (graftAddress a ha w) hb :=
        Subtype.ext (List.append_assoc _ _ _).symm
      refine ⟨S.extend w hb', by simp [Rules.extend, hlen], ?_⟩
      rw [← hext, graftAddress_window] at hyb
      obtain ⟨v, hv, hev⟩ := hyb
      exact e.injective hev ▸ hv
  · change A.symm (e z) = z
    rw [← hAe, AffineEquiv.symm_apply_apply]

theorem shifted_ae_addressCoverage (B : GeneratorBounds t) (p : ℝ) (i : ℕ) :
    ∀ᵐ z ∂physicalRootProbability (suffixGraft B p i),
      z ∈ (suffixLayout (roundedNodeHeight t) p i).addressCoverage := by
  let hD := suffixRoot_open B p i
  have hLow := horizontalRoot_bounded_below (suffixGraft_subset_pyramid B p i)
  have hSupport : planarEntranceMeasure hD (frontier (suffixRoot B p i))ᶜ = 0 :=
    outward_planarEntranceMeasure_frontier_compl hD subset_union_left hLow
  have hUncovered := planarEntranceMeasure_null_of_lineCover hD subset_union_left hLow
    (uncovered_shifted_lineCover B p i)
  rw [physicalRootProbability_ae, horizontalRootMeasure_eq_planarEntranceRestriction
    (suffixGraft_subset_pyramid B p i) hD]
  filter_upwards [ae_restrict_of_ae (ae_iff.mpr hSupport),
    ae_restrict_mem isOpen_openFootprintWindow.measurableSet,
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hUncovered)] with z hz hf hno
  by_contra hn
  exact hno ⟨hz, hf, hn⟩

private theorem shifted_eq_of_windows (B : GeneratorBounds t) (p : ℝ) (i : ℕ)
    {u v : ShiftedAddress t p i} (hlen : u.val.length = v.val.length) {z : Ambient 3}
    (hu : z ∈ (suffixLayout (roundedNodeHeight t) p i).window u)
    (hv : z ∈ (suffixLayout (roundedNodeHeight t) p i).window v) : u = v := by
  by_contra hn
  have hp : ¬ u.val <+: v.val := fun h => hn (Subtype.ext (h.eq_of_length hlen))
  have hq : ¬ v.val <+: u.val := fun h => hn (Subtype.ext (h.eq_of_length hlen.symm).symm)
  exact disjoint_left.mp (shifted_windows_incomparable_disjoint B p i hp hq)
    (suffixWindow_eq_wordWindow _ p i u ▸ hu) (suffixWindow_eq_wordWindow _ p i v ▸ hv)

open scoped Classical in
def shiftedAddressAt (p : ℝ) (i n : ℕ) (z : Ambient 3) : ShiftedAddress t p i :=
  if hz : z ∈ (suffixLayout (roundedNodeHeight t) p i).addressCoverage then
    (hz n).choose else (suffixRules (roundedNodeHeight t) p i).defaultAddress n

theorem shiftedAddressAt_length (p : ℝ) (i n : ℕ) (z : Ambient 3) :
    (shiftedAddressAt (t := t) p i n z).val.length = n := by
  classical
  by_cases hz : z ∈ (suffixLayout (roundedNodeHeight t) p i).addressCoverage
  · rw [shiftedAddressAt, dite_eq_left hz]
    exact (Exists.choose_spec (hz n)).1
  · rw [shiftedAddressAt, dite_eq_right hz]
    exact (suffixRules (roundedNodeHeight t) p i).defaultAddress_length n

private theorem shiftedAddressAt_mem_window (p : ℝ) (i n : ℕ) {z : Ambient 3}
    (hz : z ∈ (suffixLayout (roundedNodeHeight t) p i).addressCoverage) :
    z ∈ (suffixLayout (roundedNodeHeight t) p i).window (shiftedAddressAt p i n z) := by
  classical
  rw [shiftedAddressAt, dite_eq_left hz]
  exact (Exists.choose_spec (hz n)).2

private theorem shiftedAddressAt_eq_iff (B : GeneratorBounds t) (p : ℝ) (i n : ℕ) {z : Ambient 3}
    (hz : z ∈ (suffixLayout (roundedNodeHeight t) p i).addressCoverage) (w : ShiftedAddress t p i) :
    shiftedAddressAt p i n z = w ↔
      w.val.length = n ∧ z ∈ (suffixLayout (roundedNodeHeight t) p i).window w := by
  constructor
  · rintro rfl
    exact ⟨shiftedAddressAt_length p i n z, shiftedAddressAt_mem_window p i n hz⟩
  · intro hw
    exact shifted_eq_of_windows B p i ((shiftedAddressAt_length p i n z).trans hw.1.symm)
      (shiftedAddressAt_mem_window p i n hz) hw.2

theorem shiftedAddressAt_prefix (B : GeneratorBounds t) (p : ℝ) (i : ℕ)
    {m n : ℕ} (hmn : m ≤ n) (z : Ambient 3) :
    (shiftedAddressAt (t := t) p i m z).val <+: (shiftedAddressAt (t := t) p i n z).val := by
  classical
  let L := suffixLayout (roundedNodeHeight t) p i
  let R := suffixRules (roundedNodeHeight t) p i
  by_cases hz : z ∈ L.addressCoverage
  · let w := shiftedAddressAt (t := t) p i n z
    let v := R.truncate m w
    have hp : v.val <+: w.val := List.take_prefix _ _
    have h := (shiftedAddressAt_eq_iff B p i m hz v).2
      ⟨by change (w.val.take m).length = m
          rw [List.length_take, shiftedAddressAt_length, min_eq_left hmn],
        by rw [suffixWindow_eq_wordWindow]
           apply shifted_windows_nested B p i hp
           rw [← suffixWindow_eq_wordWindow (roundedNodeHeight t) p i w]
           exact shiftedAddressAt_mem_window p i n hz⟩
    exact h.symm ▸ hp
  · change z ∉ (suffixLayout (roundedNodeHeight t) p i).addressCoverage at hz
    simp only [shiftedAddressAt, dite_eq_right hz]
    exact R.defaultAddress_prefix hmn

theorem shiftedAddressAt_measurable (B : GeneratorBounds t) (p : ℝ) (i n : ℕ)
    [MeasurableSpace (ShiftedAddress t p i)] : Measurable (shiftedAddressAt (t := t) p i n) := by
  classical
  let R := suffixRules (roundedNodeHeight t) p i
  let L := suffixLayout (roundedNodeHeight t) p i
  apply measurable_to_countable'
  intro w
  have heq : shiftedAddressAt p i n ⁻¹' {w} =
      (⋃ (_ : w.val.length = n), L.addressCoverage ∩ L.window w) ∪
      (⋃ (_ : R.defaultAddress n = w), L.addressCoverageᶜ) := by
    ext z
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff]
    by_cases hz : z ∈ L.addressCoverage
    · rw [shiftedAddressAt_eq_iff B p i n hz w]
      simp [hz, L]
    · have hz' : z ∉ (suffixLayout (roundedNodeHeight t) p i).addressCoverage := hz
      rw [shiftedAddressAt, dite_eq_right hz']
      simp [hz, R]
  rw [heq]
  exact (MeasurableSet.iUnion fun _ => L.measurableSet_addressCoverage.inter
    (L.isOpen_window w).measurableSet).union
      (MeasurableSet.iUnion fun _ => L.measurableSet_addressCoverage.compl)

/-- The coherent geometric address selector for the actual shifted catalogue. -/
def shiftedCode (B : GeneratorBounds t) (p : ℝ) (i : ℕ) :
    PhysicalAddressCode (suffixLayout (roundedNodeHeight t) p i) where
  atDepth := shiftedAddressAt p i
  measurable := fun n => @shiftedAddressAt_measurable t B p i n ⊤
  depth := shiftedAddressAt_length p i
  nested := shiftedAddressAt_prefix B p i

/-- The isolated suffix selects the unique covered address of the indicated depth. -/
theorem shiftedCode_atDepth_eq_iff (B : GeneratorBounds t) (p : ℝ) (i n : ℕ) {z : Ambient 3}
    (hz : z ∈ (suffixLayout (roundedNodeHeight t) p i).addressCoverage)
    (w : ShiftedAddress t p i) :
    (shiftedCode B p i).atDepth n z = w ↔
      w.val.length = n ∧ z ∈ (suffixLayout (roundedNodeHeight t) p i).window w :=
  shiftedAddressAt_eq_iff B p i n hz w

private theorem shiftedCode_fiber (B : GeneratorBounds t) (p : ℝ) (i k : ℕ)
    (w : ShiftedAddress t p i) (hlen : w.val.length = k) :
    (shiftedCode B p i).word 0 k ⁻¹' {w.val} =ᵐ[physicalRootProbability (suffixGraft B p i)]
      wordWindow (roundedNodeHeight t) w.val := by
  filter_upwards [shifted_ae_addressCoverage B p i] with z hz
  simp only [mem_preimage, mem_singleton_iff, PhysicalAddressCode.word, Nat.zero_add, List.drop_zero]
  rw [← Subtype.ext_iff]
  change shiftedAddressAt p i k z = w ↔ z ∈ wordWindow (roundedNodeHeight t) w.val
  rw [shiftedAddressAt_eq_iff B p i k hz w, and_iff_right hlen, suffixWindow_eq_wordWindow]

theorem shiftedLayout_graft (B : GeneratorBounds t) (p : ℝ) (i : ℕ) :
    layoutGraft (suffixLayout (roundedNodeHeight t) p i)
      (fun n => profileAt p (positiveProfile B) (i+n)) = suffixGraft B p i := by
  let h := roundedNodeHeight t
  let R := suffixRules h p i
  let L := suffixLayout h p i
  have hcap (w : R.Address) :
      (L.numbered.site (R.index w)).placement.chart '' graphCap
        (profileAt p (positiveProfile B) (i+(L.numbered.site (R.index w)).generation)) =
        addressCap B p i w.val := by
    rw [suffixPlacement_eq_wordPlacement h p i w, (L.site_metrics w).2]
    rfl
  apply le_antisymm
  · intro z hz
    obtain ⟨n, hn⟩ := mem_iUnion.mp hz
    let w := R.enumeration n
    have hindex : R.index w = n := R.index_enumeration n
    exact mem_iUnion.mpr ⟨w, hcap w ▸ (by simpa only [hindex] using hn)⟩
  · exact iUnion_subset fun w z hz => mem_iUnion.mpr ⟨R.index w, hcap w ▸ hz⟩

/-- The actual isolated suffix experiment at the selected generation. -/
def shiftedExperiment (B : GeneratorBounds t) (p : ℝ) (i : ℕ) :
    PhysicalRootWordExperiment (Alphabet t) (fun n => profileAt p (positiveProfile B) (i+n)) where
  rules := suffixRules (roundedNodeHeight t) p i
  layout := suffixLayout (roundedNodeHeight t) p i
  code := shiftedCode B p i
  contained := shiftedLayout_graft B p i ▸ suffixGraft_subset_pyramid B p i

theorem shiftedExperiment_graft (B : GeneratorBounds t) (p : ℝ) (i : ℕ) :
    (shiftedExperiment B p i).graft = suffixGraft B p i := shiftedLayout_graft B p i

private theorem homogeneous_profile (B : GeneratorBounds t) (label : Bool) (n : ℕ) :
    profileAt (homogeneousParameter label) (positiveProfile B) (0+n) =
      seedProfile (positiveProfile B) label := by
  classical
  cases label
  · simp only [profileAt, seedProfile, Bool.false_eq_true, ite_false, ite_eq_right
      (fun h => Bool.false_ne_true ((homogeneous_label false _).mp h))]
  · simp only [profileAt, seedProfile, ite_true, ite_eq_left ((homogeneous_label true _).mpr rfl)]

/-- The stationary experiment is the actual low or high cap root. -/
def homogeneousExperiment (B : GeneratorBounds t) (label : Bool) :
    PhysicalRootWordExperiment (Alphabet t) (fun _ => seedProfile (positiveProfile B) label) where
  rules := suffixRules (roundedNodeHeight t) (homogeneousParameter label) 0
  layout := suffixLayout (roundedNodeHeight t) (homogeneousParameter label) 0
  code := shiftedCode B (homogeneousParameter label) 0
  contained := by
    have he : (fun _ : ℕ => seedProfile (positiveProfile B) label) =
        (fun n => profileAt (homogeneousParameter label) (positiveProfile B) (0+n)) :=
      funext (fun n => (homogeneous_profile B label n).symm)
    rw [he, shiftedLayout_graft]
    exact suffixGraft_subset_pyramid B _ _

theorem homogeneousExperiment_graft (B : GeneratorBounds t) (label : Bool) :
    (homogeneousExperiment B label).graft = suffixGraft B (homogeneousParameter label) 0 := by
  unfold PhysicalRootWordExperiment.graft
  change layoutGraft (suffixLayout (roundedNodeHeight t) (homogeneousParameter label) 0)
    (fun _ => seedProfile (positiveProfile B) label) = _
  rw [show (fun _ : ℕ => seedProfile (positiveProfile B) label) =
    (fun n => profileAt (homogeneousParameter label) (positiveProfile B) (0+n)) from
      funext (fun n => (homogeneous_profile B label n).symm)]
  exact shiftedLayout_graft B _ _

open scoped Classical in
def shiftedCell (p : ℝ) (i k : ℕ) (w : Word (Alphabet t)) : Set (Ambient 3) :=
  if w.length = k ∧ Valid (suffixRules (roundedNodeHeight t) p i).allowed w
  then wordWindow (roundedNodeHeight t) w else ∅

theorem shiftedCell_open (p : ℝ) (i k : ℕ) (w : Word (Alphabet t)) :
    IsOpen (shiftedCell p i k w) := by
  classical
  unfold shiftedCell
  split
  · exact (wordPlacement (roundedNodeHeight t) w).chart.isOpenMap _ isOpen_horizontalPyramid
  · exact isOpen_empty

private theorem shiftedCell_fiber (B : GeneratorBounds t) (p : ℝ) (i k : ℕ)
    (w : Word (Alphabet t)) :
    (shiftedCode B p i).word 0 k ⁻¹' {w} =ᵐ[physicalRootProbability (suffixGraft B p i)]
      shiftedCell p i k w := by
  classical
  by_cases hw : w.length = k ∧ Valid (suffixRules (roundedNodeHeight t) p i).allowed w
  · rw [shiftedCell, ite_eq_left hw]
    exact shiftedCode_fiber B p i k ⟨w, hw.2⟩ hw.1
  · rw [shiftedCell, ite_eq_right hw]
    apply Eventually.of_forall
    intro z
    refine ⟨fun hz => ?_, False.elim⟩
    simp only [mem_preimage, mem_singleton_iff, PhysicalAddressCode.word,
      Nat.zero_add, List.drop_zero] at hz
    change (shiftedAddressAt (t := t) p i k z).val = w at hz
    exact hw ⟨hz ▸ shiftedAddressAt_length p i k z, hz ▸ (shiftedAddressAt p i k z).property⟩

private theorem shiftedCell_eq_of_match {p q : ℝ} {i j k : ℕ} (w : Word (Alphabet t))
    (hm : ∀ l < k, highLabel p (i+l) ↔ highLabel q (j+l)) :
    shiftedCell p i k w = shiftedCell q j k w := by
  classical
  by_cases hlen : w.length = k
  · have he := suffix_valid_iff _ w (fun l hl => hm l (hlen ▸ hl))
    by_cases hv : Valid (suffixRules (roundedNodeHeight t) p i).allowed w
    · simp only [shiftedCell, ite_eq_left (And.intro hlen hv), ite_eq_left (And.intro hlen (he.mp hv))]
    · rw [shiftedCell, shiftedCell, ite_eq_right (fun hh => hv hh.2),
        ite_eq_right (fun hh => hv (he.mpr hh.2))]
  · simp only [shiftedCell, hlen, false_and, ite_false]

private theorem shiftedCell_nullFrontier (B : GeneratorBounds t) (p : ℝ) (i k : ℕ)
    (w : Word (Alphabet t)) :
    planarEntranceMeasure (suffixRoot_open B p i) (frontier (shiftedCell p i k w ∩ openFootprintWindow)) = 0 := by
  classical
  let h := roundedNodeHeight t
  let L := suffixLayout h p i
  let hD := suffixRoot_open B p i
  let μ := planarEntranceMeasure hD
  by_cases hw : w.length = k ∧ Valid (suffixRules h p i).allowed w
  · let a : ShiftedAddress t p i := ⟨w, hw.2⟩
    have hWall : μ (frontier openFootprintWindow) = 0 :=
      planarEntranceMeasure_frontier_openFootprintWindow_zero (suffixGraft_subset_pyramid B p i) hD
    have hCov := shifted_ae_addressCoverage B p i
    rw [physicalRootProbability_ae, horizontalRootMeasure_eq_planarEntranceRestriction
      (suffixGraft_subset_pyramid B p i) hD] at hCov
    have hNull : μ (frontier (L.window a) ∩ openFootprintWindow) = 0 := by
      rw [← Measure.restrict_apply isClosed_frontier.measurableSet, measure_eq_zero_iff_ae_notMem]
      filter_upwards [hCov] with z hz
      obtain ⟨v, hvk, hv⟩ := hz k
      intro hzf
      by_cases he : v = a
      · exact hzf.2 ((L.isOpen_window a).interior_eq.symm ▸ (he ▸ hv))
      · have hp : ¬ a.val <+: v.val := fun hh =>
          he (Subtype.ext (hh.eq_of_length (hw.1.trans hvk.symm)).symm)
        have hq : ¬ v.val <+: a.val := fun hh =>
          he (Subtype.ext (hh.eq_of_length (hvk.trans hw.1.symm)))
        have hd := shifted_windows_incomparable_disjoint B p i hp hq
        rw [← suffixWindow_eq_wordWindow h p i a, ← suffixWindow_eq_wordWindow h p i v] at hd
        have hComp : L.window a ⊆ (L.window v)ᶜ := fun _ hx hy => disjoint_left.mp hd hx hy
        exact (closure_minimal hComp (L.isOpen_window v).isClosed_compl (frontier_subset_closure hzf)) hv
    have hCell : shiftedCell p i k w = L.window a := by
      rw [shiftedCell, ite_eq_left hw, suffixWindow_eq_wordWindow]
    rw [hCell]
    apply measure_mono_null _ (measure_union_null hNull hWall)
    intro z hz
    rcases frontier_inter_subset (L.window a) openFootprintWindow hz with hleft | hright
    · by_cases hf : z ∈ openFootprintWindow
      · exact Or.inl ⟨hleft.1, hf⟩
      · exact Or.inr ⟨hleft.2, fun hin => hf (interior_subset hin)⟩
    · exact Or.inr hright.2
  · have hf : shiftedCell p i k w = ∅ := by
      rw [shiftedCell, ite_eq_right (show ¬ (w.length = k ∧
        Valid (suffixRules (roundedNodeHeight t) p i).allowed w) from hw)]
    rw [hf, empty_inter, frontier_empty, measure_empty]

theorem eventual_shifted_cell_fiber (B : GeneratorBounds t) (p : ℝ)
    (label : Bool) (k : ℕ) (w : Word (Alphabet t)) :
    ∀ᶠ run in comap (fun run : LabelRun p label => run.val.2) atTop,
      ((shiftedExperiment B p run.val.1).code.word 0 k ⁻¹' {w}) =ᵐ[
        (shiftedExperiment B p run.val.1).law] shiftedCell (homogeneousParameter label) 0 k w := by
  refine eventually_comap.mpr (eventually_atTop.mpr ⟨k, fun len hlen run he => ?_⟩)
  have hMatch (l : ℕ) (hl : l < k) :
      highLabel p (run.val.1+l) ↔ highLabel (homogeneousParameter label) (0+l) := by
    rw [Nat.zero_add]
    exact (run.property l (by simpa only [he] using hl.trans_le hlen)).trans
      (homogeneous_label label l).symm
  rw [← shiftedCell_eq_of_match w hMatch]
  change (shiftedCode B p run.val.1).word 0 k ⁻¹' {w} =ᵐ[
    physicalRootProbability (shiftedExperiment B p run.val.1).graft] _
  rw [shiftedExperiment_graft]
  exact shiftedCell_fiber B p run.val.1 k w

/-- All the compact-domain and aperture continuity hypotheses required for
uniform atom convergence follow from the installed physical catalogue. -/
def physicalLongRunGeometry (B : GeneratorBounds t) (p : ℝ) :
    PhysicalLongRunGeometry (homogeneousExperiment B) (shiftedExperiment B p) where
  compactSide := by
    intro label future hRun
    simp only [shiftedExperiment_graft, homogeneousExperiment_graft]
    exact suffixRoot_compactSideConvergence B label future hRun
  exterior := by
    intro label
    rw [homogeneousExperiment_graft]
    change HasExteriorCorkscrews (suffixRoot B (homogeneousParameter label) 0)
    rw [suffixRoot_zero_eq_mixedRoot]
    exact PhysicalLongLag.actual_mixed_hasExteriorCorkscrews B _
  cell := fun label k w => shiftedCell (homogeneousParameter label) 0 k w
  measurableCell := fun _ _ _ => (shiftedCell_open _ _ _ _).measurableSet
  nullCellFrontier := by
    intro label k w _
    have h := shiftedCell_nullFrontier B (homogeneousParameter label) 0 k w
    convert h using 1
    simp only [homogeneousExperiment_graft, suffixRoot]
  seedFiber := by
    intro label k w _
    change (shiftedCode B (homogeneousParameter label) 0).word 0 k ⁻¹' {w} =ᵐ[
      physicalRootProbability (homogeneousExperiment B label).graft] _
    rw [homogeneousExperiment_graft]
    exact shiftedCell_fiber B (homogeneousParameter label) 0 k w
  eventualSuffixFiber := fun label k w _ => eventual_shifted_cell_fiber B p label k w

/-- Actual normalized atom convergence for every fixed physical word,
including zero-mass words of the homogeneous law. -/
theorem actual_tendsto_root_atoms (B : GeneratorBounds t) (p : ℝ) (label : Bool)
    (k : ℕ) (w : Word (Alphabet t)) :
    Tendsto (fun run : LabelRun p label => ((shiftedExperiment B p run.val.1).wordLaw k).real {w})
      (comap (fun run : LabelRun p label => run.val.2) atTop)
      (𝓝 (((homogeneousExperiment B label).wordLaw k).real {w})) := by
  classical
  let S := homogeneousExperiment B label
  let F (run : LabelRun p label) := shiftedExperiment B p run.val.1
  let A := shiftedCell (homogeneousParameter label) 0 k w
  let marker := A.piecewise (fun _ => true) (fun _ => false)
  let len (run : LabelRun p label) := run.val.2
  have hm : Measurable marker :=
    Measurable.piecewise (shiftedCell_open _ _ _ _).measurableSet measurable_const measurable_const
  have hMarker : marker ⁻¹' ({true} : Set Bool) = A := by
    ext z
    by_cases hz : z ∈ A <;> simp [marker, hz]
  have hNull : planarEntranceMeasure S.isOpenRoot (frontier (A ∩ openFootprintWindow)) = 0 := by
    have h := shiftedCell_nullFrontier B (homogeneousParameter label) 0 k w
    convert h using 1
    simp only [S, A, homogeneousExperiment_graft, suffixRoot]
  have hT := tendsto_normalizedHorizontalRootMeasure_map_real_word_of_long_runs len
    S.contained (fun run => (F run).contained) S.isOpenRoot (fun run => (F run).isOpenRoot)
    ((physicalLongRunGeometry B p).compactSide label) ((physicalLongRunGeometry B p).exterior label)
    hm true (hMarker.symm ▸ hNull)
  have hSeed : (S.law.map marker).real {true} = (S.wordLaw k).real {w} := by
    rw [PhysicalRootWordExperiment.wordLaw, map_measureReal_apply hm (measurableSet_singleton _),
      map_measureReal_apply (S.code.measurable_word 0 k) (measurableSet_singleton _), hMarker]
    apply measureReal_congr
    symm
    change (shiftedCode B (homogeneousParameter label) 0).word 0 k ⁻¹' {w} =ᵐ[
      physicalRootProbability (homogeneousExperiment B label).graft] _
    rw [homogeneousExperiment_graft]
    exact shiftedCell_fiber B (homogeneousParameter label) 0 k w
  change Tendsto (fun run : LabelRun p label => ((F run).law.map marker).real {true})
    (comap len atTop) (𝓝 ((S.law.map marker).real {true})) at hT
  rw [hSeed] at hT
  apply hT.congr'
  filter_upwards [eventual_shifted_cell_fiber B p label k w] with run hr
  rw [PhysicalRootWordExperiment.wordLaw, map_measureReal_apply hm (measurableSet_singleton _),
    map_measureReal_apply ((F run).code.measurable_word 0 k) (measurableSet_singleton _), hMarker]
  exact measureReal_congr hr.symm

/-- Each fixed homogeneous word atom is the uniform limit of the
corresponding actual isolated suffix atom over long initial runs. -/
theorem actual_uniform_root_atoms (B : GeneratorBounds t) (p : ℝ) (label : Bool) (k : ℕ)
    (w : Word (Alphabet t)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m, ∀ start length, m ≤ length → IsLabelRun p label start length →
      |((shiftedExperiment B p start).wordLaw k).real {w} -
        ((homogeneousExperiment B label).wordLaw k).real {w}| < δ := by
  have h := (Metric.tendsto_nhds.mp (actual_tendsto_root_atoms B p label k w)) δ hδ
  obtain ⟨m, hm⟩ := eventually_atTop.mp (eventually_comap.mp h)
  refine ⟨m, fun start length hlen hrun => ?_⟩
  simpa only [Real.dist_eq] using hm length hlen (⟨(start, length), hrun⟩ : LabelRun p label) rfl

/-- On an actual prefix the pulled-back word observation agrees
almost surely with the geometric observation of the isolated suffix.
Coverage is transported pointwise, without a power-comparison premise. -/
theorem actual_word_chart_agreement (B : GeneratorBounds t) (p : ℝ) (n k : ℕ)
    (a : (rules (roundedNodeHeight t) p).Address) (ha : a.val.length = n) :
    let L := layout (roundedNodeHeight t) p
    let A := PhysicalAddressCode.ofGeometry (geometry B p)
    ∀ᵐ z ∂(normalizeOn (planarEntranceMeasure (mixedGraft_topology B p).2.2.2.1)
      (physicalPrefixAperture L a)),
      A.word n k z = (shiftedExperiment B p n).code.word 0 k ((physicalPrefixChart L a).symm z) := by
  intro L A
  let h := roundedNodeHeight t
  let R := rules h p
  let G := geometry B p
  let hD := (mixedGraft_topology B p).2.2.2.1
  let μ := planarEntranceMeasure hD
  let e := prefixChart p a
  have he (z : Ambient 3) : (physicalPrefixChart L a).symm z = e.symm z := by
    unfold physicalPrefixChart e
    rw [prefixChart_numbered]
    rfl
  rw [physicalPrefixAperture_eq_window G a]
  have hSub : L.window a ⊆ openFootprintWindow := by
    have hA := physicalPrefixAperture_eq_window G a
    rw [← hA]
    exact inter_subset_right
  have hCov := mixed_ae_addressCoverage B p
  rw [physicalRootProbability_ae, horizontalRootMeasure_eq_planarEntranceRestriction
    (mixedGraft_topology B p).1 hD] at hCov
  have hCovA : ∀ᵐ z ∂normalizeOn μ (L.window a), z ∈ L.addressCoverage :=
    Measure.ae_smul_measure (ae_mono (Measure.restrict_mono_set μ hSub) hCov) _
  have hWin : ∀ᵐ z ∂normalizeOn μ (L.window a), z ∈ L.window a :=
    Measure.ae_smul_measure (ae_restrict_mem (L.isOpen_window a).measurableSet) _
  filter_upwards [hCovA, hWin] with z hz hza
  rw [he]
  have hain : A.atDepth n z = a := (G.addressAt_eq_iff hz n a).mpr ⟨ha, hza⟩
  have hdesc (j : ℕ) :
      ∃ w : ShiftedAddress t p n, w.val = (A.atDepth (n+j) z).val.drop n ∧
        w.val.length = j ∧ e.symm z ∈ (suffixLayout h p n).window w := by
    let v := A.atDepth (n+j) z
    have hv : a.val <+: v.val := hain ▸ A.nested (Nat.le_add_right n j) z
    have hvz := G.addressAt_mem_window hz (n+j)
    obtain ⟨w, hwe, hww⟩ := descendant_window_eq_suffix h p a v hv
    have hwz : e.symm z ∈ (suffixLayout h p n).window (ha ▸ w) := by
      have hh : e.symm z ∈ (suffixLayout h p a.val.length).window w := by
        rw [← hww]
        exact mem_image_of_mem _ hvz
      exact (show (suffixLayout h p a.val.length).window w =
        (suffixLayout h p n).window (ha ▸ w) by cases ha; rfl) ▸ hh
    have hwval : (ha ▸ w : ShiftedAddress t p n).val = v.val.drop n := by
      cases ha
      exact hwe
    refine ⟨ha ▸ w, hwval, ?_, hwz⟩
    rw [hwval, List.length_drop, A.depth]
    omega
  have hCoverage : e.symm z ∈ (suffixLayout h p n).addressCoverage := by
    intro j
    obtain ⟨w, _, hw, hwz⟩ := hdesc j
    exact ⟨w, hw, hwz⟩
  obtain ⟨w, hw, hlen, hwz⟩ := hdesc k
  have hWord := (shiftedAddressAt_eq_iff B p n k hCoverage w).mpr ⟨hlen, hwz⟩
  simp only [PhysicalAddressCode.word, Nat.zero_add, List.drop_zero]
  change (A.atDepth (n+k) z).val.drop n = (shiftedAddressAt (t := t) p n k (e.symm z)).val
  rw [hWord, hw]

end
end ABG4.MixedLongRunTransfer
