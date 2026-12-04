module

public import ABG4.OrganizedSites
public import ABG4.RootEntrance

@[expose] public section
namespace ABG4.OrganizedSites

open Set MeasureTheory Filter Harmonic ABG4.PhysicalStage ABG4.SixFaces

namespace Rules

variable {count : ℕ → ℕ} (R : Rules count)

/-- Truncation preserves validity because valid words contain all their prefixes. -/
def truncate (n : ℕ) (w : R.Address) : R.Address :=
  ⟨w.val.take n, Valid.of_prefix (List.take_prefix n w.val) w.property⟩

theorem truncate_eq_of_prefix {u v : R.Address} (h : u.val <+: v.val) :
    R.truncate u.val.length v = u := by
  apply Subtype.ext
  exact (List.prefix_iff_eq_take.mp h).symm

/-- A fixed infinite valid chain used to define total observations on the uncovered set. -/
noncomputable def defaultAddress : ℕ → R.Address
  | 0 => R.root
  | n + 1 =>
    R.extend (defaultAddress n) (R.noTerminal _ (defaultAddress n).property).choose_spec

theorem defaultAddress_length (n : ℕ) : (R.defaultAddress n).val.length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [defaultAddress, extend, List.length_append, List.length_singleton, ih]

theorem defaultAddress_prefix {m n : ℕ} (h : m ≤ n) :
    (R.defaultAddress m).val <+: (R.defaultAddress n).val := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ n _ ih =>
    apply ih.trans
    exact ⟨[_], rfl⟩

end Rules

namespace Layout

variable {count : ℕ → ℕ} {R : Rules count} {L : Layout R}
variable {p : ℝ} {positive : CapProfile}

theorem isOpen_window (L : Layout R) (w : R.Address) : IsOpen (L.window w) :=
  (L.numbered.site (R.index w)).placement.chart.isOpenMap _ isOpen_horizontalPyramid

/-- Physical coverage simultaneously at every symbolic generation. -/
def addressCoverage (L : Layout R) : Set (Ambient 3) :=
  {z | ∀ n, ∃ w : R.Address, w.val.length = n ∧ z ∈ L.window w}

theorem measurableSet_addressCoverage (L : Layout R) : MeasurableSet L.addressCoverage := by
  have heq : L.addressCoverage =
      ⋂ n : ℕ, ⋃ w : R.Address, ⋃ (_ : w.val.length = n), L.window w := by
    ext z
    simp [addressCoverage]
  rw [heq]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun w =>
    MeasurableSet.iUnion fun _ => (L.isOpen_window w).measurableSet

theorem ae_mem_addressCoverage (L : Layout R) (μ : Measure (Ambient 3))
    (hcover : ∀ n, ∀ᵐ z ∂μ, ∃ w : R.Address, w.val.length = n ∧ z ∈ L.window w) :
    ∀ᵐ z ∂μ, z ∈ L.addressCoverage :=
  ae_all_iff.mpr hcover

namespace Geometry

variable (G : L.Geometry p positive)

include G in
theorem windows_disjoint_of_length {u v : R.Address}
    (hlen : u.val.length = v.val.length) (hne : u ≠ v) :
    Disjoint (L.window u) (L.window v) := by
  apply G.windows.incomparable_disjoint
  · exact fun h => hne (Subtype.ext (h.eq_of_length hlen))
  · exact fun h => hne (Subtype.ext (h.eq_of_length hlen.symm).symm)

include G in
theorem eq_of_mem_windows_of_length {z : Ambient 3} {u v : R.Address}
    (hlen : u.val.length = v.val.length) (hu : z ∈ L.window u) (hv : z ∈ L.window v) : u = v := by
  by_contra hne
  exact Set.disjoint_left.mp (G.windows_disjoint_of_length hlen hne) hu hv

include G in
theorem existsUnique_windowAddress {z : Ambient 3} {n : ℕ}
    (h : ∃ w : R.Address, w.val.length = n ∧ z ∈ L.window w) :
    ∃! w : R.Address, w.val.length = n ∧ z ∈ L.window w := by
  obtain ⟨w, hwlen, hw⟩ := h
  exact ⟨w, ⟨hwlen, hw⟩, fun v hv => G.eq_of_mem_windows_of_length (hv.1.trans hwlen.symm) hv.2 hw⟩

/-- The unique physical address on the coverage set, with a fixed coherent chain elsewhere. -/
noncomputable def addressAt (_G : L.Geometry p positive) (n : ℕ) (z : Ambient 3) : R.Address := by
  classical
  exact if hz : z ∈ L.addressCoverage then (hz n).choose else R.defaultAddress n

theorem addressAt_length (n : ℕ) (z : Ambient 3) : (G.addressAt n z).val.length = n := by
  classical
  by_cases hz : z ∈ L.addressCoverage
  · rw [addressAt, dite_eq_left hz]
    exact (Exists.choose_spec (hz n)).1
  · rw [addressAt, dite_eq_right hz]
    exact R.defaultAddress_length n

theorem addressAt_mem_window {z : Ambient 3} (hz : z ∈ L.addressCoverage) (n : ℕ) :
    z ∈ L.window (G.addressAt n z) := by
  classical
  rw [addressAt, dite_eq_left hz]
  exact (Exists.choose_spec (hz n)).2

/-- The code and the windows agree pointwise wherever every generation is covered. -/
theorem addressAt_eq_iff {z : Ambient 3} (hz : z ∈ L.addressCoverage) (n : ℕ) (w : R.Address) :
    G.addressAt n z = w ↔ w.val.length = n ∧ z ∈ L.window w := by
  constructor
  · rintro rfl
    exact ⟨G.addressAt_length n z, G.addressAt_mem_window hz n⟩
  · exact fun hw => G.eq_of_mem_windows_of_length
      ((G.addressAt_length n z).trans hw.1.symm) (G.addressAt_mem_window hz n) hw.2

/-- Truncations agree everywhere, including outside the physical coverage set. -/
theorem truncate_addressAt {m n : ℕ} (h : m ≤ n) (z : Ambient 3) :
    R.truncate m (G.addressAt n z) = G.addressAt m z := by
  classical
  by_cases hz : z ∈ L.addressCoverage
  · symm
    apply (G.addressAt_eq_iff hz m _).2
    refine ⟨?_, ?_⟩
    · change ((G.addressAt n z).val.take m).length = m
      rw [List.length_take, G.addressAt_length, min_eq_left h]
    · exact G.windows.nested_of_prefix (List.take_prefix m _) (G.addressAt_mem_window hz n)
  · simp only [addressAt, dite_eq_right hz]
    simpa only [R.defaultAddress_length] using
      R.truncate_eq_of_prefix (R.defaultAddress_prefix h)

theorem addressAt_prefix {m n : ℕ} (h : m ≤ n) (z : Ambient 3) :
    (G.addressAt m z).val <+: (G.addressAt n z).val := by
  rw [← G.truncate_addressAt h z]
  exact List.take_prefix m _

theorem measurableSet_addressAt_fiber (n : ℕ) (w : R.Address) :
    MeasurableSet (G.addressAt n ⁻¹' {w}) := by
  classical
  have h₁ : MeasurableSet (⋃ (_ : w.val.length = n), L.addressCoverage ∩ L.window w) :=
    MeasurableSet.iUnion fun _ => L.measurableSet_addressCoverage.inter (L.isOpen_window w).measurableSet
  have h₂ : MeasurableSet (⋃ (_ : R.defaultAddress n = w), L.addressCoverageᶜ) :=
    MeasurableSet.iUnion fun _ => L.measurableSet_addressCoverage.compl
  convert h₁.union h₂ using 1
  ext z
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
    Set.mem_inter_iff, Set.mem_compl_iff]
  by_cases hz : z ∈ L.addressCoverage
  · rw [G.addressAt_eq_iff hz]
    simp [hz]
  · rw [addressAt, dite_eq_right hz]
    simp [hz]

theorem measurable_addressAt (n : ℕ) [MeasurableSpace R.Address] :
    Measurable (G.addressAt n) :=
  measurable_to_countable' (G.measurableSet_addressAt_fiber n)

theorem ae_addressAt_mem_window (μ : Measure (Ambient 3))
    (hcover : ∀ n, ∀ᵐ z ∂μ, ∃ w : R.Address, w.val.length = n ∧ z ∈ L.window w) :
    ∀ᵐ z ∂μ, ∀ n, z ∈ L.window (G.addressAt n z) :=
  (L.ae_mem_addressCoverage μ hcover).mono fun _ hz n => G.addressAt_mem_window hz n

/-- Each code fiber has the mass of the corresponding geometric window. -/
theorem measure_addressAt_fiber (μ : Measure (Ambient 3))
    (hcover : ∀ᵐ z ∂μ, z ∈ L.addressCoverage) {n : ℕ} {w : R.Address}
    (hlen : w.val.length = n) :
    μ (G.addressAt n ⁻¹' {w}) = μ (L.window w) := by
  apply measure_congr
  filter_upwards [hcover] with z hz
  exact (G.addressAt_eq_iff hz n w).trans (and_iff_right hlen)

/-- For the restricted exit law every observed physical window has positive mass almost surely. -/
theorem ae_addressAt_positive_window (μ : Measure (Ambient 3))
    (hcover : ∀ n, ∀ᵐ z ∂μ, ∃ w : R.Address, w.val.length = n ∧ z ∈ L.window w) :
    ∀ᵐ z ∂μ, ∀ n, 0 < μ (L.window (G.addressAt n z)) := by
  have hpos : ∀ᵐ z ∂μ, ∀ w : R.Address, z ∈ L.window w → 0 < μ (L.window w) := by
    apply ae_all_iff.mpr
    intro w
    by_cases hw : μ (L.window w) = 0
    · exact (measure_eq_zero_iff_ae_notMem.mp hw).mono fun _ hn hz => (hn hz).elim
    · exact Eventually.of_forall fun _ _ => zero_lt_iff.mpr hw
  filter_upwards [G.ae_addressAt_mem_window μ hcover, hpos] with z hz hp n
  exact hp (G.addressAt n z) (hz n)

theorem ae_addressAt_positive_fiber (μ : Measure (Ambient 3))
    (hcover : ∀ n, ∀ᵐ z ∂μ, ∃ w : R.Address, w.val.length = n ∧ z ∈ L.window w) :
    ∀ᵐ z ∂μ, ∀ n, 0 < μ (G.addressAt n ⁻¹' {G.addressAt n z}) := by
  filter_upwards [G.ae_addressAt_positive_window μ hcover] with z hz n
  rw [G.measure_addressAt_fiber μ (L.ae_mem_addressCoverage μ hcover) (G.addressAt_length n z)]
  exact hz n

/-- A physical exit point in the isolated root experiment gives a measurable address. -/
theorem measurable_rootObservation_addressAt [MeasurableSpace R.Address] {U : Set (Ambient 3)}
    (hU : IsOpen U) (n : ℕ) : Measurable (G.addressAt n ∘ ABG4.rootObservation U) :=
  (G.measurable_addressAt n).comp (ABG4.measurable_rootObservation hU)

/-- The hypothesis is coverage under the genuine Brownian exit law on the root patch.
Consequently the coded path experiment ends inside the selected window at every depth. -/
theorem ae_rootExperiment_addressAt_mem_window {S : Set (Ambient 3)}
    (hS : IsOpen (horizontalRoot S))
    (hcover : ∀ n, ∀ᵐ z ∂horizontalRootMeasure S,
      ∃ w : R.Address, w.val.length = n ∧ z ∈ L.window w) :
    ∀ᵐ γ ∂ABG4.rootExperiment.restrict
        (ABG4.rootObservation (horizontalRoot S) ⁻¹' horizontalRootPatch S),
      ∀ n, ABG4.rootObservation (horizontalRoot S) γ ∈
        L.window (G.addressAt n (ABG4.rootObservation (horizontalRoot S) γ)) := by
  have h := G.ae_addressAt_mem_window (horizontalRootMeasure S) hcover
  rw [horizontalRootMeasure, Measure.restrict_map
    (ABG4.measurable_rootObservation hS) (measurable_horizontalRootPatch hS)] at h
  exact ae_of_ae_map (ABG4.measurable_rootObservation hS).aemeasurable h

end Geometry
end Layout
end ABG4.OrganizedSites
