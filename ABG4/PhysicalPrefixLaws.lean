module

public import ABG4.PhysicalAddressCoding
public import ABG4.PhysicalRootContinuity
public import ABG4.BlockScheduleRate
public import ABG4.BlockEndpoint
public import ABG4.PrefixBlockMeans

@[expose] public section

namespace ABG4

open Classical Filter Finset Harmonic MeasureTheory OrganizedSites Set SixFaces
open scoped ENNReal Topology

local instance addressMeasurableSpace {count : ℕ → ℕ} {R : Rules count} :
    MeasurableSpace R.Address := ⊤

local instance addressMeasurableSingletonClass {count : ℕ → ℕ} {R : Rules count} :
    MeasurableSingletonClass R.Address := ⟨fun _ => trivial⟩

local instance wordMeasurableSpace {count : ℕ → ℕ} :
    MeasurableSpace (Word count) := ⊤

local instance wordMeasurableSingletonClass {count : ℕ → ℕ} :
    MeasurableSingletonClass (Word count) := ⟨fun _ => trivial⟩

/-- The genuine normalized finite planar exit experiment, restricted to the
root aperture used by the six-face transfer. -/
noncomputable abbrev physicalRootProbability := normalizedHorizontalRootMeasure

theorem physicalRootProbability_isProbabilityMeasure {G : Set (Ambient 3)}
    (hG : horizontalRootMeasure G univ ≠ 0) :
    IsProbabilityMeasure (physicalRootProbability G) := by
  exact normalizedHorizontalRootMeasure_isProbabilityMeasure (zero_lt_iff.mpr hG)

theorem physicalRootProbability_ae {G : Set (Ambient 3)} :
    ae (physicalRootProbability G) = ae (horizontalRootMeasure G) := by
  change ae ((horizontalRootMeasure G univ)⁻¹ • horizontalRootMeasure G) = ae (horizontalRootMeasure G)
  exact Measure.ae_ennreal_smul_measure_eq (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) _

/-- A coherent, measurable choice of valid address on the actual layout.
A choice on the null exceptional set is used only to define its filtration. -/
structure PhysicalAddressCode {count : ℕ → ℕ} {R : Rules count} (L : Layout R) where
  atDepth : ℕ → Ambient 3 → R.Address
  measurable : ∀ n, Measurable (atDepth n)
  depth : ∀ n z, (atDepth n z).val.length = n
  nested : ∀ {i j}, i ≤ j → ∀ z, (atDepth i z).val <+: (atDepth j z).val

namespace PhysicalAddressCode

variable {count : ℕ → ℕ} {R : Rules count} {L : Layout R}
variable (A : PhysicalAddressCode L)

theorem take_atDepth {i j : ℕ} (hij : i ≤ j) (z : Ambient 3) :
    ((A.atDepth j z).val.take i) = (A.atDepth i z).val := by
  simpa only [A.depth i z] using (List.prefix_iff_eq_take.mp (A.nested hij z)).symm

theorem earlier_eq_of_atDepth_eq {i j : ℕ} (hij : i ≤ j) {z y : Ambient 3}
    (h : A.atDepth j z = A.atDepth j y) : A.atDepth i z = A.atDepth i y := by
  apply Subtype.ext
  rw [← A.take_atDepth hij z, ← A.take_atDepth hij y, h]

theorem comap_le_of_fibers {Ω B D : Type*} {m : MeasurableSpace B}
    (q : Ω → B) (p : Ω → D) (h : ∀ x y, p x = p y → q x = q y) :
    m.comap q ≤ (⊤ : MeasurableSpace D).comap p := by
  intro s hs
  obtain ⟨t, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  refine MeasurableSpace.measurableSet_comap.mpr ⟨p '' (q ⁻¹' t), trivial, ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    change q x ∈ t
    change q y ∈ t at hy
    rwa [h y x he] at hy
  · intro hx
    exact mem_image_of_mem p hx

/-- The actual countable address partitions increase at each generation. -/
def filtration :
    Filtration ℕ (inferInstance : MeasurableSpace (Ambient 3)) where
  seq n := (inferInstance : MeasurableSpace R.Address).comap (A.atDepth n)
  mono' i j hij := comap_le_of_fibers (A.atDepth i) (A.atDepth j)
    (fun _ _ h => A.earlier_eq_of_atDepth_eq hij h)
  le' n := (A.measurable n).comap_le

/-- The physical cylinder is the fiber of the depth-`n` address. -/
def cylinder (n : ℕ) (z : Ambient 3) : Set (Ambient 3) :=
  A.atDepth n ⁻¹' {A.atDepth n z}

theorem ae_cylinder_eq_window (μ : Measure (Ambient 3))
    {p : ℝ} {positive : PhysicalStage.CapProfile} (G : L.Geometry p positive)
    (h : ∀ᵐ z ∂μ, ∀ n, z ∈ L.window (A.atDepth n z))
    (n : ℕ) (z : Ambient 3) :
    A.cylinder n z =ᵐ[μ] L.window (A.atDepth n z) := by
  filter_upwards [h] with y hy
  constructor
  · intro he
    change A.atDepth n y = A.atDepth n z at he
    exact he ▸ hy n
  · intro hw
    change A.atDepth n y = A.atDepth n z
    by_contra hne
    have hnoprefix {v w : R.Address} (hlen : v.val.length = w.val.length)
        (hne : v ≠ w) : ¬ v.val <+: w.val := by
      intro hp
      apply hne
      apply Subtype.ext
      rw [List.prefix_iff_eq_take.mp hp, hlen, List.take_length]
    have hd := G.windows.incomparable_disjoint
      (hnoprefix ((A.depth n y).trans (A.depth n z).symm) hne)
      (hnoprefix ((A.depth n z).trans (A.depth n y).symm) (fun h => hne h.symm))
    exact Set.disjoint_left.mp hd (hy n) hw

/-- The next `k` symbols inside the actual depth-`start+k` cylinder. -/
def word (start k : ℕ) (z : Ambient 3) : Word count :=
  (A.atDepth (start + k) z).val.drop start

theorem word_length (start k : ℕ) (z : Ambient 3) : (A.word start k z).length = k := by
  simp [word, A.depth]

theorem measurable_word (start k : ℕ) : Measurable (A.word start k) :=
  (measurable_of_countable (fun a : R.Address => a.val.drop start)).comp
    (A.measurable (start + k))

theorem append_word (start k : ℕ) (z : Ambient 3) :
    (A.atDepth start z).val ++ A.word start k z = (A.atDepth (start + k) z).val := by
  rw [← A.take_atDepth (Nat.le_add_right start k) z, word, List.take_append_drop]

theorem word_fiber_inter_cylinder (start k : ℕ) (z : Ambient 3) :
    A.word start k ⁻¹' {A.word start k z} ∩ A.cylinder start z = A.cylinder (start + k) z := by
  ext y
  constructor
  · rintro ⟨hw, hp⟩
    change A.atDepth start y = A.atDepth start z at hp
    change A.word start k y = A.word start k z at hw
    change A.atDepth (start+k) y = A.atDepth (start+k) z
    apply Subtype.ext
    rw [← A.append_word start k y, ← A.append_word start k z, hw, hp]
  · intro h
    change A.atDepth (start+k) y = A.atDepth (start+k) z at h
    exact ⟨congrArg (fun a : R.Address => a.val.drop start) h,
      A.earlier_eq_of_atDepth_eq (Nat.le_add_right start k) h⟩

/-- Pushforward of the normalized restriction of the root law to the
actual observed prefix. It retains all physical exit paths in that prefix. -/
noncomputable def wordLaw (μ : Measure (Ambient 3)) (start k : ℕ) (a : R.Address) :
    Measure (Word count) :=
  (normalizedPrefixMeasure μ (A.atDepth start) a).map (A.word start k)

theorem wordLaw_isProbabilityMeasure {μ : Measure (Ambient 3)} [IsFiniteMeasure μ]
    {start k : ℕ} {a : R.Address} (h : μ (A.atDepth start ⁻¹' {a}) ≠ 0) :
    IsProbabilityMeasure (A.wordLaw μ start k a) := by
  let _ := normalizedPrefixMeasure_isProbabilityMeasure h
  exact (Measure.isProbabilityMeasure_map_iff (A.measurable_word start k).aemeasurable).mpr
    inferInstance

theorem wordLaw_observed_atom (μ : Measure (Ambient 3)) (start k : ℕ) (z : Ambient 3) :
    (A.wordLaw μ start k (A.atDepth start z)).real {A.word start k z} =
      conditionalWeight μ (A.cylinder start z) (A.cylinder (start + k) z) := by
  rw [wordLaw, map_measureReal_apply (A.measurable_word start k) (measurableSet_singleton _)]
  simp only [normalizedPrefixMeasure, measureReal_def, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, conditionalWeight]
  rw [Measure.restrict_apply ((A.measurable_word start k) (measurableSet_singleton _))]
  change ((μ (A.cylinder start z)).toReal)⁻¹ *
      (μ (A.word start k ⁻¹' {A.word start k z} ∩ A.cylinder start z)).toReal =
    (μ (A.cylinder (start+k) z)).toReal / (μ (A.cylinder start z)).toReal
  rw [A.word_fiber_inter_cylinder, div_eq_inv_mul]

theorem ae_positive_cylinder_real (μ : Measure (Ambient 3)) [IsFiniteMeasure μ] :
    ∀ᵐ z ∂μ, ∀ n, 0 < μ.real (A.cylinder n z) := by
  apply ae_all_iff.mpr
  intro n
  filter_upwards [ae_positive_prefix_mass (μ := μ) (prefixObs := A.atDepth n)] with z hz
  exact ENNReal.toReal_pos hz (measure_ne_top _ _)

/-- Logarithmic inverse-width in the installed octadic placement. -/
noncomputable def clock (n : ℕ) (z : Ambient 3) : ℝ :=
  ((L.numbered.site (R.index (A.atDepth n z))).placement.exponent : ℝ) * Real.log 8

/-- Relative log-width per generation is determined by the subsequent word
and does not involve the enclosing prefix. -/
noncomputable def wordWidth (k : ℕ) (w : Word count) : ℝ :=
  (level w : ℝ) * Real.log 8 / (k : ℝ)

theorem clock_difference (start k : ℕ) (z : Ambient 3) :
    A.clock (start + k) z - A.clock start z = (level (A.word start k z) : ℝ) * Real.log 8 := by
  unfold clock
  rw [(L.site_metrics (A.atDepth (start + k) z)).1, (L.site_metrics (A.atDepth start z)).1,
    ← A.append_word start k z, level_append, Nat.cast_add]
  ring

theorem scheduleBlock_clock_eq_wordWidth (k b : ℕ) (z : Ambient 3) :
    scheduleBlock (clockIncrement A.clock) k b z = wordWidth k (A.word (b*k) k z) := by
  have ht : ∀ j, (∑ i ∈ range j, clockIncrement A.clock (b*k+i) z) =
      A.clock (b*k+j) z-A.clock (b*k) z := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [sum_range_succ, ih, clockIncrement, Nat.add_assoc]; ring
  rw [scheduleBlock, ht, A.clock_difference, wordWidth]

theorem ae_scheduleBlock_information_eq_wordInformation (μ : Measure (Ambient 3))
    [IsFiniteMeasure μ] (k b : ℕ) :
    ∀ᵐ z ∂μ, scheduleBlock (informationIncrement μ A.cylinder) k b z =
      blockInformation (A.wordLaw μ (b*k) k (A.atDepth (b*k) z)) k (A.word (b*k) k z) := by
  filter_upwards [A.ae_positive_cylinder_real μ] with z hz
  have ht := conditional_information_sum μ (fun j => A.cylinder (b*k+j) z)
    (fun j => hz (b*k+j)) k
  simp only [Nat.add_zero] at ht
  unfold scheduleBlock blockInformation
  rw [A.wordLaw_observed_atom, conditionalWeight, Real.log_div
    (hz _).ne' (hz _).ne']
  exact congrArg (fun t : ℝ => t / (k : ℝ)) (by
    simp only [informationIncrement, Nat.add_assoc] at ⊢
    rw [ht]
    ring)

/-- The geometric windows give a coherent address at every endpoint. Away
from the covered windows the selector uses a fixed valid branch. -/
noncomputable def ofGeometry {p : ℝ} {positive : PhysicalStage.CapProfile}
    (G : L.Geometry p positive) : PhysicalAddressCode L where
  atDepth := G.addressAt
  measurable := fun n => G.measurable_addressAt n
  depth := G.addressAt_length
  nested := G.addressAt_prefix

theorem ae_ofGeometry_mem_window {p : ℝ} {positive : PhysicalStage.CapProfile}
    (G : L.Geometry p positive) (μ : Measure (Ambient 3))
    (hcover : ∀ n, ∀ᵐ z ∂μ, ∃ w : R.Address, w.val.length = n ∧ z ∈ L.window w) :
    ∀ᵐ z ∂μ, ∀ n, z ∈ L.window ((ofGeometry G).atDepth n z) :=
  G.ae_addressAt_mem_window μ hcover

private theorem stronglyMeasurable_of_address_fiber (n : ℕ) (f : Ambient 3 → ℝ)
    (h : ∀ x y, A.atDepth n x = A.atDepth n y → f x = f y) :
    StronglyMeasurable[A.filtration n] f := by
  apply Measurable.stronglyMeasurable
  intro t _
  refine MeasurableSpace.measurableSet_comap.mpr
    ⟨A.atDepth n '' (f ⁻¹' t), trivial, ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    change f x ∈ t
    change f y ∈ t at hy
    rwa [h y x he] at hy
  · intro hx
    exact mem_image_of_mem _ hx

theorem informationIncrement_adapted (μ : Measure (Ambient 3)) (n : ℕ) :
    StronglyMeasurable[A.filtration (n+1)] (informationIncrement μ A.cylinder n) := by
  apply A.stronglyMeasurable_of_address_fiber
  intro x y h
  have ht := A.earlier_eq_of_atDepth_eq (Nat.le_succ n) h
  simp only [informationIncrement, cylinder, h, ht]

theorem clockIncrement_adapted (n : ℕ) :
    StronglyMeasurable[A.filtration (n+1)] (clockIncrement A.clock n) := by
  apply A.stronglyMeasurable_of_address_fiber
  intro x y h
  have ht := A.earlier_eq_of_atDepth_eq (Nat.le_succ n) h
  simp only [clockIncrement, clock, h, ht]

private theorem scheduleBlock_integrable {μ : Measure (Ambient 3)} {Y : ℕ → Ambient 3 → ℝ}
    (hInt : ∀ n, Integrable (Y n) μ) (k b : ℕ) :
    Integrable (scheduleBlock Y k b) μ :=
  (integrable_finsetSum (range k) fun i _ => hInt (b*k+i)).div_const _

theorem ae_conditional_information_block_of_wordMeans
    {μ : Measure (Ambient 3)} [IsFiniteMeasure μ] (k b : ℕ)
    (hInt : ∀ n, Integrable (informationIncrement μ A.cylinder n) μ)
    (bound : ℝ → Prop)
    (h : ∀ a, μ (A.atDepth (b*k) ⁻¹' {a}) ≠ 0 →
      bound (∫ w, blockInformation (A.wordLaw μ (b*k) k a) k w ∂(A.wordLaw μ (b*k) k a))) :
    ∀ᵐ z ∂μ, bound (μ[scheduleBlock (informationIncrement μ A.cylinder) k b | A.filtration (b*k)] z) :=
  ae_condExp_of_prefixWordIntegral (A.measurable (b*k)) (A.measurable_word (b*k) k)
    (scheduleBlock_integrable hInt k b) (fun a => blockInformation (A.wordLaw μ (b*k) k a) k)
    (A.ae_scheduleBlock_information_eq_wordInformation μ k b) bound h

theorem ae_conditional_clock_block_of_wordMeans
    {μ : Measure (Ambient 3)} [IsFiniteMeasure μ] (k b : ℕ)
    (hInt : ∀ n, Integrable (clockIncrement A.clock n) μ)
    (bound : ℝ → Prop)
    (h : ∀ a, μ (A.atDepth (b*k) ⁻¹' {a}) ≠ 0 →
      bound (∫ w, wordWidth k w ∂(A.wordLaw μ (b*k) k a))) :
    ∀ᵐ z ∂μ, bound (μ[scheduleBlock (clockIncrement A.clock) k b | A.filtration (b*k)] z) :=
  ae_condExp_of_prefixWordIntegral (A.measurable (b*k)) (A.measurable_word (b*k) k)
    (scheduleBlock_integrable hInt k b) (fun _ => wordWidth k)
    (Eventually.of_forall (A.scheduleBlock_clock_eq_wordWidth k b)) bound h

private theorem scheduleBlock_one (Y : ℕ → Ambient 3 → ℝ) (n : ℕ) :
    scheduleBlock Y 1 n = Y n := by ext z; simp [scheduleBlock]

theorem ae_conditional_information_secondMoment
    {μ : Measure (Ambient 3)} [IsFiniteMeasure μ]
    (hLp : ∀ n, MemLp (informationIncrement μ A.cylinder n) 2 μ)
    {V : ℝ}
    (h : ∀ n a, μ (A.atDepth n ⁻¹' {a}) ≠ 0 →
      (∫ w, (blockInformation (A.wordLaw μ n 1 a) 1 w)^2 ∂(A.wordLaw μ n 1 a)) ≤ V)
    (n : ℕ) :
    ∀ᵐ z ∂μ, μ[(fun x => (informationIncrement μ A.cylinder n x)^2) | A.filtration n] z ≤ V := by
  apply ae_condExp_of_prefixWordIntegral (A.measurable n) (A.measurable_word n 1)
    (hLp n).integrable_sq (fun a w => (blockInformation (A.wordLaw μ n 1 a) 1 w)^2)
    (bound := (· ≤ V))
  · filter_upwards [A.ae_scheduleBlock_information_eq_wordInformation μ 1 n] with z hz
    simpa only [scheduleBlock_one, Nat.mul_one] using congrArg (fun x : ℝ => x^2) hz
  · exact h n

theorem ae_conditional_clock_secondMoment
    {μ : Measure (Ambient 3)} [IsFiniteMeasure μ]
    (hLp : ∀ n, MemLp (clockIncrement A.clock n) 2 μ)
    {V : ℝ}
    (h : ∀ n a, μ (A.atDepth n ⁻¹' {a}) ≠ 0 →
      (∫ w, (wordWidth 1 w)^2 ∂(A.wordLaw μ n 1 a)) ≤ V)
    (n : ℕ) :
    ∀ᵐ z ∂μ, μ[(fun x => (clockIncrement A.clock n x)^2) | A.filtration n] z ≤ V := by
  apply ae_condExp_of_prefixWordIntegral (A.measurable n) (A.measurable_word n 1)
    (hLp n).integrable_sq (fun _ w => (wordWidth 1 w)^2)
    (bound := (· ≤ V))
  · apply Eventually.of_forall
    intro z
    simpa only [scheduleBlock_one, Nat.mul_one] using
      congrArg (fun x : ℝ => x^2) (A.scheduleBlock_clock_eq_wordWidth 1 n z)
  · exact h n

end PhysicalAddressCode

open PhysicalStage

/-- Recursively placed graph caps for any chosen generator sequence,
including each constant generator and each suffix of the calibrated one. -/
noncomputable def layoutGraft {count : ℕ → ℕ} {R : Rules count} (L : Layout R)
    (profiles : ℕ → CapProfile) : Set (Ambient 3) :=
  ⋃ n, (L.numbered.site n).placement.chart '' graphCap (profiles (L.numbered.site n).generation)

theorem layoutGraft_profileAt {count : ℕ → ℕ} {R : Rules count} (L : Layout R)
    (p : ℝ) (positive : CapProfile) :
    layoutGraft L (profileAt p positive) = graft p positive L.numbered.site := by
  unfold layoutGraft graft
  apply le_antisymm
  · intro z hz
    obtain ⟨n, hn⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨n+1, Or.inr hn⟩
  · exact iUnion_subset (by
      intro n
      induction n with
      | zero => exact empty_subset _
      | succ n ih =>
        exact union_subset ih (subset_iUnion (fun i =>
          (L.numbered.site i).placement.chart '' graphCap
            (profileAt p positive (L.numbered.site i).generation)) n))

theorem isOpen_horizontalRoot_layoutGraft {count : ℕ → ℕ} {R : Rules count} (L : Layout R)
    (profiles : ℕ → CapProfile) : IsOpen (horizontalRoot (layoutGraft L profiles)) := by
  apply IsOpen.union
  · exact isOpen_Ioi.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)
  · apply isOpen_iUnion
    intro n
    exact (L.numbered.site n).placement.chart.isOpenMap _ (graphCap_open _)

/-- The genuinely normalized word law of a physical graph-cap root with the
specified generator sequence. Homogeneous and isolated suffix laws use
this same experiment. -/
structure PhysicalRootWordExperiment (count : ℕ → ℕ) (profiles : ℕ → CapProfile) where
  rules : Rules count
  layout : Layout rules
  code : PhysicalAddressCode layout
  contained : layoutGraft layout profiles ⊆ horizontalPyramid

namespace PhysicalRootWordExperiment

variable {count : ℕ → ℕ} {profiles : ℕ → CapProfile}
variable (E : PhysicalRootWordExperiment count profiles)

noncomputable def graft : Set (Ambient 3) := layoutGraft E.layout profiles

noncomputable def law : Measure (Ambient 3) := physicalRootProbability E.graft

theorem isOpenRoot : IsOpen (horizontalRoot E.graft) :=
  isOpen_horizontalRoot_layoutGraft E.layout profiles

instance : IsProbabilityMeasure E.law :=
  normalizedHorizontalRootMeasure_isProbabilityMeasure
    (horizontalRootMeasure_univ_pos E.contained E.isOpenRoot)

noncomputable def wordLaw (k : ℕ) : Measure (Word count) :=
  E.law.map (E.code.word 0 k)

instance (k : ℕ) : IsProbabilityMeasure (E.wordLaw k) := by
  exact (Measure.isProbabilityMeasure_map_iff (E.code.measurable_word 0 k).aemeasurable).mpr
    inferInstance

end PhysicalRootWordExperiment

/-- An initial run is represented by its start and a certified lower bound on
the number of consecutive symbols. This also covers an infinite constant run. -/
def IsLabelRun (p : ℝ) (label : Bool) (start length : ℕ) : Prop :=
  ∀ i < length, highLabel p (start + i) ↔ label = true

abbrev LabelRun (p : ℝ) (label : Bool) :=
  {entry : ℕ × ℕ // IsLabelRun p label entry.1 entry.2}

noncomputable def seedProfile (positive : CapProfile) (label : Bool) : CapProfile :=
  if label then positive else CapProfile.flat

/-- Geometric conditions for convergence of the actual word masses. The
qualification on each fixed word cell concerns both the geometric wall
and the measurable physical address observation. -/
structure PhysicalLongRunGeometry {count : ℕ → ℕ} {p : ℝ} {positive : CapProfile}
    (seeds : ∀ label, PhysicalRootWordExperiment count (fun _ => seedProfile positive label))
    (suffixes : ∀ start, PhysicalRootWordExperiment count (fun n => profileAt p positive (start+n))) where
  compactSide : ∀ label (future : ℕ → LabelRun p label),
    Tendsto (fun j => (future j).val.2) atTop atTop →
    CompactSideConvergence
      (fun j => horizontalRoot ((suffixes (future j).val.1).graft))
      (horizontalRoot ((seeds label).graft))
  exterior : ∀ label, HasExteriorCorkscrews (horizontalRoot ((seeds label).graft))
  cell : Bool → ℕ → Word count → Set (Ambient 3)
  measurableCell : ∀ label k w, MeasurableSet (cell label k w)
  nullCellFrontier : ∀ label k w, 0 < ((seeds label).wordLaw k).real {w} →
    planarEntranceMeasure (seeds label).isOpenRoot (frontier (cell label k w ∩ openFootprintWindow)) = 0
  seedFiber : ∀ label k w, 0 < ((seeds label).wordLaw k).real {w} →
    ((seeds label).code.word 0 k ⁻¹' {w}) =ᵐ[(seeds label).law] cell label k w
  eventualSuffixFiber : ∀ label k w, 0 < ((seeds label).wordLaw k).real {w} →
    ∀ᶠ run in comap (fun run : LabelRun p label => run.val.2) atTop,
      ((suffixes run.val.1).code.word 0 k ⁻¹' {w}) =ᵐ[(suffixes run.val.1).law] cell label k w

namespace PhysicalLongRunGeometry

variable {count : ℕ → ℕ} {p : ℝ} {positive : CapProfile}
variable {seeds : ∀ label, PhysicalRootWordExperiment count (fun _ => seedProfile positive label)}
variable {suffixes : ∀ start, PhysicalRootWordExperiment count (fun n => profileAt p positive (start+n))}

/-- Compact-side convergence and continuity of the geometric word test
yield the uniform atom approximation used by the physical block proof. -/
theorem uniform_root_atoms (G : PhysicalLongRunGeometry seeds suffixes) (label : Bool)
    (k : ℕ) (w : Word count) (hw : 0 < ((seeds label).wordLaw k).real {w})
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ m, ∀ start length, m ≤ length → IsLabelRun p label start length →
      |((suffixes start).wordLaw k).real {w} - ((seeds label).wordLaw k).real {w}| < δ := by
  let cell := G.cell label k w
  let marker := cell.piecewise (fun _ => true) (fun _ => false)
  let len (run : LabelRun p label) := run.val.2
  let rooted (run : LabelRun p label) := suffixes run.val.1
  have hmarker : Measurable marker := Measurable.piecewise (G.measurableCell label k w)
    measurable_const measurable_const
  have hfiber : marker ⁻¹' ({true} : Set Bool) = cell := by
    ext z
    by_cases hz : z ∈ cell <;> simp [marker, hz]
  have hfixed := tendsto_normalizedHorizontalRootMeasure_map_real_word_of_long_runs len
    (seeds label).contained (fun run => (rooted run).contained) (seeds label).isOpenRoot
    (fun run => (rooted run).isOpenRoot) (G.compactSide label) (G.exterior label) hmarker true
    (by rw [hfiber]; exact G.nullCellFrontier label k w hw)
  have hseed : (((seeds label).law).map marker).real {true} = ((seeds label).wordLaw k).real {w} := by
    rw [PhysicalRootWordExperiment.wordLaw, map_measureReal_apply hmarker (measurableSet_singleton _),
      map_measureReal_apply ((seeds label).code.measurable_word 0 k) (measurableSet_singleton _), hfiber]
    exact measureReal_congr (G.seedFiber label k w hw).symm
  have hactual : Tendsto (fun run : LabelRun p label => ((rooted run).wordLaw k).real {w})
      (comap len atTop) (𝓝 (((seeds label).wordLaw k).real {w})) := by
    change Tendsto (fun run : LabelRun p label => (((rooted run).law).map marker).real {true})
      (comap len atTop) (𝓝 ((((seeds label).law).map marker).real {true})) at hfixed
    rw [hseed] at hfixed
    apply hfixed.congr'
    filter_upwards [G.eventualSuffixFiber label k w hw] with run hr
    rw [PhysicalRootWordExperiment.wordLaw, map_measureReal_apply hmarker (measurableSet_singleton _),
      map_measureReal_apply ((rooted run).code.measurable_word 0 k) (measurableSet_singleton _), hfiber]
    exact measureReal_congr hr.symm
  obtain ⟨m, hm⟩ := eventually_atTop.mp (eventually_comap.mp ((Metric.tendsto_nhds.mp hactual) δ hδ))
  refine ⟨m, fun start length hlen hrun => ?_⟩
  simpa only [Real.dist_eq] using hm length hlen (⟨(start, length), hrun⟩ : LabelRun p label) rfl

end PhysicalLongRunGeometry

/-- Remaining analytic inputs for the physical isolated suffix laws and
the actual conditional word laws. All measures are determined by the
finite-plane exit experiment and the physical address data. -/
structure PhysicalWordTransfer {count : ℕ → ℕ} {R : Rules count} {L : Layout R}
    (A : PhysicalAddressCode L) (μ : Measure (Ambient 3)) (p : ℝ) (positive : CapProfile)
    (hRate χRate : Bool → ℝ) where
  seeds : ∀ label, PhysicalRootWordExperiment count (fun _ => seedProfile positive label)
  suffixes : ∀ start, PhysicalRootWordExperiment count (fun n => profileAt p positive (start + n))
  homogeneous : ∀ label, ∀ᵐ z ∂(seeds label).law,
    Tendsto (fun k => blockInformation ((seeds label).wordLaw k) k
      ((seeds label).code.word 0 k z)) atTop (𝓝 (hRate label)) ∧
    Tendsto (fun k => PhysicalAddressCode.wordWidth k ((seeds label).code.word 0 k z))
      atTop (𝓝 (χRate label))
  longRunGeometry : PhysicalLongRunGeometry seeds suffixes
  powerConstant : ℝ
  powerExponent : ℝ
  variance : ℝ
  powerConstant_nonneg : 0 ≤ powerConstant
  powerExponent_pos : 0 < powerExponent
  powerExponent_lt_one : powerExponent < 1
  power : ∀ k start a, μ (A.atDepth start ⁻¹' {a}) ≠ 0 →
    Harmonic.MeasurePowerBound (A.wordLaw μ start k a) ((suffixes start).wordLaw k)
      powerConstant powerExponent
  informationMoment : ∀ k start a, μ (A.atDepth start ⁻¹' {a}) ≠ 0 →
    MemLp (blockInformation ((suffixes start).wordLaw k) k) 2 (A.wordLaw μ start k a) ∧
    (∫ w, (blockInformation ((suffixes start).wordLaw k) k w)^2 ∂(A.wordLaw μ start k a)) ≤ variance
  widthMoment : ∀ k start a, μ (A.atDepth start ⁻¹' {a}) ≠ 0 →
    MemLp (PhysicalAddressCode.wordWidth k) 2 (A.wordLaw μ start k a) ∧
    (∫ w, (PhysicalAddressCode.wordWidth k w)^2 ∂(A.wordLaw μ start k a)) ≤ variance

namespace PhysicalWordTransfer

variable {count : ℕ → ℕ} {R : Rules count} {L : Layout R}
variable {A : PhysicalAddressCode L} {μ : Measure (Ambient 3)} [IsProbabilityMeasure μ]
variable {p : ℝ} {positive : CapProfile} {hRate χRate : Bool → ℝ}

/-- Apply the abstract homogeneous-block argument to the actual conditional
word pushforwards and both physical seed experiments, with common cutoffs. -/
theorem exists_blockWordMeans (T : PhysicalWordTransfer A μ p positive hRate χRate) {ε : ℝ} (hε : 0 < ε) :
    ∃ k > 0, ∃ m, ∀ label start length, m + k ≤ length → IsLabelRun p label start length →
      ∀ a, μ (A.atDepth start ⁻¹' {a}) ≠ 0 →
        |(∫ w, blockInformation (A.wordLaw μ start k a) k w ∂(A.wordLaw μ start k a)) -
          hRate label| < ε ∧
        |(∫ w, PhysicalAddressCode.wordWidth k w ∂(A.wordLaw μ start k a)) -
          χRate label| < ε := by
  let P (label : Bool) (k : ℕ) (run : LabelRun p label) :=
    ∀ a, μ (A.atDepth run.val.1 ⁻¹' {a}) ≠ 0 →
      |(∫ w, blockInformation (A.wordLaw μ run.val.1 k a) k w
        ∂(A.wordLaw μ run.val.1 k a)) - hRate label| < ε ∧
      |(∫ w, PhysicalAddressCode.wordWidth k w ∂(A.wordLaw μ run.val.1 k a)) - χRate label| < ε
  let len (label : Bool) (run : LabelRun p label) := run.val.2
  have ht (label : Bool) : ∀ᶠ k in atTop, 0 < k ∧
      ∀ᶠ run in comap (len label) atTop, P label k run := by
    let Prefix (run : LabelRun p label) := {a : R.Address // μ (A.atDepth run.val.1 ⁻¹' {a}) ≠ 0}
    let obs (k : ℕ) (run : LabelRun p label) (a : Prefix run) := A.wordLaw μ run.val.1 k a.val
    let root (k : ℕ) (run : LabelRun p label) := (T.suffixes run.val.1).wordLaw k
    let _ : ∀ k run (a : Prefix run), IsProbabilityMeasure (obs k run a) :=
      fun _ _ a => A.wordLaw_isProbabilityMeasure a.property
    let _ : ∀ k run, IsProbabilityMeasure (root k run) := fun _ _ => inferInstance
    have hAtom (k : ℕ) (w : Word count) (hw : 0 < ((T.seeds label).wordLaw k).real {w}) :
        Tendsto (fun run => (root k run).real {w}) (comap (len label) atTop)
          (𝓝 (((T.seeds label).wordLaw k).real {w})) := by
      apply tendsto_word_mass_of_long_runs
      intro δ hδ
      obtain ⟨m, hm⟩ := T.longRunGeometry.uniform_root_atoms label k w hw hδ
      exact ⟨m, fun run hr => hm run.val.1 run.val.2 hr run.property⟩
    have h := eventually_conditional_block_rates (comap (len label) atTop)
      (T.seeds label).wordLaw root obs PhysicalAddressCode.wordWidth
      T.powerConstant_nonneg T.powerExponent_pos T.powerExponent_lt_one
      (homogeneous_block_typicality_of_ae ((T.seeds label).code.word 0)
        ((T.seeds label).code.measurable_word 0) PhysicalAddressCode.wordWidth (T.homogeneous label))
      hAtom
      (fun k => Eventually.of_forall fun run a => T.power k run.val.1 a.val a.property)
      (fun k => Eventually.of_forall fun run a =>
        T.informationMoment k run.val.1 a.val a.property)
      (fun k => Eventually.of_forall fun run a =>
        T.widthMoment k run.val.1 a.val a.property) hε
    filter_upwards [h] with k hk
    refine ⟨hk.1, ?_⟩
    filter_upwards [hk.2] with run hr
    exact fun a ha => hr ⟨a, ha⟩
  obtain ⟨k, hk, m, hcommon⟩ := exists_common_block_and_run_length len P ht
  exact ⟨k, hk, m, fun label start length hlen hrun => hcommon label ⟨(start, length), hrun⟩ hlen⟩


/-- Physical one-generation moments for information and contraction. The
conditional bounds are stated on the actual child word laws. -/
structure StepMoments where
  variance : ℝ
  nonnegative : 0 ≤ variance
  information : ∀ n a, μ (A.atDepth n ⁻¹' {a}) ≠ 0 →
    MemLp (blockInformation (A.wordLaw μ n 1 a) 1) 2 (A.wordLaw μ n 1 a) ∧
    (∫ w, (blockInformation (A.wordLaw μ n 1 a) 1 w)^2 ∂(A.wordLaw μ n 1 a)) ≤ variance
  contraction : ∀ n a, μ (A.atDepth n ⁻¹' {a}) ≠ 0 →
    MemLp (PhysicalAddressCode.wordWidth 1) 2 (A.wordLaw μ n 1 a) ∧
    (∫ w, (PhysicalAddressCode.wordWidth 1 w)^2 ∂(A.wordLaw μ n 1 a)) ≤ variance

theorem StepMoments.infoLp (M : StepMoments (A := A) (μ := μ)) (n : ℕ) :
    MemLp (informationIncrement μ A.cylinder n) 2 μ := by
  apply memLp_of_uniform_prefixWord_secondMoment (A.measurable n) (A.measurable_word n 1)
    ((A.informationIncrement_adapted μ n).mono (A.filtration.le _)).measurable.aemeasurable
    (fun a => blockInformation (A.wordLaw μ n 1 a) 1) (V := M.variance)
  · filter_upwards [A.ae_scheduleBlock_information_eq_wordInformation μ 1 n] with z hz
    simpa only [PhysicalAddressCode.scheduleBlock_one, Nat.mul_one] using hz
  · exact M.information n

theorem StepMoments.clockLp (M : StepMoments (A := A) (μ := μ)) (n : ℕ) :
    MemLp (clockIncrement A.clock n) 2 μ := by
  apply memLp_of_uniform_prefixWord_secondMoment (A.measurable n) (A.measurable_word n 1)
    ((A.clockIncrement_adapted n).mono (A.filtration.le _)).measurable.aemeasurable
    (fun _ => PhysicalAddressCode.wordWidth 1) (V := M.variance)
  · apply Eventually.of_forall
    intro z
    simpa only [PhysicalAddressCode.scheduleBlock_one, Nat.mul_one] using
      A.scheduleBlock_clock_eq_wordWidth 1 n z
  · exact M.contraction n

/-- The actual mixed root has the two almost-sure rates furnished by its
physical conditional word laws. -/
theorem ae_realized_rates (T : PhysicalWordTransfer A μ p positive hRate χRate)
    (M : StepMoments (A := A) (μ := μ)) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    ∀ᵐ z ∂μ,
      Tendsto (fun N : ℕ => (∑ i ∈ range N, informationIncrement μ A.cylinder i z) /
        (N : ℝ)) atTop (𝓝 (mix p (hRate false) (hRate true))) ∧
      Tendsto (fun N : ℕ => (∑ i ∈ range N, clockIncrement A.clock i z) /
        (N : ℝ)) atTop (𝓝 (mix p (χRate false) (χRate true))) := by
  have hblocks (ε : ℝ) (hε : 0 < ε) : ∃ k > 0, ∃ m : ℕ, ∀ b,
      (∀ i < m+k, highLabel p (b*k+i) ↔ highLabel p (b*k)) →
      ∀ a, μ (A.atDepth (b*k) ⁻¹' {a}) ≠ 0 →
      |(∫ w, blockInformation (A.wordLaw μ (b*k) k a) k w ∂(A.wordLaw μ (b*k) k a)) -
        (if highLabel p (b*k) then hRate true else hRate false)| ≤ ε ∧
      |(∫ w, PhysicalAddressCode.wordWidth k w ∂(A.wordLaw μ (b*k) k a)) -
        (if highLabel p (b*k) then χRate true else χRate false)| ≤ ε := by
    obtain ⟨k, hk, m, hkm⟩ := T.exists_blockWordMeans hε
    refine ⟨k, hk, m, fun b hb a ha => ?_⟩
    by_cases H : highLabel p (b*k)
    · have Hrun : IsLabelRun p true (b*k) (m+k) := fun i hi => by simp [(hb i hi), H]
      have hh := hkm true (b*k) (m+k) le_rfl Hrun a ha
      simpa only [ite_eq_left H] using ⟨hh.1.le, hh.2.le⟩
    · have Hrun : IsLabelRun p false (b*k) (m+k) := fun i hi => by simp [(hb i hi), H]
      have hh := hkm false (b*k) (m+k) le_rfl Hrun a ha
      simpa only [ite_eq_right H] using ⟨hh.1.le, hh.2.le⟩
  have hI := ae_schedule_rate_of_conditional_block_means A.filtration
    (informationIncrement μ A.cylinder) (A.informationIncrement_adapted μ) M.infoLp
    M.nonnegative (A.ae_conditional_information_secondMoment M.infoLp
      (fun n a ha => (M.information n a ha).2))
    hp₀ hp₁ (hRate false) (hRate true) (by
      intro ε hε
      obtain ⟨k, hk, m, hkm⟩ := hblocks ε hε
      refine ⟨k, hk, m, fun b hb => ?_⟩
      exact A.ae_conditional_information_block_of_wordMeans k b
        (fun n => (M.infoLp n).integrable (by norm_num))
        (fun x => |x - if highLabel p (b*k) then hRate true else hRate false| ≤ ε)
        (fun a ha => (hkm b hb a ha).1))
  have hC := ae_schedule_rate_of_conditional_block_means A.filtration
    (clockIncrement A.clock) A.clockIncrement_adapted M.clockLp
    M.nonnegative (A.ae_conditional_clock_secondMoment M.clockLp
      (fun n a ha => (M.contraction n a ha).2))
    hp₀ hp₁ (χRate false) (χRate true) (by
      intro ε hε
      obtain ⟨k, hk, m, hkm⟩ := hblocks ε hε
      refine ⟨k, hk, m, fun b hb => ?_⟩
      exact A.ae_conditional_clock_block_of_wordMeans k b
        (fun n => (M.clockLp n).integrable (by norm_num))
        (fun x => |x - if highLabel p (b*k) then χRate true else χRate false| ≤ ε)
        (fun a ha => (hkm b hb a ha).2))
  exact hI.and hC

end PhysicalWordTransfer

theorem conditionalWeight_physicalRootProbability {G : Set (Ambient 3)}
    (hG : horizontalRootMeasure G univ ≠ 0) (parent child : Set (Ambient 3)) :
    conditionalWeight (physicalRootProbability G) parent child =
      conditionalWeight (horizontalRootMeasure G) parent child := by
  simp only [conditionalWeight, normalizedHorizontalRootMeasure, measureReal_def,
    smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
  exact mul_div_mul_left _ _ (inv_ne_zero
    (ENNReal.toReal_ne_zero.mpr ⟨hG, measure_ne_top _ _⟩))

/-- Trapping by the true layout windows, with the ball radii and the
physical octadic log-width on the same per-generation scale. -/
def PhysicalWindowTrapping {count : ℕ → ℕ} {R : Rules count} {L : Layout R}
    (A : PhysicalAddressCode L) (μ : Measure (Ambient 3))
    (inner outer : ℕ → Ambient 3 → ℝ) : Prop :=
  ∀ᵐ z ∂μ,
    (∀ᶠ n in atTop, Metric.ball z (Real.exp (-(inner n z))) ≤ᵐ[μ] L.window (A.atDepth n z)) ∧
    (∀ᶠ n in atTop, L.window (A.atDepth n z) ≤ᵐ[μ] Metric.ball z (Real.exp (-(outer n z)))) ∧
    Tendsto (fun n : ℕ => inner n z / n - A.clock n z / n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => outer n z / n - A.clock n z / n) atTop (𝓝 0)

/-- The physical conditional-word argument and the Euclidean trapping
estimates give the cylinder premises for the six-face endpoint theorem.
Its measure is the unnormalized physical planar aperture restriction. -/
theorem ae_physical_cylinders_of_wordLaws
    {count : ℕ → ℕ} {R : Rules count} {L : Layout R} {p : ℝ}
    {positive : CapProfile} (G : L.Geometry p positive)
    {χ₀ χ₁ h₁ : ℝ} (c₀ : 0 < χ₀) (c₁ : 0 < χ₁) (surplus : endpoint*χ₁ < h₁)
    (hp : p = density endpoint (2*χ₀) χ₀ h₁ χ₁)
    (T : PhysicalWordTransfer (PhysicalAddressCode.ofGeometry G)
      (physicalRootProbability (graft p positive L.numbered.site)) p positive
      (fun b => if b then h₁ else 2*χ₀) (fun b => if b then χ₁ else χ₀))
    (M : PhysicalWordTransfer.StepMoments (A := PhysicalAddressCode.ofGeometry G)
      (μ := physicalRootProbability (graft p positive L.numbered.site)))
    (hcover : ∀ n, ∀ᵐ z ∂horizontalRootMeasure (graft p positive L.numbered.site),
      ∃ w : R.Address, w.val.length = n ∧ z ∈ L.window w)
    (inner outer : ℕ → Ambient 3 → ℝ)
    (trapping : PhysicalWindowTrapping (PhysicalAddressCode.ofGeometry G)
      (horizontalRootMeasure (graft p positive L.numbered.site)) inner outer) :
    ∀ᵐ z ∂horizontalRootMeasure (graft p positive L.numbered.site),
      CylinderEstimates (horizontalRootMeasure (graft p positive L.numbered.site)) z p
        (2*χ₀) h₁ χ₀ χ₁ := by
  let A := PhysicalAddressCode.ofGeometry G
  let g := graft p positive L.numbered.site
  let μ := horizontalRootMeasure g
  let ν := physicalRootProbability g
  have hTopology := G.facetIncidence.physical_graft_topology
  have rootMass : horizontalRootMeasure g univ ≠ 0 :=
    (horizontalRootMeasure_univ_pos hTopology.1 hTopology.2.2.2.1).ne'
  let _ : IsProbabilityMeasure ν := physicalRootProbability_isProbabilityMeasure rootMass
  obtain ⟨h₀, h₁', _, _⟩ := calibration (s := endpoint) (h₀ := 2*χ₀)
    (mul_le_mul_of_nonneg_right two_lt_endpoint.le c₀.le) surplus c₀ c₁
  rw [← hp] at h₀ h₁'
  have rate := T.ae_realized_rates M h₀ h₁'.le
  rw [physicalRootProbability_ae] at rate
  have sameInfo (j : ℕ) (z : Ambient 3) :
      informationIncrement ν A.cylinder j z = informationIncrement μ A.cylinder j z := by
    unfold informationIncrement
    change -Real.log (conditionalWeight (physicalRootProbability g) _ _) =
      -Real.log (conditionalWeight (horizontalRootMeasure g) _ _)
    rw [conditionalWeight_physicalRootProbability rootMass]
  simp only [Bool.false_eq_true, ite_false, ite_true] at rate
  have hfreq := prefix_frequency h₀ h₁'.le
  have hmix (v₀ v₁ : ℝ) :
      Tendsto (fun n : ℕ => mix ((prefixCount p n : ℝ)/n) v₀ v₁) atTop (𝓝 (mix p v₀ v₁)) :=
    ((tendsto_const_nhds.sub hfreq).mul_const v₀).add (hfreq.mul_const v₁)
  have hwins := PhysicalAddressCode.ae_ofGeometry_mem_window G μ hcover
  filter_upwards [A.ae_positive_cylinder_real μ, rate, trapping] with z hz hrate ht
  obtain ⟨hi, hc⟩ := hrate
  obtain ⟨hinner, houter, hiClock, hoClock⟩ := ht
  refine ⟨fun n => A.cylinder n z, fun n => A.clock n z, fun n => inner n z, fun n => outer n z,
    hz, ?_, ?_, ?_, ?_, hiClock, hoClock⟩
  · filter_upwards [hinner] with n hn
    filter_upwards [hn, A.ae_cylinder_eq_window μ G hwins n z] with y hy he
    exact fun h => he.mpr (hy h)
  · filter_upwards [houter] with n hn
    filter_upwards [hn, A.ae_cylinder_eq_window μ G hwins n z] with y hy he
    exact fun h => hy (he.mp h)
  · have hconstant : Tendsto (fun n : ℕ => Real.log (μ.real (A.cylinder 0 z))/n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hi' : Tendsto (fun n : ℕ => (∑ i ∈ range n, informationIncrement μ A.cylinder i z)/n)
        atTop (𝓝 (mix p (2*χ₀) h₁)) := by
      change Tendsto (fun n : ℕ => (∑ i ∈ range n, informationIncrement ν A.cylinder i z)/n)
        atTop (𝓝 (mix p (2*χ₀) h₁)) at hi
      simpa only [sameInfo] using hi
    have htend := (hi'.sub hconstant).sub (hmix (2*χ₀) h₁)
    rw [sub_zero, sub_self] at htend
    convert htend using 1
    funext n
    have hsum := conditional_information_sum μ (fun j => A.cylinder j z) hz n
    change (∑ j ∈ range n, informationIncrement μ A.cylinder j z) = _ at hsum
    rw [hsum]
    ring
  · have hconstant : Tendsto (fun n : ℕ => A.clock 0 z/n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have htend := (hc.add hconstant).sub (hmix χ₀ χ₁)
    rw [add_zero, sub_self] at htend
    convert htend using 1
    funext n
    have hsum : (∑ j ∈ range n, clockIncrement A.clock j z) = A.clock n z - A.clock 0 z := by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih, clockIncrement]; ring
    rw [hsum]
    ring

/-- The constructed six-face domain has the calibrated endpoint when its
actual isolated root word laws and Euclidean trapping meet the stated
conditions. In particular, the conditioned laws are not parameters of
this conclusion. -/
theorem center_box_endpoint_of_physical_wordLaws
    {count : ℕ → ℕ} {R : Rules count} {L : Layout R} {p : ℝ}
    {positive : CapProfile} (G : L.Geometry p positive)
    {χ₀ χ₁ h₁ : ℝ} (c₀ : 0 < χ₀) (c₁ : 0 < χ₁) (surplus : endpoint*χ₁ < h₁)
    (hp : p = density endpoint (2*χ₀) χ₀ h₁ χ₁)
    (T : PhysicalWordTransfer (PhysicalAddressCode.ofGeometry G)
      (physicalRootProbability (graft p positive L.numbered.site)) p positive
      (fun b => if b then h₁ else 2*χ₀) (fun b => if b then χ₁ else χ₀))
    (M : PhysicalWordTransfer.StepMoments (A := PhysicalAddressCode.ofGeometry G)
      (μ := physicalRootProbability (graft p positive L.numbered.site)))
    (hcover : ∀ n, ∀ᵐ z ∂horizontalRootMeasure (graft p positive L.numbered.site),
      ∃ w : R.Address, w.val.length = n ∧ z ∈ L.window w)
    (inner outer : ℕ → Ambient 3 → ℝ)
    (trapping : PhysicalWindowTrapping (PhysicalAddressCode.ofGeometry G)
      (horizontalRootMeasure (graft p positive L.numbered.site)) inner outer) :
    let D := cube ∪ (⋃ f, faceChart f ⁻¹' graft p positive L.numbered.site)
    let μ := harmonicMeasure D 0
    IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧ (0 : Ambient 3) ∈ D ∧
    μ (frontier D)ᶜ = 0 ∧
    (∀ᵐ x ∂μ, Tendsto (localDimensionQuotient μ x) (𝓝[>] 0) (𝓝 endpoint)) ∧
    upperHausdorffDimension μ = ENNReal.ofReal endpoint :=
  G.facetIncidence.center_box_endpoint_of_physical_cylinders c₀ c₁ surplus hp
    (ae_physical_cylinders_of_wordLaws G c₀ c₁ surplus hp T M hcover inner outer trapping)

end ABG4
