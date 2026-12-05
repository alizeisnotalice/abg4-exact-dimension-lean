module

public import ABG5.AddressLaw
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith

@[expose] public section

namespace ABG5
open Filter Function MeasureTheory Set
open scoped Topology ENNReal BigOperators

/-- Probability measures with a common quantitative absolute-continuity bound
have a setwise probability limit along any ultrafilter. -/
theorem exists_probabilityMeasure_ultrafilter_limit {X : Type*} [MeasurableSpace X]
    (base : Measure X) [IsFiniteMeasure base] (P : ℕ → Measure X)
    (hP : ∀ n, IsProbabilityMeasure (P n)) (F : Ultrafilter ℕ)
    (ω : ℝ≥0∞ → ℝ≥0∞) (hω : Tendsto ω (𝓝 0) (𝓝 0))
    (hdom : ∀ n A, MeasurableSet A → P n A ≤ ω (base A)) :
    ∃ Q : Measure X, IsProbabilityMeasure Q ∧
      (∀ A, MeasurableSet A → Tendsto (fun n => P n A) (↑F : Filter ℕ) (𝓝 (Q A))) ∧
      (∀ A, MeasurableSet A → Q A ≤ ω (base A)) := by
  classical
  have hex (A : Set X) : ∃ q : ℝ≥0∞, Tendsto (fun n => P n A) (↑F : Filter ℕ) (𝓝 q) := by
    obtain ⟨q, _, hq⟩ := isCompact_univ.ultrafilter_le_nhds
      (F.map fun n => P n A) (by simp)
    exact ⟨q, hq⟩
  choose q hq using hex
  have q_empty : q ∅ = 0 := tendsto_nhds_unique (hq ∅) (by simp)
  have q_univ : q univ = 1 := by
    refine tendsto_nhds_unique (hq univ) (tendsto_const_nhds.congr fun n => ?_)
    let := hP n
    exact measure_univ.symm
  have q_le (A : Set X) (hA : MeasurableSet A) : q A ≤ ω (base A) :=
    le_of_tendsto_of_tendsto' (hq A) tendsto_const_nhds (fun n => hdom n A hA)
  have q_union (A B : Set X) (h : Disjoint A B) (hB : MeasurableSet B) :
      q (A ∪ B) = q A + q B :=
    tendsto_nhds_unique (hq (A ∪ B))
      (((hq A).add (hq B)).congr fun n => (measure_union h hB).symm)
  have q_finset {s : ℕ → Set X} (hs : ∀ i, MeasurableSet (s i))
      (hdisj : Pairwise (Disjoint on s)) (t : Finset ℕ) :
      q (⋃ i ∈ t, s i) = ∑ i ∈ t, q (s i) := by
    induction t using Finset.induction_on with
    | empty => simpa using q_empty
    | @insert a t hat ht =>
      have hB : MeasurableSet (⋃ i ∈ t, s i) := MeasurableSet.biUnion t.finite_toSet.countable
        (fun i _ => hs i)
      have hD : Disjoint (s a) (⋃ i ∈ t, s i) := by
        refine Set.disjoint_iUnion_right.mpr fun i => Set.disjoint_iUnion_right.mpr fun hi => ?_
        exact hdisj (fun heq => hat (heq ▸ hi))
      rw [Finset.set_biUnion_insert, Finset.sum_insert hat, q_union _ _ hD hB, ht]
  have q_iUnion ⦃s : ℕ → Set X⦄ (hs : ∀ i, MeasurableSet (s i))
      (hdisj : Pairwise (Disjoint on s)) : q (⋃ i, s i) = ∑' i, q (s i) := by
    let S := ⋃ i, s i
    let B (n : ℕ) := ⋃ i ∈ Finset.range n, s i
    have hS : MeasurableSet S := MeasurableSet.iUnion hs
    have hB (n : ℕ) : MeasurableSet (B n) := MeasurableSet.biUnion
      (Finset.range n).finite_toSet.countable (fun i _ => hs i)
    have hBS (n : ℕ) : B n ⊆ S := fun x hx => by
      obtain ⟨i, _, hi⟩ := Set.mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨i, hi⟩
    have hanti : Antitone fun n => S \ B n := by
      intro n m hnm x hx
      refine ⟨hx.1, fun hn => hx.2 ?_⟩
      obtain ⟨i, hi, hix⟩ := Set.mem_iUnion₂.mp hn
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hnm), hix⟩
    have hinter : (⋂ n, S \ B n) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      have hmem := Set.mem_iInter.mp hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hmem 0).1
      exact (hmem (i + 1)).2 (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self i), hi⟩)
    have htail : Tendsto (fun n => base (S \ B n)) atTop (𝓝 0) := by
      simpa only [hinter, measure_empty, Function.comp_def] using tendsto_measure_iInter_atTop
        (μ := base) (fun n => (hS.diff (hB n)).nullMeasurableSet) hanti
        ⟨0, measure_ne_top _ _⟩
    have hqTail : Tendsto (fun n => q (S \ B n)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hω.comp htail)
        (fun _ => zero_le) (fun n => q_le _ (hS.diff (hB n)))
    have hsum := (CompleteLattice.summable (f := fun i => q (s i))).hasSum.tendsto_sum_nat
    have hlim := hsum.add hqTail
    rw [add_zero] at hlim
    refine tendsto_nhds_unique (tendsto_const_nhds (x := q S)) (hlim.congr fun n => ?_)
    rw [← q_finset hs hdisj]
    calc
      q (B n) + q (S \ B n) = q (B n ∪ (S \ B n)) :=
        (q_union _ _ disjoint_sdiff_right (hS.diff (hB n))).symm
      _ = q S := by rw [union_sdiff_self, union_eq_self_of_subset_left (hBS n)]
  let Q := Measure.ofMeasurable (fun A _ => q A) q_empty q_iUnion
  have hQ (A : Set X) (hA : MeasurableSet A) : Q A = q A :=
    Measure.ofMeasurable_apply A hA
  exact ⟨Q, ⟨(hQ _ MeasurableSet.univ).trans q_univ⟩,
    fun A hA => (hQ A hA).symm ▸ hq A,
    fun A hA => (hQ A hA).symm ▸ q_le A hA⟩

/-- A setwise cluster point of asymptotically invariant probability measures is
a probability measure preserved by the given transformation. -/
theorem exists_measurePreserving_ultrafilter_limit {X : Type*} [MeasurableSpace X]
    (base : Measure X) [IsFiniteMeasure base] (f : X → X) (hf : Measurable f)
    (P : ℕ → Measure X) (hP : ∀ n, IsProbabilityMeasure (P n))
    (ω : ℝ≥0∞ → ℝ≥0∞) (hω : Tendsto ω (𝓝 0) (𝓝 0))
    (hdom : ∀ n A, MeasurableSet A → P n A ≤ ω (base A))
    (hinv : ∀ A, MeasurableSet A →
      Tendsto (fun n => (P n).real (f ⁻¹' A) - (P n).real A) atTop (𝓝 0)) :
    ∃ (Q : Measure X) (F : Ultrafilter ℕ), ↑F ≤ (atTop : Filter ℕ) ∧ IsProbabilityMeasure Q ∧
      MeasurePreserving f Q Q ∧
      (∀ A, MeasurableSet A → Tendsto (fun n => P n A) (↑F : Filter ℕ) (𝓝 (Q A))) ∧
      (∀ A, MeasurableSet A → Q A ≤ ω (base A)) := by
  let F := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨Q, hQ, hlim, hbound⟩ :=
    exists_probabilityMeasure_ultrafilter_limit base P hP F ω hω hdom
  let := hQ
  have hF : ↑F ≤ (atTop : Filter ℕ) := Ultrafilter.of_le _
  refine ⟨Q, F, hF, hQ, ⟨hf, Measure.ext fun A hA => ?_⟩, hlim, hbound⟩
  rw [Measure.map_apply hf hA, ← measureReal_eq_measureReal_iff]
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique
    (((ENNReal.tendsto_toReal (measure_ne_top Q _)).comp (hlim _ (hf hA))).sub
      ((ENNReal.tendsto_toReal (measure_ne_top Q _)).comp (hlim _ hA))) ?_
  exact (hinv A hA).mono_left hF

/-- The average of the pushforwards at times `0,…,n`. -/
noncomputable def cesaroOrbitMeasure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → X) (n : ℕ) : Measure X :=
  ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range (n + 1), μ.map (f^[k])

theorem cesaroOrbitMeasure_apply {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → X} (hf : Measurable f) (n : ℕ)
    {A : Set X} (hA : MeasurableSet A) :
    cesaroOrbitMeasure μ f n A =
      ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (n + 1), μ ((f^[k]) ⁻¹' A) := by
  rw [cesaroOrbitMeasure, smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply]
  exact congrArg (_ * ·) (Finset.sum_congr rfl (fun k _ => Measure.map_apply (hf.iterate k) hA))

theorem isProbabilityMeasure_cesaroOrbitMeasure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → X} (hf : Measurable f) (n : ℕ) :
    IsProbabilityMeasure (cesaroOrbitMeasure μ f n) := by
  constructor
  rw [cesaroOrbitMeasure_apply μ hf n MeasurableSet.univ]
  simp only [preimage_univ, measure_univ, Finset.sum_const, nsmul_eq_mul, Finset.card_range,
    mul_one]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

theorem cesaroOrbitMeasure_real_apply {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → X} (hf : Measurable f) (n : ℕ)
    {A : Set X} (hA : MeasurableSet A) :
    (cesaroOrbitMeasure μ f n).real A =
      (∑ k ∈ Finset.range (n + 1), μ.real ((f^[k]) ⁻¹' A)) / ((n + 1 : ℕ) : ℝ) := by
  rw [measureReal_def, cesaroOrbitMeasure_apply μ hf n hA, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),
    ENNReal.toReal_natCast, div_eq_mul_inv, mul_comm]
  rfl

theorem tendsto_cesaroOrbitMeasure_invariance {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → X} (hf : Measurable f)
    {A : Set X} (hA : MeasurableSet A) :
    Tendsto (fun n => (cesaroOrbitMeasure μ f n).real (f ⁻¹' A) -
      (cesaroOrbitMeasure μ f n).real A) atTop (𝓝 0) := by
  let u (k : ℕ) := μ.real ((f^[k]) ⁻¹' A)
  have hbdd (n : ℕ) : -1 ≤ u (n + 1) - u 0 ∧ u (n + 1) - u 0 ≤ 1 := by
    constructor
    · linarith [show u 0 ≤ 1 from measureReal_le_one,
        show 0 ≤ u (n + 1) from ENNReal.toReal_nonneg]
    · exact (sub_le_self _ ENNReal.toReal_nonneg).trans measureReal_le_one
  have hcast : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  refine (tendsto_bdd_div_atTop_nhds_zero (.of_forall fun n => (hbdd n).1)
    (.of_forall fun n => (hbdd n).2) hcast).congr fun n => ?_
  rw [cesaroOrbitMeasure_real_apply μ hf n (hf hA), cesaroOrbitMeasure_real_apply μ hf n hA,
    ← sub_div]
  have hu (k : ℕ) : μ.real ((f^[k]) ⁻¹' (f ⁻¹' A)) = u (k + 1) := by
    change μ.real ((f^[k]) ⁻¹' (f ⁻¹' A)) = μ.real ((f^[k + 1]) ⁻¹' A)
    rw [Function.iterate_succ', ← Set.preimage_comp]
  simp_rw [hu]
  change _ = ((∑ k ∈ Finset.range (n + 1), u (k + 1)) -
    ∑ k ∈ Finset.range (n + 1), u k) / _
  congr 1
  have h := Finset.sum_range_succ' u (n + 1)
  rw [Finset.sum_range_succ] at h
  linarith

/-- Uniform upper power comparison of all time shifts suffices for a stationary
probability limit. The limit inherits the same upper power comparison. -/
theorem exists_stationary_of_orbit_power_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → X} (hf : Measurable f)
    {C : ℝ≥0∞} (hC : C ≠ ∞) {a : ℝ} (ha : 0 < a)
    (hpow : ∀ k (A : Set X), MeasurableSet A → μ ((f^[k]) ⁻¹' A) ≤ C * (μ A) ^ a) :
    ∃ (ν : Measure X) (F : Ultrafilter ℕ), ↑F ≤ (atTop : Filter ℕ) ∧
      IsProbabilityMeasure ν ∧ MeasurePreserving f ν ν ∧
      (∀ A, MeasurableSet A → Tendsto (fun n => cesaroOrbitMeasure μ f n A)
        (↑F : Filter ℕ) (𝓝 (ν A))) ∧
      (∀ A, MeasurableSet A → ν A ≤ C * (μ A) ^ a) := by
  refine exists_measurePreserving_ultrafilter_limit μ f hf (cesaroOrbitMeasure μ f)
    (isProbabilityMeasure_cesaroOrbitMeasure μ hf) (fun x => C * x ^ a)
    (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hC ha) ?_
    (fun _ => tendsto_cesaroOrbitMeasure_invariance μ hf)
  intro n A hA
  rw [cesaroOrbitMeasure_apply μ hf n hA]
  calc
    _ ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ *
        ∑ _ ∈ Finset.range (n + 1), C * (μ A) ^ a :=
      by
        gcongr with k hk
        exact hpow k A hA
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, ← mul_assoc,
        ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

section Addresses

variable {ι : Type*} [MeasurableSpace ι]

/-- Bounds for the future, multiplied by the mass of the finite history. This
form also applies to histories of zero mass and is linear in the law. -/
def AddressJointBounds (μ : Measure (ℕ → ι)) (lo hi : Set (ℕ → ι) → ℝ≥0∞) : Prop :=
  ∀ (n : ℕ) (w : Fin n → ι) (A : Set (ℕ → ι)), MeasurableSet A →
    lo A * μ (addressCylinder w) ≤ μ (addressShift n ⁻¹' A ∩ addressCylinder w) ∧
    μ (addressShift n ⁻¹' A ∩ addressCylinder w) ≤ hi A * μ (addressCylinder w)

theorem addressPowerComparison_iff_jointBounds (μ ν : Measure (ℕ → ι))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {C a : ℝ} (hC : 0 < C) (ha : 0 < a) :
    AddressPowerComparison μ ν C a ↔ AddressJointBounds μ
      (fun A => ENNReal.ofReal ((ν.real A / C) ^ a⁻¹))
      (fun A => ENNReal.ofReal C * (ν A) ^ a) := by
  let lo (A : Set (ℕ → ι)) := ENNReal.ofReal ((ν.real A / C) ^ a⁻¹)
  let hi (A : Set (ℕ → ι)) := ENNReal.ofReal C * (ν A) ^ a
  have heq (n : ℕ) (w : Fin n → ι) (A : Set (ℕ → ι)) (hA : MeasurableSet A)
      (hw : μ (addressCylinder w) ≠ 0) :
      ((addressFutureLaw μ w).real A ≤ C * (ν.real A) ^ a ∧
        ν.real A ≤ C * ((addressFutureLaw μ w).real A) ^ a) ↔
      (lo A * μ (addressCylinder w) ≤ μ (addressShift n ⁻¹' A ∩ addressCylinder w) ∧
        μ (addressShift n ⁻¹' A ∩ addressCylinder w) ≤ hi A * μ (addressCylinder w)) := by
    let B := addressCylinder w
    let J := addressShift n ⁻¹' A ∩ B
    have hb : 0 < μ.real B := ENNReal.toReal_pos hw (measure_ne_top _ _)
    have hL : lo A ≠ ∞ := ENNReal.ofReal_ne_top
    have hU : hi A ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg ha.le (measure_ne_top _ _))
    have h₁ : (lo A * μ B).toReal = (ν.real A / C) ^ a⁻¹ * μ.real B := by
      rw [ENNReal.toReal_mul]
      change (ENNReal.ofReal ((ν.real A / C) ^ a⁻¹)).toReal * μ.real B = _
      have hnn : 0 ≤ (ν.real A / C) ^ a⁻¹ :=
        Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg hC.le) _
      exact congrArg (fun t => t * μ.real B) (ENNReal.toReal_ofReal hnn)
    have h₂ : (hi A * μ B).toReal = (C * (ν.real A) ^ a) * μ.real B := by
      simp only [ENNReal.toReal_mul, hi, ENNReal.toReal_ofReal hC.le,
        ← ENNReal.toReal_rpow, measureReal_def]
    have hbase0 : 0 ≤ ν.real A := ENNReal.toReal_nonneg
    have hcond0 : 0 ≤ μ.real J / μ.real B := div_nonneg ENNReal.toReal_nonneg hb.le
    have hlow : ν.real A ≤ C * (μ.real J / μ.real B) ^ a ↔ lo A * μ B ≤ μ J := by
      rw [mul_comm C, ← div_le_iff₀ hC,
        ← Real.rpow_inv_le_iff_of_pos (div_nonneg hbase0 hC.le) hcond0 ha, le_div_iff₀ hb, ← h₁]
      exact ENNReal.toReal_le_toReal (ENNReal.mul_ne_top hL (measure_ne_top _ _))
        (measure_ne_top _ _)
    have hupp : μ.real J / μ.real B ≤ C * (ν.real A) ^ a ↔ μ J ≤ hi A * μ B := by
      rw [div_le_iff₀ hb, ← h₂]
      exact ENNReal.toReal_le_toReal (measure_ne_top _ _)
        (ENNReal.mul_ne_top hU (measure_ne_top _ _))
    rw [addressFutureLaw_real_apply μ w hA]
    exact ⟨fun h => ⟨hlow.mp h.2, hupp.mp h.1⟩, fun h => ⟨hupp.mpr h.2, hlow.mpr h.1⟩⟩
  constructor
  · intro h n w A hA
    by_cases hw : μ (addressCylinder w) = 0
    · have hj : μ (addressShift n ⁻¹' A ∩ addressCylinder w) = 0 :=
        measure_mono_null inter_subset_right hw
      simp [hw, hj]
    · exact (heq n w A hA hw).mp (h n w hw A hA)
  · exact fun h n w hw A hA => (heq n w A hA hw).mpr (h n w A hA)

variable [Countable ι] [MeasurableSingletonClass ι]

private theorem measure_inter_prefix_preimage (μ : Measure (ℕ → ι))
    {n : ℕ} (W : Set (Fin n → ι)) (A : Set (ℕ → ι)) (hA : MeasurableSet A) :
    μ (A ∩ addressPrefix n ⁻¹' W) = ∑' w : W, μ (A ∩ addressCylinder w.val) := by
  have hset : A ∩ addressPrefix n ⁻¹' W = ⋃ w : W, A ∩ addressCylinder w.val := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨⟨addressPrefix n x, hx.2⟩, hx.1, rfl⟩
    · intro hx
      obtain ⟨w, hw⟩ := mem_iUnion.mp hx
      have he : addressPrefix n x = w.val := hw.2
      exact ⟨hw.1, by rw [mem_preimage, he]; exact w.property⟩
  rw [hset, measure_iUnion]
  · intro u v huv
    exact Set.disjoint_left.mpr fun x hx hy => huv (Subtype.ext
      ((show addressPrefix n x = u.val from hx.2).symm.trans hy.2))
  · intro w
    exact hA.inter ((addressFiltration (ι := ι)).le n _ (measurableSet_addressCylinder w.val))

/-- Shifting a law keeps any uniform conditional bounds. The proof partitions
a shifted history into all cylinder atoms of the combined history length. -/
theorem AddressJointBounds.map_addressShift {μ : Measure (ℕ → ι)}
    {lo hi : Set (ℕ → ι) → ℝ≥0∞} (h : AddressJointBounds μ lo hi) (k : ℕ) :
    AddressJointBounds (μ.map (addressShift k)) lo hi := by
  intro n w A hA
  have hm := measurable_addressShift (ι := ι) k
  have hB := (addressFiltration (ι := ι)).le n _ (measurableSet_addressCylinder w)
  have hJ := (measurable_addressShift n hA).inter hB
  let tail (z : Fin (k + n) → ι) (j : Fin n) := z ⟨k + j, Nat.add_lt_add_left j.isLt k⟩
  let W : Set (Fin (k + n) → ι) := {z | tail z = w}
  have he : addressShift k ⁻¹' addressCylinder w = addressPrefix (k + n) ⁻¹' W := rfl
  have hp : addressShift k ⁻¹' (addressShift n ⁻¹' A) = addressShift (k + n) ⁻¹' A := by
    rw [← preimage_comp]
    congr 1
    funext x j
    simp [addressShift, Function.comp_apply, Nat.add_assoc]
  rw [Measure.map_apply hm hB, Measure.map_apply hm hJ, preimage_inter, hp, he]
  rw [measure_inter_prefix_preimage μ W _ (measurable_addressShift (k + n) hA)]
  have hmass := measure_inter_prefix_preimage μ W univ MeasurableSet.univ
  simp only [univ_inter] at hmass
  rw [hmass, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  exact ⟨tsum_le_tsum fun z => (h (k + n) z.val A hA).1,
    tsum_le_tsum fun z => (h (k + n) z.val A hA).2⟩

/-- Cesàro mixtures keep the conditional bounds, without any lower bound on
the mass of the conditioning cylinders. -/
theorem AddressJointBounds.cesaro_addressShift {μ : Measure (ℕ → ι)}
    {lo hi : Set (ℕ → ι) → ℝ≥0∞} (h : AddressJointBounds μ lo hi) (k : ℕ) :
    AddressJointBounds (cesaroOrbitMeasure μ (addressShift 1) k) lo hi := by
  intro n w A hA
  have hm := measurable_addressShift (ι := ι) 1
  have hB := (addressFiltration (ι := ι)).le n _ (measurableSet_addressCylinder w)
  have hJ := (measurable_addressShift n hA).inter hB
  rw [cesaroOrbitMeasure_apply μ hm k hB, cesaroOrbitMeasure_apply μ hm k hJ]
  simp_rw [← addressShift_eq_iterate]
  have hj (i : ℕ) := h.map_addressShift i n w A hA
  simp_rw [Measure.map_apply (measurable_addressShift _) hB,
    Measure.map_apply (measurable_addressShift _) hJ] at hj
  constructor
  · rw [mul_left_comm, Finset.mul_sum]
    gcongr with i hi
    exact (hj i).1
  · rw [mul_left_comm (hi A)]
    gcongr
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => (hj i).2)

omit [Countable ι] in
/-- Joint bounds with finite coefficients pass to a setwise probability limit. -/
theorem AddressJointBounds.of_tendsto {F : Filter ℕ} [F.NeBot] {Q : Measure (ℕ → ι)}
    (P : ℕ → Measure (ℕ → ι)) {lo hi : Set (ℕ → ι) → ℝ≥0∞}
    (hlo : ∀ A, lo A ≠ ∞) (hhi : ∀ A, hi A ≠ ∞)
    (hP : ∀ i, AddressJointBounds (P i) lo hi)
    (hlim : ∀ A, MeasurableSet A → Tendsto (fun n => P n A) F (𝓝 (Q A))) :
    AddressJointBounds Q lo hi := by
  intro n w A hA
  have hB := (addressFiltration (ι := ι)).le n _ (measurableSet_addressCylinder w)
  have hJ := (measurable_addressShift n hA).inter hB
  exact ⟨le_of_tendsto_of_tendsto' (ENNReal.Tendsto.const_mul (hlim _ hB) (.inr (hlo A)))
      (hlim _ hJ) (fun i => (hP i n w A hA).1),
    le_of_tendsto_of_tendsto' (hlim _ hJ)
      (ENNReal.Tendsto.const_mul (hlim _ hB) (.inr (hhi A))) (fun i => (hP i n w A hA).2)⟩

/-- The root law's uniform two-sided comparison to itself at every conditional
future produces an equivalent stationary ergodic law with the same comparisons. -/
theorem exists_ergodic_addressLaw_of_powerComparison (μ : Measure (ℕ → ι))
    [IsProbabilityMeasure μ] {C a : ℝ} (hC : 0 < C) (ha : 0 < a)
    (hpow : AddressPowerComparison μ μ C a) :
    ∃ ν : Measure (ℕ → ι), IsProbabilityMeasure ν ∧ Ergodic (addressShift 1) ν ∧
      AddressPowerComparison ν μ C a ∧ ν ≪ μ ∧ μ ≪ ν := by
  let lo (A : Set (ℕ → ι)) := ENNReal.ofReal ((μ.real A / C) ^ a⁻¹)
  let hi (A : Set (ℕ → ι)) := ENNReal.ofReal C * (μ A) ^ a
  have hjoint : AddressJointBounds μ lo hi :=
    (addressPowerComparison_iff_jointBounds μ μ hC ha).mp hpow
  have horbit (k : ℕ) (A : Set (ℕ → ι)) (hA : MeasurableSet A) :
      μ (((addressShift 1)^[k]) ⁻¹' A) ≤ ENNReal.ofReal C * (μ A) ^ a := by
    let w : Fin 0 → ι := Fin.elim0
    have hw : addressCylinder w = univ := by
      ext x
      simp only [addressCylinder, mem_preimage, mem_singleton_iff, mem_univ, iff_true]
      funext j
      exact Fin.elim0 j
    have hh := (hjoint.map_addressShift k 0 w A hA).2
    rw [hw, addressShift_eq_iterate 0] at hh
    simp only [Function.iterate_zero, preimage_id, inter_univ] at hh
    rw [Measure.map_apply (measurable_addressShift k) hA,
      Measure.map_apply (measurable_addressShift k) MeasurableSet.univ, preimage_univ,
      measure_univ, mul_one, addressShift_eq_iterate k] at hh
    exact hh
  obtain ⟨ν, F, _, hν, hstat, hlim, _⟩ := exists_stationary_of_orbit_power_bound μ
    (measurable_addressShift 1) ENNReal.ofReal_ne_top ha horbit
  let := hν
  have hνJoint : AddressJointBounds ν lo hi := AddressJointBounds.of_tendsto
    (cesaroOrbitMeasure μ (addressShift 1)) (fun _ => ENNReal.ofReal_ne_top)
    (fun _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg ha.le (measure_ne_top _ _)))
    hjoint.cesaro_addressShift hlim
  have hνPow := (addressPowerComparison_iff_jointBounds ν μ hC ha).mpr hνJoint
  exact ⟨ν, hν, ergodic_addressShift_of_powerComparison ν μ hstat hC ha hνPow, hνPow,
    absolutelyContinuous_of_addressPowerComparison ν μ ha hνPow⟩

end Addresses
