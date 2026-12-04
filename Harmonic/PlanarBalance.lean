module

public import Harmonic.PlanarLayers
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Mass balance for finite modifications of planar entrance

The same time-zero measure remains outside the footprint of either domain.
All gains and losses are finite, and the equality of full fluxes uses only
addition of measures.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

@[expose] public section

namespace Harmonic

noncomputable section

/-- Planar entrance started only on a measurable footprint. -/
def restrictedEntranceMeasure {n : ℕ} {D : Set (Ambient (n + 1))} (hD : IsOpen D)
    (Q : Set (Ambient n)) : Measure (Ambient (n + 1)) :=
  (volume.restrict Q).bind (entranceKernel hD)

theorem restrictedEntranceMeasure_apply {n : ℕ} {D : Set (Ambient (n + 1))}
    (hD : IsOpen D) (Q : Set (Ambient n)) {S : Set (Ambient (n + 1))} (hS : MeasurableSet S) :
    restrictedEntranceMeasure hD Q S = ∫⁻ x in Q, harmonicMeasure D (planeEmbed x) S :=
  Measure.bind_apply hS (entranceKernel hD).aemeasurable

/-- Entrance points outside the footprint exit at time zero, giving the
explicit common summand that cancels from a comparison of stages. -/
theorem planarEntranceMeasure_eq_restricted_add_unmoved {n : ℕ}
    {D : Set (Ambient (n + 1))} (hD : IsOpen D)
    {Q : Set (Ambient n)} (hQ : MeasurableSet Q) (hOut : ∀ x ∉ Q, planeEmbed x ∉ D) :
    planarEntranceMeasure hD = restrictedEntranceMeasure hD Q +
      (volume.restrict Qᶜ).map planeEmbed := by
  ext S hS
  rw [add_apply, Measure.map_apply (continuous_planeEmbed n).measurable hS,
    planarEntranceMeasure_apply hD hS, restrictedEntranceMeasure_apply hD Q hS]
  have hOutside :
      (∫⁻ x in Qᶜ, harmonicMeasure D (planeEmbed x) S) =
        volume.restrict Qᶜ (planeEmbed ⁻¹' S) := by
    rw [← lintegral_indicator_one ((continuous_planeEmbed n).measurable hS)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hQ.compl] with x hx
    rw [harmonicMeasure_of_notMem hD (hOut x hx), Measure.dirac_apply' _ hS]
    rfl
  rw [← hOutside, ← lintegral_add_measure, Measure.restrict_add_restrict_compl hQ]

/-- The mass of the footprint is exactly the total mass of the restricted
entrance measure for every domain with a lower height bound. -/
theorem restrictedEntranceMeasure_univ {n : ℕ} {D : Set (Ambient (n + 1))}
    (hD : IsOpen D) {a : ℝ} (hLower : ∀ z ∈ D, a ≤ z.ofLp (Fin.last n))
    (Q : Set (Ambient n)) :
    restrictedEntranceMeasure hD Q univ = volume Q := by
  have hMass (x : Ambient n) : harmonicMeasure D (planeEmbed x) univ = 1 := by
    have : IsProbabilityMeasure (harmonicMeasure D (planeEmbed x)) :=
      exitKernel_isMarkov hD hLower |>.isProbabilityMeasure (planeEmbed x)
    exact measure_univ
  rw [restrictedEntranceMeasure_apply hD Q MeasurableSet.univ]
  simp only [hMass, lintegral_const, Measure.restrict_apply_univ, one_mul]

theorem restrictedEntranceMeasure_isFinite {n : ℕ} {D : Set (Ambient (n + 1))}
    (hD : IsOpen D) {a : ℝ} (hLower : ∀ z ∈ D, a ≤ z.ofLp (Fin.last n))
    {Q : Set (Ambient n)} (hFin : volume Q < ∞) :
    IsFiniteMeasure (restrictedEntranceMeasure hD Q) :=
  ⟨(restrictedEntranceMeasure_univ hD hLower Q).trans_lt hFin⟩

/-- Nested continuation increases mass on any Borel target outside the
larger open domain, for the same restricted planar entrance experiment. -/
theorem restrictedEntranceMeasure_le_of_target_subset_compl {n : ℕ}
    {D U : Set (Ambient (n + 1))} (hD : IsOpen D) (hU : IsOpen U) (hSub : D ⊆ U)
    {a : ℝ} (hLower : ∀ z ∈ U, a ≤ z.ofLp (Fin.last n))
    (Q : Set (Ambient n)) {S : Set (Ambient (n + 1))}
    (hS : MeasurableSet S) (hOut : S ⊆ Uᶜ) :
    restrictedEntranceMeasure hD Q S ≤ restrictedEntranceMeasure hU Q S := by
  rw [restrictedEntranceMeasure_apply hD Q hS, restrictedEntranceMeasure_apply hU Q hS]
  exact lintegral_mono fun x ↦ harmonicMeasure_le_of_target_subset_compl (planeEmbed x) hD hU hSub
    (fun z ↦ euclideanWiener_ae_finiteExit_of_lower_coordinate_bound z (Fin.last n) hLower) hS hOut

theorem restrictedEntranceMeasure_restrict_le_of_subset_compl {n : ℕ}
    {D U : Set (Ambient (n + 1))} (hD : IsOpen D) (hU : IsOpen U) (hSub : D ⊆ U)
    {a : ℝ} (hLower : ∀ z ∈ U, a ≤ z.ofLp (Fin.last n))
    (Q : Set (Ambient n)) {C : Set (Ambient (n + 1))}
    (hC : MeasurableSet C) (hOut : C ⊆ Uᶜ) :
    (restrictedEntranceMeasure hD Q).restrict C ≤ (restrictedEntranceMeasure hU Q).restrict C := by
  refine Measure.le_iff.mpr fun S hS ↦ ?_
  rw [Measure.restrict_apply hS, Measure.restrict_apply hS]
  exact restrictedEntranceMeasure_le_of_target_subset_compl hD hU hSub hLower Q
    (hS.inter hC) (inter_subset_right.trans hOut)

/-- Continuing the old exits that lie inside the enlarged domain produces
the new restricted entrance law. Exterior exits keep their original locations. -/
theorem restrictedEntranceMeasure_eq_nested_continuation {n : ℕ}
    {D U : Set (Ambient (n + 1))} (hD : IsOpen D) (hU : IsOpen U) (hSub : D ⊆ U)
    {a : ℝ} (hLower : ∀ z ∈ U, a ≤ z.ofLp (Fin.last n)) (Q : Set (Ambient n)) :
    restrictedEntranceMeasure hU Q =
      ((restrictedEntranceMeasure hD Q).restrict U).bind (exitKernel hU) +
        (restrictedEntranceMeasure hD Q).restrict Uᶜ := by
  let μ := restrictedEntranceMeasure hD Q
  have hBind : restrictedEntranceMeasure hU Q = exitKernel hU ∘ₘ μ := by
    ext S hS
    change (volume.restrict Q).bind (entranceKernel hU) S =
      ((volume.restrict Q).bind (entranceKernel hD)).bind (exitKernel hU) S
    rw [Measure.bind_apply hS (entranceKernel hU).aemeasurable,
      Measure.bind_apply hS (exitKernel hU).aemeasurable,
      Measure.lintegral_bind (entranceKernel hD).aemeasurable
        ((exitKernel hU).measurable_coe hS).aemeasurable]
    exact lintegral_congr fun x ↦ harmonicMeasure_nested_apply_of_ae_finite (planeEmbed x)
      hD hU hSub (fun z ↦ euclideanWiener_ae_finiteExit_of_lower_coordinate_bound z (Fin.last n)
        hLower) hS
  have hFix : exitKernel hU ∘ₘ μ.restrict Uᶜ = μ.restrict Uᶜ := by
    calc
      _ = Kernel.id ∘ₘ μ.restrict Uᶜ := by
        apply Measure.comp_congr
        filter_upwards [ae_restrict_mem hU.measurableSet.compl (μ := μ)] with x hx
        exact (harmonicMeasure_of_notMem hU hx).trans (Kernel.id_apply x).symm
      _ = _ := Measure.id_comp
  calc
    _ = exitKernel hU ∘ₘ μ := hBind
    _ = exitKernel hU ∘ₘ (μ.restrict U + μ.restrict Uᶜ) := by
      rw [Measure.restrict_add_restrict_compl hU.measurableSet]
    _ = _ := by rw [Measure.comp_add, hFix]

private theorem planeEmbed_mem_closure_of_outward {n : ℕ} {D : Set (Ambient (n + 1))}
    (hSub : upperHalfSpace n ⊆ D) (x : Ambient n) : planeEmbed x ∈ closure D := by
  have hCont : Continuous (fun v : ℝ ↦ horizontalLayer v x) :=
    continuous_horizontalLayer.comp (continuous_id.prodMk continuous_const)
  have hZero : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by simp [closure_Ioi]
  have hIncl : (fun v : ℝ ↦ horizontalLayer v x) '' Ioi 0 ⊆ D := by
    rintro _ ⟨v, hv, rfl⟩
    apply hSub
    change 0 < (horizontalLayer v x).ofLp (Fin.last n)
    simpa only [horizontalLayer_height] using (mem_Ioi.mp hv)
  exact closure_mono hIncl
    (image_closure_subset_closure_image hCont ⟨0, hZero, horizontalLayer_zero x⟩)

private theorem planeEmbed_mem_frontier_of_outward {n : ℕ} {D : Set (Ambient (n + 1))}
    (hD : IsOpen D) (hSub : upperHalfSpace n ⊆ D) {x : Ambient n} (hx : planeEmbed x ∉ D) :
    planeEmbed x ∈ frontier D := by
  rw [frontier, hD.interior_eq]
  exact ⟨planeEmbed_mem_closure_of_outward hSub x, hx⟩

/-- Planar entrance of an outward domain leaves on its frontier, including
the time-zero paths with poles already on that frontier. -/
theorem restrictedEntranceMeasure_frontier_compl {n : ℕ} {D : Set (Ambient (n + 1))}
    (hD : IsOpen D) (hSub : upperHalfSpace n ⊆ D) (Q : Set (Ambient n)) :
    restrictedEntranceMeasure hD Q (frontier D)ᶜ = 0 := by
  rw [restrictedEntranceMeasure_apply hD Q isClosed_frontier.measurableSet.compl]
  apply (lintegral_eq_zero_iff ((measurable_harmonicMeasure_apply hD
    isClosed_frontier.measurableSet.compl).comp (continuous_planeEmbed n).measurable)).mpr
  exact ae_of_all _ fun x ↦ by
    change harmonicMeasure D (planeEmbed x) (frontier D)ᶜ = 0
    by_cases hx : planeEmbed x ∈ D
    · exact harmonicMeasure_frontier_compl hD hx
    · rw [harmonicMeasure_of_notMem hD hx, Measure.dirac_apply' _ isClosed_frontier.measurableSet.compl,
        indicator_of_notMem (notMem_compl_iff.mpr (planeEmbed_mem_frontier_of_outward hD hSub hx))]

private theorem measure_eq_restrict_inter_add_restrict_diff {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {A B : Set α} (hNull : μ Aᶜ = 0)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ = μ.restrict (A ∩ B) + μ.restrict (A \ B) := by
  have hCover : (A ∩ B) ∪ (A \ B) = A := by
    ext x
    simp
  have hDisjoint : Disjoint (A ∩ B) (A \ B) :=
    disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  calc
    μ = μ.restrict A := (Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hNull)).symm
    _ = μ.restrict ((A ∩ B) ∪ (A \ B)) := by rw [hCover]
    _ = _ := Measure.restrict_union hDisjoint (hA.diff hB)

private theorem unmoved_restrict_eq_zero {n : ℕ}
    {Q : Set (Ambient n)} {A : Set (Ambient (n + 1))} (hA : MeasurableSet A)
    (hOutside : ∀ x ∉ Q, planeEmbed x ∉ A) :
    ((volume.restrict Qᶜ).map planeEmbed).restrict A = 0 := by
  apply Measure.restrict_eq_zero.mpr
  rw [Measure.map_apply (continuous_planeEmbed n).measurable hA,
    Measure.restrict_apply ((continuous_planeEmbed n).measurable hA)]
  have hEmpty : planeEmbed ⁻¹' A ∩ Qᶜ = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx ↦ hOutside x hx.2 hx.1
  rw [hEmpty, measure_empty]

/-- For a nested pair, the common boundary gains a nonnegative finite measure.
The full flux comparison is an additive equality. The removed patch mass
minus the replacement patch mass equals the total shared gain. -/
theorem planarEntranceMeasure_nested_balance {n : ℕ}
    {D U : Set (Ambient (n + 1))} (hD : IsOpen D) (hU : IsOpen U)
    (hOutward : upperHalfSpace n ⊆ D) (hSub : D ⊆ U)
    {a : ℝ} (hLower : ∀ z ∈ U, a ≤ z.ofLp (Fin.last n))
    {Q : Set (Ambient n)} (hQ : MeasurableSet Q) (hFin : volume Q < ∞)
    (hOut : ∀ x ∉ Q, planeEmbed x ∉ U) :
    ∃ gain : Measure (Ambient (n + 1)), IsFiniteMeasure gain ∧
      gain = (((restrictedEntranceMeasure hD Q).restrict U).bind (exitKernel hU)).restrict
        (frontier D ∩ frontier U) ∧
      gain (frontier D ∩ frontier U)ᶜ = 0 ∧
      (restrictedEntranceMeasure hD Q).restrict (frontier D ∩ frontier U) + gain =
        (restrictedEntranceMeasure hU Q).restrict (frontier D ∩ frontier U) ∧
      planarEntranceMeasure hD + (planarEntranceMeasure hU).restrict (frontier U \ frontier D) + gain =
        planarEntranceMeasure hU + (planarEntranceMeasure hD).restrict (frontier D \ frontier U) ∧
      (planarEntranceMeasure hD).real (frontier D \ frontier U) -
        (planarEntranceMeasure hU).real (frontier U \ frontier D) = gain.real univ := by
  let C := frontier D ∩ frontier U
  let O := frontier D \ frontier U
  let N := frontier U \ frontier D
  let μ := restrictedEntranceMeasure hD Q
  let ν := restrictedEntranceMeasure hU Q
  let B := (volume.restrict Qᶜ).map (@planeEmbed n)
  have hLowerD : ∀ z ∈ D, a ≤ z.ofLp (Fin.last n) := fun z hz ↦ hLower z (hSub hz)
  have hμ : IsFiniteMeasure μ := restrictedEntranceMeasure_isFinite hD hLowerD hFin
  have hν : IsFiniteMeasure ν := restrictedEntranceMeasure_isFinite hU hLower hFin
  have hMeasD : MeasurableSet (frontier D) := isClosed_frontier.measurableSet
  have hMeasU : MeasurableSet (frontier U) := isClosed_frontier.measurableSet
  have hSharedOut : C ⊆ Uᶜ := by
    intro z hz
    have hFront : z ∈ frontier U := hz.2
    rw [frontier, hU.interior_eq] at hFront
    exact hFront.2
  have hBelow : μ.restrict C ≤ ν.restrict C :=
    restrictedEntranceMeasure_restrict_le_of_subset_compl hD hU hSub hLower Q
      (hMeasD.inter hMeasU) hSharedOut
  let gain := ν.restrict C - μ.restrict C
  have hGain : IsFiniteMeasure gain := isFiniteMeasure_of_le (ν.restrict C) Measure.sub_le
  have hContinued : ν = (μ.restrict U).bind (exitKernel hU) + μ.restrict Uᶜ :=
    restrictedEntranceMeasure_eq_nested_continuation hD hU hSub hLower Q
  have hGainEq : gain = ((μ.restrict U).bind (exitKernel hU)).restrict C := by
    dsimp only [gain]
    nth_rw 1 [hContinued]
    rw [Measure.restrict_add, Measure.restrict_restrict (hMeasD.inter hMeasU),
      inter_eq_left.mpr hSharedOut, Measure.add_sub_cancel]
  have hGainSupport : gain Cᶜ = 0 := by
    have hLe : gain ≤ ν.restrict C := Measure.sub_le
    have hZero : ν.restrict C Cᶜ = 0 := by
      rw [Measure.restrict_apply (hMeasD.inter hMeasU).compl, compl_inter_self, measure_empty]
    exact le_antisymm ((hLe Cᶜ).trans_eq hZero) bot_le
  have hShared : μ.restrict C + gain = ν.restrict C :=
    (add_comm _ _).trans (Measure.sub_add_cancel_of_le hBelow)
  have hOldSplit : μ = μ.restrict C + μ.restrict O :=
    measure_eq_restrict_inter_add_restrict_diff (restrictedEntranceMeasure_frontier_compl hD hOutward Q)
      hMeasD hMeasU
  have hNewSplit : ν = ν.restrict C + ν.restrict N := by
    simpa only [inter_comm (frontier U) (frontier D)] using
      measure_eq_restrict_inter_add_restrict_diff
        (restrictedEntranceMeasure_frontier_compl hU (hOutward.trans hSub) Q) hMeasU hMeasD
  have hLocalEq : μ + ν.restrict N + gain = ν + μ.restrict O := by
    calc
      _ = (μ.restrict C + μ.restrict O) + ν.restrict N + gain := by rw [← hOldSplit]
      _ = (μ.restrict C + gain + ν.restrict N) + μ.restrict O := by ac_rfl
      _ = _ := by rw [hShared, ← hNewSplit]
  have hOutD : ∀ x ∉ Q, planeEmbed x ∉ D := fun x hx hz ↦ hOut x hx (hSub hz)
  have hOldFull : planarEntranceMeasure hD = μ + B :=
    planarEntranceMeasure_eq_restricted_add_unmoved hD hQ hOutD
  have hNewFull : planarEntranceMeasure hU = ν + B :=
    planarEntranceMeasure_eq_restricted_add_unmoved hU hQ hOut
  have hOldPatch : (planarEntranceMeasure hD).restrict O = μ.restrict O := by
    rw [hOldFull, Measure.restrict_add, unmoved_restrict_eq_zero (hMeasD.diff hMeasU)
      (fun x hx hO ↦ hO.2 (planeEmbed_mem_frontier_of_outward hU (hOutward.trans hSub) (hOut x hx))),
      add_zero]
  have hNewPatch : (planarEntranceMeasure hU).restrict N = ν.restrict N := by
    rw [hNewFull, Measure.restrict_add, unmoved_restrict_eq_zero (hMeasU.diff hMeasD)
      (fun x hx hN ↦ hN.2 (planeEmbed_mem_frontier_of_outward hD hOutward (hOutD x hx))), add_zero]
  refine ⟨gain, hGain, hGainEq, hGainSupport, hShared, ?_, ?_⟩
  · change planarEntranceMeasure hD + (planarEntranceMeasure hU).restrict N + gain =
      planarEntranceMeasure hU + (planarEntranceMeasure hD).restrict O
    rw [hOldPatch, hNewPatch, hOldFull, hNewFull]
    calc
      _ = μ + ν.restrict N + gain + B := by ac_rfl
      _ = _ := by rw [hLocalEq]; ac_rfl
  · change (planarEntranceMeasure hD).real O - (planarEntranceMeasure hU).real N = gain.real univ
    have hOldMass : (planarEntranceMeasure hD).real O = (μ.restrict O).real univ := by
      rw [← measureReal_restrict_apply_univ (μ := planarEntranceMeasure hD) O, hOldPatch]
    have hNewMass : (planarEntranceMeasure hU).real N = (ν.restrict N).real univ := by
      rw [← measureReal_restrict_apply_univ (μ := planarEntranceMeasure hU) N, hNewPatch]
    rw [hOldMass, hNewMass]
    have hTotal : μ.real univ = ν.real univ := by
      simp only [μ, ν, measureReal_def, restrictedEntranceMeasure_univ hD hLowerD,
        restrictedEntranceMeasure_univ hU hLower]
    have hLocalReal := congrArg (fun m : Measure (Ambient (n + 1)) ↦ m.real univ) hLocalEq
    change (μ + ν.restrict N + gain).real univ = (ν + μ.restrict O).real univ at hLocalReal
    rw [measureReal_add_apply, measureReal_add_apply, measureReal_add_apply] at hLocalReal
    linarith

/-- The entropy integrand for a flux density, including value zero at zero. -/
def fluxEntropy (q : ℝ) : ℝ := q * Real.log q

theorem fluxEntropy_rescale {scale : ℝ} (hScale : 0 < scale) (q : ℝ) :
    fluxEntropy (scale * q) = scale * fluxEntropy q + (scale * Real.log scale) * q := by
  by_cases hq : q = 0
  · simp [hq, fluxEntropy]
  · unfold fluxEntropy
    rw [Real.log_mul hScale.ne' hq]
    ring

/-- Rescaling a signed difference of entropy densities only requires
integrability of the two differences on the shared part. -/
theorem integral_fluxEntropy_sub_rescale {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {scale : ℝ} (hScale : 0 < scale) {old new : X → ℝ}
    (hMass : Integrable (fun x ↦ new x - old x) μ)
    (hEntropy : Integrable (fun x ↦ fluxEntropy (new x) - fluxEntropy (old x)) μ) :
    (∫ x, fluxEntropy (scale * new x) - fluxEntropy (scale * old x) ∂μ) =
      scale * (∫ x, fluxEntropy (new x) - fluxEntropy (old x) ∂μ) +
        (scale * Real.log scale) * (∫ x, new x - old x ∂μ) := by
  calc
    _ = ∫ x, scale * (fluxEntropy (new x) - fluxEntropy (old x)) +
        (scale * Real.log scale) * (new x - old x) ∂μ := by
      apply integral_congr_ae
      exact ae_of_all _ fun x ↦ by
        simp only [fluxEntropy_rescale hScale]
        ring
    _ = _ := by
      rw [integral_add (hEntropy.const_mul scale) (hMass.const_mul (scale * Real.log scale)),
        integral_const_mul, integral_const_mul]

private theorem integral_fluxEntropy_rescale {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {scale : ℝ} (hScale : 0 < scale) {q : X → ℝ}
    (hMass : Integrable q μ) (hEntropy : Integrable (fun x ↦ fluxEntropy (q x)) μ) :
    (∫ x, fluxEntropy (scale * q x) ∂μ) =
      scale * (∫ x, fluxEntropy (q x) ∂μ) + (scale * Real.log scale) * (∫ x, q x ∂μ) := by
  simpa [fluxEntropy] using integral_fluxEntropy_sub_rescale (old := fun _ ↦ 0)
    (new := q) μ hScale (by simpa using hMass) (by simpa [fluxEntropy] using hEntropy)

/-- The logarithmic rescaling term cancels when the change of mass on the
shared part plus the new patch mass equals the old patch mass. -/
theorem signedFluxEntropy_rescale_cancel
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Y) (ξ : Measure Z) {scale : ℝ} (hScale : 0 < scale)
    {old new : X → ℝ} {removed : Y → ℝ} {replacement : Z → ℝ}
    (hSharedMass : Integrable (fun x ↦ new x - old x) μ)
    (hSharedEntropy : Integrable (fun x ↦ fluxEntropy (new x) - fluxEntropy (old x)) μ)
    (hRemovedMass : Integrable removed ν)
    (hRemovedEntropy : Integrable (fun y ↦ fluxEntropy (removed y)) ν)
    (hReplacementMass : Integrable replacement ξ)
    (hReplacementEntropy : Integrable (fun z ↦ fluxEntropy (replacement z)) ξ)
    (hBalance : (∫ y, removed y ∂ν) - (∫ z, replacement z ∂ξ) =
      ∫ x, new x - old x ∂μ) :
    (∫ x, fluxEntropy (scale * new x) - fluxEntropy (scale * old x) ∂μ) +
        (∫ z, fluxEntropy (scale * replacement z) ∂ξ) -
        (∫ y, fluxEntropy (scale * removed y) ∂ν) =
      scale * ((∫ x, fluxEntropy (new x) - fluxEntropy (old x) ∂μ) +
        (∫ z, fluxEntropy (replacement z) ∂ξ) - (∫ y, fluxEntropy (removed y) ∂ν)) := by
  rw [integral_fluxEntropy_sub_rescale μ hScale hSharedMass hSharedEntropy,
    integral_fluxEntropy_rescale ξ hScale hReplacementMass hReplacementEntropy,
    integral_fluxEntropy_rescale ν hScale hRemovedMass hRemovedEntropy, ← hBalance]
  ring

end

end Harmonic
