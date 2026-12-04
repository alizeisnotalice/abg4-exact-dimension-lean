module

public import Harmonic.NestedExit
public import Harmonic.HalfSpaceExit
public import Harmonic.CorkscrewEscape
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section
namespace ABG4
open Set MeasureTheory Filter Harmonic
open scoped ENNReal Topology

/-- A location-dependent bad future, charged on a selected set of locations. -/
theorem selected_prod_bound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite ν] (eligible : Set X)
    (hE : MeasurableSet eligible) (bad : Set (X × Y)) (hB : MeasurableSet bad)
    (θ : ℝ≥0∞) (bound : ∀ x ∈ eligible, ν (Prod.mk x ⁻¹' bad) ≤ θ) :
    μ.prod ν ((Prod.fst ⁻¹' eligible) ∩ bad) ≤ θ*μ eligible := by
  classical
  rw [Measure.prod_apply ((measurable_fst hE).inter hB)]
  calc
    _ ≤ ∫⁻ x, eligible.indicator (fun _ => θ) x ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ eligible
      · have heq : Prod.mk x ⁻¹' ((Prod.fst ⁻¹' eligible) ∩ bad) = Prod.mk x ⁻¹' bad := by
          ext y
          simp [hx]
        simpa [heq, hx] using bound x hx
      · have heq : Prod.mk x ⁻¹' ((Prod.fst ⁻¹' eligible) ∩ bad) = ∅ := by
          ext y
          simp [hx]
        simp [heq, hx]
    _ = _ := by rw [lintegral_indicator hE, setLIntegral_const]

/-- After the actual first exit from an immediate post-site stage, a bad
continuation costs at most theta times the eligible incoming mass. The
terminal event need not be known at the stopping time. -/
theorem eligible_continuation_bound_of_ae_finite (pole : Ambient 3) (stage : Set (Ambient 3))
    (hOpen : IsOpen stage) (exitFinite : ∀ᵐ γ ∂euclideanWiener 3 pole, exitTime stage γ ≠ ⊤)
    (eligible : Set (Ambient 3)) (hE : MeasurableSet eligible)
    (bad : Set (Ambient 3 × Path (Ambient 3))) (hB : MeasurableSet bad)
    (terminal : Set (Path (Ambient 3))) (θ : ℝ≥0∞)
    (escape : ∀ x ∈ eligible, euclideanWiener 3 0 (Prod.mk x ⁻¹' bad) ≤ θ) :
    euclideanWiener 3 pole (terminal ∩ {γ | exitPoint stage γ ∈ eligible ∧
      (exitPoint stage γ, futurePath (exitTime stage γ).toNNReal γ) ∈ bad})
      ≤ θ * harmonicMeasure stage pole eligible := by
  let observe (γ : Path (Ambient 3)) :=
    (exitPoint stage γ, futurePath (exitTime stage γ).toNNReal γ)
  let A := Prod.fst ⁻¹' eligible ∩ bad
  have hA : MeasurableSet A := (measurable_fst hE).inter hB
  have hObs : Measurable observe := (measurable_exitPoint hOpen).prodMk
    (measurable_futurePath_stopped (ENNReal.measurable_toNNReal.comp (measurable_exitTime hOpen)))
  have joint : (euclideanWiener 3 pole).map observe =
      (harmonicMeasure stage pole).prod (euclideanWiener 3 0) :=
    joint_exit_and_future_of_ae_finite pole hOpen exitFinite
  have H : euclideanWiener 3 pole (observe ⁻¹' A) =
      (harmonicMeasure stage pole).prod (euclideanWiener 3 0) A := by
    rw [← joint, Measure.map_apply hObs hA]
  exact (measure_mono (inter_subset_right (s := terminal) (t := observe ⁻¹' A))).trans
    (H.le.trans (selected_prod_bound _ _ _ hE _ hB θ escape))

theorem eligible_continuation_bound (pole : Ambient 3) (stage : Set (Ambient 3))
    (hOpen : IsOpen stage) (hb : Bornology.IsBounded stage)
    (eligible : Set (Ambient 3)) (hE : MeasurableSet eligible)
    (bad : Set (Ambient 3 × Path (Ambient 3))) (hB : MeasurableSet bad)
    (terminal : Set (Path (Ambient 3))) (θ : ℝ≥0∞)
    (escape : ∀ x ∈ eligible, euclideanWiener 3 0 (Prod.mk x ⁻¹' bad) ≤ θ) :
    euclideanWiener 3 pole (terminal ∩ {γ | exitPoint stage γ ∈ eligible ∧
      (exitPoint stage γ, futurePath (exitTime stage γ).toNNReal γ) ∈ bad})
      ≤ θ * harmonicMeasure stage pole eligible :=
  eligible_continuation_bound_of_ae_finite pole stage hOpen
    (euclideanWiener_ae_finiteExit (by decide) pole hb) eligible hE bad hB terminal θ escape

/-- The isolated finite-pole graph may be unbounded horizontally. -/
theorem eligible_continuation_bound_above_plane (pole : Ambient 3) (stage : Set (Ambient 3))
    (hOpen : IsOpen stage) (a : ℝ) (above : ∀ x ∈ stage, a ≤ x.ofLp 2)
    (eligible : Set (Ambient 3)) (hE : MeasurableSet eligible)
    (bad : Set (Ambient 3 × Path (Ambient 3))) (hB : MeasurableSet bad)
    (terminal : Set (Path (Ambient 3))) (θ : ℝ≥0∞)
    (escape : ∀ x ∈ eligible, euclideanWiener 3 0 (Prod.mk x ⁻¹' bad) ≤ θ) :
    euclideanWiener 3 pole (terminal ∩ {γ | exitPoint stage γ ∈ eligible ∧
      (exitPoint stage γ, futurePath (exitTime stage γ).toNNReal γ) ∈ bad})
      ≤ θ * harmonicMeasure stage pole eligible :=
  eligible_continuation_bound_of_ae_finite pole stage hOpen
    (euclideanWiener_ae_finiteExit_of_lower_coordinate_bound pole 2 above) eligible hE bad hB terminal θ escape

/-- All entrance mass relevant to the root is captured on its finite planar
footprint: an exterior starting pole exits immediately at that very pole. -/
theorem root_entrance_localization {X : Type*} [MeasurableSpace X] (entrance : Measure X)
    (plane : X → Ambient 3) (Q : Set X) (hQ : MeasurableSet Q)
    (D : Set (Ambient 3)) (hD : IsOpen D) (root : Set (Ambient 3)) (hroot : MeasurableSet root)
    (outside : ∀ x ∉ Q, plane x ∉ D ∧ plane x ∉ root) :
    (∫⁻ x, harmonicMeasure D (plane x) root ∂entrance) =
      ∫⁻ x in Q, harmonicMeasure D (plane x) root ∂entrance := by
  rw [← lintegral_indicator hQ]
  apply lintegral_congr
  intro x
  by_cases h : x ∈ Q
  · rw [indicator_of_mem h]
  · obtain ⟨ext, disjoint⟩ := outside x h
    rw [indicator_of_notMem h, harmonicMeasure_of_notMem hD ext,
      Measure.dirac_apply' _ hroot, indicator_of_notMem disjoint]

end ABG4
