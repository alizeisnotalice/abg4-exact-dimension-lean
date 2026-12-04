module

public import Harmonic.LocalExitComparison
import Harmonic.BrownianScaling
import Harmonic.CoordinateSymmetry
import Harmonic.OrthogonalProjection

/-!
# Similarity covariance of Brownian exit laws

Spatial scaling by `r` is paired with a rescaling of the Brownian clock by `r²`.
The first-exit law then transforms by the spatial map, including at points on the boundary.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

@[expose] public section

namespace Harmonic

noncomputable section

/-- The homeomorphism `x ↦ a + r • L x` for positive spatial scale `r`. -/
def exitSimilarity {n : ℕ} (a : Ambient n) {r : ℝ} (hr : 0 < r)
    (L : Ambient n ≃ₗᵢ[ℝ] Ambient n) : Ambient n ≃ₜ Ambient n :=
  L.toHomeomorph.trans ((Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft a))

@[simp] theorem exitSimilarity_apply {n : ℕ} (a : Ambient n) {r : ℝ} (hr : 0 < r)
    (L : Ambient n ≃ₗᵢ[ℝ] Ambient n) (x : Ambient n) :
    exitSimilarity a hr L x = a + r • L x := rfl

private def similarityOrthogonalPath {n : ℕ} (L : Ambient n ≃ₗᵢ[ℝ] Ambient n)
    (γ : Path (Ambient n)) : Path (Ambient n) :=
  ⟨fun t => L (γ t), L.continuous.comp γ.continuous⟩

private theorem measurable_similarityOrthogonalPath {n : ℕ}
    (L : Ambient n ≃ₗᵢ[ℝ] Ambient n) : Measurable (similarityOrthogonalPath L) :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    L.continuous.measurable.comp (ContinuousMap.measurable_eval t)

private theorem map_similarityOrthogonalPath {n : ℕ} (L : Ambient n ≃ₗᵢ[ℝ] Ambient n)
    (p : Ambient n) :
    (euclideanWiener n p).map (similarityOrthogonalPath L) = euclideanWiener n (L p) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let rows : Fin n → Ambient n := fun i => L.symm (b i)
  have hrows : Orthonormal ℝ rows := by
    classical
    simpa only [orthonormal_iff_ite, rows, LinearIsometryEquiv.inner_map_map]
      using orthonormal_iff_ite.1 b.orthonormal
  have hProj (x : Ambient n) : rowProjection rows x = L x := by
    ext i
    rw [rowProjection_apply]
    change inner ℝ (L.symm (b i)) x = (L x) i
    rw [← L.inner_map_map (L.symm _) x, L.apply_symm_apply, EuclideanSpace.basisFun_inner]
  have hPath : rowProjectionPath rows = similarityOrthogonalPath L := by
    funext γ
    apply ContinuousMap.ext
    intro t
    exact hProj (γ t)
  simpa only [hPath, hProj] using map_rowProjectionPath_euclideanWiener hrows p

/-- The spatial similarity applied to a path read at the inverse squared scale. -/
def exitSimilarityPath {n : ℕ} (a : Ambient n) {r : ℝ} (hr : 0 < r)
    (L : Ambient n ≃ₗᵢ[ℝ] Ambient n) (γ : Path (Ambient n)) : Path (Ambient n) :=
  ⟨fun t => exitSimilarity a hr L (γ ((r.toNNReal ^ 2)⁻¹ * t)),
    (exitSimilarity a hr L).continuous.comp
      (γ.continuous.comp (continuous_const.mul continuous_id))⟩

theorem exitSimilarityPath_apply {n : ℕ} (a : Ambient n) {r : ℝ} (hr : 0 < r)
    (L : Ambient n ≃ₗᵢ[ℝ] Ambient n) (γ : Path (Ambient n)) (t : Time) :
    exitSimilarityPath a hr L γ t =
      exitSimilarity a hr L (γ ((r.toNNReal ^ 2)⁻¹ * t)) := rfl

theorem measurable_exitSimilarityPath {n : ℕ} (a : Ambient n) {r : ℝ} (hr : 0 < r)
    (L : Ambient n ≃ₗᵢ[ℝ] Ambient n) : Measurable (exitSimilarityPath a hr L) :=
  ContinuousMap.measurable_iff_eval.2 fun _ =>
    (exitSimilarity a hr L).continuous.measurable.comp (ContinuousMap.measurable_eval _)

private theorem exitSimilarity_scale_ne_zero {r : ℝ} (hr : 0 < r) : r.toNNReal ≠ 0 := by
  intro h
  apply hr.ne'
  simpa only [Real.coe_toNNReal _ hr.le, NNReal.coe_zero] using
    congrArg (fun x : Time => (x : ℝ)) h

/-- The space-time similarity sends Brownian motion started at `p` to Brownian motion started at
the transformed pole. -/
theorem map_exitSimilarityPath_euclideanWiener {n : ℕ} (a : Ambient n) {r : ℝ} (hr : 0 < r)
    (L : Ambient n ≃ₗᵢ[ℝ] Ambient n) (p : Ambient n) :
    (euclideanWiener n p).map (exitSimilarityPath a hr L) =
      euclideanWiener n (exitSimilarity a hr L p) := by
  have hComp : exitSimilarityPath a hr L = translatePath (exitSimilarity a hr L p) ∘
      similarityOrthogonalPath L ∘ rescaleCenteredPath r.toNNReal⁻¹ p := by
    funext γ
    apply ContinuousMap.ext
    intro t
    simp only [exitSimilarityPath_apply, exitSimilarity_apply, Function.comp_apply,
      translatePath_apply, similarityOrthogonalPath, ContinuousMap.coe_mk, rescaleCenteredPath_apply,
      NNReal.coe_inv, inv_inv, Real.coe_toNNReal _ hr.le, ← inv_pow, L.map_smul, L.map_sub, smul_sub]
    abel
  have hT : Measurable (translatePath (exitSimilarity a hr L p)) :=
    measurable_translatePath.comp (measurable_const.prodMk measurable_id)
  rw [hComp, ← Measure.map_map hT ((measurable_similarityOrthogonalPath L).comp
    (measurable_rescaleCenteredPath _ p)),
    ← Measure.map_map (measurable_similarityOrthogonalPath L) (measurable_rescaleCenteredPath _ p),
    map_rescaleCenteredPath_euclideanWiener _ (inv_ne_zero (exitSimilarity_scale_ne_zero hr)),
    map_similarityOrthogonalPath, map_zero, map_translatePath_euclideanWiener_add, add_zero]

section Reparametrization

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
variable {D : Set E} {γ : Path E} {γ' : Path F} {r : Time}

private theorem notMem_image_of_reparametrized_path (e : E ≃ₜ F)
    (hPath : ∀ t : Time, γ' t = e (γ (r⁻¹ * t))) (t : Time) :
    γ' t ∉ e '' D ↔ γ (r⁻¹ * t) ∉ D := by
  rw [hPath]
  exact not_congr e.injective.mem_set_image

/-- The time change preserves whether a continuous path exits. -/
theorem exitTime_ne_top_reparametrized_iff (e : E ≃ₜ F) (hr : r ≠ 0)
    (hPath : ∀ t : Time, γ' t = e (γ (r⁻¹ * t))) :
    exitTime (e '' D) γ' ≠ ⊤ ↔ exitTime D γ ≠ ⊤ := by
  rw [exitTime_ne_top_iff, exitTime_ne_top_iff]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨r⁻¹ * t, (notMem_image_of_reparametrized_path e hPath t).mp ht⟩
  · rintro ⟨t, ht⟩
    refine ⟨r * t, (notMem_image_of_reparametrized_path e hPath (r * t)).mpr ?_⟩
    rw [← mul_assoc, inv_mul_cancel₀ hr, one_mul]
    exact ht

/-- A homeomorphism and a positive linear change of time rescale the first exit clock. -/
theorem exitTime_reparametrized (e : E ≃ₜ F) (hD : IsOpen D) (hr : r ≠ 0)
    (hPath : ∀ t : Time, γ' t = e (γ (r⁻¹ * t))) :
    exitTime (e '' D) γ' = (r : ℝ≥0∞) * exitTime D γ := by
  have hOpen : IsOpen (e '' D) := e.isOpenMap D hD
  have hsublevel (t : Time) :
      exitTime (e '' D) γ' ≤ (t : ℝ≥0∞) ↔ exitTime D γ ≤ (↑(r⁻¹ * t) : ℝ≥0∞) := by
    rw [exitTime_le_iff_exists hOpen, exitTime_le_iff_exists hD]
    constructor
    · rintro ⟨s, hst, hs⟩
      exact ⟨r⁻¹ * s, mul_le_mul_of_nonneg_left hst zero_le, (notMem_image_of_reparametrized_path e hPath s).mp hs⟩
    · rintro ⟨s, hst, hs⟩
      refine ⟨r * s, ?_, (notMem_image_of_reparametrized_path e hPath (r * s)).mpr ?_⟩
      · calc
          r * s ≤ r * (r⁻¹ * t) := mul_le_mul_of_nonneg_left hst zero_le
          _ = t := by rw [← mul_assoc, mul_inv_cancel₀ hr, one_mul]
      · rw [← mul_assoc, inv_mul_cancel₀ hr, one_mul]
        exact hs
  by_cases hfin : exitTime D γ ≠ ⊤
  · have hfin' := (exitTime_ne_top_reparametrized_iff e hr hPath).mpr hfin
    let s := (exitTime D γ).toNNReal
    let t := (exitTime (e '' D) γ').toNNReal
    have hs : (s : ℝ≥0∞) = exitTime D γ := ENNReal.coe_toNNReal hfin
    have ht : (t : ℝ≥0∞) = exitTime (e '' D) γ' := ENNReal.coe_toNNReal hfin'
    apply le_antisymm
    · rw [← hs, ← ENNReal.coe_mul, hsublevel, ← mul_assoc, inv_mul_cancel₀ hr, one_mul, hs]
    · have hst : s ≤ r⁻¹ * t := ENNReal.coe_le_coe.mp (by
        rw [hs, ← hsublevel, ht])
      rw [← hs, ← ht, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
      calc
        r * s ≤ r * (r⁻¹ * t) := mul_le_mul_of_nonneg_left hst zero_le
        _ = t := by rw [← mul_assoc, mul_inv_cancel₀ hr, one_mul]
  · have hf : exitTime D γ = ⊤ := not_ne_iff.mp hfin
    have hf' : exitTime (e '' D) γ' = ⊤ := by
      by_contra h
      exact hfin ((exitTime_ne_top_reparametrized_iff e hr hPath).mp h)
    rw [hf, hf', ENNReal.mul_top (by exact_mod_cast hr)]

/-- The exit point transforms by the homeomorphism. For infinite exit times the
conventional exit-point definition evaluates the path at time zero on both sides. -/
theorem exitPoint_reparametrized (e : E ≃ₜ F) (hD : IsOpen D) (hr : r ≠ 0)
    (hPath : ∀ t : Time, γ' t = e (γ (r⁻¹ * t))) :
    exitPoint (e '' D) γ' = e (exitPoint D γ) := by
  unfold exitPoint
  rw [hPath, exitTime_reparametrized e hD hr hPath, ENNReal.toNNReal_mul,
    ENNReal.toNNReal_coe, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]

end Reparametrization

/-- Brownian harmonic measure is covariant under spatial similarities. The equality holds
for any open domain because finite-exit events correspond under the change of clock. -/
theorem harmonicMeasure_map_similarity {n : ℕ} (a : Ambient n) {r : ℝ} (hr : 0 < r)
    (L : Ambient n ≃ₗᵢ[ℝ] Ambient n) {D : Set (Ambient n)} (hD : IsOpen D) (p : Ambient n) :
    (harmonicMeasure D p).map (exitSimilarity a hr L) =
      harmonicMeasure (exitSimilarity a hr L '' D) (exitSimilarity a hr L p) := by
  let e := exitSimilarity a hr L
  let P := exitSimilarityPath a hr L
  have hD' : IsOpen (e '' D) := e.isOpenMap D hD
  have hScale : r.toNNReal ^ 2 ≠ 0 := pow_ne_zero _ (exitSimilarity_scale_ne_zero hr)
  ext S hS
  have hEvent : P ⁻¹' exitEvent (e '' D) S = exitEvent D (e ⁻¹' S) := by
    ext γ
    have hPath : ∀ t : Time, P γ t = e (γ ((r.toNNReal ^ 2)⁻¹ * t)) :=
      exitSimilarityPath_apply a hr L γ
    change (exitTime (e '' D) (P γ) ≠ ⊤ ∧ exitPoint (e '' D) (P γ) ∈ S) ↔
      (exitTime D γ ≠ ⊤ ∧ e (exitPoint D γ) ∈ S)
    rw [exitTime_ne_top_reparametrized_iff (D := D) e hScale hPath,
      exitPoint_reparametrized e hD hScale hPath]
  change (harmonicMeasure D p).map e S = harmonicMeasure (e '' D) (e p) S
  rw [Measure.map_apply e.measurable hS,
    harmonicMeasure_apply_eq_exitEvent p hD (e.measurable hS),
    harmonicMeasure_apply_eq_exitEvent (e p) hD' hS,
    ← map_exitSimilarityPath_euclideanWiener a hr L p,
    Measure.map_apply (measurable_exitSimilarityPath a hr L) (measurableSet_exitEvent hD' hS),
    hEvent]

/-- Covariance with the affine similarity written as an explicit function. -/
theorem harmonicMeasure_map_affineSimilarity {n : ℕ} (a : Ambient n) {r : ℝ} (hr : 0 < r)
    (L : Ambient n ≃ₗᵢ[ℝ] Ambient n) {D : Set (Ambient n)} (hD : IsOpen D) (p : Ambient n) :
    (harmonicMeasure D p).map (fun x => a + r • L x) =
      harmonicMeasure ((fun x => a + r • L x) '' D) (a + r • L p) :=
  harmonicMeasure_map_similarity a hr L hD p

/-- A Borel exit target has the same mass as its image under a similarity. -/
theorem harmonicMeasure_similarity_apply_image {n : ℕ} (a : Ambient n) {r : ℝ} (hr : 0 < r)
    (L : Ambient n ≃ₗᵢ[ℝ] Ambient n) {D S : Set (Ambient n)} (hD : IsOpen D)
    (hS : MeasurableSet S) (p : Ambient n) :
    harmonicMeasure (exitSimilarity a hr L '' D) (exitSimilarity a hr L p)
        (exitSimilarity a hr L '' S) = harmonicMeasure D p S := by
  let e := exitSimilarity a hr L
  change harmonicMeasure (e '' D) (e p) (e '' S) = harmonicMeasure D p S
  rw [← harmonicMeasure_map_similarity a hr L hD p,
    Measure.map_apply e.measurable (e.measurableEmbedding.measurableSet_image' hS),
    e.injective.preimage_image]

/-- Restricting to a Borel exit target commutes with pushforward by a similarity. -/
theorem harmonicMeasure_similarity_map_restrict {n : ℕ} (a : Ambient n) {r : ℝ} (hr : 0 < r)
    (L : Ambient n ≃ₗᵢ[ℝ] Ambient n) {D S : Set (Ambient n)} (hD : IsOpen D)
    (hS : MeasurableSet S) (p : Ambient n) :
    ((harmonicMeasure D p).restrict S).map (exitSimilarity a hr L) =
      (harmonicMeasure (exitSimilarity a hr L '' D) (exitSimilarity a hr L p)).restrict
        (exitSimilarity a hr L '' S) := by
  let e := exitSimilarity a hr L
  have hMap := harmonicMeasure_map_similarity a hr L hD p
  have hS' : MeasurableSet (e '' S) := e.measurableEmbedding.measurableSet_image' hS
  ext T hT
  change ((harmonicMeasure D p).restrict S).map e T =
    (harmonicMeasure (e '' D) (e p)).restrict (e '' S) T
  rw [Measure.map_apply e.measurable hT, Measure.restrict_apply (e.measurable hT),
    Measure.restrict_apply hT, ← hMap, Measure.map_apply e.measurable (hT.inter hS'),
    preimage_inter, e.injective.preimage_image]

/-- The real-valued version of similarity invariance for a Borel exit target. -/
theorem harmonicMeasure_similarity_real_image {n : ℕ} (a : Ambient n) {r : ℝ} (hr : 0 < r)
    (L : Ambient n ≃ₗᵢ[ℝ] Ambient n) {D S : Set (Ambient n)} (hD : IsOpen D)
    (hS : MeasurableSet S) (p : Ambient n) :
    (harmonicMeasure (exitSimilarity a hr L '' D) (exitSimilarity a hr L p)).real
        (exitSimilarity a hr L '' S) = (harmonicMeasure D p).real S :=
  congrArg ENNReal.toReal (harmonicMeasure_similarity_apply_image a hr L hD hS p)

end

end Harmonic
