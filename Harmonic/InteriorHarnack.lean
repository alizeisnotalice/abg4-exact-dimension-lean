module

public import Harmonic.PoleComparison
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Interior ball averages for Brownian exit laws

On a compact sphere an invariant probability is uniquely determined. Comparing
pairs at distance less than a small radius gives a coupling of any two such
probabilities. The resulting spherical mean can be integrated in polar coordinates.
-/

open Filter Set MeasureTheory Metric
open scoped ENNReal NNReal Topology Pointwise RealInnerProductSpace

@[expose] public section

namespace Harmonic

noncomputable section

/-- On a compact metric space, two probabilities with the same spatial invariance of ball
mass must agree. No common group action is required: each probability's ball mass may a
priori depend on radius in its own way. -/
theorem probability_eq_of_center_independent_ball_mass {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ x y : X, ∀ r : ℝ, μ (ball x r) = μ (ball y r))
    (hν : ∀ x y : X, ∀ r : ℝ, ν (ball x r) = ν (ball y r)) : μ = ν := by
  classical
  obtain ⟨x₀, -, hx₀⟩ := ν.nonempty_inter_support_of_pos (show 0 < ν univ by simp)
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  apply sub_eq_zero.mp
  rw [← abs_eq_zero]
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  simp only [zero_add]
  obtain ⟨r, hr, hδ⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous f.continuous) ε hε
  let C : Set (X × X) := {z | dist z.1 z.2 < r}
  have hC : MeasurableSet C := measurableSet_lt (continuous_fst.dist continuous_snd).measurable
    measurable_const
  let κ := (μ.prod ν).restrict C
  let c := ν (ball x₀ r)
  let c' := μ (ball x₀ r)
  have hc : 0 < c := (Measure.mem_support_iff_forall x₀).1 hx₀ _ (ball_mem_nhds x₀ hr)
  have hκ₁ : κ.map Prod.fst = c • μ := by
    ext A hA
    rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA),
      Measure.prod_apply ((measurable_fst hA).inter hC), smul_apply, smul_eq_mul]
    have hsec (x : X) : Prod.mk x ⁻¹' (Prod.fst ⁻¹' A ∩ C) =
        if x ∈ A then ball x r else ∅ := by
      classical
      by_cases hx : x ∈ A <;> ext y <;> simp [C, hx, mem_ball, dist_comm]
    calc
      _ = ∫⁻ x, A.indicator (fun _ => c) x ∂μ := by
        apply lintegral_congr
        intro x
        classical
        by_cases hx : x ∈ A <;> simp [hsec, hx, c, hν x x₀ r]
      _ = c * μ A := by rw [lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ]
  have hκ₂ : κ.map Prod.snd = c' • ν := by
    ext A hA
    rw [Measure.map_apply measurable_snd hA, Measure.restrict_apply (measurable_snd hA),
      Measure.prod_apply_symm ((measurable_snd hA).inter hC), smul_apply, smul_eq_mul]
    have hsec (y : X) : (fun x : X => (x, y)) ⁻¹' (Prod.snd ⁻¹' A ∩ C) =
        if y ∈ A then ball y r else ∅ := by
      classical
      by_cases hy : y ∈ A <;> ext x <;> simp [C, hy, mem_ball]
    calc
      _ = ∫⁻ y, A.indicator (fun _ => c') y ∂ν := by
        apply lintegral_congr
        intro y
        classical
        by_cases hy : y ∈ A <;> simp [hsec, hy, c', hμ y x₀ r]
      _ = c' * ν A := by rw [lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ]
  have hMass₁ : κ univ = c := by
    have h := congrArg (fun m : Measure X => m univ) hκ₁
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ, smul_apply] using h
  have hMass₂ : κ univ = c' := by
    have h := congrArg (fun m : Measure X => m univ) hκ₂
    simpa [Measure.map_apply measurable_snd MeasurableSet.univ, smul_apply] using h
  rw [← hMass₂, hMass₁] at hκ₂
  have hReal : 0 < c.toReal := ENNReal.toReal_pos hc.ne' (measure_ne_top _ _)
  have hBounded (i : X × X → X) (hi : Measurable i) : Integrable (fun z => f (i z)) κ := by
    apply (integrable_const ‖f‖).mono (f.continuous.measurable.comp hi).aestronglyMeasurable
    exact ae_of_all _ fun z => by simpa using f.norm_coe_le_norm (i z)
  have hInt := norm_integral_le_of_norm_le_const (μ := κ) (f := fun z => f z.1 - f z.2)
    (C := ε) (by
      filter_upwards [ae_restrict_mem hC] with z hz
      exact (show ‖f z.1 - f z.2‖ < ε by rw [← dist_eq_norm]; exact hδ hz).le)
  have hInt₁ : ∫ z, f z.1 ∂κ = c.toReal * (∫ x, f x ∂μ) := by
    rw [← integral_map measurable_fst.aemeasurable f.continuous.measurable.aestronglyMeasurable,
      hκ₁, integral_smul_measure, smul_eq_mul]
  have hInt₂ : ∫ z, f z.2 ∂κ = c.toReal * (∫ x, f x ∂ν) := by
    rw [← integral_map measurable_snd.aemeasurable f.continuous.measurable.aestronglyMeasurable,
      hκ₂, integral_smul_measure, smul_eq_mul]
  rw [integral_sub (hBounded Prod.fst measurable_fst) (hBounded Prod.snd measurable_snd),
    hInt₁, hInt₂, ← mul_sub, norm_mul, Real.norm_of_nonneg hReal.le, Real.norm_eq_abs,
    measureReal_def, hMass₁, mul_comm ε] at hInt
  exact le_of_mul_le_mul_left hInt hReal

/-- The unit sphere in the canonical Euclidean space. -/
abbrev UnitSphere (n : ℕ) := Metric.sphere (0 : Ambient n) 1

/-- The probability obtained by normalizing the polar-coordinate surface measure. -/
def unitSphereProbability (n : ℕ) : Measure (UnitSphere n) :=
  (((volume : Measure (Ambient n)).toSphere) univ)⁻¹ • (volume : Measure (Ambient n)).toSphere

/-- Identify the unit sphere with the sphere of radius `r` centered at `p`. -/
def centerSphere {n : ℕ} (p : Ambient n) (r : ℝ) (x : UnitSphere n) : Ambient n :=
  p + r • (x : Ambient n)

private theorem nontrivialAmbient {n : ℕ} (hn : 0 < n) : Nontrivial (Ambient n) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  infer_instance

private theorem centerSphere_embedding {n : ℕ} (p : Ambient n) {r : ℝ} (hr : 0 < r) :
    MeasurableEmbedding (centerSphere p r) :=
  ((Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft p)).measurableEmbedding.comp
    (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet)

private theorem centerSphere_range {n : ℕ} (p : Ambient n) {r : ℝ} (hr : 0 < r) :
    range (centerSphere p r) = sphere p r := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    have hx : ‖(x : Ambient n)‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    rw [mem_sphere, centerSphere, dist_eq_norm, add_comm p, add_sub_cancel_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr, hx, mul_one]
  · intro hy
    have hny : ‖y - p‖ = r := by rwa [mem_sphere, dist_eq_norm] at hy
    let x : UnitSphere n := ⟨r⁻¹ • (y - p), mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), hny, inv_mul_cancel₀ hr.ne'])⟩
    refine ⟨x, ?_⟩
    change p + r • (r⁻¹ • (y - p)) = y
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    abel

private theorem unitSphereProbability_isProbability {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (unitSphereProbability n) := by
  have : Nontrivial (Ambient n) := nontrivialAmbient hn
  let ν := (volume : Measure (Ambient n)).toSphere
  have hnz : ν univ ≠ 0 := fun h => Measure.toSphere_ne_zero _ (Measure.measure_univ_eq_zero.1 h)
  constructor
  change (ν univ)⁻¹ • ν univ = 1
  rw [smul_eq_mul, ENNReal.inv_mul_cancel hnz (measure_ne_top ν _)]

private def sphereRotation {n : ℕ} (L : Ambient n ≃ₗᵢ[ℝ] Ambient n)
    (x : UnitSphere n) : UnitSphere n :=
  ⟨L x, mem_sphere_zero_iff_norm.2 (by rw [L.norm_map, mem_sphere_zero_iff_norm.1 x.2])⟩

private theorem sphereRotation_dist {n : ℕ} (L : Ambient n ≃ₗᵢ[ℝ] Ambient n)
    (x y : UnitSphere n) : dist (sphereRotation L x) (sphereRotation L y) = dist x y :=
  L.isometry.dist_eq _ _

private theorem sphereRotation_image_ball {n : ℕ} (L : Ambient n ≃ₗᵢ[ℝ] Ambient n)
    (x : UnitSphere n) (δ : ℝ) : sphereRotation L '' ball x δ = ball (sphereRotation L x) δ := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    rwa [mem_ball, sphereRotation_dist]
  · intro hy
    let z := sphereRotation L.symm y
    have hz : sphereRotation L z = y := Subtype.ext (L.apply_symm_apply _)
    refine ⟨z, mem_ball.2 ?_, hz⟩
    rwa [← sphereRotation_dist L, hz]

private theorem exists_sphereRotation {n : ℕ} (x y : UnitSphere n) :
    ∃ L : Ambient n ≃ₗᵢ[ℝ] Ambient n, sphereRotation L x = y := by
  have he : ‖(x : Ambient n)‖ = ‖(y : Ambient n)‖ :=
    (mem_sphere_zero_iff_norm.1 x.2).trans (mem_sphere_zero_iff_norm.1 y.2).symm
  exact ⟨_, Subtype.ext (Submodule.reflection_sub he)⟩

private theorem unitSphereProbability_ball_mass {n : ℕ} (x y : UnitSphere n) (δ : ℝ) :
    unitSphereProbability n (ball x δ) = unitSphereProbability n (ball y δ) := by
  obtain ⟨L, rfl⟩ := exists_sphereRotation x y
  let C (z : UnitSphere n) := Ioo (0 : ℝ) 1 • (Subtype.val '' ball z δ : Set (Ambient n))
  have hC : L '' C x = C (sphereRotation L x) := by
    ext z
    constructor
    · rintro ⟨_, ⟨a, ha, _, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
      refine ⟨a, ha, _, ⟨sphereRotation L u, mem_ball.2 ?_, rfl⟩, (L.map_smul a _).symm⟩
      rwa [sphereRotation_dist]
    · rintro ⟨a, ha, _, ⟨v, hv, rfl⟩, rfl⟩
      rw [← sphereRotation_image_ball L x δ] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      exact ⟨a • (u : Ambient n), ⟨a, ha, _, ⟨u, hu, rfl⟩, rfl⟩, L.map_smul a _⟩
  have hvol : (volume : Measure (Ambient n)) (C x) = volume (C (sphereRotation L x)) := by
    rw [← hC, ← L.measurePreserving.measure_preimage_emb L.toHomeomorph.measurableEmbedding (L '' C x),
      L.injective.preimage_image]
  simp only [unitSphereProbability, smul_apply, smul_eq_mul,
    Measure.toSphere_apply' _ isOpen_ball.measurableSet]
  exact congrArg (fun a : ℝ≥0∞ => ((volume : Measure (Ambient n)).toSphere univ)⁻¹ *
    ((Module.finrank ℝ (Ambient n) : ℝ≥0∞) * a)) hvol

private theorem ball_exit_comap_ball_mass {n : ℕ} (p : Ambient n) {r : ℝ} (hr : 0 < r)
    (x y : UnitSphere n) (δ : ℝ) :
    ((harmonicMeasure (ball p r) p).comap (centerSphere p r)) (ball x δ) =
      ((harmonicMeasure (ball p r) p).comap (centerSphere p r)) (ball y δ) := by
  obtain ⟨L, rfl⟩ := exists_sphereRotation x y
  let F := rotateAbout p L
  have hF (z : UnitSphere n) : F (centerSphere p r z) = centerSphere p r (sphereRotation L z) := by
    change p + L (p + r • (z : Ambient n) - p) = p + r • L z
    rw [add_sub_cancel_left, L.map_smul]
  have hInj : Function.Injective F := by
    intro a b hab
    change p + L (a - p) = p + L (b - p) at hab
    have he : a - p = b - p := L.injective (add_left_cancel hab)
    simpa only [sub_add_cancel] using congrArg (· + p) he
  have hPreimage : F ⁻¹' (centerSphere p r '' ball (sphereRotation L x) δ) =
      centerSphere p r '' ball x δ := by
    rw [← sphereRotation_image_ball L x δ, image_image]
    have heq : centerSphere p r ∘ sphereRotation L = F ∘ centerSphere p r :=
      funext fun z => (hF z).symm
    change F ⁻¹' ((centerSphere p r ∘ sphereRotation L) '' ball x δ) = _
    rw [heq, Set.image_comp, hInj.preimage_image]
  rw [(centerSphere_embedding p hr).comap_apply, (centerSphere_embedding p hr).comap_apply,
    ← hPreimage]
  exact harmonicMeasure_ball_rotate p L r
    ((centerSphere_embedding p hr).measurableSet_image.2 isOpen_ball.measurableSet)

/-- Brownian exit from the center of a ball is the normalized surface probability on its sphere. -/
theorem harmonicMeasure_ball_center_eq_map_unitSphereProbability {n : ℕ} (hn : 0 < n)
    (p : Ambient n) {r : ℝ} (hr : 0 < r) :
    harmonicMeasure (ball p r) p = (unitSphereProbability n).map (centerSphere p r) := by
  have : Nontrivial (Ambient n) := nontrivialAmbient hn
  let : CompactSpace (UnitSphere n) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  let μ := harmonicMeasure (ball p r) p
  let e := centerSphere p r
  let η := μ.comap e
  have hE : MeasurableEmbedding e := centerSphere_embedding p hr
  have hμfin : IsProbabilityMeasure μ := harmonicMeasure_isProbabilityMeasure hn p isOpen_ball isBounded_ball
  have hs : ∀ᵐ y ∂μ, y ∈ sphere p r := by
    change μ (sphere p r)ᶜ = 0
    rw [← frontier_ball p hr.ne']
    exact harmonicMeasure_frontier_compl isOpen_ball (mem_ball_self hr)
  have hs' : ∀ᵐ y ∂μ, y ∈ range e := by simpa [e, centerSphere_range p hr] using hs
  have hη : η.map e = μ := by
    rw [hE.map_comap μ, Measure.restrict_eq_self_of_ae_mem hs']
  have : IsProbabilityMeasure η := (Measure.isProbabilityMeasure_map_iff hE.measurable.aemeasurable).1
    (hη.symm ▸ hμfin)
  have : IsProbabilityMeasure (unitSphereProbability n) := unitSphereProbability_isProbability hn
  have h : η = unitSphereProbability n := probability_eq_of_center_independent_ball_mass
    (ball_exit_comap_ball_mass p hr) (unitSphereProbability_ball_mass (n := n))
  change μ = (unitSphereProbability n).map e
  rw [← hη, h]

/-- The Brownian mean value identity on concentric spherical shells. -/
theorem harmonicMeasure_sphere_mean {n : ℕ} (hn : 0 < n)
    {U S : Set (Ambient n)} (hU : IsOpen U) (hS : MeasurableSet S)
    (hFin : ∀ x ∈ U, ∀ᵐ γ ∂euclideanWiener n x, exitTime U γ ≠ ⊤)
    (p : Ambient n) {r : ℝ} (hr : 0 < r) (hBall : ball p r ⊆ U) :
    harmonicMeasure U p S = ∫⁻ x : UnitSphere n,
      harmonicMeasure U (centerSphere p r x) S ∂unitSphereProbability n := by
  rw [harmonicMeasure_nested_apply_of_ae_finite p isOpen_ball hU hBall (finiteExit_extend_to_exterior hU hFin) hS,
    harmonicMeasure_ball_center_eq_map_unitSphereProbability hn p hr,
    lintegral_map (measurable_harmonicMeasure_apply hU hS) (centerSphere_embedding p hr).measurable]

private def radialPoint {n : ℕ} (p : Ambient n) (z : UnitSphere n × Ioi (0 : ℝ)) : Ambient n :=
  centerSphere p (z.2 : ℝ) z.1

private theorem continuous_radialPoint {n : ℕ} (p : Ambient n) : Continuous (radialPoint p) := by
  unfold radialPoint centerSphere
  fun_prop

private theorem radialPoint_mem_ball_iff {n : ℕ} (p : Ambient n)
    (z : UnitSphere n × Ioi (0 : ℝ)) (R : ℝ) :
    radialPoint p z ∈ ball p R ↔ (z.2 : ℝ) < R := by
  have h : ‖(z.1 : Ambient n)‖ = 1 := mem_sphere_zero_iff_norm.1 z.1.2
  have hp : 0 < (z.2 : ℝ) := z.2.2
  rw [mem_ball, radialPoint, centerSphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos hp, h, mul_one]

private theorem map_radialPoint_polarMeasure {n : ℕ} (hn : 0 < n) (p : Ambient n) :
    (((volume : Measure (Ambient n)).toSphere).prod (Measure.volumeIoiPow (n - 1))).map
      (radialPoint p) = volume := by
  have : Nontrivial (Ambient n) := nontrivialAmbient hn
  let A : Set (Ambient n) := ({0}ᶜ : Set (Ambient n))
  let H := homeomorphUnitSphereProd (Ambient n)
  let vol : Measure (Ambient n) := volume
  have hPolar : (vol.comap (Subtype.val : A → Ambient n)).map H =
      (vol.toSphere).prod (Measure.volumeIoiPow (n - 1)) := by
    simpa [H, A, finrank_euclideanSpace] using
      (Measure.measurePreserving_homeomorphUnitSphereProd vol).map_eq
  have he : MeasurableEmbedding (Subtype.val : A → Ambient n) :=
    MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl
  have hAdd : Measurable (fun x : Ambient n => p + x) := measurable_const.add measurable_id
  have hComp : radialPoint p ∘ H = (fun x : Ambient n => p + x) ∘ (Subtype.val : A → Ambient n) := by
    funext x
    have h := congrArg Subtype.val (H.symm_apply_apply x)
    rw [homeomorphUnitSphereProd_symm_apply_coe] at h
    exact congrArg (p + ·) h
  have hAE : ∀ᵐ y ∂vol, y ∈ range (Subtype.val : A → Ambient n) := by
    simp only [Subtype.range_coe]
    change A ∈ ae vol
    rw [mem_ae_iff]
    simp [A]
  rw [← hPolar, Measure.map_map (continuous_radialPoint p).measurable H.measurable, hComp,
    ← Measure.map_map hAdd he.measurable, he.map_comap,
    Measure.restrict_eq_self_of_ae_mem hAE]
  exact (measurePreserving_add_left vol p).map_eq

private theorem lintegral_ball_eq_polar_constant {n : ℕ} (hn : 0 < n) (p : Ambient n)
    {R : ℝ} (hR : 0 < R) {f : Ambient n → ℝ≥0∞} (hf : Measurable f) (a : ℝ≥0∞)
    (hmean : ∀ r, 0 < r → r < R → ∫⁻ z : UnitSphere n, f (centerSphere p r z)
      ∂(volume : Measure (Ambient n)).toSphere = a) :
    ∫⁻ x in ball p R, f x = a * (Measure.volumeIoiPow (n - 1)) (Iio ⟨R, hR⟩) := by
  let σ := (volume : Measure (Ambient n)).toSphere
  let ρ := Measure.volumeIoiPow (n - 1)
  let K := Iio (⟨R, hR⟩ : Ioi (0 : ℝ))
  let B := ball p R
  have hB : MeasurableSet B := isOpen_ball.measurableSet
  have hK : MeasurableSet K := measurableSet_Iio
  have hmeas : Measurable (B.indicator f ∘ radialPoint p) :=
    (hf.indicator hB).comp (continuous_radialPoint p).measurable
  calc
    _ = ∫⁻ x, B.indicator f x := (lintegral_indicator hB f).symm
    _ = ∫⁻ z, B.indicator f (radialPoint p z) ∂σ.prod ρ := by
      rw [← lintegral_map (hf.indicator hB) (continuous_radialPoint p).measurable,
        map_radialPoint_polarMeasure hn p]
    _ = ∫⁻ r, K.indicator (fun _ => a) r ∂ρ := by
      change (∫⁻ z, (B.indicator f ∘ radialPoint p) z ∂σ.prod ρ) = _
      rw [lintegral_prod_symm' _ hmeas]
      apply lintegral_congr
      intro r
      by_cases hr : r ∈ K
      · rw [indicator_of_mem hr]
        trans ∫⁻ z : UnitSphere n, f (centerSphere p (r : ℝ) z) ∂σ
        · exact lintegral_congr fun z => indicator_of_mem ((radialPoint_mem_ball_iff p (z, r) R).2 hr) _
        · exact hmean r r.2 hr
      · rw [indicator_of_notMem hr, ← lintegral_zero (μ := σ)]
        exact lintegral_congr fun z => indicator_of_notMem
          (fun h => hr ((radialPoint_mem_ball_iff p (z, r) R).1 h)) _
    _ = _ := lintegral_indicator_const hK a

/-- Interior exit probabilities satisfy the volume mean value identity on every contained ball. -/
theorem harmonicMeasure_ball_mean {n : ℕ} (hn : 0 < n) {U S : Set (Ambient n)}
    (hU : IsOpen U) (hS : MeasurableSet S)
    (hFin : ∀ x ∈ U, ∀ᵐ γ ∂euclideanWiener n x, exitTime U γ ≠ ⊤)
    (p : Ambient n) {R : ℝ} (hR : 0 < R) (hBall : ball p R ⊆ U) :
    ∫⁻ x in ball p R, harmonicMeasure U x S = harmonicMeasure U p S * volume (ball p R) := by
  let σ := (volume : Measure (Ambient n)).toSphere
  let c := σ univ
  have : Nontrivial (Ambient n) := nontrivialAmbient hn
  have hc : c ≠ 0 := fun h => Measure.toSphere_ne_zero _ (Measure.measure_univ_eq_zero.1 h)
  have hσ : c • unitSphereProbability n = σ := by
    change c • (c⁻¹ • σ) = σ
    rw [smul_smul, ENNReal.mul_inv_cancel hc (measure_ne_top _ _), one_smul]
  have hMean (r : ℝ) (hr : 0 < r) (hrR : r < R) :
      ∫⁻ z : UnitSphere n, harmonicMeasure U (centerSphere p r z) S ∂σ =
        harmonicMeasure U p S * c := by
    rw [← hσ, lintegral_smul_measure, smul_eq_mul, mul_comm c,
      ← harmonicMeasure_sphere_mean hn hU hS hFin p hr ((ball_subset_ball hrR.le).trans hBall)]
  have hVol := lintegral_ball_eq_polar_constant hn p hR (f := fun _ => 1) measurable_const c
    (fun _ _ _ => by simp [c, σ])
  rw [setLIntegral_const, one_mul] at hVol
  rw [lintegral_ball_eq_polar_constant hn p hR (measurable_harmonicMeasure_apply hU hS) _ hMean,
    hVol, mul_assoc]

/-- Quantitative Harnack comparison using a ball inclusion. The factor is the volume ratio. -/
theorem harmonicMeasure_le_mul_of_ball_subset_ball {n : ℕ} (hn : 0 < n)
    {U S : Set (Ambient n)} (hU : IsOpen U) (hS : MeasurableSet S)
    (hFin : ∀ x ∈ U, ∀ᵐ γ ∂euclideanWiener n x, exitTime U γ ≠ ⊤)
    {p q : Ambient n} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hIncl : ball p r ⊆ ball q R) (hBall : ball q R ⊆ U) :
    harmonicMeasure U p S ≤ ENNReal.ofReal ((R / r) ^ n) * harmonicMeasure U q S := by
  let vol : Measure (Ambient n) := volume
  let c := vol (ball p r)
  let k := ENNReal.ofReal ((R / r) ^ n)
  have hRatio : vol (ball q R) = k * c := by
    have h := Measure.addHaar_ball_mul_of_pos vol q (div_pos hR hr) r
    rw [div_mul_cancel₀ R hr.ne', finrank_euclideanSpace, Fintype.card_fin,
      ← Measure.addHaar_ball_center vol p r] at h
    exact h
  have hInt : (∫⁻ x in ball p r, harmonicMeasure U x S) ≤
      ∫⁻ x in ball q R, harmonicMeasure U x S := lintegral_mono_set hIncl
  rw [harmonicMeasure_ball_mean hn hU hS hFin p hr (hIncl.trans hBall),
    harmonicMeasure_ball_mean hn hU hS hFin q hR hBall, hRatio] at hInt
  change harmonicMeasure U p S * c ≤ harmonicMeasure U q S * (k * c) at hInt
  have hc : c * c⁻¹ = 1 := ENNReal.mul_inv_cancel
    ((measure_ball_pos (μ := vol) p hr).ne') measure_ball_lt_top.ne
  have hm := mul_le_mul_left hInt c⁻¹
  rw [mul_assoc, hc, mul_one, mul_assoc, mul_assoc, hc, mul_one, mul_comm _ k] at hm
  exact hm

/-- Uniform dimension-dependent comparison for a single Harnack step. -/
theorem harmonicMeasure_le_two_pow_of_dist_le {n : ℕ} (hn : 0 < n)
    {U S : Set (Ambient n)} (hU : IsOpen U) (hS : MeasurableSet S)
    (hFin : ∀ x ∈ U, ∀ᵐ γ ∂euclideanWiener n x, exitTime U γ ≠ ⊤)
    {p q : Ambient n} {r : ℝ} (hr : 0 < r) (hdist : dist p q ≤ r)
    (hBall : ball q (2 * r) ⊆ U) :
    harmonicMeasure U p S ≤ (2 : ℝ≥0∞) ^ n * harmonicMeasure U q S := by
  have hIncl : ball p r ⊆ ball q (2 * r) := by
    intro y hy
    rw [mem_ball] at hy ⊢
    have h := dist_triangle y p q
    linarith
  have h := harmonicMeasure_le_mul_of_ball_subset_ball hn hU hS hFin hr (by positivity) hIncl hBall
  rwa [mul_div_cancel_right₀ (2 : ℝ) hr.ne', ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat] at h

/-- Iterating the local estimate along a finite chain gives explicit comparison at its endpoints. -/
theorem harmonicMeasure_le_harnack_chain {n : ℕ} (hn : 0 < n)
    {U S : Set (Ambient n)} (hU : IsOpen U) (hS : MeasurableSet S)
    (hFin : ∀ x ∈ U, ∀ᵐ γ ∂euclideanWiener n x, exitTime U γ ≠ ⊤)
    (p : ℕ → Ambient n) (r : ℕ → ℝ) (m : ℕ) (hr : ∀ j < m, 0 < r j)
    (hDist : ∀ j < m, dist (p j) (p (j + 1)) ≤ r j)
    (hBall : ∀ j < m, ball (p (j + 1)) (2 * r j) ⊆ U) :
    harmonicMeasure U (p 0) S ≤ ((2 : ℝ≥0∞) ^ n) ^ m * harmonicMeasure U (p m) S := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h₁ := ih (fun j hj => hr j (hj.trans m.lt_succ_self))
      (fun j hj => hDist j (hj.trans m.lt_succ_self)) (fun j hj => hBall j (hj.trans m.lt_succ_self))
    have h₂ := harmonicMeasure_le_two_pow_of_dist_le hn hU hS hFin (hr m m.lt_succ_self)
      (hDist m m.lt_succ_self) (hBall m m.lt_succ_self)
    have hStep := mul_le_mul_right h₂ (((2 : ℝ≥0∞) ^ n) ^ m)
    exact h₁.trans (by simpa only [pow_succ, mul_assoc] using hStep)

end

end Harmonic
