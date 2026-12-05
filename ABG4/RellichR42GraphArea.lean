module

public import ABG4.RellichR42FaceNormalization
public import ABG4.RellichR42TraceOld
public import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Analysis.InnerProductSpace.NormDet

@[expose] public section

namespace ABG4.Periodic

open Filter Function Harmonic InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory RealInnerProductSpace

noncomputable section

/-- The affine graph in the orthonormal site coordinates. -/
def r42AffineGraph (a b₁ b₂ : ℝ) (x : Ambient 2) : Space :=
  r42TracePoint x (a + b₁ * x 0 + b₂ * x 1)

private def r42AffineGraphLinear (b₁ b₂ : ℝ) : Ambient 2 →L[ℝ] Space :=
  r42Plate +
    ContinuousLinearMap.smulRight (b₁ • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 +
      b₂ • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1) r42Normal

private theorem r42AffineGraph_eq_translate (a b₁ b₂ : ℝ) (x : Ambient 2) :
    r42AffineGraph a b₁ b₂ x = a • r42Normal + r42AffineGraphLinear b₁ b₂ x := by
  unfold r42AffineGraph r42TracePoint r42AffineGraphLinear
  change r42Plate x + (a + b₁ * x 0 + b₂ * x 1) • r42Normal =
    a • r42Normal + (r42Plate x + (b₁ * x 0 + b₂ * x 1) • r42Normal)
  simp only [add_smul]
  abel

private theorem r42AffineGraphLinear_basis (b₁ b₂ : ℝ) :
    let A := r42AffineGraphLinear b₁ b₂
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    A (e 0) = WithLp.toLp 2 ![1,0,b₁] ∧ A (e 1) = WithLp.toLp 2 ![0,1,b₂] := by
  constructor <;> ext i <;> fin_cases i <;>
    norm_num [r42AffineGraphLinear, r42Plate, r42Normal, EuclideanSpace.basisFun_apply,
      EuclideanSpace.single]

private theorem r42AffineGraphLinear_normDet (b₁ b₂ : ℝ) :
    (r42AffineGraphLinear b₁ b₂).toLinearMap.normDet = Real.sqrt (1+b₁^2+b₂^2) := by
  let A := r42AffineGraphLinear b₁ b₂
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have h : A.toLinearMap.normDet ^ 2 =
      (Matrix.gram ℝ (fun i ↦ A (e i))).det := A.toLinearMap.normDet_sq_eq_det_gram e
  have hGram : Matrix.gram ℝ (fun i ↦ A (e i)) =
      !![1+b₁^2, b₁*b₂; b₁*b₂, 1+b₂^2] := by
    ext i j
    obtain ⟨h₀,h₁⟩ := r42AffineGraphLinear_basis b₁ b₂
    change A (e 0) = _ at h₀
    change A (e 1) = _ at h₁
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.gram, h₀, h₁, PiLp.inner_apply, Fin.sum_univ_three] <;> ring
  rw [hGram, Matrix.det_fin_two] at h
  apply (sq_eq_sq₀ A.toLinearMap.normDet_nonneg (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  convert h using 1
  · simp
    ring

/-- True Euclidean Hausdorff area of an affine graph patch, using its
orthonormal horizontal projection. -/
theorem r42_affineGraph_euclideanHausdorffMeasure (a b₁ b₂ : ℝ) (S : Set (Ambient 2)) :
    μHE[2] (r42AffineGraph a b₁ b₂ '' S) =
      ENNReal.ofReal (Real.sqrt (1+b₁^2+b₂^2)) * volume S := by
  let A := r42AffineGraphLinear b₁ b₂
  let T := IsometryEquiv.addLeft (a • r42Normal)
  have he : r42AffineGraph a b₁ b₂ '' S = T '' (A.toLinearMap '' S) := by
    rw [image_image]
    exact congrArg (· '' S) (funext (r42AffineGraph_eq_translate a b₁ b₂))
  rw [he]
  rw [T.isometry.euclideanHausdorffMeasure_image]
  have hD : A.toLinearMap.normDet = Real.sqrt (1+b₁^2+b₂^2) := r42AffineGraphLinear_normDet b₁ b₂
  simpa only [finrank_euclideanSpace_fin, hD] using
    A.toLinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume S

/-- The unit-normal affine face area equals the true Euclidean Hausdorff
measure restricted to the whole face. -/
theorem r42_affineFaceArea_eq_true_area (c : Space) (L : Space ≃ₗᵢ[ℝ] Space) :
    affineFaceArea c L = (μHE[2] : Measure Space).restrict (range (affineFaceEmbed c L)) := by
  have hA : (μHE[2] : Measure (Ambient 2)) = volume := by
    simpa only [finrank_euclideanSpace_fin] using
      (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := Ambient 2))
  unfold affineFaceArea
  rw [← hA, (isometry_affineFaceEmbed c L).map_euclideanHausdorffMeasure]

theorem continuous_r42AffineGraph (a b₁ b₂ : ℝ) :
    Continuous (r42AffineGraph a b₁ b₂) := by
  rw [show r42AffineGraph a b₁ b₂ = (fun x ↦ a • r42Normal + r42AffineGraphLinear b₁ b₂ x) from
    funext (r42AffineGraph_eq_translate a b₁ b₂)]
  exact continuous_const.add (r42AffineGraphLinear b₁ b₂).continuous

@[simp] theorem r42Horizontal_r42AffineGraph (a b₁ b₂ : ℝ) (x : Ambient 2) :
    r42Horizontal (r42AffineGraph a b₁ b₂ x) = x :=
  r42TracePoint_horizontal _ _

private theorem r42AffineGraph_normal (a b₁ b₂ : ℝ) (x : Ambient 2) :
    (r42AffineGraph a b₁ b₂ x) 2 = a + b₁*x 0 + b₂*x 1 :=
  r42TracePoint_normal _ _

theorem measurableEmbedding_r42AffineGraph (a b₁ b₂ : ℝ) :
    MeasurableEmbedding (r42AffineGraph a b₁ b₂) := by
  let B := r42AffineGraph a b₁ b₂
  have hb : LeftInverse r42Horizontal B := r42Horizontal_r42AffineGraph a b₁ b₂
  refine ⟨hb.injective, (continuous_r42AffineGraph a b₁ b₂).measurable, ?_⟩
  intro S hS
  have hImage : B '' S =
      {y | y 2 = a + b₁*(r42Horizontal y) 0 + b₂*(r42Horizontal y) 1} ∩ r42Horizontal ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨by rw [mem_ofPred_eq, hb x, r42AffineGraph_normal], ?_⟩
      change r42Horizontal (B x) ∈ S
      rwa [hb x]
    · rintro ⟨h₁,h₂⟩
      refine ⟨r42Horizontal y,h₂,?_⟩
      change r42TracePoint (r42Horizontal y) (a+b₁*(r42Horizontal y) 0+b₂*(r42Horizontal y) 1) = y
      rw [← show y 2 = a+b₁*(r42Horizontal y) 0+b₂*(r42Horizontal y) 1 from h₁]
      ext i
      fin_cases i <;> simp [r42TracePoint, r42Plate, r42Horizontal, r42Normal,
        EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  rw [hImage]
  exact (isClosed_eq (PiLp.continuous_apply 2 _ (2 : Fin 3))
    (by fun_prop)).measurableSet.inter (r42Horizontal.continuous.measurable hS)

/-- Push forward projected Lebesgue measure to the affine graph, weighted
by precisely its constant Jacobian. The target area is true Euclidean
Hausdorff measure, including its Lebesgue normalization. -/
theorem r42_affineGraphArea_restrict_eq_map (a b₁ b₂ : ℝ) (S : Set (Ambient 2)) :
    (μHE[2] : Measure Space).restrict (r42AffineGraph a b₁ b₂ '' S) =
      ENNReal.ofReal (Real.sqrt (1+b₁^2+b₂^2)) •
        (volume.restrict S).map (r42AffineGraph a b₁ b₂) := by
  let B := r42AffineGraph a b₁ b₂
  have hB := (continuous_r42AffineGraph a b₁ b₂).measurable
  ext V hV
  rw [Measure.restrict_apply hV, smul_apply, smul_eq_mul, Measure.map_apply hB hV,
    Measure.restrict_apply (hB hV)]
  have heq : V ∩ B '' S = B '' ((B ⁻¹' V) ∩ S) := by
    ext y
    constructor
    · rintro ⟨hy,x,hx,rfl⟩
      exact ⟨x,⟨hy,hx⟩,rfl⟩
    · rintro ⟨x,⟨h₁,h₂⟩,rfl⟩
      exact ⟨h₁,x,h₂,rfl⟩
  rw [heq]
  exact r42_affineGraph_euclideanHausdorffMeasure a b₁ b₂ _

/-- The orthonormal affine face derivative law on an affine graph patch
is the pushforward of horizontal Lebesgue measure weighted by the
actual inward derivative and the exact graph Jacobian. -/
theorem r42_affineFaceDerivativeMeasure_restrict_graph
    (a b₁ b₂ : ℝ) (c : Space) (L : Space ≃ₗᵢ[ℝ] Space)
    {S : Set (Ambient 2)} (hS : MeasurableSet S)
    (hFace : r42AffineGraph a b₁ b₂ '' S ⊆ range (affineFaceEmbed c L))
    {G : Space → ℝ} (hG : ContDiff ℝ 2 G) :
    let B := r42AffineGraph a b₁ b₂
    (affineFaceDerivativeMeasure c L G).restrict (B '' S) =
      ((volume.restrict S).withDensity (fun x ↦
        ENNReal.ofReal (Real.sqrt (1+b₁^2+b₂^2) * fderiv ℝ G (B x) (affineFaceNormal L)))).map B := by
  let B := r42AffineGraph a b₁ b₂
  let J := Real.sqrt (1+b₁^2+b₂^2)
  let d : Space → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (fderiv ℝ G y (affineFaceNormal L))
  have hB := measurableEmbedding_r42AffineGraph a b₁ b₂
  have hImage : MeasurableSet (B '' S) := hB.measurableSet_image.mpr hS
  have hdm : Measurable d := ((hG.fderiv_right (m := 1) (by norm_num)).clm_apply
    contDiff_const).continuous.measurable.ennreal_ofReal
  have hμ : (affineFaceArea c L).restrict (B '' S) =
      ENNReal.ofReal J • (volume.restrict S).map B := by
    rw [r42_affineFaceArea_eq_true_area, Measure.restrict_restrict hImage,
      inter_eq_left.mpr hFace, r42_affineGraphArea_restrict_eq_map]
  change ((affineFaceArea c L).withDensity d).restrict (B '' S) = _
  rw [restrict_withDensity hImage, hμ, withDensity_smul_measure, ← r42_map_withDensity_comp _ hB.measurable hdm,
    ← Measure.map_smul _ hB.measurable.aemeasurable, ← withDensity_smul _ (hdm.comp hB.measurable)]
  congr 2
  funext x
  exact (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm

#print axioms r42_affineGraphArea_restrict_eq_map
#print axioms r42_affineFaceDerivativeMeasure_restrict_graph

#print axioms r42_affineGraph_euclideanHausdorffMeasure
#print axioms r42_affineFaceArea_eq_true_area

end

end ABG4.Periodic
