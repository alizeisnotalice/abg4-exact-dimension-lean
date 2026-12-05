module

public import Harmonic.OutwardPotential
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic

/-!
# The flux density on an affine face

An orthogonal affine chart carries the horizontal measure to the face area.
For compactly supported tests, Green's identity on the positive side of the
chart identifies the distributional flux with the inward normal derivative.
-/

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Laplacian RealInnerProductSpace Topology

@[expose] public section

namespace Harmonic

noncomputable section

/-- Translate an orthogonal Euclidean chart by its origin. -/
def affineFaceChart {n : ℕ} (c : Ambient (n + 1))
    (L : Ambient (n + 1) ≃ₗᵢ[ℝ] Ambient (n + 1)) : Ambient (n + 1) ≃ₜ Ambient (n + 1) :=
  L.toHomeomorph.trans (Homeomorph.addLeft c)

@[simp] theorem affineFaceChart_apply {n : ℕ} (c : Ambient (n + 1))
    (L : Ambient (n + 1) ≃ₗᵢ[ℝ] Ambient (n + 1)) (x : Ambient (n + 1)) :
    affineFaceChart c L x = c + L x := rfl

/-- The inward unit normal of the positive side in the affine chart. -/
def affineFaceNormal {n : ℕ} (L : Ambient (n + 1) ≃ₗᵢ[ℝ] Ambient (n + 1)) :
    Ambient (n + 1) :=
  L (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n))

@[simp] theorem norm_affineFaceNormal {n : ℕ}
    (L : Ambient (n + 1) ≃ₗᵢ[ℝ] Ambient (n + 1)) : ‖affineFaceNormal L‖ = 1 := by
  rw [affineFaceNormal, L.norm_map]
  exact (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).norm_eq_one (Fin.last n)

/-- Any unit normal can be used as the final axis of an affine face chart. -/
theorem exists_affineFaceNormal_eq {n : ℕ} {v : Ambient (n + 1)} (hv : ‖v‖ = 1) :
    ∃ L : Ambient (n + 1) ≃ₗᵢ[ℝ] Ambient (n + 1), affineFaceNormal L = v := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let e := b (Fin.last n)
  let L := (Submodule.span ℝ {e - v})ᗮ.reflection
  exact ⟨L, Submodule.reflection_sub ((b.norm_eq_one _).trans hv.symm)⟩

/-- The affine chart on the horizontal plane. -/
def affineFaceEmbed {n : ℕ} (c : Ambient (n + 1))
    (L : Ambient (n + 1) ≃ₗᵢ[ℝ] Ambient (n + 1)) (p : Ambient n) : Ambient (n + 1) :=
  affineFaceChart c L (planeEmbed p)

/-- Euclidean area on the affine plane, with unit normalization in orthonormal coordinates. -/
def affineFaceArea {n : ℕ} (c : Ambient (n + 1))
    (L : Ambient (n + 1) ≃ₗᵢ[ℝ] Ambient (n + 1)) : Measure (Ambient (n + 1)) :=
  (volume : Measure (Ambient n)).map (affineFaceEmbed c L)

theorem affineFaceChart_measurePreserving {n : ℕ} (c : Ambient (n + 1))
    (L : Ambient (n + 1) ≃ₗᵢ[ℝ] Ambient (n + 1)) :
    MeasurePreserving (affineFaceChart c L) volume volume :=
  (measurePreserving_add_left volume c).comp L.measurePreserving

theorem affineFaceChart_inner_normal {n : ℕ} (c : Ambient (n + 1))
    (L : Ambient (n + 1) ≃ₗᵢ[ℝ] Ambient (n + 1)) (x : Ambient (n + 1)) :
    ⟪affineFaceChart c L x - c, affineFaceNormal L⟫_ℝ = planarHeight x := by
  rw [affineFaceChart_apply, add_comm c, add_sub_cancel_right, affineFaceNormal,
    L.inner_map_map, real_inner_comm (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n)) x,
    EuclideanSpace.basisFun_inner]
  rfl

theorem affineFaceEmbed_inner_normal {n : ℕ} (c : Ambient (n + 1))
    (L : Ambient (n + 1) ≃ₗᵢ[ℝ] Ambient (n + 1)) (p : Ambient n) :
    ⟪affineFaceEmbed c L p - c, affineFaceNormal L⟫_ℝ = 0 := by
  rw [affineFaceEmbed, affineFaceChart_inner_normal, planarHeight, planeEmbed]
  simp only [Fin.snoc_last]

theorem isometry_planeEmbed {n : ℕ} : Isometry (@planeEmbed n) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_castSucc]
  simp [planeEmbed]

theorem isometry_affineFaceEmbed {n : ℕ} (c : Ambient (n + 1))
    (L : Ambient (n + 1) ≃ₗᵢ[ℝ] Ambient (n + 1)) : Isometry (affineFaceEmbed c L) := by
  apply Isometry.of_dist_eq
  intro x y
  change dist (c + L (planeEmbed x)) (c + L (planeEmbed y)) = dist x y
  rw [dist_add_left, L.dist_map, isometry_planeEmbed.dist_eq]

theorem isFiniteMeasureOnCompacts_affineFaceArea {n : ℕ} (c : Ambient (n + 1))
    (L : Ambient (n + 1) ≃ₗᵢ[ℝ] Ambient (n + 1)) :
    IsFiniteMeasureOnCompacts (affineFaceArea c L) := by
  refine ⟨fun K hK => ?_⟩
  let he := isometry_affineFaceEmbed c L
  rw [affineFaceArea, Measure.map_apply he.continuous.measurable hK.measurableSet]
  exact (he.isClosedEmbedding.isCompact_preimage hK).measure_lt_top

private theorem fderiv_comp_affineFaceChart {n : ℕ}
    (c : Ambient (n + 1)) (L : Ambient (n + 1) ≃ₗᵢ[ℝ] Ambient (n + 1))
    {g : Ambient (n + 1) → ℝ} (x v : Ambient (n + 1))
    (hg : DifferentiableAt ℝ g (affineFaceChart c L x)) :
    fderiv ℝ (g ∘ affineFaceChart c L) x v =
      fderiv ℝ g (affineFaceChart c L x) (L v) := by
  have he : HasFDerivAt (affineFaceChart c L) L.toContinuousLinearEquiv.toContinuousLinearMap x :=
    (L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).const_add c
  rw [(hg.hasFDerivAt.comp x he).fderiv]
  rfl

private theorem laplacian_comp_affineFaceChart {n : ℕ}
    (c : Ambient (n + 1)) (L : Ambient (n + 1) ≃ₗᵢ[ℝ] Ambient (n + 1))
    (g : Ambient (n + 1) → ℝ) (x : Ambient (n + 1)) :
    (Δ (g ∘ affineFaceChart c L)) x = (Δ g) (affineFaceChart c L x) := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let e := L.toContinuousLinearEquiv
  have he := e.iteratedFDerivWithin_comp_right (s := (univ : Set (Ambient (n + 1))))
    (fun z => g (c + z)) uniqueDiffOn_univ (x := x) (mem_univ _) 2
  simp only [preimage_univ, iteratedFDerivWithin_univ] at he
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ (b.map L)]
  simp only
  apply Finset.sum_congr rfl
  intro i _
  change iteratedFDeriv ℝ 2 ((fun z => g (c + z)) ∘ e) x ![b i, b i] = _
  rw [he, iteratedFDeriv_comp_add_left]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousLinearEquiv.coe_coe]
  congr 1
  funext j
  fin_cases j <;> rfl

private theorem eventuallyEq_zero_of_notMem_tsupport {n : ℕ} {g : Ambient n → ℝ}
    {x : Ambient n} (hx : x ∉ tsupport g) : g =ᶠ[𝓝 x] 0 :=
  (show ∀ᶠ y in 𝓝 x, y ∉ tsupport g from
    (show IsClosed (tsupport g) from isClosed_closure).isOpen_compl.mem_nhds hx).mono
    fun _ hy => image_eq_zero_of_notMem_tsupport hy

private theorem fderiv_eq_zero_of_notMem_tsupport {n : ℕ} {g : Ambient n → ℝ}
    {x : Ambient n} (hx : x ∉ tsupport g) : fderiv ℝ g x = 0 := by
  rw [(eventuallyEq_zero_of_notMem_tsupport hx).fderiv_eq]
  simp

private theorem laplacian_eq_zero_of_notMem_tsupport {n : ℕ} {g : Ambient n → ℝ}
    {x : Ambient n} (hx : x ∉ tsupport g) : (Δ g) x = 0 := by
  rw [(laplacian_congr_nhds (eventuallyEq_zero_of_notMem_tsupport hx)).eq_of_nhds]
  change (Δ (fun _ : Ambient n => (0 : ℝ))) x = 0
  rw [laplacian_const]
  rfl

private def faceDirectional {d : ℕ} (f : Ambient d → ℝ) (v : Ambient d) (z : Ambient d) : ℝ :=
  fderiv ℝ f z v

private theorem faceDirectional_contDiff {d : ℕ} {f : Ambient d → ℝ} (hf : ContDiff ℝ 2 f)
    (v : Ambient d) : ContDiff ℝ 1 (faceDirectional f v) :=
  (hf.fderiv_right (by norm_num)).clm_apply contDiff_const

private theorem faceDirectional_faceDirectional {d : ℕ} {f : Ambient d → ℝ}
    (hf : ContDiff ℝ 2 f) (v z : Ambient d) :
    fderiv ℝ (faceDirectional f v) z v = iteratedFDeriv ℝ 2 f z ![v,v] := by
  have h₁ : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  unfold faceDirectional
  rw [fderiv_clm_apply (h₁.differentiable one_ne_zero z) (differentiableAt_const v),
    iteratedFDeriv_two_apply]
  simp

private def faceGreenComponent {d : ℕ} (g φ : Ambient d → ℝ) (v : Ambient d) (z : Ambient d) : ℝ :=
  g z * faceDirectional φ v z - φ z * faceDirectional g v z

private theorem faceGreenComponent_contDiff {d : ℕ} {g φ : Ambient d → ℝ}
    (hg : ContDiff ℝ 2 g) (hφ : ContDiff ℝ 2 φ) (v : Ambient d) :
    ContDiff ℝ 1 (faceGreenComponent g φ v) :=
  ((hg.of_le (by norm_num)).mul (faceDirectional_contDiff hφ v)).sub
    ((hφ.of_le (by norm_num)).mul (faceDirectional_contDiff hg v))

private theorem faceGreenComponent_hasCompactSupport {d : ℕ} {g φ : Ambient d → ℝ}
    (hφc : HasCompactSupport φ) (v : Ambient d) :
    HasCompactSupport (faceGreenComponent g φ v) :=
  (hφc.fderiv_apply ℝ v).mul_left.sub hφc.mul_right

private theorem fderiv_faceGreenComponent {d : ℕ} {g φ : Ambient d → ℝ}
    (hg : ContDiff ℝ 2 g) (hφ : ContDiff ℝ 2 φ) (v z : Ambient d) :
    fderiv ℝ (faceGreenComponent g φ v) z v =
      g z * iteratedFDeriv ℝ 2 φ z ![v,v] - φ z * iteratedFDeriv ℝ 2 g z ![v,v] := by
  have hG := (hg.differentiable (by norm_num) z).hasFDerivAt
  have hP := (hφ.differentiable (by norm_num) z).hasFDerivAt
  have hG' := ((faceDirectional_contDiff hg v).differentiable one_ne_zero z).hasFDerivAt
  have hP' := ((faceDirectional_contDiff hφ v).differentiable one_ne_zero z).hasFDerivAt
  have hF := ((hG.mul hP').sub (hP.mul hG')).fderiv
  change fderiv ℝ (faceGreenComponent g φ v) z = _ at hF
  rw [hF]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul,
    faceDirectional_faceDirectional hφ, faceDirectional_faceDirectional hg]
  unfold faceDirectional
  ring

private theorem sum_fderiv_faceGreenComponent {d : ℕ} {g φ : Ambient d → ℝ}
    (hg : ContDiff ℝ 2 g) (hφ : ContDiff ℝ 2 φ) (z : Ambient d) :
    (∑ i : Fin d, fderiv ℝ (faceGreenComponent g φ (EuclideanSpace.basisFun (Fin d) ℝ i))
      z (EuclideanSpace.basisFun (Fin d) ℝ i)) = g z * (Δ φ) z - φ z * (Δ g) z := by
  simp only [fderiv_faceGreenComponent hg hφ, laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin d) ℝ), Finset.sum_sub_distrib, ← Finset.mul_sum]

private def axisLine {n : ℕ} (i : Fin (n + 1)) (p : Fin n → ℝ) (t : ℝ) :
    Ambient (n + 1) :=
  WithLp.toLp 2 (Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) i t p)

private theorem axisLine_eq {n : ℕ} (i : Fin (n + 1)) (p : Fin n → ℝ) (t : ℝ) :
    axisLine i p t = axisLine i p 0 + t • EuclideanSpace.basisFun (Fin (n + 1)) ℝ i := by
  apply WithLp.ofLp_injective 2
  funext j
  refine (i.forall_iff_succAbove
    (P := fun j => (axisLine i p t).ofLp j =
      (axisLine i p 0 + t • EuclideanSpace.basisFun (Fin (n + 1)) ℝ i).ofLp j)).2
    ⟨?_, fun k => ?_⟩ j
  · simp [axisLine, EuclideanSpace.basisFun_apply]
  · simp [axisLine, EuclideanSpace.basisFun_apply, Fin.succAbove_ne]

private theorem isometry_axisLine {n : ℕ} (i : Fin (n + 1)) (p : Fin n → ℝ) :
    Isometry (axisLine i p) := by
  refine Isometry.of_dist_eq fun t u => ?_
  rw [axisLine_eq i p t, axisLine_eq i p u]
  simp [dist_eq_norm, ← sub_smul, norm_smul]

private theorem contDiff_axisLine {n : ℕ} (i : Fin (n + 1)) (p : Fin n → ℝ) :
    ContDiff ℝ 1 (axisLine i p) := by
  rw [funext (axisLine_eq i p)]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

private theorem deriv_comp_axisLine {n : ℕ} {f : Ambient (n + 1) → ℝ}
    (hf : ContDiff ℝ 1 f) (i : Fin (n + 1)) (p : Fin n → ℝ) (t : ℝ) :
    deriv (f ∘ axisLine i p) t =
      fderiv ℝ f (axisLine i p t) (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) := by
  have hline : HasDerivAt (axisLine i p) (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i) t := by
    rw [funext (axisLine_eq i p)]
    simpa only [id_eq, one_smul] using
      (((hasDerivAt_id t).smul_const (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)).const_add
        (axisLine i p 0))
  exact (((hf.differentiable one_ne_zero) (axisLine i p t)).hasFDerivAt.comp_hasDerivAt t hline).deriv

private def axisEquiv {n : ℕ} (i : Fin (n + 1)) :
    ℝ × (Fin n → ℝ) ≃ᵐ Ambient (n + 1) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm.trans
    (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ))

private theorem measurePreserving_axisEquiv {n : ℕ} (i : Fin (n + 1)) :
    MeasurePreserving (axisEquiv i) ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
      (volume : Measure (Ambient (n + 1))) :=
  (PiLp.volume_preserving_toLp (Fin (n + 1))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm _)

private theorem axisEquiv_apply {n : ℕ} (i : Fin (n + 1)) (t : ℝ) (p : Fin n → ℝ) :
    axisEquiv i (t, p) = axisLine i p t := rfl

private theorem integral_fderiv_basis_upperHalfSpace {n : ℕ} (i : Fin (n + 1))
    {f : Ambient (n + 1) → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    (∫ z in upperHalfSpace n, fderiv ℝ f z (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)) =
      if i = Fin.last n then -(∫ p : Ambient n, f (planeEmbed p)) else 0 := by
  classical
  let D (z : Ambient (n + 1)) := fderiv ℝ f z (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)
  let k := (upperHalfSpace n).indicator D
  have hD : Integrable D :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply _ _)
  have hk : Integrable k := hD.indicator (isOpen_upperHalfSpace n).measurableSet
  have hE := measurePreserving_axisEquiv i
  have hFubini :
      (∫ z in upperHalfSpace n, D z) = ∫ p : Fin n → ℝ, ∫ t : ℝ, k (axisLine i p t) := by
    calc
      _ = ∫ z, k z := (integral_indicator (isOpen_upperHalfSpace n).measurableSet).symm
      _ = ∫ q, k (axisEquiv i q) ∂(volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)) :=
        (hE.integral_comp' k).symm
      _ = ∫ p : Fin n → ℝ, ∫ t : ℝ, k (axisEquiv i (t, p)) :=
        integral_prod_symm (fun q => k (axisEquiv i q)) (hE.integrable_comp_of_integrable hk)
      _ = _ := by simp only [axisEquiv_apply]
  change (∫ z in upperHalfSpace n, D z) = _
  rw [hFubini]
  have hcs (p : Fin n → ℝ) : HasCompactSupport (f ∘ axisLine i p) :=
    hc.comp_isClosedEmbedding (isometry_axisLine i p).isClosedEmbedding
  have hcd (p : Fin n → ℝ) : ContDiff ℝ 1 (f ∘ axisLine i p) :=
    hf.comp (contDiff_axisLine i p)
  by_cases hi : i = Fin.last n
  · subst i
    rw [ite_eq_left rfl]
    have hs (p : Fin n → ℝ) :
        (∫ t : ℝ, k (axisLine (Fin.last n) p t)) = -f (planeEmbed (WithLp.toLp 2 p)) := by
      have hind (t : ℝ) : k (axisLine (Fin.last n) p t) =
          (Ioi 0).indicator (deriv (f ∘ axisLine (Fin.last n) p)) t := by
        have hm : axisLine (Fin.last n) p t ∈ upperHalfSpace n ↔ t ∈ Ioi (0 : ℝ) := by
          simp [axisLine, upperHalfSpace]
        change (upperHalfSpace n).indicator D (axisLine (Fin.last n) p t) = _
        rw [indicator_apply, indicator_apply, hm, deriv_comp_axisLine hf]
      simp_rw [hind, integral_indicator measurableSet_Ioi]
      rw [HasCompactSupport.integral_Ioi_deriv_eq (hcd p) (hcs p)]
      simp [axisLine, planeEmbed]
    simp_rw [hs, integral_neg]
    congr 1
    exact (PiLp.volume_preserving_toLp (Fin n)).integral_comp'
      (f := MeasurableEquiv.toLp 2 (Fin n → ℝ)) (fun x => f (planeEmbed x))
  · rw [ite_eq_right hi]
    have hs (p : Fin n → ℝ) : (∫ t : ℝ, k (axisLine i p t)) = 0 := by
      obtain ⟨j, hj⟩ : ∃ j : Fin n, i.succAbove j = Fin.last n :=
        Fin.exists_succAbove_eq (fun h => hi h.symm)
      have hm (t : ℝ) : axisLine i p t ∈ upperHalfSpace n ↔ 0 < p j := by
        change (0 < (axisLine i p t).ofLp (Fin.last n)) ↔ 0 < p j
        rw [← hj]
        simp [axisLine]
      by_cases hp : 0 < p j
      · have hind (t : ℝ) : k (axisLine i p t) = deriv (f ∘ axisLine i p) t := by
          simp only [k, indicator_of_mem ((hm t).mpr hp), D, deriv_comp_axisLine hf]
        simp_rw [hind]
        exact integral_eq_zero_of_hasDerivAt_of_integrable
          (fun t => ((hcd p).differentiable one_ne_zero t).hasDerivAt)
          (((hcd p).continuous_deriv le_rfl).integrable_of_hasCompactSupport (hcs p).deriv)
          ((hcd p).continuous.integrable_of_hasCompactSupport (hcs p))
      · have hind (t : ℝ) : k (axisLine i p t) = 0 :=
          indicator_of_notMem (fun h => hp ((hm t).mp h)) D
        simp_rw [hind, integral_zero]
    simp_rw [hs, integral_zero]

/-- The integral of the divergence of a compactly supported (C^1) vector field over a
standard upper half-space is its outward flux through the coordinate plane. -/
theorem integral_divergence_upperHalfSpace {n : ℕ}
    (F : Fin (n + 1) → Ambient (n + 1) → ℝ)
    (hF : ∀ i, ContDiff ℝ 1 (F i)) (hc : ∀ i, HasCompactSupport (F i)) :
    (∫ z in upperHalfSpace n, ∑ i, fderiv ℝ (F i) z (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)) =
      -(∫ p : Ambient n, F (Fin.last n) (planeEmbed p)) := by
  have hI (i : Fin (n + 1)) :
      IntegrableOn (fun z => fderiv ℝ (F i) z (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i))
        (upperHalfSpace n) :=
    (((hF i).continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hc i).fderiv_apply _ _) |>.integrableOn
  rw [integral_finsetSum _ (fun i _ => hI i)]
  simp only [integral_fderiv_basis_upperHalfSpace _ (hF _) (hc _)]
  simp


section MeasureDetermination

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

private theorem measure_compact_le_of_smooth_test_eq {μ ν : Measure E}
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hTest : ∀ φ : E → ℝ, ContDiff ℝ 3 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, φ x ∂μ) = ∫ x, φ x ∂ν) : μ K ≤ ν K := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  by_contra! hlt
  obtain ⟨W, hKW, hW, hνW⟩ := hK.exists_isOpen_lt_of_lt (μ := ν) (μ K) hlt
  obtain ⟨V, hV, hKV, hVsub, hVcompact⟩ :=
    exists_open_between_and_isCompact_closure hK (hU.inter hW) (subset_inter hKU hKW)
  obtain ⟨φ, hφ, hφ01, hφV, hφK⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := 3) hV hK.isClosed hKV
  have hφc : HasCompactSupport φ := by
    simpa only [HasCompactSupport, tsupport, hφV] using hVcompact
  have hφU : tsupport φ ⊆ U := by
    simpa only [tsupport, hφV] using hVsub.trans inter_subset_left
  have hφ0 (x : E) : 0 ≤ φ x := (hφ01 (mem_range_self x)).1
  have hφ1 (x : E) : φ x ≤ 1 := (hφ01 (mem_range_self x)).2
  have hφeq : (∫⁻ x, ENNReal.ofReal (φ x) ∂μ) = ∫⁻ x, ENNReal.ofReal (φ x) ∂ν := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hφ.continuous.integrable_of_hasCompactSupport hφc)
        (Eventually.of_forall hφ0),
      ← ofReal_integral_eq_lintegral_ofReal (hφ.continuous.integrable_of_hasCompactSupport hφc)
        (Eventually.of_forall hφ0), hTest φ hφ hφc hφU]
  have hLower : μ K ≤ ∫⁻ x, ENNReal.ofReal (φ x) ∂μ := by
    calc
      μ K = ∫⁻ x, K.indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ := by
        rw [lintegral_indicator hK.isClosed.measurableSet, lintegral_const, Measure.restrict_apply_univ, one_mul]
      _ ≤ _ := lintegral_mono fun x => by
        by_cases hx : x ∈ K
        · simp [indicator_of_mem hx, (hφK x).mp hx]
        · simp [indicator_of_notMem hx]
  have hUpper : (∫⁻ x, ENNReal.ofReal (φ x) ∂ν) ≤ ν V := by
    calc
      _ ≤ ∫⁻ x, V.indicator (fun _ => (1 : ℝ≥0∞)) x ∂ν := lintegral_mono fun x => by
        by_cases hx : x ∈ V
        · rw [indicator_of_mem hx, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (hφ1 x)
        · have hx' : x ∉ support φ := by rwa [hφV]
          simp [indicator_of_notMem hx, notMem_support.mp hx']
      _ = ν V := by rw [lintegral_indicator hV.measurableSet, lintegral_const,
        Measure.restrict_apply_univ, one_mul]
  have hVW : V ⊆ W := subset_closure.trans (hVsub.trans inter_subset_right)
  exact (hLower.trans (hφeq.le.trans (hUpper.trans (measure_mono hVW)))).not_gt hνW

/-- Smooth compactly supported tests inside `U` determine the restriction to `U` of
locally finite Borel measures on a finite-dimensional real normed space. -/
theorem restrict_eq_of_integral_contDiff_eq_on_open {μ ν : Measure E}
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    {U : Set E} (hU : IsOpen U)
    (hTest : ∀ φ : E → ℝ, ContDiff ℝ 3 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x, φ x ∂μ) = ∫ x, φ x ∂ν) : μ.restrict U = ν.restrict U := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  have hcompact (K : Set E) (hK : IsCompact K) (hKU : K ⊆ U) : μ K = ν K :=
    le_antisymm (measure_compact_le_of_smooth_test_eq hU hK hKU hTest)
      (measure_compact_le_of_smooth_test_eq hU hK hKU (fun φ a b c => (hTest φ a b c).symm))
  ext S hS
  rw [Measure.restrict_apply hS, Measure.restrict_apply hS,
    (hS.inter hU.measurableSet).measure_eq_iSup_isCompact μ,
    (hS.inter hU.measurableSet).measure_eq_iSup_isCompact ν]
  exact iSup_congr fun K => iSup_congr fun hKS => iSup_congr fun hK =>
    hcompact K hK (hKS.trans inter_subset_right)


end MeasureDetermination

/-- A differentiable function vanishing at the base point cannot have a negative
directional derivative along a ray on which its values are eventually nonnegative. -/
theorem fderiv_apply_nonneg_of_eventually_nonneg_ray
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x n : E} (hg : DifferentiableAt ℝ g x) (hzero : g x = 0)
    (hnonneg : ∀ᶠ t : ℝ in 𝓝[Ioi 0] 0, 0 ≤ g (x + t • n)) :
    0 ≤ fderiv ℝ g x n := by
  have hline : HasDerivAt (fun t : ℝ => x + t • n) n 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const n).const_add x
  have hderiv : HasDerivAt (fun t : ℝ => g (x + t • n)) (fderiv ℝ g x n) 0 :=
    hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  apply ge_of_tendsto hderiv.tendsto_slope_zero_right
  have hpos : ∀ᶠ t : ℝ in 𝓝[Ioi 0] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [hnonneg, hpos] with t ht htpos
  simp only [zero_add, zero_smul, add_zero, hzero, sub_zero, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr htpos.le) ht


/-- Green's formula for a function extended by zero below the horizontal plane.
The continuation is harmonic on the part of the positive side seen by the test. -/
theorem integral_laplacian_mul_eq_inwardDerivative_plane {n : ℕ} {V : Set (Ambient (n + 1))}
    {u g φ : Ambient (n + 1) → ℝ} (hg : ContDiff ℝ 2 g) (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (hφV : tsupport φ ⊆ V)
    (hProfile : ∀ᵐ z ∂volume, z ∈ V → u z = (upperHalfSpace n).indicator g z)
    (hPlate : ∀ p : Ambient n, planeEmbed p ∈ V → g (planeEmbed p) = 0)
    (hHarm : ∀ z ∈ V, z ∈ upperHalfSpace n → (Δ g) z = 0) :
    (∫ z, (Δ φ) z * u z) =
      ∫ p : Ambient n, φ (planeEmbed p) *
        fderiv ℝ g (planeEmbed p) (EuclideanSpace.basisFun (Fin (n + 1)) ℝ (Fin.last n)) := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let F (i : Fin (n + 1)) := faceGreenComponent g φ (b i)
  have hDiv := integral_divergence_upperHalfSpace F
    (fun i => faceGreenComponent_contDiff hg hφ (b i))
    (fun i => faceGreenComponent_hasCompactSupport hφc (b i))
  change (∫ z in upperHalfSpace n, ∑ i, fderiv ℝ (faceGreenComponent g φ (b i)) z (b i)) =
    -(∫ p : Ambient n, F (Fin.last n) (planeEmbed p)) at hDiv
  dsimp only [b] at hDiv
  simp_rw [sum_fderiv_faceGreenComponent hg hφ] at hDiv
  calc
    _ = ∫ z in upperHalfSpace n, g z * (Δ φ) z - φ z * (Δ g) z := by
      rw [← integral_indicator (isOpen_upperHalfSpace n).measurableSet]
      apply integral_congr_ae
      filter_upwards [hProfile] with z hz
      by_cases ht : z ∈ tsupport φ
      · rw [hz (hφV ht)]
        by_cases hpos : z ∈ upperHalfSpace n
        · rw [indicator_of_mem hpos, indicator_of_mem hpos, hHarm z (hφV ht) hpos,
            mul_zero, sub_zero, mul_comm]
        · rw [indicator_of_notMem hpos, indicator_of_notMem hpos, mul_zero]
      · by_cases hpos : z ∈ upperHalfSpace n
        · rw [indicator_of_mem hpos, laplacian_eq_zero_of_notMem_tsupport ht,
            image_eq_zero_of_notMem_tsupport ht]
          simp
        · rw [indicator_of_notMem hpos, laplacian_eq_zero_of_notMem_tsupport ht, zero_mul]
    _ = -(∫ p : Ambient n, F (Fin.last n) (planeEmbed p)) := hDiv
    _ = _ := by
      rw [← integral_neg]
      apply integral_congr_ae
      refine ae_of_all _ fun p => ?_
      change -(g (planeEmbed p) * faceDirectional φ (b (Fin.last n)) (planeEmbed p) -
        φ (planeEmbed p) * faceDirectional g (b (Fin.last n)) (planeEmbed p)) = _
      by_cases ht : planeEmbed p ∈ tsupport φ
      · rw [hPlate p (hφV ht), zero_mul, zero_sub, neg_neg]
        rfl
      · simp only [faceDirectional, fderiv_eq_zero_of_notMem_tsupport ht,
          zero_apply, image_eq_zero_of_notMem_tsupport ht, mul_zero,
          zero_mul, sub_self, neg_zero]

/-- Green's formula in an affine orthogonal chart. The zero extension is only assumed
almost everywhere on the open region that contains the support of the test. -/
theorem integral_laplacian_mul_eq_inwardDerivative_affineFace {n : ℕ}
    (c : Ambient (n + 1)) (L : Ambient (n + 1) ≃ₗᵢ[ℝ] Ambient (n + 1))
    {V : Set (Ambient (n + 1))} {u g φ : Ambient (n + 1) → ℝ}
    (hg : ContDiff ℝ 2 g) (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (hφV : tsupport φ ⊆ V)
    (hProfile : ∀ᵐ z ∂volume, z ∈ V →
      u z = {w | 0 < ⟪w - c, affineFaceNormal L⟫_ℝ}.indicator g z)
    (hPlate : ∀ z ∈ V, ⟪z - c, affineFaceNormal L⟫_ℝ = 0 → g z = 0)
    (hHarm : ∀ z ∈ V, 0 < ⟪z - c, affineFaceNormal L⟫_ℝ → (Δ g) z = 0) :
    (∫ z, (Δ φ) z * u z) =
      ∫ p : Ambient n, φ (affineFaceEmbed c L p) *
        fderiv ℝ g (affineFaceEmbed c L p) (affineFaceNormal L) := by
  let e := affineFaceChart c L
  let V' := e ⁻¹' V
  let H := {w | 0 < ⟪w - c, affineFaceNormal L⟫_ℝ}
  have heC : ContDiff ℝ 2 (e : Ambient (n + 1) → Ambient (n + 1)) :=
    contDiff_const.add L.toContinuousLinearEquiv.contDiff
  have heμ := affineFaceChart_measurePreserving c L
  have hPos (x : Ambient (n + 1)) : e x ∈ H ↔ x ∈ upperHalfSpace n := by
    change 0 < ⟪e x - c, affineFaceNormal L⟫_ℝ ↔ 0 < planarHeight x
    rw [affineFaceChart_inner_normal]
  have hProfile' : ∀ᵐ x ∂volume, x ∈ V' →
      (u ∘ e) x = (upperHalfSpace n).indicator (g ∘ e) x := by
    filter_upwards [heμ.quasiMeasurePreserving.tendsto_ae.eventually hProfile] with x hx hxV
    change u (e x) = _
    rw [hx hxV]
    by_cases h : x ∈ upperHalfSpace n
    · rw [indicator_of_mem (hPos x |>.mpr h), indicator_of_mem h]
      rfl
    · rw [indicator_of_notMem (fun h' => h (hPos x |>.mp h')), indicator_of_notMem h]
  have hPlate' (p : Ambient n) (hp : planeEmbed p ∈ V') : (g ∘ e) (planeEmbed p) = 0 :=
    hPlate (affineFaceEmbed c L p) hp (affineFaceEmbed_inner_normal c L p)
  have hHarm' (x : Ambient (n + 1)) (hx : x ∈ V') (hPos' : x ∈ upperHalfSpace n) :
      (Δ (g ∘ e)) x = 0 := by
    rw [laplacian_comp_affineFaceChart]
    exact hHarm (e x) hx (hPos x |>.mpr hPos')
  have hφV' : tsupport (φ ∘ e) ⊆ V' := by
    rw [tsupport_comp_eq_preimage]
    exact preimage_mono hφV
  have hGreen := integral_laplacian_mul_eq_inwardDerivative_plane
    (hg.comp heC) (hφ.comp heC) (hφc.comp_homeomorph e) hφV' hProfile' hPlate' hHarm'
  calc
    _ = ∫ x, (Δ (φ ∘ e)) x * (u ∘ e) x := by
      dsimp only [e]
      simp_rw [laplacian_comp_affineFaceChart]
      exact (heμ.integral_comp e.measurableEmbedding (fun z => (Δ φ) z * u z)).symm
    _ = _ := by
      rw [hGreen]
      apply integral_congr_ae
      refine ae_of_all _ fun p => ?_
      simp only [Function.comp_apply]
      rw [fderiv_comp_affineFaceChart c L _ _ (hg.differentiable (by norm_num) _)]
      rfl

/-- The derivative read from a continuation is the one-sided inward derivative of the
original profile on the affine plane. -/
theorem hasDerivWithinAt_affineFace_inward_of_eqOn {n : ℕ}
    (c : Ambient (n + 1)) (L : Ambient (n + 1) ≃ₗᵢ[ℝ] Ambient (n + 1))
    {V : Set (Ambient (n + 1))} (hV : IsOpen V) {x : Ambient (n + 1)} (hx : x ∈ V)
    (hPlate : ⟪x - c, affineFaceNormal L⟫_ℝ = 0) {u g : Ambient (n + 1) → ℝ}
    (hg : DifferentiableAt ℝ g x)
    (hAgree : EqOn g u (V ∩ {z | 0 ≤ ⟪z - c, affineFaceNormal L⟫_ℝ})) :
    HasDerivWithinAt (fun t : ℝ => u (x + t • affineFaceNormal L))
      (fderiv ℝ g x (affineFaceNormal L)) (Ici 0) 0 := by
  let v := affineFaceNormal L
  have hLine : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hDeriv : HasDerivAt (fun t : ℝ => g (x + t • v)) (fderiv ℝ g x v) 0 :=
    hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine (by simp)
  apply hDeriv.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ self_mem_Ici
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ V :=
    hLine.continuousAt.tendsto (hV.mem_nhds (by simpa using hx))
  filter_upwards [hNear.filter_mono nhdsWithin_le_nhds,
    (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[Ici 0] 0, 0 ≤ t)] with t ht ht0
  have hHeight : ⟪x + t • v - c, v⟫_ℝ = t := by
    rw [add_sub_right_comm, inner_add_left, (show ⟪x - c, v⟫_ℝ = 0 from hPlate),
      zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_affineFaceNormal,
      one_pow, mul_one]
  have hSide : 0 ≤ ⟪x + t • v - c, v⟫_ℝ := by
    rw [hHeight]
    exact ht0
  exact (hAgree ⟨ht, hSide⟩).symm

/-- Surface measure on the chart plane weighted by the nonnegative inward derivative. -/
def affineFaceDerivativeMeasure {n : ℕ} (c : Ambient (n + 1))
    (L : Ambient (n + 1) ≃ₗᵢ[ℝ] Ambient (n + 1)) (g : Ambient (n + 1) → ℝ) :
    Measure (Ambient (n + 1)) :=
  (affineFaceArea c L).withDensity (fun z => ENNReal.ofReal (fderiv ℝ g z (affineFaceNormal L)))

theorem isFiniteMeasureOnCompacts_affineFaceDerivativeMeasure {n : ℕ} (c : Ambient (n + 1))
    (L : Ambient (n + 1) ≃ₗᵢ[ℝ] Ambient (n + 1)) {g : Ambient (n + 1) → ℝ}
    (hg : ContDiff ℝ 2 g) : IsFiniteMeasureOnCompacts (affineFaceDerivativeMeasure c L g) := by
  let μ := affineFaceArea c L
  let d (z : Ambient (n + 1)) := fderiv ℝ g z (affineFaceNormal L)
  let := isFiniteMeasureOnCompacts_affineFaceArea c L
  have hd : Continuous d := ((hg.fderiv_right (m := 1) (by norm_num)).clm_apply
    contDiff_const).continuous
  refine ⟨fun S hS => ?_⟩
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hd.continuousOn
  have hle : ∀ᵐ z ∂μ.restrict S, ENNReal.ofReal (d z) ≤ ENNReal.ofReal M := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with z hz
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs] using hM z hz))
  change μ.withDensity (fun z => ENNReal.ofReal (d z)) S < ⊤
  rw [withDensity_apply _ hS.measurableSet]
  refine (lintegral_mono_ae hle).trans_lt ?_
  rw [lintegral_const, Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS.measure_lt_top

/-- A positive distributional Laplacian agrees locally with the affine surface measure
weighted by the inward derivative of the positive-side continuation. -/
theorem restrict_eq_affineFaceDerivativeMeasure_of_distributionalFlux {n : ℕ}
    (c : Ambient (n + 1)) (L : Ambient (n + 1) ≃ₗᵢ[ℝ] Ambient (n + 1))
    {V : Set (Ambient (n + 1))} (hV : IsOpen V)
    (μ : Measure (Ambient (n + 1))) [IsFiniteMeasureOnCompacts μ]
    {u g : Ambient (n + 1) → ℝ} (hg : ContDiff ℝ 2 g)
    (hDistribution : ∀ {φ : Ambient (n + 1) → ℝ}, ContDiff ℝ 3 φ →
      HasCompactSupport φ → tsupport φ ⊆ V →
        (∫ z, φ z ∂μ) = ∫ z, (Δ φ) z * u z)
    (hProfile : ∀ᵐ z ∂volume, z ∈ V →
      u z = {w | 0 < ⟪w - c, affineFaceNormal L⟫_ℝ}.indicator g z)
    (hPlate : ∀ z ∈ V, ⟪z - c, affineFaceNormal L⟫_ℝ = 0 → g z = 0)
    (hHarm : ∀ z ∈ V, 0 < ⟪z - c, affineFaceNormal L⟫_ℝ → (Δ g) z = 0)
    (hNormal : ∀ z ∈ V, ⟪z - c, affineFaceNormal L⟫_ℝ = 0 →
      0 ≤ fderiv ℝ g z (affineFaceNormal L)) :
    μ.restrict V = (affineFaceDerivativeMeasure c L g).restrict V := by
  let d (z : Ambient (n + 1)) := fderiv ℝ g z (affineFaceNormal L)
  have hd : Continuous d := ((hg.fderiv_right (m := 1) (by norm_num)).clm_apply
    contDiff_const).continuous
  let := isFiniteMeasureOnCompacts_affineFaceDerivativeMeasure c L hg
  apply restrict_eq_of_integral_contDiff_eq_on_open hV
  intro φ hφ hφc hφV
  rw [hDistribution hφ hφc hφV,
    integral_laplacian_mul_eq_inwardDerivative_affineFace c L hg
      (hφ.of_le (by norm_num)) hφc hφV hProfile hPlate hHarm]
  change _ = ∫ z, φ z ∂(affineFaceArea c L).withDensity (fun z => ENNReal.ofReal (d z))
  rw [integral_withDensity_eq_integral_toReal_smul hd.measurable.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  rw [affineFaceArea, (isometry_affineFaceEmbed c L).isClosedEmbedding.measurableEmbedding.integral_map]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  change φ (affineFaceEmbed c L p) * d (affineFaceEmbed c L p) =
    (ENNReal.ofReal (d (affineFaceEmbed c L p))).toReal • φ (affineFaceEmbed c L p)
  by_cases hp : affineFaceEmbed c L p ∈ V
  · rw [ENNReal.toReal_ofReal (hNormal (affineFaceEmbed c L p) hp
      (affineFaceEmbed_inner_normal c L p)), smul_eq_mul, mul_comm]
  · have hp0 : φ (affineFaceEmbed c L p) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hp (hφV h))
    rw [hp0, zero_mul, smul_zero]

/-- On any open affine-face chart with a smooth positive-side continuation, the actual
planar Brownian flux equals area weighted by the continuation's inward normal derivative.
The agreement includes the plane, where the potential vanishes. -/
theorem planarEntranceMeasure_restrict_affineFace_eq {n : ℕ}
    (c : Ambient (n + 1)) (L : Ambient (n + 1) ≃ₗᵢ[ℝ] Ambient (n + 1))
    {D V : Set (Ambient (n + 1))} (hD : IsOpen D) (hV : IsOpen V)
    (hUpper : upperHalfSpace n ⊆ D) {H : ℝ}
    (hLower : ∀ z ∈ D, -H ≤ planarHeight z)
    (hHalf : ∀ z ∈ V, z ∈ D ↔ 0 < ⟪z - c, affineFaceNormal L⟫_ℝ)
    {g : Ambient (n + 1) → ℝ} (hg : ContDiff ℝ 2 g)
    (hAgree : EqOn g (planarFluxPotential D)
      (V ∩ {z | 0 ≤ ⟪z - c, affineFaceNormal L⟫_ℝ})) :
    (planarEntranceMeasure hD).restrict V = (affineFaceDerivativeMeasure c L g).restrict V := by
  let u := planarFluxPotential D
  let v := affineFaceNormal L
  obtain ⟨hFin, hFlux⟩ := planarEntranceMeasure_distributionalFlux hD hUpper hLower
  let := hFin
  apply restrict_eq_affineFaceDerivativeMeasure_of_distributionalFlux c L hV
    (planarEntranceMeasure hD) hg (u := u) (fun hφ hφc _ => hFlux hφ hφc)
  · refine ae_of_all _ fun z hz => ?_
    change u z = {w | 0 < ⟪w - c, v⟫_ℝ}.indicator g z
    by_cases hpos : 0 < ⟪z - c, v⟫_ℝ
    · rw [indicator_of_mem (show z ∈ {w | 0 < ⟪w - c, v⟫_ℝ} from hpos)]
      exact (hAgree ⟨hz, hpos.le⟩).symm
    · rw [indicator_of_notMem (show z ∉ {w | 0 < ⟪w - c, v⟫_ℝ} from hpos)]
      exact planarFluxPotential_eq_zero_of_notMem hD (fun hzD => hpos ((hHalf z hz).1 hzD))
  · intro z hz hzero
    rw [hAgree ⟨hz, hzero.ge⟩]
    exact planarFluxPotential_eq_zero_of_notMem hD (fun hzD => (hzero.not_gt) ((hHalf z hz).1 hzD))
  · intro z hz hpos
    have hzD : z ∈ D := (hHalf z hz).2 hpos
    have heq : g =ᶠ[𝓝 z] u :=
      (show ∀ᶠ y in 𝓝 z, y ∈ V ∩ D from (hV.inter hD).mem_nhds ⟨hz, hzD⟩).mono
        (fun y hy => hAgree ⟨hy.1, ((hHalf y hy.1).1 hy.2).le⟩)
    exact (laplacian_congr_nhds heq).eq_of_nhds.trans
      (harmonicOnNhd_planarFluxPotential hD hUpper hLower z hzD).2.eq_of_nhds
  · intro z hz hzero
    change 0 ≤ fderiv ℝ g z v
    have hzero' : ⟪z - c, v⟫_ℝ = 0 := hzero
    have hg0 : g z = 0 := by
      rw [hAgree ⟨hz, hzero.ge⟩]
      exact planarFluxPotential_eq_zero_of_notMem hD (fun hzD => hzero.not_gt ((hHalf z hz).1 hzD))
    apply fderiv_apply_nonneg_of_eventually_nonneg_ray (hg.differentiable (by norm_num) z) hg0
    have hNear : ∀ᶠ t : ℝ in 𝓝 0, z + t • v ∈ V :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.tendsto
        (hV.mem_nhds (by simpa using hz))
    have htPos : ∀ᶠ t : ℝ in 𝓝[Ioi 0] 0, 0 < t := self_mem_nhdsWithin
    filter_upwards [hNear.filter_mono nhdsWithin_le_nhds, htPos] with t ht hpos
    have hn : ‖v‖ = 1 := norm_affineFaceNormal L
    have hSide : 0 < ⟪z + t • v - c, v⟫_ℝ := by
      rw [add_sub_right_comm, inner_add_left, hzero', zero_add, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
      exact hpos
    rw [hAgree ⟨ht, hSide.le⟩]
    exact planarFluxPotential_nonneg hD hUpper hLower _

end

end Harmonic
