module

public import ABG4.RellichDivergence
public import ABG4.PhysicalStage
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

namespace ABG4.Rellich

open ABG4.Periodic
open Filter MeasureTheory
open scoped BigOperators ContDiff Convolution NNReal RealInnerProductSpace Topology

variable {X : Type*}

/-- From flattened to physical coordinates. -/
def graphFlatten (P : X → ℝ) (w : X × ℝ) : X × ℝ := (w.1, w.2 + P w.1)

@[simp] theorem graphFlatten_neg (P : X → ℝ) (w : X × ℝ) :
    graphFlatten (fun x ↦ -P x) (graphFlatten P w) = w := by
  rcases w with ⟨x, s⟩
  simp [graphFlatten]

/-- A measurable height produces a volume-preserving shear, by translation in each fiber. -/
theorem graphFlatten_measurePreserving [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {P : X → ℝ} (hP : Measurable P) :
    MeasurePreserving (graphFlatten P) (μ.prod volume) (μ.prod volume) :=
  (MeasurePreserving.id μ).skew_product (g := fun x s ↦ s + P x)
    (measurable_snd.add (hP.comp measurable_fst))
    (Eventually.of_forall fun x ↦ (measurePreserving_add_right volume (P x)).map_eq)

/-- The physical upper graph pulls back to the flat upper half-space. -/
theorem preimage_graphFlatten_upper (P : X → ℝ) :
    graphFlatten P ⁻¹' {w : X × ℝ | P w.1 < w.2} = {w : X × ℝ | 0 < w.2} := by
  ext w
  simp [graphFlatten]

/-- The volume identity localizes to the preimage of any measurable physical cap. -/
theorem graphFlatten_measurePreserving_restrict [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    {P : X → ℝ} (hP : Measurable P) {s : Set (X × ℝ)} (hs : MeasurableSet s) :
    MeasurePreserving (graphFlatten P) ((μ.prod volume).restrict (graphFlatten P ⁻¹' s))
      ((μ.prod volume).restrict s) := by
  have h := graphFlatten_measurePreserving μ hP
  exact ⟨h.measurable, (Measure.restrict_map h.measurable hs).symm.trans
    (congrArg (fun m ↦ m.restrict s) h.map_eq)⟩

section Derivative

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Derivative of the physical-coordinate shear at a point where the height is differentiable. -/
theorem hasFDerivAt_graphFlatten {P : X → ℝ} {dP : X →L[ℝ] ℝ} {w : X × ℝ}
    (hP : HasFDerivAt P dP w.1) :
    HasFDerivAt (graphFlatten P)
      ((ContinuousLinearMap.fst ℝ X ℝ).prod
        (ContinuousLinearMap.snd ℝ X ℝ + dP.comp (ContinuousLinearMap.fst ℝ X ℝ))) w :=
  hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add (hP.comp w hasFDerivAt_fst))

/-- Directional chain rule for the pulled-back field. -/
theorem fderiv_graphFlatten_comp_apply {P : X → ℝ} {F : X × ℝ → ℝ}
    {dP : X →L[ℝ] ℝ} {dF : (X × ℝ) →L[ℝ] ℝ} {w : X × ℝ}
    (hP : HasFDerivAt P dP w.1) (hF : HasFDerivAt F dF (graphFlatten P w))
    (v : X × ℝ) :
    fderiv ℝ (F ∘ graphFlatten P) w v = dF (v.1, v.2 + dP v.1) := by
  rw [(hF.comp w (hasFDerivAt_graphFlatten hP)).fderiv]
  rfl

end Derivative

/-- Pullback of a physical gradient by the transpose of the graph shear. -/
def graphPullGrad (a : ℝ × ℝ) (g : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![g 0 + a.1 * g 2, g 1 + a.2 * g 2, g 2]

/-- Inverse transpose gives the physical gradient from the flat gradient. -/
def graphPhysicalGrad (a : ℝ × ℝ) (g : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![g 0 - a.1 * g 2, g 1 - a.2 * g 2, g 2]

@[simp] theorem graphPhysicalGrad_pullGrad (a : ℝ × ℝ) (g : Fin 3 → ℝ) :
    graphPhysicalGrad a (graphPullGrad a g) = g := by
  funext i
  fin_cases i <;> simp [graphPhysicalGrad, graphPullGrad]

/-- Cartesian gradient chain rule for classically differentiable height and field. -/
theorem cartPartial_graphFlatten_comp {P : Phase → ℝ} {F : Phase × ℝ → ℝ}
    {dP : Phase →L[ℝ] ℝ} {w : Phase × ℝ}
    (hP : HasFDerivAt P dP w.1) (hF : DifferentiableAt ℝ F (graphFlatten P w)) :
    (fun i ↦ cartPartial (F ∘ graphFlatten P) i w) =
      graphPullGrad (dP (1, 0), dP (0, 1))
        (fun i ↦ cartPartial F i (graphFlatten P w)) := by
  funext i
  rw [cartPartial, fderiv_graphFlatten_comp_apply hP hF.hasFDerivAt]
  let L := fderiv ℝ F (graphFlatten P w)
  have e₀ : (((1, 0), dP (1, 0)) : Phase × ℝ) =
      cartAxis 0 + dP (1, 0) • cartAxis 2 := by simp [cartAxis]
  have e₁ : (((0, 1), dP (0, 1)) : Phase × ℝ) =
      cartAxis 1 + dP (0, 1) • cartAxis 2 := by simp [cartAxis]
  have h₀ : L ((1, 0), dP (1, 0)) = L (cartAxis 0) + dP (1, 0) * L (cartAxis 2) := by
    rw [e₀, map_add, map_smul, smul_eq_mul]
  have h₁ : L ((0, 1), dP (0, 1)) = L (cartAxis 1) + dP (0, 1) * L (cartAxis 2) := by
    rw [e₁, map_add, map_smul, smul_eq_mul]
  have hzero : dP (0, 0) = 0 := dP.map_zero
  fin_cases i
  · simpa [graphPullGrad, cartPartial, cartAxis, L] using h₀
  · simpa [graphPullGrad, cartPartial, cartAxis, L] using h₁
  · simp [graphPullGrad, cartPartial, cartAxis, hzero]

/-- Pullback of the identity diffusion matrix, in the coordinates (x₁,x₂,s). -/
def graphCoeff (a : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, 0, -a.1], ![0, 1, -a.2], ![-a.1, -a.2, 1 + a.1 ^ 2 + a.2 ^ 2]]

/-- The flat coefficient bilinear form exactly represents the physical gradient pairing. -/
theorem graphCoeff_pairing (a : ℝ × ℝ) (g h : Fin 3 → ℝ) :
    (∑ i, g i * ∑ j, graphCoeff a i j * h j) =
      ∑ i, graphPhysicalGrad a g i * graphPhysicalGrad a h i := by
  simp [Fin.sum_univ_three, graphCoeff, graphPhysicalGrad]
  ring

private theorem shear_energy_le (a b x y z : ℝ) (ha : a ^ 2 + b ^ 2 ≤ 1) :
    (x - a * z) ^ 2 + (y - b * z) ^ 2 + z ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  have hx := sq_nonneg (x + a * z)
  have hy := sq_nonneg (y + b * z)
  have hab := mul_le_mul_of_nonneg_right ha (sq_nonneg z)
  nlinarith [sq_nonneg x, sq_nonneg y]

/-- Uniform ellipticity for any height whose Euclidean slope is at most one. -/
theorem graphCoeff_ellipticity (a : ℝ × ℝ) (g : Fin 3 → ℝ) (ha : a.1 ^ 2 + a.2 ^ 2 ≤ 1) :
    (∑ i, g i ^ 2) / 3 ≤ (∑ i, g i * ∑ j, graphCoeff a i j * g j) ∧
      (∑ i, g i * ∑ j, graphCoeff a i j * g j) ≤ 3 * ∑ i, g i ^ 2 := by
  rw [graphCoeff_pairing]
  simp [← pow_two, Fin.sum_univ_three, graphPhysicalGrad]
  constructor
  · apply (div_le_iff₀ (show (0 : ℝ) < 3 by norm_num)).2
    have h := shear_energy_le (-a.1) (-a.2) (g 0 - a.1 * g 2) (g 1 - a.2 * g 2) (g 2)
      (by simpa [neg_sq] using ha)
    convert h using 1 <;> ring
  · exact shear_energy_le a.1 a.2 (g 0) (g 1) (g 2) ha

theorem continuous_graphCoeff : Continuous graphCoeff := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp [graphCoeff] <;> fun_prop

/-- Coefficient matrices converge almost everywhere when the two slopes do. -/
theorem ae_tendsto_graphCoeff [MeasurableSpace X] {μ : Measure X}
    {a : ℕ → X → ℝ × ℝ} {b : X → ℝ × ℝ}
    (h : ∀ᵐ x ∂μ, Tendsto (fun n ↦ a n x) atTop (𝓝 (b x))) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ graphCoeff (a n x)) atTop (𝓝 (graphCoeff (b x))) :=
  h.mono fun _ hx ↦ (continuous_graphCoeff.tendsto _).comp hx

/-- The same diffusion coefficient as an operator on Euclidean gradients. -/
noncomputable def graphCoeffCLM (a : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3) (graphCoeff a)

theorem continuous_graphCoeffCLM : Continuous graphCoeffCLM := by
  let L := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3)).toAlgEquiv.toLinearMap
  exact L.continuous_of_finiteDimensional.comp continuous_graphCoeff

theorem graphCoeffCLM_pairing (a : ℝ × ℝ) (g h : EuclideanSpace ℝ (Fin 3)) :
    ⟪g, graphCoeffCLM a h⟫ =
      ∑ i, graphPhysicalGrad a g.ofLp i * graphPhysicalGrad a h.ofLp i := by
  rw [graphCoeffCLM, Matrix.inner_toEuclideanCLM]
  exact graphCoeff_pairing a g.ofLp h.ofLp

/-- The coefficient is uniformly positive in the Euclidean inner product. -/
theorem graphCoeffCLM_ellipticity (a : ℝ × ℝ) (g : EuclideanSpace ℝ (Fin 3))
    (ha : a.1 ^ 2 + a.2 ^ 2 ≤ 1) :
    ‖g‖ ^ 2 / 3 ≤ ⟪g, graphCoeffCLM a g⟫ ∧ ⟪g, graphCoeffCLM a g⟫ ≤ 3 * ‖g‖ ^ 2 := by
  rw [graphCoeffCLM, Matrix.inner_toEuclideanCLM, EuclideanSpace.real_norm_sq_eq]
  exact graphCoeff_ellipticity a g.ofLp ha

/-- The upper quadratic bound also bounds the operator norm because the coefficient
is a Gram matrix. -/
theorem graphCoeffCLM_norm_le (a : ℝ × ℝ) (ha : a.1 ^ 2 + a.2 ^ 2 ≤ 1) :
    ‖graphCoeffCLM a‖ ≤ 3 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro g
  let h := graphCoeffCLM a g
  have henergy (v : EuclideanSpace ℝ (Fin 3)) :
      (∑ i, graphPhysicalGrad a v.ofLp i ^ 2) ≤ 3 * ‖v‖ ^ 2 := by
    have hq := (graphCoeffCLM_ellipticity a v ha).2
    simpa only [graphCoeffCLM_pairing, ← pow_two] using hq
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (graphPhysicalGrad a h.ofLp) (graphPhysicalGrad a g.ofLp)
  have hq := hcs.trans (mul_le_mul (henergy h) (henergy g)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
  rw [← graphCoeffCLM_pairing, show graphCoeffCLM a g = h from rfl,
    real_inner_self_eq_norm_sq] at hq
  change ‖h‖ ≤ 3 * ‖g‖
  by_cases hh : h = 0
  · simp [hh]
  · apply (sq_le_sq₀ (norm_nonneg h) (by positivity)).1
    have hh' : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh)
    apply le_of_mul_le_mul_left _ hh'
    calc
      ‖h‖ ^ 2 * ‖h‖ ^ 2 = (‖h‖ ^ 2) ^ 2 := by ring
      _ ≤ (3 * ‖h‖ ^ 2) * (3 * ‖g‖ ^ 2) := hq
      _ = ‖h‖ ^ 2 * (3 * ‖g‖) ^ 2 := by ring

theorem ae_tendsto_graphCoeffCLM [MeasurableSpace X] {μ : Measure X}
    {a : ℕ → X → ℝ × ℝ} {b : X → ℝ × ℝ}
    (h : ∀ᵐ x ∂μ, Tendsto (fun n ↦ a n x) atTop (𝓝 (b x))) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ graphCoeffCLM (a n x)) atTop (𝓝 (graphCoeffCLM (b x))) :=
  h.mono fun _ hx ↦ (continuous_graphCoeffCLM.tendsto _).comp hx

section Mollification

open ContinuousLinearMap Metric MeasureTheory.Measure Set

variable [NormedAddCommGroup X]

/-- One concrete choice of shrinking smooth kernels. -/
noncomputable def graphMollifier (j : ℕ) : ContDiffBump (0 : X) where
  rIn := (1 / ((j : ℝ) + 1)) / 2
  rOut := 1 / ((j : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

theorem tendsto_rOut_graphMollifier :
    Tendsto (fun j ↦ (graphMollifier (X := X) j).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

variable [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasureSpace X] [BorelSpace X] [IsAddHaarMeasure (volume : Measure X)]

/-- Horizontal mollification by a smooth bump of integral one. -/
noncomputable def graphMollify (φ : ContDiffBump (0 : X)) (P : X → ℝ) : X → ℝ :=
  φ.normed volume ⋆[lsmul ℝ ℝ, volume] P

theorem contDiff_graphMollify (φ : ContDiffBump (0 : X)) {P : X → ℝ} (hP : Continuous P) :
    ContDiff ℝ ∞ (graphMollify φ P) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hP.locallyIntegrable

theorem dist_graphMollify_le (φ : ContDiffBump (0 : X)) {P : X → ℝ} {K : ℝ≥0}
    (hP : LipschitzWith K P) (x : X) :
    dist (graphMollify φ P x) (P x) ≤ K * φ.rOut := by
  apply φ.dist_normed_convolution_le hP.continuous.aestronglyMeasurable
  exact fun y hy ↦ ((lipschitzWith_iff_dist_le_mul.mp hP) y x).trans
    (mul_le_mul_of_nonneg_left (le_of_lt hy) K.coe_nonneg)

/-- Averaging translates preserves the Euclidean Lipschitz bound. -/
theorem lipschitzWith_graphMollify (φ : ContDiffBump (0 : X)) {P : X → ℝ} {K : ℝ≥0}
    (hP : LipschitzWith K P) : LipschitzWith K (graphMollify φ P) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  let k := φ.normed (volume : Measure X)
  have hInt (z : X) : Integrable (fun t ↦ k t * P (z - t)) := by
    exact (φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
      (lsmul ℝ ℝ) φ.continuous_normed.locallyIntegrable hP.continuous z)
  have hdist := lipschitzWith_iff_dist_le_mul.mp hP
  have hBound (t : X) : ‖k t * P (x - t) - k t * P (y - t)‖ ≤ k t * (K * dist x y) := by
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (φ.nonneg_normed t), ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (by simpa using hdist (x - t) (y - t)) (φ.nonneg_normed t)
  rw [dist_eq_norm]
  change ‖(∫ t, k t * P (x - t)) - (∫ t, k t * P (y - t))‖ ≤ _
  rw [← integral_sub (hInt x) (hInt y)]
  calc
    _ ≤ ∫ t, k t * (K * dist x y) :=
      norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _) (Eventually.of_forall hBound)
    _ = _ := by rw [integral_mul_const, φ.integral_normed, one_mul]

/-- A sufficiently small mollifier preserves the derivative at an affine point. -/
theorem hasFDerivAt_graphMollify_of_eqOn_affine (φ : ContDiffBump (0 : X))
    {P : X → ℝ} {L : X →ᵃ[ℝ] ℝ} {x : X} {r : ℝ}
    (hP : EqOn P L (ball x r)) (hr : φ.rOut < r / 2) :
    HasFDerivAt (graphMollify φ P) L.linear.toContinuousLinearMap x := by
  let k := φ.normed (volume : Measure X)
  let dL := L.linear.toContinuousLinearMap
  let c := ∫ t, k t * dL t
  have hInt : Integrable (fun t ↦ k t * dL t) := by
    apply (φ.continuous_normed.mul dL.continuous).integrable_of_hasCompactSupport
    exact φ.hasCompactSupport_normed.mul_right
  have hlocal : graphMollify φ P =ᶠ[𝓝 x] fun y ↦ dL y + L 0 - c := by
    filter_upwards [ball_mem_nhds x (φ.rOut_pos.trans hr)] with y hy
    change (∫ t, k t * P (y - t)) = dL y + L 0 - c
    have h_aff (z : X) : L z = dL z + L 0 := by
      have h := L.map_vadd 0 z
      change L (z + 0) = dL z + L 0 at h
      simpa only [add_zero] using h
    have h_eq (t : X) : k t * P (y - t) = k t * (dL y + L 0) - k t * dL t := by
      by_cases ht : k t = 0
      · simp [ht]
      · have ht' : t ∈ ball (0 : X) φ.rOut := by
          rw [← φ.support_normed_eq (μ := (volume : Measure X))]
          exact ht
        have hdist : dist (y - t) y = dist t 0 := by
          rw [dist_eq_norm, dist_zero_right, sub_sub_cancel_left, norm_neg]
        have hy' := dist_triangle (y - t) y x
        rw [hdist] at hy'
        have hball : y - t ∈ ball x r := by
          rw [mem_ball] at ht' hy ⊢
          linarith
        rw [hP hball, h_aff, map_sub]
        ring
    rw [integral_congr_ae (Eventually.of_forall h_eq), integral_sub
      (φ.integrable_normed.mul_const _) hInt, integral_mul_const, φ.integral_normed, one_mul]
  exact ((dL.hasFDerivAt.add_const (L 0)).sub_const c).congr_of_eventuallyEq hlocal

end Mollification

section Polyhedral

open ABG4.PhysicalStage Harmonic Set

private theorem ae_ne_of_ne_affine {f g : Ambient 2 →ᵃ[ℝ] ℝ} (h : f ≠ g) :
    ∀ᵐ x : Ambient 2, f x ≠ g x := by
  let S := ({0} : AffineSubspace ℝ ℝ).comap (f - g)
  have hS (x : Ambient 2) : x ∈ S ↔ f x = g x := by simp [S, sub_eq_zero]
  have htop : S ≠ ⊤ := by
    intro hST
    exact h (AffineMap.ext fun x ↦ (hS x).mp (hST ▸ AffineSubspace.mem_top ℝ (Ambient 2) x))
  have heq : {x : Ambient 2 | ¬ f x ≠ g x} = (S : Set (Ambient 2)) := by
    ext x
    simp [hS x]
  rw [ae_iff, heq]
  exact Measure.addHaar_affineSubspace (volume : Measure (Ambient 2)) S htop

/-- Away from a null set, each finite marked cap is locally given by one affine height. -/
theorem ae_eventuallyEq_affine_capProfile (P : CapProfile) :
    ∀ᵐ x : Ambient 2, ∃ i, P.height =ᶠ[𝓝 x] P.affineHeight i := by
  have hp (i j : Fin P.cellCount) :
      ∀ᵐ x : Ambient 2, P.affineHeight i x = P.affineHeight j x →
        P.affineHeight i = P.affineHeight j := by
    by_cases h : P.affineHeight i = P.affineHeight j
    · exact Eventually.of_forall fun _ _ ↦ h
    · exact (ae_ne_of_ne_affine h).mono fun _ hx he ↦ (hx he).elim
  filter_upwards [ae_all_iff.2 fun i ↦ ae_all_iff.2 (hp i)] with x hx
  obtain ⟨i, hi⟩ := P.exists_cell x
  refine ⟨i, ?_⟩
  have hc : ∀ᶠ y in 𝓝 x, ∀ j, y ∈ P.cell j → x ∈ P.cell j := by
    apply eventually_all.2
    intro j
    by_cases hj : x ∈ P.cell j
    · exact Eventually.of_forall fun _ _ ↦ hj
    · have h : ∀ᶠ y in 𝓝 x, y ∉ P.cell j := (P.closedCell j).isOpen_compl.mem_nhds hj
      exact h.mono fun _ hy hy' ↦ False.elim (hy hy')
  filter_upwards [hc] with y hy
  obtain ⟨j, hj⟩ := P.exists_cell y
  rw [P.height_eq hj, hx j i (P.agree j i x (hy j hj) hi)]

/-- For shrinking normalized smooth kernels the derivatives of a finite marked cap agree
eventually almost everywhere. This applies to the rounded cap and its flat exterior. -/
theorem ae_eventuallyEq_fderiv_graphMollify_capProfile (P : CapProfile)
    (φ : ℕ → ContDiffBump (0 : Ambient 2))
    (hφ : Tendsto (fun j ↦ (φ j).rOut) atTop (𝓝 0)) :
    ∀ᵐ x : Ambient 2,
      (fun j ↦ fderiv ℝ (graphMollify (φ j) P.height) x) =ᶠ[atTop]
        fun _ ↦ fderiv ℝ P.height x := by
  filter_upwards [ae_eventuallyEq_affine_capProfile P] with x hx
  obtain ⟨i, hi⟩ := hx
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hi
  let dL := (P.affineHeight i).linear.toContinuousLinearMap
  have hL : HasFDerivAt (P.affineHeight i) dL x := by
    have h_eq : (P.affineHeight i : Ambient 2 → ℝ) =ᶠ[𝓝 x] fun y ↦ dL y + P.affineHeight i 0 := by
      apply Eventually.of_forall
      intro y
      have h := (P.affineHeight i).map_vadd 0 y
      change P.affineHeight i (y + 0) = dL y + P.affineHeight i 0 at h
      simpa only [add_zero] using h
    exact (dL.hasFDerivAt.add_const _).congr_of_eventuallyEq h_eq
  filter_upwards [hφ.eventually_lt_const (half_pos hr)] with j hj
  exact ((hasFDerivAt_graphMollify_of_eqOn_affine (φ j) hball hj).fderiv).trans
    (hL.congr_of_eventuallyEq hi).fderiv.symm

/-- Coordinates of the horizontal derivative in the Euclidean orthonormal basis. -/
noncomputable def graphSlope (dP : Ambient 2 →L[ℝ] ℝ) : ℝ × ℝ :=
  (dP (EuclideanSpace.basisFun (Fin 2) ℝ 0), dP (EuclideanSpace.basisFun (Fin 2) ℝ 1))

theorem graphSlope_sq_eq (dP : Ambient 2 →L[ℝ] ℝ) :
    (graphSlope dP).1 ^ 2 + (graphSlope dP).2 ^ 2 = ‖dP‖ ^ 2 := by
  simpa [graphSlope, Fin.sum_univ_two] using
    ((EuclideanSpace.basisFun (Fin 2) ℝ).norm_dual dP).symm

/-- Coefficient of a Euclidean graph as a field on the flat cylinder. -/
noncomputable def graphPullbackCoeff (P : Ambient 2 → ℝ) (w : Ambient 2 × ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  graphCoeffCLM (graphSlope (fderiv ℝ P w.1))

theorem measurable_graphPullbackCoeff (P : Ambient 2 → ℝ) :
    Measurable (graphPullbackCoeff P) := by
  have hd : Measurable (fun w : Ambient 2 × ℝ ↦ fderiv ℝ P w.1) :=
    (measurable_fderiv ℝ P).comp measurable_fst
  exact continuous_graphCoeffCLM.measurable.comp
    (((ContinuousLinearMap.measurable_apply _).comp hd).prodMk
      ((ContinuousLinearMap.measurable_apply _).comp hd))

theorem graphPullbackCoeff_norm_and_elliptic {P : Ambient 2 → ℝ}
    (hP : LipschitzWith 1 P) (w : Ambient 2 × ℝ) :
    ‖graphPullbackCoeff P w‖ ≤ 3 ∧
      ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ 2 / 3 ≤ ⟪v, graphPullbackCoeff P w v⟫ := by
  have hd : ‖fderiv ℝ P w.1‖ ≤ 1 := by
    simpa using (norm_fderiv_le_of_lipschitz (x₀ := w.1) ℝ hP)
  have ha : (graphSlope (fderiv ℝ P w.1)).1 ^ 2 + (graphSlope (fderiv ℝ P w.1)).2 ^ 2 ≤ 1 := by
    rw [graphSlope_sq_eq]
    simpa using pow_le_pow_left₀ (norm_nonneg _) hd 2
  exact ⟨graphCoeffCLM_norm_le _ ha, fun v ↦ (graphCoeffCLM_ellipticity _ v ha).1⟩

/-- Euclidean horizontal axes followed by the vertical axis. -/
noncomputable def graphCoordinateGradient (dF : (Ambient 2 × ℝ) →L[ℝ] ℝ) : Fin 3 → ℝ :=
  ![dF (EuclideanSpace.basisFun (Fin 2) ℝ 0, 0),
    dF (EuclideanSpace.basisFun (Fin 2) ℝ 1, 0), dF (0, 1)]

/-- The graph shear sends the physical gradient to its flat-coordinate pullback. -/
theorem graphCoordinateGradient_comp {P : Ambient 2 → ℝ} {F : Ambient 2 × ℝ → ℝ}
    {dP : Ambient 2 →L[ℝ] ℝ} {w : Ambient 2 × ℝ}
    (hP : HasFDerivAt P dP w.1) (hF : DifferentiableAt ℝ F (graphFlatten P w)) :
    graphCoordinateGradient (fderiv ℝ (F ∘ graphFlatten P) w) =
      graphPullGrad (graphSlope dP)
        (graphCoordinateGradient (fderiv ℝ F (graphFlatten P w))) := by
  let dF := fderiv ℝ F (graphFlatten P w)
  have hv (v : Ambient 2) : dF (v, dP v) = dF (v, 0) + dP v * dF (0, 1) := by
    have he : ((v, dP v) : Ambient 2 × ℝ) = (v, 0) + dP v • (0, 1) := by simp
    rw [he, map_add, map_smul, smul_eq_mul]
  funext i
  fin_cases i <;> simp [graphCoordinateGradient, graphPullGrad, graphSlope,
    fderiv_graphFlatten_comp_apply hP hF.hasFDerivAt, ← hv, dF]

/-- Cartesian physical energy pairing equals the matrix pairing at differentiability points. -/
theorem graphPullbackCoeff_comp_pairing {P : Ambient 2 → ℝ} {F H : Ambient 2 × ℝ → ℝ}
    {w : Ambient 2 × ℝ} (hP : DifferentiableAt ℝ P w.1)
    (hF : DifferentiableAt ℝ F (graphFlatten P w)) (hH : DifferentiableAt ℝ H (graphFlatten P w)) :
    ⟪WithLp.toLp 2 (graphCoordinateGradient (fderiv ℝ (F ∘ graphFlatten P) w)),
      graphPullbackCoeff P w (WithLp.toLp 2
        (graphCoordinateGradient (fderiv ℝ (H ∘ graphFlatten P) w)))⟫ =
      ∑ i, graphCoordinateGradient (fderiv ℝ F (graphFlatten P w)) i *
        graphCoordinateGradient (fderiv ℝ H (graphFlatten P w)) i := by
  rw [graphPullbackCoeff, graphCoeffCLM_pairing]
  simp only [graphCoordinateGradient_comp hP.hasFDerivAt hF,
    graphCoordinateGradient_comp hP.hasFDerivAt hH, graphPhysicalGrad_pullGrad]

private theorem ae_graphCylinder_of_ae {p : Ambient 2 → Prop} (hp : ∀ᵐ x : Ambient 2, p x) :
    ∀ᵐ w ∂(volume : Measure (Ambient 2)).prod (volume : Measure ℝ), p w.1 := by
  rw [ae_iff]
  have heq : {w : Ambient 2 × ℝ | ¬ p w.1} = {x | ¬ p x} ×ˢ (univ : Set ℝ) := by
    ext w
    simp
  rw [heq, Measure.prod_prod, ae_iff.mp hp, zero_mul]

/-- The mollified cap coefficients converge on the fixed cylinder in operator norm a.e. -/
theorem ae_tendsto_graphPullbackCoeff_capProfile (P : CapProfile)
    (φ : ℕ → ContDiffBump (0 : Ambient 2))
    (hφ : Tendsto (fun j ↦ (φ j).rOut) atTop (𝓝 0)) :
    ∀ᵐ w ∂(volume : Measure (Ambient 2)).prod (volume : Measure ℝ),
      Tendsto (fun j ↦ graphPullbackCoeff (graphMollify (φ j) P.height) w) atTop
        (𝓝 (graphPullbackCoeff P.height w)) := by
  let good (x : Ambient 2) := (fun j ↦ fderiv ℝ (graphMollify (φ j) P.height) x) =ᶠ[atTop]
    fun _ ↦ fderiv ℝ P.height x
  have hgood : ∀ᵐ x : Ambient 2, good x := ae_eventuallyEq_fderiv_graphMollify_capProfile P φ hφ
  refine (ae_graphCylinder_of_ae hgood).mono fun w hw' ↦ ?_
  have heq : (fun j ↦ graphPullbackCoeff (graphMollify (φ j) P.height) w) =ᶠ[atTop]
      fun _ ↦ graphPullbackCoeff P.height w :=
    hw'.mono fun j hj ↦ congrArg (fun dP ↦ graphCoeffCLM (graphSlope dP)) hj
  exact tendsto_const_nhds.congr' heq.symm

end Polyhedral

section BottomLift

open ABG4.PhysicalStage Harmonic Metric Set

/-- Fixed vertical-cutoff extension of the bottom datum evaluated on the physical graph. -/
def graphBottomLift (G : Ambient 2 × ℝ → ℝ) (θ : ℝ → ℝ) (P : Ambient 2 → ℝ)
    (w : Ambient 2 × ℝ) : ℝ :=
  G (w.1, P w.1) * θ w.2

/-- Chain rule for the extension, both in horizontal and in vertical directions. -/
theorem fderiv_graphBottomLift_apply {G : Ambient 2 × ℝ → ℝ} {θ : ℝ → ℝ}
    {P : Ambient 2 → ℝ} {w : Ambient 2 × ℝ} {dP : Ambient 2 →L[ℝ] ℝ}
    (hG : DifferentiableAt ℝ G (w.1, P w.1)) (hθ : DifferentiableAt ℝ θ w.2)
    (hP : HasFDerivAt P dP w.1) (v : Ambient 2 × ℝ) :
    fderiv ℝ (graphBottomLift G θ P) w v =
      θ w.2 * fderiv ℝ G (w.1, P w.1) (v.1, dP v.1) +
        G (w.1, P w.1) * fderiv ℝ θ w.2 v.2 := by
  have hgraph := hasFDerivAt_fst.prodMk (hP.comp w hasFDerivAt_fst)
  have hGgraph := hG.hasFDerivAt.comp w hgraph
  have hθvert := hθ.hasFDerivAt.comp w hasFDerivAt_snd
  have hd := (hGgraph.mul hθvert).fderiv
  change fderiv ℝ (graphBottomLift G θ P) w = _ at hd
  rw [hd]
  simp [add_comm, mul_comm]

private theorem ae_differentiableAt_capProfile (P : CapProfile) :
    ∀ᵐ x : Ambient 2, DifferentiableAt ℝ P.height x := by
  refine (ae_eventuallyEq_affine_capProfile P).mono fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := hx
  let L := P.affineHeight i
  let dL := L.linear.toContinuousLinearMap
  have h_eq : (L : Ambient 2 → ℝ) =ᶠ[𝓝 x] fun y ↦ dL y + L 0 := by
    apply Eventually.of_forall
    intro y
    have h := L.map_vadd 0 y
    change L (y + 0) = dL y + L 0 at h
    simpa only [add_zero] using h
  have hdiff := (dL.hasFDerivAt.add_const (L 0)).congr_of_eventuallyEq h_eq
  exact (hdiff.congr_of_eventuallyEq hi).differentiableAt

private theorem tendsto_integral_sq_sub_of_bounded {Y Z : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [IsFiniteMeasure μ] [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {u : ℕ → Y → Z} {v : Y → Z} (uMeas : ∀ n, Measurable (u n)) (vMeas : Measurable v)
    (hLim : ∀ᵐ y ∂μ, Tendsto (fun n ↦ u n y) atTop (𝓝 (v y)))
    {H : Z → ℝ} (hH : Continuous H) {S : Set Z} (hS : IsCompact S)
    (hu : ∀ n, ∀ᵐ y ∂μ, u n y ∈ S) (hv : ∀ᵐ y ∂μ, v y ∈ S) :
    Tendsto (fun n ↦ ∫ y, (H (u n y) - H (v y)) ^ 2 ∂μ) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (hS.image hH).isBounded
  have hUb (n : ℕ) : ∀ᵐ y ∂μ, ‖(H (u n y) - H (v y)) ^ 2‖ ≤ (2 * M) ^ 2 := by
    filter_upwards [hu n, hv] with y hUy hVy
    have hDiff : ‖H (u n y) - H (v y)‖ ≤ 2 * M :=
      (norm_sub_le _ _).trans (by linarith [hM _ (mem_image_of_mem _ hUy), hM _ (mem_image_of_mem _ hVy)])
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hDiff 2
  have h := tendsto_integral_of_dominated_convergence (fun _ : Y ↦ (2 * M) ^ 2)
    (F := fun n y ↦ (H (u n y) - H (v y)) ^ 2) (f := fun _ ↦ 0)
    (fun n ↦ (((hH.measurable.comp (uMeas n)).sub (hH.measurable.comp vMeas)).pow_const 2).aestronglyMeasurable)
    (integrable_const _) hUb ?_
  · simpa only [integral_zero] using h
  · refine hLim.mono fun y hy ↦ ?_
    have hc : Tendsto (fun _ : ℕ ↦ H (v y)) atTop (𝓝 (H (v y))) := tendsto_const_nhds
    simpa only [Function.comp_apply, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (((hH.tendsto (v y)).comp hy).sub hc).pow 2

/-- The fixed-cutoff lifts converge in squared L² error, for the value and each Cartesian
derivative on any compact flat cap. The same statement holds for any fixed direction. -/
theorem tendsto_graphBottomLift_capProfile (P : CapProfile) (hP : LipschitzWith 1 P.height)
    (φ : ℕ → ContDiffBump (0 : Ambient 2))
    (hφ : Tendsto (fun j ↦ (φ j).rOut) atTop (𝓝 0))
    {G : Ambient 2 × ℝ → ℝ} {θ : ℝ → ℝ} (hG : ContDiff ℝ 1 G) (hθ : ContDiff ℝ 1 θ)
    {K : Set (Ambient 2 × ℝ)} (hK : IsCompact K) :
    Tendsto (fun j ↦ ∫ w in K,
      (graphBottomLift G θ (graphMollify (φ j) P.height) w - graphBottomLift G θ P.height w) ^ 2)
      atTop (𝓝 0) ∧
    ∀ v : Ambient 2 × ℝ, Tendsto (fun j ↦ ∫ w in K,
      (fderiv ℝ (graphBottomLift G θ (graphMollify (φ j) P.height)) w v -
        fderiv ℝ (graphBottomLift G θ P.height) w v) ^ 2) atTop (𝓝 0) := by
  let Pj (j : ℕ) := graphMollify (φ j) P.height
  let J := (Ambient 2 × ℝ) × (ℝ × (Ambient 2 →L[ℝ] ℝ))
  let U (j : ℕ) (w : Ambient 2 × ℝ) : J := (w, Pj j w.1, fderiv ℝ (Pj j) w.1)
  let L (w : Ambient 2 × ℝ) : J := (w, P.height w.1, fderiv ℝ P.height w.1)
  let μ : Measure (Ambient 2 × ℝ) := volume.restrict K
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_ne_top
  have hPj (j : ℕ) : LipschitzWith 1 (Pj j) := lipschitzWith_graphMollify _ hP
  have Hd (Q : Ambient 2 → ℝ) (hl : LipschitzWith 1 Q) (w : Ambient 2 × ℝ) :
      ‖fderiv ℝ Q w.1‖ ≤ 1 := by
    simpa using (norm_fderiv_le_of_lipschitz (x₀ := w.1) ℝ hl)
  have hErr (j : ℕ) (x : Ambient 2) : dist (Pj j x) (P.height x) ≤ (φ j).rOut := by
    simpa using dist_graphMollify_le (φ j) hP x
  have hHeight (x : Ambient 2) : Tendsto (fun j ↦ Pj j x) atTop (𝓝 (P.height x)) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) (fun j ↦ hErr j x) hφ)
  have hUmeas (j : ℕ) : Measurable (U j) := by
    exact measurable_id.prodMk
      (((hPj j).continuous.measurable.comp measurable_fst).prodMk
        ((measurable_fderiv ℝ (Pj j)).comp measurable_fst))
  have hLmeas : Measurable L := measurable_id.prodMk
    ((hP.continuous.measurable.comp measurable_fst).prodMk
      ((measurable_fderiv ℝ P.height).comp measurable_fst))
  have hUlim : ∀ᵐ w ∂μ, Tendsto (fun j ↦ U j w) atTop (𝓝 (L w)) := by
    filter_upwards [ae_restrict_of_ae (ae_graphCylinder_of_ae
      (ae_eventuallyEq_fderiv_graphMollify_capProfile P φ hφ))] with w hw
    have hder : Tendsto (fun j ↦ fderiv ℝ (Pj j) w.1) atTop (𝓝 (fderiv ℝ P.height w.1)) :=
      tendsto_const_nhds.congr' hw.symm
    have hcw : Tendsto (fun _ : ℕ ↦ w) atTop (𝓝 w) := tendsto_const_nhds
    exact hcw.prodMk_nhds ((hHeight w.1).prodMk_nhds hder)
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    (hK.image (hP.continuous.comp continuous_fst)).isBounded
  obtain ⟨R, hR⟩ := hφ.bddAbove_range
  let S : Set J := K ×ˢ (closedBall 0 (M + max R 0) ×ˢ closedBall 0 1)
  have hS : IsCompact S := hK.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hUw (j : ℕ) : ∀ᵐ w ∂μ, U j w ∈ S := by
    filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with w hw
    have hheight : ‖Pj j w.1‖ ≤ M + max R 0 := by
      have hm : ‖P.height w.1‖ ≤ M := hM _ (mem_image_of_mem _ hw)
      have hd := hErr j w.1
      have hr : (φ j).rOut ≤ max R 0 := (hR (mem_range_self j)).trans (le_max_left _ _)
      rw [dist_eq_norm] at hd
      exact (norm_le_norm_sub_add (Pj j w.1) (P.height w.1)).trans (by linarith)
    exact ⟨hw, by simpa only [mem_closedBall, dist_zero_right] using hheight,
      by simpa only [mem_closedBall, dist_zero_right] using Hd (Pj j) (hPj j) w⟩
  have hLw : ∀ᵐ w ∂μ, L w ∈ S := by
    filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with w hw
    have hheight : ‖P.height w.1‖ ≤ M + max R 0 :=
      (hM _ (mem_image_of_mem _ hw)).trans (le_add_of_nonneg_right (le_max_right _ _))
    exact ⟨hw, by simpa only [mem_closedBall, dist_zero_right] using hheight,
      by simpa only [mem_closedBall, dist_zero_right] using Hd P.height hP w⟩
  have hDCT (H : J → ℝ) (hH : Continuous H) :
      Tendsto (fun n ↦ ∫ w, (H (U n w) - H (L w)) ^ 2 ∂μ) atTop (𝓝 0) :=
    tendsto_integral_sq_sub_of_bounded hUmeas hLmeas hUlim hH hS hUw hLw
  constructor
  · let H (z : J) := G (z.1.1, z.2.1) * θ z.1.2
    exact hDCT H (by dsimp [H]; fun_prop)
  · intro v
    let H (z : J) := θ z.1.2 * fderiv ℝ G (z.1.1, z.2.1) (v.1, z.2.2 v.1) +
      G (z.1.1, z.2.1) * fderiv ℝ θ z.1.2 v.2
    have hDG : Continuous (fderiv ℝ G) := (hG.fderiv_right (m := 0) (by norm_num)).continuous
    have hDθ : Continuous (fderiv ℝ θ) := (hθ.fderiv_right (m := 0) (by norm_num)).continuous
    have hH : Continuous H := by dsimp [H]; fun_prop
    have hGdiff := hG.differentiable (by norm_num : (1 : ℕ∞ω) ≠ 0)
    have hθdiff := hθ.differentiable (by norm_num : (1 : ℕ∞ω) ≠ 0)
    have hPjdiff (j : ℕ) := (contDiff_graphMollify (φ j) P.continuous_height).differentiable
      (by norm_num : (∞ : ℕ∞ω) ≠ 0)
    refine (hDCT H hH).congr' (Eventually.of_forall fun j ↦ integral_congr_ae ?_)
    filter_upwards [ae_restrict_of_ae (ae_graphCylinder_of_ae (ae_differentiableAt_capProfile P))]
      with w hw
    have h₁ := fderiv_graphBottomLift_apply (hGdiff (w.1, Pj j w.1)) (hθdiff w.2)
      ((hPjdiff j w.1).hasFDerivAt) v
    have h₂ := fderiv_graphBottomLift_apply (hGdiff (w.1, P.height w.1)) (hθdiff w.2)
      hw.hasFDerivAt v
    change (H (U j w) - H (L w)) ^ 2 =
      (fderiv ℝ (graphBottomLift G θ (Pj j)) w v - fderiv ℝ (graphBottomLift G θ P.height) w v) ^ 2
    rw [h₁, h₂]

end BottomLift

end ABG4.Rellich
