module

public import ABG4.RellichR42RimGeometry
public import ABG4.RellichR42CenteredCap
public import ABG4.RellichWeakCapProfile
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

namespace ABG4.Periodic

open Filter Function Harmonic InnerProductSpace MeasureTheory Metric PhysicalStage Set
open scoped ENNReal RealInnerProductSpace Topology

noncomputable section

/-- Orthogonal surface Jacobian in the Euclidean horizontal domain. -/
def r42ProfileJacobian (P : CapProfile) (x : Ambient 2) : ℝ :=
  Real.sqrt (1+‖fderiv ℝ P.height x‖^2)

theorem measurable_r42ProfileJacobian (P : CapProfile) : Measurable (r42ProfileJacobian P) :=
  Real.continuous_sqrt.measurable.comp (measurable_const.add
    ((measurable_fderiv ℝ P.height).norm.pow_const 2))

theorem r42ProfileJacobian_le (P : CapProfile) (h : LipschitzWith 1 P.height) (x : Ambient 2) :
    r42ProfileJacobian P x ≤ 2 := by
  have hn : ‖fderiv ℝ P.height x‖ ≤ 1 := by
    simpa using norm_fderiv_le_of_lipschitz (x₀ := x) ℝ h
  apply (Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 2)).mpr
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hn 2]

theorem measurableEmbedding_r42ProfileGraph (P : CapProfile) :
    MeasurableEmbedding (r42ProfileGraph P) := by
  let F := r42ProfileGraph P
  have hLeft : LeftInverse r42Horizontal F := fun x ↦ r42TracePoint_horizontal x (P.height x)
  have hC : Continuous F :=
    r42Plate.continuous.add (P.continuous_height.smul continuous_const)
  refine ⟨hLeft.injective,hC.measurable,?_⟩
  intro S hS
  have heq : F '' S = {y | y 2 = P.height (r42Horizontal y)} ∩ (r42Horizontal ⁻¹' S) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      change (r42TracePoint x (P.height x)) 2 = P.height (r42Horizontal (F x)) ∧ r42Horizontal (F x) ∈ S
      rw [hLeft x,r42TracePoint_normal]
      exact ⟨rfl,hx⟩
    · rintro ⟨hy,hS⟩
      refine ⟨r42Horizontal y,hS,?_⟩
      change r42TracePoint (r42Horizontal y) (P.height (r42Horizontal y)) = y
      rw [← show y 2 = P.height (r42Horizontal y) from hy]
      ext i
      fin_cases i <;> simp [r42TracePoint,r42Plate,r42Horizontal,r42Normal,
        EuclideanSpace.basisFun_apply,EuclideanSpace.single]
  rw [heq]
  exact (isClosed_eq (PiLp.continuous_apply 2 _ (2:Fin 3))
    (P.continuous_height.comp r42Horizontal.continuous)).measurableSet.inter
      (r42Horizontal.continuous.measurable hS)

private theorem r42ProfileGraph_area_null (P : CapProfile) (h : LipschitzWith 1 P.height)
    {S : Set (Ambient 2)} (hS : volume S = 0) :
    μHE[2] (r42ProfileGraph P '' S) = 0 := by
  have hLip := r42ProfileGraph_lipschitz P h
  have hp : (μHE[2] : Measure (Ambient 2)) = volume := by
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  rw [← hp] at hS
  simp only [Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def,
    smul_eq_mul, mul_eq_zero] at hS ⊢
  rcases hS with hf | hs
  · exact Or.inl hf
  · right
    apply le_antisymm _ bot_le
    have hl := hLip.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 2) S
    norm_num only [Nat.cast_ofNat,bot_eq_zero] at hs ⊢
    rwa [hs,mul_zero] at hl

private theorem r42AffineCoefficients (f : Ambient 2 →ᵃ[ℝ] ℝ) (x : Ambient 2) :
    f x = f 0 + f.linear (EuclideanSpace.basisFun (Fin 2) ℝ 0) * x 0 +
      f.linear (EuclideanSpace.basisFun (Fin 2) ℝ 1) * x 1 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have h := f.map_vadd 0 x
  change f (x+0) = f.linear x + f 0 at h
  rw [add_zero] at h
  rw [h]
  have hx : ∑ i : Fin 2, x i • b i = x := b.sum_repr x
  conv_lhs => rw [← hx]
  rw [map_sum,Fin.sum_univ_two]
  simp only [map_smul,smul_eq_mul,b]
  ring

private theorem r42_affine_derivative_normSq (f : Ambient 2 →ᵃ[ℝ] ℝ) (x : Ambient 2) :
    ‖fderiv ℝ f x‖^2 = (f.linear (EuclideanSpace.basisFun (Fin 2) ℝ 0))^2 +
      (f.linear (EuclideanSpace.basisFun (Fin 2) ℝ 1))^2 := by
  let A := f.linear.toContinuousLinearMap
  have he : (f : Ambient 2 → ℝ) = fun y ↦ A y + f 0 := by
    funext y
    have h := f.map_vadd 0 y
    change f (y+0) = A y + f 0 at h
    simpa only [add_zero] using h
  have hd : fderiv ℝ f x = A := by rw [he]; exact (A.hasFDerivAt.add_const _).fderiv
  rw [hd]
  let a := (InnerProductSpace.toDual ℝ (Ambient 2)).symm A
  have h := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_sq_inner_left a
  rw [Fin.sum_univ_two] at h
  have heval (v : Ambient 2) : ⟪a,v⟫_ℝ = A v := by
    change ((InnerProductSpace.toDual ℝ (Ambient 2)) ((InnerProductSpace.toDual ℝ (Ambient 2)).symm A)) v = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  simp only [heval, a, LinearIsometryEquiv.norm_map] at h
  change ‖A‖^2 = (A (EuclideanSpace.basisFun (Fin 2) ℝ 0))^2 +
    (A (EuclideanSpace.basisFun (Fin 2) ℝ 1))^2
  exact h.symm

private def profileAffineOpen (P : CapProfile) (n : ℕ) : Set (Ambient 2) :=
  if h : n < P.cellCount then interior {x | P.height x = P.affineHeight ⟨n,h⟩ x} else ∅

private theorem isOpen_profileAffineOpen (P : CapProfile) (n : ℕ) :
    IsOpen (profileAffineOpen P n) := by
  unfold profileAffineOpen
  split
  · exact isOpen_interior
  · exact isOpen_empty

private theorem ae_mem_iUnion_profileAffineOpen (P : CapProfile) :
    ∀ᵐ x : Ambient 2, x ∈ ⋃ n, profileAffineOpen P n := by
  filter_upwards [Rellich.ae_eventuallyEq_affine_capProfile P] with x ⟨i,hi⟩
  refine mem_iUnion.mpr ⟨i.val,?_⟩
  rw [profileAffineOpen,dif_pos i.isLt]
  exact mem_interior_iff_mem_nhds.mpr hi

private theorem r42_profile_area_patch (P : CapProfile) {S : Set (Ambient 2)}
    (hS : MeasurableSet S) {n : ℕ} (hSub : S ⊆ profileAffineOpen P n) :
    μHE[2] (r42ProfileGraph P '' S) =
      ∫⁻ x in S, ENNReal.ofReal (r42ProfileJacobian P x) := by
  by_cases h : n < P.cellCount
  · let f := P.affineHeight ⟨n,h⟩
    let a := f 0
    let b₁ := f.linear (EuclideanSpace.basisFun (Fin 2) ℝ 0)
    let b₂ := f.linear (EuclideanSpace.basisFun (Fin 2) ℝ 1)
    have hLocal (x : Ambient 2) (hx : x ∈ S) : P.height =ᶠ[𝓝 x] f := by
      have hn := hSub hx
      rwa [profileAffineOpen,dif_pos h,mem_interior_iff_mem_nhds] at hn
    have hG : EqOn (r42ProfileGraph P) (r42AffineGraph a b₁ b₂) S := by
      intro x hx
      have hE := (hLocal x hx).eq_of_nhds
      rw [r42ProfileGraph,r42AffineGraph,hE,r42AffineCoefficients f x]
    have hJ (x : Ambient 2) (hx : x ∈ S) :
        r42ProfileJacobian P x = Real.sqrt (1+b₁^2+b₂^2) := by
      rw [r42ProfileJacobian,(hLocal x hx).fderiv_eq,r42_affine_derivative_normSq]
      congr 1
      simp only [b₁,b₂]
      ring
    rw [hG.image_eq,r42_affineGraph_euclideanHausdorffMeasure]
    rw [setLIntegral_congr_fun hS (fun x hx ↦ congrArg ENNReal.ofReal (hJ x hx)),
      lintegral_const,Measure.restrict_apply_univ]
  · have hZero : S = ∅ := by simpa [profileAffineOpen,h] using hSub
    simp [hZero]

/-- The literal polyhedral profile carries true Euclidean Hausdorff area
with the exact graph Jacobian. Affine coincidences and cuts omitted by
the open affine charts have zero area by the actual Lipschitz lift. -/
theorem r42_profile_area_eq_lintegral (P : CapProfile) (h : LipschitzWith 1 P.height)
    {S : Set (Ambient 2)} (hS : MeasurableSet S) :
    μHE[2] (r42ProfileGraph P '' S) =
      ∫⁻ x in S, ENNReal.ofReal (r42ProfileJacobian P x) := by
  let F := r42ProfileGraph P
  let U := profileAffineOpen P
  let W := ⋃ n, U n
  let V (n : ℕ) := S ∩ disjointed U n
  let m := (volume : Measure (Ambient 2)).withDensity (fun x ↦ ENNReal.ofReal (r42ProfileJacobian P x))
  have hV (n : ℕ) : MeasurableSet (V n) :=
    hS.inter (MeasurableSet.disjointed (fun n ↦ (isOpen_profileAffineOpen P n).measurableSet) n)
  have hVF (n : ℕ) : MeasurableSet (F '' V n) := (measurableEmbedding_r42ProfileGraph P).measurableSet_image.mpr (hV n)
  have hVU : ⋃ n, V n = S ∩ W := by
    change (⋃ n, S ∩ disjointed U n) = S ∩ ⋃ n, U n
    rw [← inter_iUnion,iUnion_disjointed]
  have hDis : Pairwise (Disjoint on V) := by
    intro i j hij
    exact ((disjoint_disjointed U) hij).mono inter_subset_right inter_subset_right
  have hDisF : Pairwise (Disjoint on fun n ↦ F '' V n) := by
    intro i j hij
    exact (hDis hij).image (measurableEmbedding_r42ProfileGraph P).injective.injOn
      (subset_univ _) (subset_univ _)
  have hNull : volume Wᶜ = 0 := by
    exact ae_iff.mp (ae_mem_iUnion_profileAffineOpen P)
  have hNullF : μHE[2] (F '' (S \ W)) = 0 :=
    r42ProfileGraph_area_null P h (measure_mono_null (sdiff_subset_compl S W) hNull)
  have hNullM : m (S \ W) = 0 :=
    withDensity_absolutelyContinuous _ _ (measure_mono_null (sdiff_subset_compl S W) hNull)
  have hEq : S = (S ∩ W) ∪ (S \ W) := (inter_union_sdiff S W).symm
  calc
    μHE[2] (F '' S) = μHE[2] (F '' (S ∩ W)) := by
      conv_lhs => rw [hEq,image_union]
      exact le_antisymm ((measure_union_le _ _).trans_eq (by rw [hNullF,add_zero]))
        (measure_mono subset_union_left)
    _ = ∑' n, μHE[2] (F '' V n) := by
      rw [← hVU,image_iUnion,measure_iUnion hDisF hVF]
    _ = ∑' n, m (V n) := by
      apply tsum_congr
      intro n
      rw [withDensity_apply _ (hV n)]
      exact r42_profile_area_patch P (hV n) (inter_subset_right.trans (disjointed_subset U n))
    _ = m (S ∩ W) := by rw [← measure_iUnion hDis hV,hVU]
    _ = m S := by
      conv_rhs => rw [hEq]
      exact le_antisymm (measure_mono subset_union_left)
        ((measure_union_le _ _).trans_eq (by rw [hNullM,add_zero]))
    _ = _ := withDensity_apply _ hS

/-- Exact pushforward of the Jacobian-weighted projected surface measure. -/
theorem r42_profile_area_restrict_eq_map (P : CapProfile) (h : LipschitzWith 1 P.height)
    {S : Set (Ambient 2)} (hS : MeasurableSet S) :
    (μHE[2] : Measure Space).restrict (r42ProfileGraph P '' S) =
      ((volume.restrict S).withDensity (fun x ↦ ENNReal.ofReal (r42ProfileJacobian P x))).map
        (r42ProfileGraph P) := by
  let F := r42ProfileGraph P
  have hf := measurableEmbedding_r42ProfileGraph P
  ext V hV
  have he : V ∩ F '' S = F '' ((F ⁻¹' V) ∩ S) := by
    ext y
    constructor
    · rintro ⟨hy,x,hx,rfl⟩
      exact ⟨x,⟨hy,hx⟩,rfl⟩
    · rintro ⟨x,⟨hy,hx⟩,rfl⟩
      exact ⟨hy,x,hx,rfl⟩
  rw [Measure.restrict_apply hV,he,Measure.map_apply hf.measurable hV,
    withDensity_apply _ (hf.measurable hV), Measure.restrict_restrict (hf.measurable hV),
    r42_profile_area_eq_lintegral P h ((hf.measurable hV).inter hS)]

theorem r42_profile_integral (P : CapProfile) (h : LipschitzWith 1 P.height)
    {S : Set (Ambient 2)} (hS : MeasurableSet S) (f : Space → ℝ) :
    (∫ y in r42ProfileGraph P '' S, f y ∂(μHE[2])) =
      ∫ x in S, r42ProfileJacobian P x * f (r42ProfileGraph P x) := by
  rw [r42_profile_area_restrict_eq_map P h hS,
    (measurableEmbedding_r42ProfileGraph P).integral_map]
  rw [integral_withDensity_eq_integral_toReal_smul
    ((measurable_r42ProfileJacobian P).ennreal_ofReal) (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [Function.comp_apply,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),smul_eq_mul,r42ProfileJacobian]


theorem r42_profile_integrable_iff (P : CapProfile) (h : LipschitzWith 1 P.height)
    {S : Set (Ambient 2)} (hS : MeasurableSet S) (f : Space → ℝ) :
    IntegrableOn f (r42ProfileGraph P '' S) (μHE[2]) ↔
      IntegrableOn (fun x ↦ r42ProfileJacobian P x * f (r42ProfileGraph P x)) S := by
  unfold IntegrableOn
  rw [r42_profile_area_restrict_eq_map P h hS,
    (measurableEmbedding_r42ProfileGraph P).integrable_map_iff]
  rw [integrable_withDensity_iff_integrable_smul'
    ((measurable_r42ProfileJacobian P).ennreal_ofReal) (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [Function.comp_apply,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),smul_eq_mul,r42ProfileJacobian]

/-- The horizontal Lebesgue chart of a translated Rellich cap. -/
def r42MarkedHorizontal (s : Phase) (p : Phase) : Ambient 2 :=
  rellichHorizontalPoint (s+p)

theorem measurableEmbedding_r42MarkedHorizontal (s : Phase) :
    MeasurableEmbedding (r42MarkedHorizontal s) := by
  let C : Phase ≃ᵐ Ambient 2 :=
    (@MeasurableEquiv.finTwoArrow ℝ _).symm.trans (MeasurableEquiv.toLp 2 _)
  have hc : (C : Phase → Ambient 2) = rellichHorizontalPoint := by
    funext p
    rw [rellichHorizontalPoint_apply]
    rfl
  exact (hc ▸ C.measurableEmbedding).comp (measurableEmbedding_addLeft s)

theorem measurePreserving_r42MarkedHorizontal (s : Phase) : MeasurePreserving (r42MarkedHorizontal s) :=
  measurePreserving_rellichHorizontalPoint.comp (measurePreserving_r42_phaseShift s)

/-- The exact physical Jacobian in the Cartesian variables of the shifted cap. -/
theorem ae_r42MarkedJacobian (P : CapProfile) (s : Phase) :
    ∀ᵐ p : Phase, rellichGraphJacobian
        ((r42TranslatedProfile P (rellichHorizontalPoint s)).height ∘ rellichHorizontalPoint) p =
      r42ProfileJacobian P (r42MarkedHorizontal s p) := by
  have hF : (r42TranslatedProfile P (rellichHorizontalPoint s)).height ∘ rellichHorizontalPoint =
      fun p ↦ (P.height ∘ rellichHorizontalPoint) (s+p) := by
    funext p
    simp [r42TranslatedProfile_height,Function.comp_apply,map_add]
  filter_upwards [(measurePreserving_r42MarkedHorizontal s).quasiMeasurePreserving.ae
    (Rellich.ae_eventuallyEq_affine_capProfile P)] with p hp
  obtain ⟨i,hi⟩ := hp
  let L := (P.affineHeight i).linear.toContinuousLinearMap
  have he : (P.affineHeight i : Ambient 2 → ℝ) = fun x ↦ L x + P.affineHeight i 0 := by
    funext x
    have h := (P.affineHeight i).map_vadd 0 x
    change P.affineHeight i (x+0) = L x + P.affineHeight i 0 at h
    simpa only [add_zero] using h
  have hDi : DifferentiableAt ℝ (P.affineHeight i) (r42MarkedHorizontal s p) := by
    rw [he]
    exact (L.hasFDerivAt.add_const _).differentiableAt
  have hDP := hDi.congr_of_eventuallyEq hi
  rw [hF,rellichGraphJacobian,rellichSlopeSq,fderiv_comp_add_left,
    ← rellichSlopeSq,rellichSlopeSq_comp_horizontalPoint (s+p) hDP]
  rfl

theorem r42_marked_profile_integral (P : CapProfile) (h : LipschitzWith 1 P.height)
    (s : Phase) {A : Set Phase} (hA : MeasurableSet A) (f : Space → ℝ) :
    let F := r42ProfileGraph P ∘ r42MarkedHorizontal s
    let J := rellichGraphJacobian
      ((r42TranslatedProfile P (rellichHorizontalPoint s)).height ∘ rellichHorizontalPoint)
    (∫ y in F '' A, f y ∂(μHE[2])) = ∫ p in A, J p * f (F p) := by
  intro F J
  have hEmb := measurableEmbedding_r42MarkedHorizontal s
  have hPres := measurePreserving_r42MarkedHorizontal s
  change (∫ y in (r42ProfileGraph P ∘ r42MarkedHorizontal s) '' A, f y ∂(μHE[2])) = _
  rw [Set.image_comp,r42_profile_integral P h (hEmb.measurableSet_image.mpr hA),
    hPres.setIntegral_image_emb hEmb]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (ae_r42MarkedJacobian P s)] with p hp
  change r42ProfileJacobian P (r42MarkedHorizontal s p) * f (F p) = J p * f (F p)
  exact congrArg (fun j : ℝ ↦ j * f (F p)) hp.symm

theorem r42_marked_profile_integrable_iff (P : CapProfile) (h : LipschitzWith 1 P.height)
    (s : Phase) {A : Set Phase} (hA : MeasurableSet A) (f : Space → ℝ) :
    let F := r42ProfileGraph P ∘ r42MarkedHorizontal s
    let J := rellichGraphJacobian
      ((r42TranslatedProfile P (rellichHorizontalPoint s)).height ∘ rellichHorizontalPoint)
    IntegrableOn f (F '' A) (μHE[2]) ↔ IntegrableOn (fun p ↦ J p * f (F p)) A := by
  intro F J
  have hEmb := measurableEmbedding_r42MarkedHorizontal s
  have hPres := (measurePreserving_r42MarkedHorizontal s).restrict_image_emb hEmb A
  change IntegrableOn f ((r42ProfileGraph P ∘ r42MarkedHorizontal s) '' A) (μHE[2]) ↔ _
  rw [Set.image_comp,r42_profile_integrable_iff P h (hEmb.measurableSet_image.mpr hA)]
  unfold IntegrableOn
  rw [← hPres.integrable_comp_emb hEmb]
  apply integrable_congr
  filter_upwards [ae_restrict_of_ae (ae_r42MarkedJacobian P s)] with p hp
  change r42ProfileJacobian P (r42MarkedHorizontal s p) * f (F p) = J p * f (F p)
  exact congrArg (fun j : ℝ ↦ j * f (F p)) hp.symm

end

end ABG4.Periodic
