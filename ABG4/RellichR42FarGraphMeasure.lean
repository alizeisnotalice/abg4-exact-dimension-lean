module

public import ABG4.RellichR42FarArea
public import ABG4.RellichR42FarCapWindow

@[expose] public section
namespace ABG4.Periodic

open ABG4.PhysicalStage ABG4.Rellich
open Filter Function Harmonic InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal MeasureTheory NNReal Topology

noncomputable section

def r42FarGraphPoint (P : CapProfile) (x : Ambient 2) : Space := r42TracePoint x (P.height x)

def r42FarGraphJacobian (P : CapProfile) (x : Ambient 2) : ℝ :=
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  Real.sqrt (1+(fderiv ℝ P.height x (e 0))^2+(fderiv ℝ P.height x (e 1))^2)

theorem r42_far_graph_point_measurable (P : CapProfile) : Measurable (r42FarGraphPoint P) := by
  exact ((r42Plate.continuous).add (P.continuous_height.smul continuous_const)).measurable

private theorem r42_far_graph_point_injective (P : CapProfile) : Injective (r42FarGraphPoint P) :=
  (show LeftInverse r42Horizontal (r42FarGraphPoint P) from fun x ↦ r42TracePoint_horizontal _ _).injective

private theorem r42_far_graph_mark_coordinates (f : Ambient 2 →ᵃ[ℝ] ℝ) (x : Ambient 2) :
    f x = f 0 + f.linear (EuclideanSpace.basisFun (Fin 2) ℝ 0) * x 0 +
      f.linear (EuclideanSpace.basisFun (Fin 2) ℝ 1)*x 1 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hx : x 0 • e 0 + x 1 • e 1 = x := by
    ext i
    fin_cases i <;> norm_num [e, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have h : f.linear x = f x - f 0 := by
    rw [← vsub_eq_sub, ← AffineMap.linear_apply_vsub]
    simp
  rw [← hx, map_add, map_smul, map_smul] at h
  rw [hx] at h
  simp only [smul_eq_mul] at h
  linarith

private theorem r42_far_graph_affine_derivative (f : Ambient 2 →ᵃ[ℝ] ℝ) (x : Ambient 2) :
    fderiv ℝ f x = f.linear.toContinuousLinearMap := by
  have h : (f : Ambient 2 → ℝ) = fun y ↦ f.linear.toContinuousLinearMap y + f 0 := by
    funext y
    have he : f.linear y = f y - f 0 := by
      rw [← vsub_eq_sub, ← AffineMap.linear_apply_vsub]
      simp
    change f y = f.linear y + f 0
    rw [he,sub_add_cancel]
  rw [h]
  exact (f.linear.toContinuousLinearMap.hasFDerivAt.add_const _).fderiv

private theorem r42_far_ae_distinct_mark (P : CapProfile) :
    ∀ᵐ x : Ambient 2, ∀ i j, P.affineHeight i x = P.affineHeight j x → P.affineHeight i = P.affineHeight j := by
  apply ae_all_iff.2
  intro i
  apply ae_all_iff.2
  intro j
  let f := P.affineHeight i
  let g := P.affineHeight j
  by_cases h : f = g
  · exact Eventually.of_forall fun _ _ ↦ h
  · let S := ({0} : AffineSubspace ℝ ℝ).comap (f-g)
    have hS (x : Ambient 2) : x ∈ S ↔ f x = g x := by simp [S,sub_eq_zero]
    have htop : S ≠ ⊤ := by
      intro hST
      exact h (AffineMap.ext fun x ↦ (hS x).mp (hST ▸ AffineSubspace.mem_top ℝ (Ambient 2) x))
    have hz : ∀ᵐ x : Ambient 2, x ∉ (S : Set (Ambient 2)) :=
      ae_iff.mpr (by simpa using Measure.addHaar_affineSubspace (volume : Measure (Ambient 2)) S htop)
    exact hz.mono fun x hx hxEq ↦ (hx ((hS x).2 hxEq)).elim

private theorem r42_far_jacobian_on_mark (P : CapProfile) (i : Fin P.cellCount) :
    let f := P.affineHeight i
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    ∀ᵐ x : Ambient 2, x ∈ P.cell i →
      r42FarGraphJacobian P x = Real.sqrt (1+(f.linear (e 0))^2+(f.linear (e 1))^2) := by
  intro f e
  filter_upwards [ae_eventuallyEq_affine_capProfile P, r42_far_ae_distinct_mark P] with x hx hSame hxI
  obtain ⟨j,hj⟩ := hx
  have hi := P.height_eq hxI
  have hij : P.affineHeight i = P.affineHeight j := hSame _ _ (hi.symm.trans hj.self_of_nhds)
  rw [← hij] at hj
  unfold r42FarGraphJacobian
  rw [hj.fderiv_eq, r42_far_graph_affine_derivative]
  rfl

/-- The projected graph Jacobian on a finite marked profile carries
ordinary Lebesgue measure to the exact Hausdorff surface area. -/
theorem r42_far_capProfile_graph_area {P : CapProfile} {S : Set (Ambient 2)}
    (hS : MeasurableSet S) :
    let G := r42FarGraphPoint P
    let J := r42FarGraphJacobian P
    (μHE[2] : Measure Space).restrict (G '' S) =
      ((volume.restrict S).withDensity (fun x ↦ ENNReal.ofReal (J x))).map G := by
  intro G J
  classical
  haveI : NeZero P.cellCount := ⟨by
    intro h
    obtain ⟨i,_⟩ := P.exists_cell 0
    exact Fin.elim0 (h ▸ i)⟩
  let C (i : Fin P.cellCount) := disjointed (fun i ↦ S ∩ P.cell i) i
  have hC (i : Fin P.cellCount) : MeasurableSet (C i) := by
    change MeasurableSet (disjointed (fun i ↦ S ∩ P.cell i) i)
    rw [disjointed_eq_inter_compl]
    exact (hS.inter (P.closedCell i).measurableSet).inter
      (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        (hS.inter (P.closedCell j).measurableSet).compl)
  have hCS (i : Fin P.cellCount) : C i ⊆ P.cell i :=
    (disjointed_subset (fun i ↦ S ∩ P.cell i) i).trans inter_subset_right
  have hUnion : (⋃ i, C i) = S := by
    dsimp [C]
    rw [iUnion_disjointed, ← inter_iUnion, P.covers, inter_univ]
  have hDisj : Pairwise (Disjoint on C) := disjoint_disjointed _
  have hImageDisj : Pairwise (Disjoint on fun i ↦ G '' C i) :=
    fun i j hij ↦ Set.disjoint_image_of_injective (r42_far_graph_point_injective P) (hDisj hij)
  have hEq (i : Fin P.cellCount) : EqOn G
      (r42AffineGraph (P.affineHeight i 0)
        ((P.affineHeight i).linear (EuclideanSpace.basisFun (Fin 2) ℝ 0))
        ((P.affineHeight i).linear (EuclideanSpace.basisFun (Fin 2) ℝ 1))) (C i) := by
    intro x hx
    unfold G r42FarGraphPoint r42AffineGraph
    rw [P.height_eq (hCS i hx), r42_far_graph_mark_coordinates]
  have hImage (i : Fin P.cellCount) : MeasurableSet (G '' C i) := by
    rw [(hEq i).image_eq]
    exact (measurableEmbedding_r42AffineGraph _ _ _).measurableSet_image.mpr (hC i)
  have hLocal (i : Fin P.cellCount) :
      (μHE[2] : Measure Space).restrict (G '' C i) =
        ((volume.restrict (C i)).withDensity (fun x ↦ ENNReal.ofReal (J x))).map G := by
    let f := P.affineHeight i
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    let j : ℝ := Real.sqrt (1+(f.linear (e 0))^2+(f.linear (e 1))^2)
    rw [(hEq i).image_eq, r42_affineGraphArea_restrict_eq_map]
    have hJ : (fun x ↦ ENNReal.ofReal (J x)) =ᵐ[volume.restrict (C i)]
        (fun _ ↦ ENNReal.ofReal j) := by
      filter_upwards [ae_restrict_mem (hC i),ae_restrict_of_ae (r42_far_jacobian_on_mark P i)] with x hx h
      exact congrArg ENNReal.ofReal (h (hCS i hx))
    rw [withDensity_congr_ae hJ, withDensity_const, Measure.map_smul _ (r42_far_graph_point_measurable P).aemeasurable]
    congr 1
    exact Measure.map_congr ((ae_restrict_mem (hC i)).mono fun x hx ↦ (hEq i hx).symm)
  rw [← hUnion, image_iUnion, Measure.restrict_iUnion hImageDisj hImage,
    Measure.restrict_iUnion hDisj hC, withDensity_sum,
    Measure.map_sum (r42_far_graph_point_measurable P).aemeasurable]
  congr 1
  funext i
  exact hLocal i

theorem measurable_r42FarGraphJacobian (P : CapProfile) : Measurable (r42FarGraphJacobian P) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have h (i : Fin 2) : Measurable (fun x ↦ fderiv ℝ P.height x (e i)) :=
    ((ContinuousLinearMap.apply ℝ ℝ (e i)).continuous.measurable).comp (measurable_fderiv ℝ _)
  exact Real.continuous_sqrt.measurable.comp ((measurable_const.add ((h 0).pow_const 2)).add ((h 1).pow_const 2))

/-- Hausdorff integration on the graph equals integration in the projected
plane with the exact Jacobian, including integrability. -/
theorem r42_far_capProfile_graph_integral {P : CapProfile} {S : Set (Ambient 2)}
    (hS : MeasurableSet S) {f : Space → ℝ} (hf : Measurable f) :
    let G := r42FarGraphPoint P
    let J := r42FarGraphJacobian P
    (IntegrableOn f (G '' S) μHE[2] ↔ IntegrableOn (fun x ↦ J x*f (G x)) S volume) ∧
    (∫ x in G '' S, f x ∂μHE[2]) = ∫ x in S, J x*f (G x) := by
  intro G J
  let d (x : Ambient 2) := ENNReal.ofReal (J x)
  have hd : Measurable d := (measurable_r42FarGraphJacobian P).ennreal_ofReal
  have hTop : ∀ᵐ x ∂volume.restrict S, d x < ⊤ := Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hej (x : Ambient 2) : (d x).toReal = J x := ENNReal.toReal_ofReal (Real.sqrt_nonneg _)
  have hG : Measurable G := r42_far_graph_point_measurable P
  have hArea : (μHE[2] : Measure Space).restrict (G '' S) = ((volume.restrict S).withDensity d).map G :=
    r42_far_capProfile_graph_area hS
  constructor
  · rw [IntegrableOn, hArea, integrable_map_measure hf.aestronglyMeasurable hG.aemeasurable,
      integrable_withDensity_iff_integrable_smul' hd hTop]
    simp only [Pi.smul_apply, smul_eq_mul, hej, comp_apply]
    rfl
  · rw [hArea, integral_map hG.aemeasurable hf.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hd hTop]
    simp only [smul_eq_mul, hej]

theorem r42_far_graphJacobian_cartesian (P : CapProfile) (p : Phase)
    (hP : DifferentiableAt ℝ P.height (rellichHorizontalPoint p)) :
    r42FarGraphJacobian P (rellichHorizontalPoint p) =
      rellichGraphJacobian (P.height ∘ rellichHorizontalPoint) p := by
  have h0 : rellichHorizontalPoint (1,0) = EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
    ext i
    fin_cases i <;> norm_num [rellichHorizontalPoint_apply,EuclideanSpace.basisFun_apply,EuclideanSpace.single]
  have h1 : rellichHorizontalPoint (0,1) = EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i
    fin_cases i <;> norm_num [rellichHorizontalPoint_apply,EuclideanSpace.basisFun_apply,EuclideanSpace.single]
  have he : fderiv ℝ (P.height ∘ rellichHorizontalPoint) p =
      fderiv ℝ P.height (rellichHorizontalPoint p) ∘L rellichHorizontalPoint := by
    rw [fderiv_comp p hP rellichHorizontalPoint.differentiableAt, rellichHorizontalPoint.fderiv]
  rw [rellichGraphJacobian, rellichSlopeSq, he, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, h0,h1,r42FarGraphJacobian,add_assoc]

#print axioms r42_far_capProfile_graph_area
#print axioms r42_far_capProfile_graph_integral
#print axioms r42_far_graphJacobian_cartesian

end

end ABG4.Periodic
