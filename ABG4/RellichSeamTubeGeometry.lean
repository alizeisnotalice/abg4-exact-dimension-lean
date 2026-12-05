module

public import ABG4.RellichWedgeVolumeChart
public import ABG4.RellichTrueGraphSeams
public import ABG4.RellichNearestSeam
public import ABG4.RellichPhysicalSeams

/-!
# Tube-volume bound for the genuine graph seams
-/

@[expose] public section

namespace ABG4.Rellich

open Filter Function InnerProductSpace MeasureTheory Metric Set
open ABG4.Periodic Harmonic
open scoped Topology

noncomputable section

private theorem exists_basis_two_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 3) (v : E) (hv : ‖v‖ = 1) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ E, b 2 = v := by
  let s : Set (Fin 3) := {2}
  have ho : Orthonormal ℝ (s.domRestrict (fun _ ↦ v)) := by
    apply orthonormal_subsingleton_iff.mpr
    intro i
    exact hv
  obtain ⟨b,hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (by simpa using hE)
  exact ⟨b,hb 2 rfl⟩

/-- Every one-dimensional affine seam is the axis of a physical rigid
wedge chart, independently of its placement and orientation. -/
theorem exists_wedgeChart_axis_of_affineSeam (S : AffineSeam Space)
    (hS : Module.finrank ℝ S.direction = 1) :
    ∃ e : WedgePoint ≃ᵃⁱ[ℝ] Space, wedgeChartAxis e = S.carrier := by
  let a : WedgePoint := WithLp.toLp 2 ((0 : ℂ),(1 : ℝ))
  have ha : ‖a‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    norm_num [a])
  have hsource : Module.finrank ℝ WedgePoint = 3 := by
    rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).toLinearEquiv.finrank_eq]
    norm_num [Module.finrank_prod, Complex.finrank_real_complex]
  have htarget : Module.finrank ℝ Space = 3 := by simp [Space]
  have hd : S.direction ≠ ⊥ := by
    intro h
    rw [h,finrank_bot] at hS
    simp at hS
  obtain ⟨w,hw,hwne⟩ := S.direction.ne_bot_iff.mp hd
  let v := ‖w‖⁻¹ • w
  have hwPos := norm_pos_iff.mpr hwne
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hwPos.ne']
  have hVne : v ≠ 0 := by
    intro h
    rw [h,norm_zero] at hv
    simp at hv
  have hSpan : ℝ ∙ v = S.direction :=
    Submodule.eq_of_le_of_finrank_le
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (S.direction.smul_mem _ hw)))
      (by rw [hS,finrank_span_singleton hVne])
  obtain ⟨b,hb⟩ := exists_basis_two_eq hsource a ha
  obtain ⟨B,hB⟩ := exists_basis_two_eq htarget v hv
  let A := b.repr.trans B.repr.symm
  have hA : A a = v := by rw [← hb]; simp [A,hB]
  let e := A.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ S.base)
  have hAx (t : ℝ) : e (WithLp.toLp 2 ((0 : ℂ),t)) = t • v + S.base := by
    have hs : WithLp.toLp 2 ((0 : ℂ),t) = t • a := by
      apply WithLp.ofLp_injective
      exact Prod.ext (by simp [a,smul_eq_mul]) (by simp [a,smul_eq_mul])
    rw [hs]
    change A (t • a) + S.base = _
    rw [map_smul,hA]
  refine ⟨e,?_⟩
  ext x
  change (∃ t : ℝ, e (WithLp.toLp 2 ((0:ℂ),t)) = x) ↔ x-S.base ∈ S.direction
  simp only [hAx,← hSpan,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t,by simp⟩
  · rintro ⟨t,ht⟩
    exact ⟨t,by rw [ht,sub_add_cancel]⟩

/-- On each compact set, the full-distance collars of the actual graph
seams have volume little-o of their radius. -/
theorem tendsto_trueGraphSeam_collar_volume_div
    (P : ABG4.PhysicalStage.CapProfile) {K : Set Space} (hK : IsCompact K)
    (hne : (capProfileTrueGraphSeams P).Nonempty)
    {δ : ℕ → ℝ} (hδpos : ∀ j, 0 < δ j) (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun j ↦ volume.real (K ∩
      {x | infDist x (capProfileTrueGraphSeams P) ≤ 4*δ j}) / δ j) atTop (𝓝 0) := by
  classical
  let S := capProfileTrueGraphSeams P
  have hex (i : CapProfilePhysicalSeamIndex P) :=
    exists_wedgeChart_axis_of_affineSeam (capProfilePhysicalSeam P i)
      (finrank_capProfilePhysicalSeam P i)
  choose e he using hex
  have hR (i : CapProfilePhysicalSeamIndex P) :
      ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ K, ‖((e i).symm x).snd‖ ≤ R := by
    have hc : Continuous (fun x ↦ ((e i).symm x).snd) :=
      (WithLp.continuous_snd (p := 2) (α := ℂ) (β := ℝ)).comp (e i).symm.continuous
    obtain ⟨r,hr⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
    exact ⟨max 0 r,le_max_left _ _,fun x hx ↦ (hr x hx).trans (le_max_right _ _)⟩
  choose R hR₀ hRb using hR
  let A := ∑ i, R i
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ hR₀ i
  refine tendsto_volume_real_div_of_finite_wedge_tube_cover e (A := 4) (by norm_num) hA hδpos hδ _ ?_
  intro j x hx
  obtain ⟨z,hz,hzx,_⟩ := exists_nearest_seam_point (isClosed_capProfileTrueGraphSeams P) hne x
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz.2
  have hi' : z ∈ wedgeChartAxis (e i) := by rw [he]; exact hi
  have hd := (infDist_le_dist_of_mem (x := x) hi').trans (hzx.trans_le hx.2)
  have hAx := infDist_wedgeChartAxis (e i) (by norm_num : 0 < (1:ℝ)) ((e i).symm x)
  simp only [one_smul,AffineIsometryEquiv.apply_symm_apply,one_mul] at hAx
  have hXY := hRb i x hx.1
  have hiA : R i ≤ A := Finset.single_le_sum (fun k _ ↦ hR₀ k) (Finset.mem_univ i)
  have hY := (abs_le.mp (by simpa only [Real.norm_eq_abs] using hXY.trans hiA))
  apply mem_iUnion.mpr
  refine ⟨i,((e i).symm x).ofLp,⟨?_,hY⟩,?_⟩
  · rw [mem_closedBall,dist_zero_right]
    change ‖((e i).symm x).fst‖ ≤ 4*δ j
    exact hAx ▸ hd
  · exact (e i).apply_symm_apply x

/-- The same volume limit in the projected Cartesian integration chart,
restricted to the open cap of the actual graph. -/
theorem tendsto_trueGraphSeam_cartesian_volume_div (P : ABG4.PhysicalStage.CapProfile)
    (L M : ℝ) (hne : (capProfileTrueGraphSeams P).Nonempty)
    {δ : ℕ → ℝ} (hδpos : ∀ j, 0 < δ j) (hδ : Tendsto δ atTop (𝓝 0)) :
    let H := P.height ∘ rellichHorizontalPoint
    Tendsto (fun j ↦ volume.real (rellichOpenCap H L M ∩
      {w | infDist (rellichCartesianPoint w) (capProfileTrueGraphSeams P) ≤ 4*δ j}) /
        δ j) atTop (𝓝 0) := by
  intro H
  let cap := rellichGraphCap H L M
  let op := rellichOpenCap H L M
  let e := rellichCartesianChart
  let K := cartCoordinates ⁻¹' cap
  let S := capProfileTrueGraphSeams P
  let T (j : ℕ) := {x | infDist x S ≤ 4*δ j}
  have hH : Continuous H := P.continuous_height.comp rellichHorizontalPoint.continuous
  have hc := isCompact_rellichGraphCap hH L M
  have hK : IsCompact K := e.isCompact_preimage.mpr hc
  have hp := tendsto_trueGraphSeam_collar_volume_div P hK hne hδpos hδ
  have hOp := (isOpen_rellichOpenCap hH L M).measurableSet
  have hT (j : ℕ) : IsClosed (T j) :=
    isClosed_le (lipschitz_infDist_pt S).continuous continuous_const
  have hu (j : ℕ) : volume.real (op ∩ rellichCartesianPoint ⁻¹' T j) / δ j ≤
      volume.real (K ∩ T j) / δ j := by
    have hSet : cartCoordinates ⁻¹' (op ∩ rellichCartesianPoint ⁻¹' T j) =
        cartCoordinates ⁻¹' op ∩ T j := by
      ext x
      change (_ ∧ rellichCartesianPoint (cartCoordinates x) ∈ T j) ↔ _
      rw [rellichCartesianPoint_cartCoordinates]
      rfl
    have hm := measurePreserving_cartCoordinates.measure_preimage
      (hOp.inter ((hT j).measurableSet.preimage
        contDiff_rellichCartesianPoint.continuous.measurable)).nullMeasurableSet
    rw [hSet] at hm
    have he : (volume : Measure (Phase × ℝ)).real (op ∩ rellichCartesianPoint ⁻¹' T j) =
        volume.real (cartCoordinates ⁻¹' op ∩ T j) :=
      congrArg ENNReal.toReal hm.symm
    rw [he]
    exact div_le_div_of_nonneg_right
      (measureReal_mono (fun x hx ↦ ⟨rellichOpenCap_subset H L M hx.1,hx.2⟩)
        (hK.inter_right (hT j)).measure_ne_top) (hδpos j).le
  exact squeeze_zero (fun j ↦ div_nonneg measureReal_nonneg (hδpos j).le) hu hp

/-- Projection onto the horizontal variables loses at most a factor of
two in distances along the actual slope-one graph. -/
theorem dist_le_two_horizontal_of_on_capProfile_graph (P : ABG4.PhysicalStage.CapProfile)
    (hLip : LipschitzWith 1 P.height) {x y : Space}
    (hx : planarHeight (n := 2) x = P.height (dropLast x))
    (hy : planarHeight (n := 2) y = P.height (dropLast y)) :
    dist x y ≤ 2 * dist (dropLast x) (dropLast y) := by
  have hz := hLip.dist_le_mul (dropLast x) (dropLast y)
  rw [NNReal.coe_one,one_mul,← hx,← hy,Real.dist_eq] at hz
  have hSplit : (dist x y)^2 =
      (dist (dropLast x) (dropLast y))^2 + (planarHeight (n := 2) x - planarHeight (n := 2) y)^2 := by
    rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
    rfl
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  have hs := (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mpr hz
  rw [sq_abs] at hs
  nlinarith [sq_nonneg (dist (dropLast x) (dropLast y)),hSplit]

/-- A point in a true seam collar whose nearest graph point projects close
to a junction falls in a ball around the actual lifted junction. -/
theorem dist_le_lifted_junction_of_near_seam (P : ABG4.PhysicalStage.CapProfile)
    (hLip : LipschitzWith 1 P.height) {x q : Space} {p : Ambient 2}
    (hq : q ∈ capProfileTrueGraphSeams P) {δ A : ℝ}
    (hxq : dist x q ≤ 16*δ) (hp : dist (dropLast q) p ≤ A*δ) :
    dist x (horizontalLayer (P.height p) p) ≤ (16+2*A)*δ := by
  let y := horizontalLayer (P.height p) p
  have hy : planarHeight (n := 2) y = P.height (dropLast y) := by
    simp only [y,planarHeight,dropLast_horizontalLayer,horizontalLayer_height]
  have h := dist_le_two_horizontal_of_on_capProfile_graph P hLip
    (planarHeight_eq_of_mem_capProfileTrueGraphSeams P hq) hy
  rw [show dropLast y = p by simp [y]] at h
  calc
    dist x y ≤ dist x q + dist q y := dist_triangle _ _ _
    _ ≤ 16*δ + 2*(A*δ) := add_le_add hxq (h.trans (mul_le_mul_of_nonneg_left hp (by norm_num)))
    _ = _ := by ring

#print axioms exists_wedgeChart_axis_of_affineSeam
#print axioms tendsto_trueGraphSeam_collar_volume_div
#print axioms tendsto_trueGraphSeam_cartesian_volume_div
#print axioms dist_le_two_horizontal_of_on_capProfile_graph
#print axioms dist_le_lifted_junction_of_near_seam

end
end ABG4.Rellich
