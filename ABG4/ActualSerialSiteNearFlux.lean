module

public import ABG4.ActualSerialSiteNearGeometry
public import ABG4.ActualSerialSiteAffine
public import ABG4.RellichR42RimEntropy
public import ABG4.RellichR42OrientedSerialComparison

@[expose] public section

namespace ABG4.ActualSerialSiteNearFlux

open ActualSerialSiteAffine ActualSerialSiteMass ActualSerialSiteNearGeometry ActualSerialSiteNormalization
open ActualSerialStageDensity ActualStageEntropyBalance Filter Function Harmonic MeasureTheory Metric
open MixedPhaseGeometry Periodic PhysicalEntropyNear PhysicalMixedLayout PhysicalStage Set TaperedGenerator
open scoped ContDiff ENNReal InnerProductSpace RealInnerProductSpace Topology

noncomputable section

local notation "area" => (μHE[2] : Measure (Ambient 3))

variable {T : Phase → ℝ} (d : PeriodicGraphData T) (B : GeneratorBounds (taperRoot d))

private theorem measurable_unitSiteDensity (Q : OctadicPlacement) (lam : ℝ) (j : ℕ) :
    Measurable (unitSiteDensity B Q lam j) :=
  ((measurable_serialStageDensity B j).comp Q.chart.continuous.measurable).div_const _

private theorem unitSiteDensity_nonneg (Q : OctadicPlacement) {lam : ℝ}
    (hlam : 0 < lam) (j : ℕ) (y : Ambient 3) : 0 ≤ unitSiteDensity B Q lam j y :=
  div_nonneg ENNReal.toReal_nonneg hlam.le

/-- The actual unit-site near densities have the order furnished by
nested Brownian continuation. The global gain is an upper bound for the
gain on the physical near plate. -/
theorem actual_serial_near_gain (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    let Q := serialPlacement (taperRoot d) n
    let old := unitSiteDensity B Q lam n
    let new := unitSiteDensity B Q lam (n+1)
    let S := actualUnitNear d B n
    let O := Q.chart ⁻¹' removedSurface B n
    let N := Q.chart ⁻¹' replacementSurface B n
    old ≤ᵐ[(area).restrict S] new ∧
      (∫ y in S, new y-old y ∂(area)) ≤ (∫ y in O, old y ∂(area)) - (∫ y in N, new y ∂(area)) := by
  intro Q old new S O N
  let C := sharedSurface B n
  let a := octadicScale Q.exponent
  let k := ENNReal.ofReal (a^2*lam)
  obtain ⟨g,_,hg,_⟩ := whole_shared_flux_gain B n
  let f := fun y ↦ ENNReal.ofReal (old y)
  let f' := fun y ↦ ENNReal.ofReal (new y)
  have hf : Measurable f := (measurable_unitSiteDensity d B Q lam n).ennreal_ofReal
  have hK0 : k ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos (sq_pos_of_pos (octadicScale_pos _)) hlam)).ne'
  have hAll : old ≤ᵐ[(area).restrict (Q.chart ⁻¹' C)] new := by
    let σAll := (area).restrict (Q.chart ⁻¹' C)
    have hC : MeasurableSet C := isClosed_frontier.measurableSet.inter isClosed_frontier.measurableSet
    have hAllFront : C ⊆ frontier (stage B 1 n) := inter_subset_left
    have hAllFront' : C ⊆ frontier (stage B 1 (n+1)) := inter_subset_right
    have hLe : (siteFlux B n).restrict C ≤ (siteFlux B (n+1)).restrict C := by
      rw [← hg]
      apply Measure.le_iff.mpr
      intro J _
      change (siteFlux B n).restrict C J ≤ ((siteFlux B n).restrict C + g) J
      rw [add_apply]
      exact le_self_add
    have hM : ((siteFlux B n).restrict C).map Q.chart.symm ≤
        ((siteFlux B (n+1)).restrict C).map Q.chart.symm :=
      Measure.map_mono hLe Q.chart.symm.continuous.measurable
    rw [serialFlux_pullback B Q n hlam hC hAllFront,
      serialFlux_pullback B Q (n+1) hlam hC hAllFront'] at hM
    have hArea : σAll = (ENNReal.ofReal (a^2))⁻¹ • ((area).restrict C).map Q.chart.symm := by
      rw [placement_area_pullback Q hC,smul_smul]
      dsimp only [a]
      rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (octadicScale_pos _))).ne'
        ENNReal.ofReal_ne_top,one_smul]
    have hArea' : (area).restrict C = (siteArea B n).restrict C := by
      rw [siteArea,Measure.restrict_restrict_of_subset hAllFront]
    let : SigmaFinite ((area).restrict C) :=
      hArea'.symm ▸ inferInstanceAs (SigmaFinite ((siteArea B n).restrict C))
    let : SigmaFinite (((area).restrict C).map Q.chart.symm) :=
      Q.chart.toMeasurableEquiv.symm.measurableEmbedding.sigmaFinite_map
    let b := ((ENNReal.ofReal (a^2))⁻¹).toNNReal
    have hb : (b:ℝ≥0∞) = (ENNReal.ofReal (a^2))⁻¹ :=
      ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr
        (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (octadicScale_pos _))).ne')
    have hAreaNN : σAll = b • ((area).restrict C).map Q.chart.symm := by
      rw [hArea]
      ext J _
      simp only [Measure.smul_apply,Measure.nnreal_smul_coe_apply,hb,smul_eq_mul]
    let : SigmaFinite σAll := hAreaNN.symm ▸ inferInstance
    have hAE : f ≤ᵐ[σAll] f' := by
      apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hf
      intro J hJ _
      rw [← withDensity_apply _ hJ,← withDensity_apply _ hJ]
      apply (ENNReal.mul_le_mul_iff_right hK0 ENNReal.ofReal_ne_top).mp
      simpa only [Measure.smul_apply,smul_eq_mul] using hM J
    filter_upwards [hAE] with y hy
    exact (ENNReal.ofReal_le_ofReal_iff (unitSiteDensity_nonneg d B Q hlam (n+1) y)).mp hy
  obtain ⟨_,_,hInt,hMass⟩ := unitSiteDensity_mass_balance B n Q hlam
  have hSub : S ⊆ Q.chart ⁻¹' C := fun _ h ↦ h.1
  refine ⟨ae_mono (Measure.restrict_mono hSub le_rfl) hAll,?_⟩
  rw [hMass]
  exact setIntegral_mono_set hInt (hAll.mono fun _ h ↦ sub_nonneg.mpr h)
    (Eventually.of_forall fun _ h ↦ h.1)

/-- The normalized density on a flat plate is the nonnegative part of
the actual one-sided derivative in the same chart. -/
theorem actual_serial_unit_flat_density_eq (Q : OctadicPlacement) (j : ℕ) {lam r : ℝ}
    (hlam : 0 < lam) (hr : 0 < r) {A : Set (Ambient 3)} (hA : MeasurableSet A)
    (hFront : Q.chart '' A ⊆ frontier (stage B 1 j)) (hPlate : ∀ z ∈ A, z 2 = 0)
    (hHalf : ∀ c ∈ A, ∀ z ∈ ball c r, (Q.chart z ∈ stage B 1 j ↔ 0 < (z-c) 2))
    (v : Ambient 3 → ℝ)
    (hSlope : ∀ x ∈ A,
      HasDerivWithinAt (fun s : ℝ ↦ unitSitePotential B Q lam j (x+s • r42Normal)) (v x) (Ici 0) 0) :
    unitSiteDensity B Q lam j =ᵐ[(area).restrict A] fun y ↦ max 0 (v y) := by
  let L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3 := LinearIsometryEquiv.refl ℝ _
  have hNormal : affineFaceNormal L = r42Normal := rfl
  let a := octadicScale Q.exponent
  have ha : 0 < a := octadicScale_pos _
  let U := fun c : A ↦ ball (c : Ambient 3) (r/4)
  have hCover : A ⊆ ⋃ c : A, U c := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (by positivity)⟩
  obtain ⟨K,hK,hKC⟩ := (HereditarilyLindelofSpace.isLindelof A).elim_countable_subcover
    U (fun _ ↦ isOpen_ball) hCover
  let P (k : K) := A ∩ U k
  have hUnion : A = ⋃ k : K, P k := by
    ext z
    constructor
    · intro hz
      obtain ⟨c,hc,hzC⟩ := mem_iUnion₂.mp (hKC hz)
      exact mem_iUnion.mpr ⟨⟨c,hc⟩,hz,hzC⟩
    · intro hz
      obtain ⟨c,hc⟩ := mem_iUnion.mp hz
      exact hc.1
  let : Countable K := hK.to_subtype
  rw [hUnion]
  apply (ae_restrict_iUnion_iff _ _).mpr
  intro k
  let c : Ambient 3 := ((k : A) : Ambient 3)
  let S := Q.chart '' P k
  let Z := Q.chart ⁻¹' ball (Q.chart c) (a*r/4)
  have hS : MeasurableSet S :=
    Q.chart.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
      (hA.inter isOpen_ball.measurableSet)
  have hSFront : S ⊆ frontier (stage B 1 j) := (image_mono inter_subset_left).trans hFront
  have hSBall : S ⊆ ball (Q.chart c) (a*r/4) := by
    rintro _ ⟨z,hz,rfl⟩
    have hz' : dist z c < r/4 := mem_ball.mp hz.2
    rw [mem_ball]
    change dist (Q.place z) (Q.place c) < _
    rw [Q.dist_place,mul_div_assoc]
    exact mul_lt_mul_of_pos_left hz' ha
  have hDom (x : Ambient 3) (hx : x ∈ ball (Q.chart c) (a*r)) :
      x ∈ stage B 1 j ↔ 0 < ⟪x-Q.chart c,Q.frame (affineFaceNormal L)⟫_ℝ := by
    obtain ⟨z,rfl⟩ := Q.chart.surjective x
    have hz' := mem_ball.mp hx
    change dist (Q.place z) (Q.place c) < _ at hz'
    rw [Q.dist_place] at hz'
    have hz : z ∈ ball c r := mem_ball.mpr ((mul_lt_mul_iff_of_pos_left ha).mp hz')
    have hEq : ⟪Q.chart z-Q.chart c,Q.frame r42Normal⟫_ℝ = a*(z-c) 2 := by
      change ⟪Q.center+a • Q.frame z-(Q.center+a • Q.frame c),Q.frame r42Normal⟫_ℝ = _
      rw [add_sub_add_left_eq_sub,← smul_sub,← map_sub,real_inner_smul_left,Q.frame.inner_map_map,
        ← ReflectedKernel.plateHeight_apply,r42_normal_height]
    rw [hNormal,hEq,mul_pos_iff_of_pos_left ha]
    exact hHalf c k.val.property z hz
  obtain ⟨G,hG,hAgree,hRN⟩ := unitSiteDensity_eq_affine_derivative B Q j hlam
    (mul_pos ha hr) L hDom hS hSFront hSBall
  have hPre : Q.chart ⁻¹' S = P k := Q.chart.injective.preimage_image _
  rw [hPre] at hRN
  filter_upwards [hRN, ae_restrict_mem (hA.inter isOpen_ball.measurableSet)] with y hy hyP
  have hyZ : y ∈ Z := hSBall (mem_image_of_mem _ hyP)
  have hPlane : ⟪y-c,affineFaceNormal L⟫_ℝ = 0 := by
    rw [hNormal,← ReflectedKernel.plateHeight_apply,r42_normal_height]
    change y 2 - c 2 = 0
    rw [hPlate y hyP.1,hPlate c k.val.property,sub_zero]
  have hD := hasDerivWithinAt_affineFace_inward_of_eqOn c L
    (isOpen_ball.preimage Q.chart.continuous) hyZ hPlane
    (hG.differentiable (by simp) y) hAgree
  have hD' := hSlope y hyP.1
  rw [← hNormal] at hD'
  have he := (hD.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hD'.derivWithin (uniqueDiffWithinAt_Ici 0))
  rw [hy,he]

/-- Pointwise bounds for the inward slope on a flat plate control its
actual normalized Radon--Nikodym density. -/
theorem actual_serial_unit_flat_density_le (Q : OctadicPlacement) (j : ℕ) {lam r M : ℝ}
    (hlam : 0 < lam) (hr : 0 < r) (hM : 0 ≤ M) {A : Set (Ambient 3)} (hA : MeasurableSet A)
    (hFront : Q.chart '' A ⊆ frontier (stage B 1 j)) (hPlate : ∀ z ∈ A, z 2 = 0)
    (hHalf : ∀ c ∈ A, ∀ z ∈ ball c r, (Q.chart z ∈ stage B 1 j ↔ 0 < (z-c) 2))
    (hSlope : ∀ x ∈ A, ∃ v ≤ M,
      HasDerivWithinAt (fun s : ℝ ↦ unitSitePotential B Q lam j (x+s • r42Normal)) v (Ici 0) 0) :
    ∀ᵐ y ∂(area).restrict A, unitSiteDensity B Q lam j y ≤ M := by
  let v (x : Ambient 3) := derivWithin (fun s : ℝ ↦ unitSitePotential B Q lam j (x+s • r42Normal)) (Ici 0) 0
  have hD (x : Ambient 3) (hx : x ∈ A) :
      HasDerivWithinAt (fun s : ℝ ↦ unitSitePotential B Q lam j (x+s • r42Normal)) (v x) (Ici 0) 0 := by
    obtain ⟨_, _, hd⟩ := hSlope x hx
    simpa only [v, hd.derivWithin (uniqueDiffWithinAt_Ici 0)] using hd
  have hEq := actual_serial_unit_flat_density_eq d B Q j hlam hr hA hFront hPlate hHalf v hD
  filter_upwards [hEq, ae_restrict_mem hA] with x hx hxA
  obtain ⟨u, hu, hd⟩ := hSlope x hxA
  rw [hx, show v x = u from hd.derivWithin (uniqueDiffWithinAt_Ici 0)]
  exact max_le hM hu

/-- The reflected old solution identifies the actual normalized flux on
any measurable part of the old plate within radius 0.42. -/
theorem actual_serial_old_near_plate_density_eq (n : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hU : R42FlatOldSiteData (r42ChartOldProfile (serialPlacement (taperRoot d) n) (stage B 1 n)
      (octadicScale (serialPlacement (taperRoot d) n).exponent * lam)))
    {A : Set (Ambient 3)} (hA : MeasurableSet A)
    (hRadius : A ⊆ closedBall 0 (42/100:ℝ)) (hPlate : ∀ y ∈ A, y 2 = 0) :
    let Q := serialPlacement (taperRoot d) n
    let V := r42ChartOddOld Q (stage B 1 n) lam
    unitSiteDensity B Q lam n =ᵐ[(area).restrict A]
      fun y ↦ max 0 (deriv (fun s : ℝ ↦ V (y+s • r42Normal)) 0) := by
  let Q := serialPlacement (taperRoot d) n
  let D := stage B 1 n
  let U := r42ChartOldProfile Q D (octadicScale Q.exponent*lam)
  let V := r42ChartOddOld Q D lam
  have hWide : ∀ x ∈ A, ‖x‖ ≤ (42:ℝ)/100 := by
    intro x hx
    simpa only [mem_closedBall,dist_zero_right] using hRadius hx
  have hFront : Q.chart '' A ⊆ frontier D := by
    rintro _ ⟨y,hy,rfl⟩
    apply (actual_serial_old_unit_frontier d B n (closedBall_subset_ball
      (by norm_num : (42:ℝ)/100 < 469/1000) (hRadius hy))).mpr
    exact hPlate y hy
  have hLocal (c : Ambient 3) (hc : c ∈ A) (z : Ambient 3) (hz : z ∈ ball c (1/4:ℝ)) :
      Q.chart z ∈ D ↔ 0 < (z-c) 2 := by
    have hNorm : z ∈ ball 0 (37/50:ℝ) := by
      rw [mem_ball,dist_zero_right]
      have h := norm_le_insert' z c
      rw [← dist_eq_norm] at h
      linarith only [h,mem_ball.mp hz,hWide c hc]
    rw [actual_serial_old_unit_domain d B n hNorm]
    change 0 < z 2 ↔ 0 < z 2 - c 2
    rw [hPlate c hc,sub_zero]
  apply actual_serial_unit_flat_density_eq d B Q n hlam (by norm_num : (0:ℝ) < 1/4)
    hA hFront hPlate hLocal
  intro y hy
  have hy47 : ‖y‖ ≤ (47:ℝ)/100 := (hWide y hy).trans (by norm_num)
  have hy0 : ReflectedKernel.plateHeight r42Normal y = 0 := (r42_normal_height y).trans (hPlate y hy)
  have hBall : y ∈ ball 0 (74/100:ℝ) := by
    rw [mem_ball,dist_zero_right]
    exact hy47.trans_lt (by norm_num)
  have hG : ContDiffAt ℝ ∞ V y := by
    have hs := (ReflectedKernel.harmonicOnNhd_contDiffOn_oddHalfBallData
      (by norm_num : (0:ℝ) < 74/100) r42Normal_norm hU.continuous hU.nonneg hU.zero hU.smooth hU.laplacian).2
    exact (hs y hBall).contDiffAt (isOpen_ball.mem_nhds hBall)
  have hAxs : DifferentiableAt ℝ (fun s : ℝ ↦ V (y+s • r42Normal)) 0 := by
    let f : ℝ → Ambient 3 := fun s ↦ y+s • r42Normal
    have hd : DifferentiableAt ℝ V (f 0) := by
      have he : f 0 = y := by simp [f]
      rw [he]
      exact hG.differentiableAt (by simp)
    exact hd.comp 0 (by unfold f; fun_prop)
  have hEq : (fun s : ℝ ↦ V (y+s • r42Normal)) =ᶠ[𝓝[Ici 0] 0]
      fun s : ℝ ↦ unitSitePotential B Q lam n (y+s • r42Normal) := by
    have hC : Continuous (fun s : ℝ ↦ y+s • r42Normal) := by fun_prop
    have hNN : ∀ᶠ s : ℝ in 𝓝[Ici 0] 0, y+s • r42Normal ∈ ball 0 (74/100:ℝ) :=
      mem_nhdsWithin_of_mem_nhds (hC.continuousAt (x := 0) (isOpen_ball.mem_nhds (by simpa using hBall)))
    filter_upwards [hNN,self_mem_nhdsWithin] with s hs hs0
    have hPlane : 0 ≤ ReflectedKernel.plateHeight r42Normal (y+s • r42Normal) := by
      rw [map_add,map_smul,hy0,zero_add,smul_eq_mul,ReflectedKernel.plateHeight_apply,
        real_inner_self_eq_norm_sq,r42Normal_norm,one_pow,mul_one]
      exact hs0
    have hR : ‖y+s • r42Normal‖ ≤ (37:ℝ)/50 := by
      have hh := mem_ball.mp hs
      rw [dist_zero_right] at hh
      linarith only [hh]
    change V (y+s • r42Normal) = r42ChartPotential Q D (octadicScale Q.exponent*lam) (y+s • r42Normal)
    change r42ChartOddOld Q D lam (y+s • r42Normal) = _
    rw [r42ChartOddOld,ReflectedKernel.oddHalfBallData,ite_eq_left hPlane]
    exact r42_chartOldProfile_matches Q D _ hR
  exact hAxs.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hEq.symm self_mem_Ici

/-- The old normal bound applies to the actual serialized density on the
measurable old plate. -/
theorem actual_serial_old_near_plate_density_le (n : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hU : R42FlatOldSiteData (r42ChartOldProfile (serialPlacement (taperRoot d) n) (stage B 1 n)
      (octadicScale (serialPlacement (taperRoot d) n).exponent * lam)))
    {A : Set (Ambient 3)} (hA : MeasurableSet A)
    (hRadius : A ⊆ closedBall 0 (42/100:ℝ)) (hPlate : ∀ y ∈ A, y 2 = 0) :
    ∀ᵐ y ∂(area).restrict A, unitSiteDensity B (serialPlacement (taperRoot d) n) lam n y ≤ 128 := by
  filter_upwards [actual_serial_old_near_plate_density_eq d B n hlam hU hA hRadius hPlate,
    ae_restrict_mem hA] with y hy hyA
  have hy47 : ‖y‖ ≤ (47:ℝ)/100 := by
    have hr := mem_closedBall.mp (hRadius hyA)
    rw [dist_zero_right] at hr
    linarith
  have hy0 : ReflectedKernel.plateHeight r42Normal y = 0 := (r42_normal_height y).trans (hPlate y hyA)
  have hNormal := (ReflectedKernel.oddHalfBallData_normal_bounds_at_47_100_and_355_1000
    r42Normal_norm hU.continuous hU.nonneg hU.zero hU.smooth hU.laplacian hU.normalized).1 y hy47 hy0
  rw [hy]
  exact max_le (by norm_num) hNormal

/-- Exact outer part of the common near surface, with a fixed reflection
radius in the actual oriented site chart. -/
def actualUnitNearOuter (n : ℕ) : Set (Ambient 3) :=
  {z ∈ actualUnitNear d B n | ∃ i : Fin 2, (51:ℝ)/200 ≤ |r42Horizontal z i|}

theorem measurableSet_actualUnitNearOuter (n : ℕ) : MeasurableSet (actualUnitNearOuter d B n) := by
  have h : {z : Ambient 3 | ∃ i : Fin 2, (51:ℝ)/200 ≤ |r42Horizontal z i|} =
      ⋃ i : Fin 2, {z : Ambient 3 | (51:ℝ)/200 ≤ |r42Horizontal z i|} := by
    ext z
    simp only [mem_ofPred_eq,mem_iUnion]
  change MeasurableSet (actualUnitNear d B n ∩
    {z | ∃ i : Fin 2, (51:ℝ)/200 ≤ |r42Horizontal z i|})
  rw [h]
  exact (measurableSet_actualUnitNear d B n).inter (MeasurableSet.iUnion fun i ↦
    (isClosed_le continuous_const ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).comp
      r42Horizontal.continuous).abs).measurableSet)

/-- The normalized physical post-site density on the outer near plate is
at most 2^22. The Brownian comparison and reflection use the installed frame. -/
theorem actual_serial_outer_near_density_le (n : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hRight : let Q := serialPlacement (taperRoot d) n
      HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential (stage B 1 n)
        (Q.center + s • r42ChartNormal Q)) lam (Ici 0) 0) :
    ∀ᵐ y ∂(area).restrict (actualUnitNearOuter d B n),
      unitSiteDensity B (serialPlacement (taperRoot d) n) lam (n+1) y ≤ (2:ℝ)^22 := by
  let Q := serialPlacement (taperRoot d) n
  let E := stage B 1 (n+1)
  let a := octadicScale Q.exponent
  let R := a/1024
  let K := (257:ℝ)*(a*lam)
  let ν := r42ChartNormal Q
  have ha : 0 < a := octadicScale_pos _
  have hR : 0 < R := by dsimp [R]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨hE,_,hUpper,hLower,hCont,_⟩ := r42_finite_stage_geometry B 1 (n+1)
  have hValue := (r42_actual_serial_orientedComparison d B n hlam hRight).1
  have hFlat (c : Ambient 3) (hc : c ∈ actualUnitNearOuter d B n) (z : Ambient 3)
      (hz : z ∈ ball c (1/1024:ℝ)) : Q.chart z ∈ E ↔ 0 < (z-c) 2 :=
    actual_serial_outer_unit_halfBall d B n hc.1 hc.2 hz
  have hPlate (z : Ambient 3) (hz : z ∈ actualUnitNearOuter d B n) : z 2 = 0 := by
    have h := hz.1
    rw [actualUnitNear_eq d B n] at h
    exact h.1.1
  have hFront : Q.chart '' (actualUnitNearOuter d B n) ⊆ frontier E := by
    rintro _ ⟨z,hz,rfl⟩
    exact hz.1.1.2
  apply actual_serial_unit_flat_density_le d B Q (n+1) hlam (by norm_num : (0:ℝ) < 1/1024)
    (by positivity) (measurableSet_actualUnitNearOuter d B n) hFront hPlate hFlat
  intro c hc
  have hHeight (z : Ambient 3) :
      ReflectedKernel.plateHeight ν (Q.chart z-Q.chart c) = a*(z-c) 2 := by
    change ReflectedKernel.plateHeight ν
      (Q.center+a • Q.frame z-(Q.center+a • Q.frame c)) = _
    rw [add_sub_add_left_eq_sub,← smul_sub,← map_sub,map_smul,smul_eq_mul,
      ReflectedKernel.plateHeight_apply,show ν = Q.frame r42Normal from rfl,
      Q.frame.inner_map_map,← ReflectedKernel.plateHeight_apply,r42_normal_height]
  have hHalf (z : Ambient 3) (hz : z ∈ ball (Q.chart c) R) :
      z ∈ E ↔ 0 < ReflectedKernel.plateHeight ν (z-Q.chart c) := by
    obtain ⟨y,rfl⟩ := Q.chart.surjective z
    have h := mem_ball.mp hz
    change dist (Q.place y) (Q.place c) < a/1024 at h
    rw [Q.dist_place] at h
    have hy : dist y c < (1:ℝ)/1024 := (mul_lt_mul_iff_of_pos_left ha).mp
      (by convert h using 1; dsimp [a]; ring)
    rw [hHeight,mul_pos_iff_of_pos_left ha]
    exact hFlat c hc y (mem_ball.mpr hy)
  have hBnd (z : Ambient 3) (hz : z ∈ closedBall (Q.chart c) (R/2)) :
      planarFluxPotential E z ≤ K := by
    obtain ⟨y,rfl⟩ := Q.chart.surjective z
    have h := mem_closedBall.mp hz
    change dist (Q.place y) (Q.place c) ≤ a/1024/2 at h
    rw [Q.dist_place] at h
    have hd : dist y c ≤ (1:ℝ)/2048 := (mul_le_mul_iff_of_pos_left ha).mp
      (by convert h using 1; dsimp [a]; ring)
    have hcN : ‖c‖ ≤ (42:ℝ)/100 := by simpa only [mem_closedBall,dist_zero_right] using hc.1.2
    have hyN : ‖y‖ ≤ (47:ℝ)/100 := by
      have hh := norm_le_insert' y c
      rw [← dist_eq_norm] at hh
      linarith only [hh,hd,hcN]
    have hb := (div_le_iff₀ (mul_pos ha hlam)).mp (hValue y hyN)
    exact hb
  obtain ⟨g,hg,hAgree⟩ := ReflectedKernel.exists_smooth_planarFluxPotential_of_halfBall
    hE hUpper hLower hR (r42_chartNormal_norm Q) hHalf
  let L := (LinearIsometryEquiv.refl ℝ (Ambient 3)).trans Q.frame
  have hL : affineFaceNormal L = ν := rfl
  have hDer := MixedHighStageNormalBound.actual_affine_normal_derivative_le hE hUpper hLower hCont
    hR hK L (fun y hy ↦ by simpa only [hL,ReflectedKernel.plateHeight_apply] using hHalf y hy) hBnd
    (hg.differentiable (by simp) (Q.chart c))
    (by simpa only [hL,ReflectedKernel.plateHeight_apply] using hAgree)
  let v := fderiv ℝ g (Q.chart c) ν / lam
  have hv : v ≤ (2:ℝ)^22 := by
    rw [hL] at hDer
    apply (div_le_iff₀ hlam).mpr
    apply hDer.trans
    dsimp only [K,R]
    rw [div_le_iff₀ (by positivity : 0 < a/1024)]
    nlinarith only [mul_nonneg ha.le hlam.le]
  let W : Ambient 3 → ℝ := fun y ↦ g (Q.chart y)/(a*lam)
  have hW : DifferentiableAt ℝ W c :=
    ((hg.comp (unitSite_chart_contDiff Q)).div_const _).differentiable (by simp) c
  have hAxis : HasDerivAt (fun s : ℝ ↦ W (c+s • r42Normal)) v 0 := by
    let f : ℝ → Ambient 3 := fun s ↦ c+s • r42Normal
    have hBase : HasDerivAt f r42Normal 0 := by
      simpa only [f,id_eq,one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const r42Normal).const_add c
    have h0 : f 0 = c := by simp [f]
    have hd : DifferentiableAt ℝ W (f 0) := h0.symm ▸ hW
    have he := hd.hasFDerivAt.comp_hasDerivAt 0 hBase
    change HasDerivAt (fun s : ℝ ↦ W (c+s • r42Normal)) (fderiv ℝ W (f 0) r42Normal) 0 at he
    rw [h0] at he
    have hvEq : fderiv ℝ W c r42Normal = v :=
      fderiv_unitSite_reparametrization Q hlam (hg.differentiable (by simp) _)
    rwa [hvEq] at he
  have hEq : (fun s : ℝ ↦ W (c+s • r42Normal)) =ᶠ[𝓝[Ici 0] 0]
      fun s : ℝ ↦ unitSitePotential B Q lam (n+1) (c+s • r42Normal) := by
    let A : ℝ → Ambient 3 := fun s ↦ Q.chart (c+s • r42Normal)
    have hA : Continuous A := Q.chart.continuous.comp (by fun_prop)
    have hA₀ : A 0 = Q.chart c := by simp [A]
    have hNB : closedBall (Q.chart c) (R/4) ∈ 𝓝 (A 0) := by
      rw [hA₀]
      exact closedBall_mem_nhds _ (by positivity)
    have hNear : ∀ᶠ s : ℝ in 𝓝[Ici 0] 0, A s ∈ closedBall (Q.chart c) (R/4) :=
      mem_nhdsWithin_of_mem_nhds (hA.continuousAt hNB)
    filter_upwards [hNear,self_mem_nhdsWithin] with s hs hs0
    have hUp : 0 ≤ ReflectedKernel.plateHeight ν (A s-Q.chart c) := by
      change 0 ≤ ReflectedKernel.plateHeight ν (Q.chart (c+s • r42Normal)-Q.chart c)
      rw [hHeight,add_sub_cancel_left]
      have hnZ : r42Normal 2 = 1 := by norm_num [r42Normal,EuclideanSpace.basisFun_apply,EuclideanSpace.single]
      change 0 ≤ a*(s*r42Normal 2)
      rw [hnZ,mul_one]
      exact mul_nonneg ha.le hs0
    exact congrArg (fun q : ℝ ↦ q/(a*lam)) (hAgree ⟨hs,hUp⟩)
  exact ⟨v,hv,hAxis.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hEq.symm self_mem_Ici⟩

private theorem abs_fluxEntropy_le_one_add_sq {q : ℝ} (hq : 0 ≤ q) :
    |fluxEntropy q| ≤ 1+q^2 := by
  rcases hq.eq_or_lt with h0 | hpos
  · simp [← h0,fluxEntropy]
  rcases le_or_gt q 1 with h | h
  · calc
      _ ≤ 1 := by rw [fluxEntropy,mul_comm]; exact (Real.abs_log_mul_self_lt q hpos h).le
      _ ≤ _ := le_add_of_nonneg_right (sq_nonneg q)
  · rw [fluxEntropy,abs_of_nonneg (mul_nonneg hq (Real.log_nonneg h.le)),pow_two]
    have ht := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpos) hq
    have hQ := mul_nonneg hq (zero_le_one (α := ℝ))
    nlinarith only [ht,hQ]

private theorem integrable_fluxEntropy_of_sq {σ : Measure (Ambient 3)} [IsFiniteMeasure σ]
    {q : Ambient 3 → ℝ} (hm : Measurable q) (hq : 0 ≤ᵐ[σ] q)
    (hSq : Integrable (fun y ↦ (q y)^2) σ) :
    Integrable (fun y ↦ fluxEntropy (q y)) σ := by
  refine ((integrable_const (1:ℝ)).add hSq).mono'
    (hm.mul (Real.measurable_log.comp hm)).aestronglyMeasurable ?_
  filter_upwards [hq] with y hy
  rw [Real.norm_eq_abs]
  exact abs_fluxEntropy_le_one_add_sq hy

/-- The old physical rim has the certified absolute entropy and mass on
the true unit surface, with the physical incident-slope normalization. -/
private theorem actual_serial_old_rim_budget_with_integrability (n : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hU : R42FlatOldSiteData (r42ChartOldProfile (serialPlacement (taperRoot d) n) (stage B 1 n)
      (octadicScale (serialPlacement (taperRoot d) n).exponent * lam))) :
    let Q := serialPlacement (taperRoot d) n
    let A := Q.chart ⁻¹' removedSurface B n ∩ r42Horizontal ⁻¹' PhysicalEdgeStrip.projectedCoreᶜ
    let old := unitSiteDensity B Q lam n
    IntegrableOn (fun y ↦ fluxEntropy (old y)) A (area) ∧
    (∫ y in A, old y ∂(area)) ≤ (Certificate.oldRim:ℝ) ∧
      |∫ y in A, fluxEntropy (old y) ∂(area)| ≤ (Certificate.rim:ℝ)+90*(Certificate.oldRim:ℝ) := by
  intro Q A old
  let σ := (area).restrict A
  have hEq : A = r42ProfileGraph CapProfile.flat '' r42ChangedRim d :=
    (actual_serial_unit_rim_surfaces d B n).1
  have hA : MeasurableSet A := by
    rw [hEq]
    exact (measurableEmbedding_r42ProfileGraph CapProfile.flat).measurableSet_image.mpr
      (measurableSet_r42ChangedRim d)
  have hPlate : ∀ y ∈ A, y 2 = 0 := by
    rw [hEq]
    rintro _ ⟨x,_,rfl⟩
    rw [r42ProfileGraph,r42TracePoint_normal,CapProfile.flat_height]
  have hR : A ⊆ closedBall 0 (42/100:ℝ) := by
    rw [hEq]
    rintro _ ⟨x,hx,rfl⟩
    have hxS := (r42ChangedRim_subset_r42ProjectedRim d hx).1
    have h₀ := pow_le_pow_left₀ (abs_nonneg (x 0)) (abs_le.mpr hxS.1) 2
    have h₁ := pow_le_pow_left₀ (abs_nonneg (x 1)) (abs_le.mpr hxS.2) 2
    rw [sq_abs] at h₀ h₁
    rw [r42ProfileGraph,CapProfile.flat_height,mem_closedBall,dist_zero_right]
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [r42TracePoint_norm_sq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    have hc : 2*(Certificate.c:ℝ)^2 ≤ ((42:ℝ)/100)^2 := by
      norm_num [Certificate.c,Certificate.a,Certificate.w]
    linarith only [h₀,h₁,hc]
  have hArea : σ univ ≤ ENNReal.ofReal (Certificate.rim : ℝ) := by
    change (area).restrict A univ ≤ _
    rw [Measure.restrict_apply_univ,hEq]
    have hF₀ : LipschitzWith 1 CapProfile.flat.height := by
      rw [show CapProfile.flat.height = fun _ ↦ 0 from funext CapProfile.flat_height]
      exact LipschitzWith.const' 0
    exact r42_profile_rim_surface_area_le CapProfile.flat hF₀
      (image_mono (r42ChangedRim_subset_r42ProjectedRim d))
  have hRim₀ : 0 ≤ (Certificate.rim:ℝ) := by norm_num [Certificate.rim,Certificate.w]
  have hAreaR : σ.real univ ≤ (Certificate.rim:ℝ) := by
    rw [measureReal_def,← ENNReal.toReal_ofReal hRim₀]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hArea
  let : IsFiniteMeasure σ := ⟨hArea.trans_lt ENNReal.ofReal_lt_top⟩
  have hb : ∀ᵐ y ∂σ, old y ≤ 128 :=
    actual_serial_old_near_plate_density_le d B n hlam hU hA hR hPlate
  have h0 : 0 ≤ᵐ[σ] old := Eventually.of_forall (unitSiteDensity_nonneg d B Q hlam n)
  have hm := measurable_unitSiteDensity d B Q lam n
  have hInt : Integrable old σ := (integrable_const (128:ℝ)).mono'
    hm.aestronglyMeasurable (by
      filter_upwards [h0,hb] with y hy hb
      rwa [Real.norm_eq_abs,abs_of_nonneg hy])
  have hB2 : ∀ᵐ y ∂σ, (old y)^2 ≤ (128:ℝ)^2 := by
    filter_upwards [h0,hb] with y hy hY
    exact pow_le_pow_left₀ hy hY 2
  have hInt2 : Integrable (fun y ↦ (old y)^2) σ := (integrable_const ((128:ℝ)^2)).mono'
    (hm.pow_const 2).aestronglyMeasurable (hB2.mono fun y hy ↦ by
      rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)])
  have hMass := integral_mono_ae hInt (integrable_const (128:ℝ)) hb
  have hSq := integral_mono_ae hInt2 (integrable_const ((128:ℝ)^2)) hB2
  rw [integral_const,smul_eq_mul] at hMass hSq
  have hM : (∫ y, old y ∂σ) ≤ (Certificate.oldRim:ℝ) := by
    refine hMass.trans ?_
    unfold Certificate.oldRim
    push_cast
    linarith only [hAreaR]
  have hL₂ : (∫ y, (old y)^2 ∂σ) ≤ (2:ℝ)^48 := by
    refine hSq.trans ?_
    norm_num [Certificate.rim,Certificate.w] at hAreaR ⊢
    linarith only [hAreaR]
  exact ⟨integrable_fluxEntropy_of_sq hm h0 hInt2,hM,rim_entropy_bound hInt hInt2 h0
    (by norm_num [Certificate.oldRim,Certificate.rim,Certificate.w]) hAreaR hM hL₂⟩

/-- The old physical rim has the certified absolute entropy and mass on
the true unit surface, with the physical incident-slope normalization. -/
theorem actual_serial_old_rim_budget (n : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hU : R42FlatOldSiteData (r42ChartOldProfile (serialPlacement (taperRoot d) n) (stage B 1 n)
      (octadicScale (serialPlacement (taperRoot d) n).exponent * lam))) :
    let Q := serialPlacement (taperRoot d) n
    let A := Q.chart ⁻¹' removedSurface B n ∩ r42Horizontal ⁻¹' PhysicalEdgeStrip.projectedCoreᶜ
    let old := unitSiteDensity B Q lam n
    (∫ y in A, old y ∂(area)) ≤ (Certificate.oldRim:ℝ) ∧
      |∫ y in A, fluxEntropy (old y) ∂(area)| ≤ (Certificate.rim:ℝ)+90*(Certificate.oldRim:ℝ) :=
  (actual_serial_old_rim_budget_with_integrability d B n hlam hU).2

/-- The true surface square-moment bound on the shared near plate follows
from its inner portion and the actual outer reflection estimate. -/
theorem actual_serial_near_square_moment (n : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hRight : let Q := serialPlacement (taperRoot d) n
      HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential (stage B 1 n)
        (Q.center+s • r42ChartNormal Q)) lam (Ici 0) 0) :
    let Q := serialPlacement (taperRoot d) n
    let q := unitSiteDensity B Q lam (n+1)
    let O := actualUnitNearOuter d B n
    let A := actualUnitNear d B n
    let I := A \ O
    IntegrableOn (fun y ↦ (q y)^2) I (area) →
    (∫ y in I, (q y)^2 ∂(area)) ≤ (2:ℝ)^25 →
      IntegrableOn (fun y ↦ (q y)^2) A (area) ∧
      (∫ y in A, (q y)^2 ∂(area)) ≤ (2:ℝ)^48 := by
  intro Q q O A I hI hIM
  let σ := (area).restrict O
  have hO : MeasurableSet O := measurableSet_actualUnitNearOuter d B n
  have hA : MeasurableSet A := measurableSet_actualUnitNear d B n
  have hOA : O ⊆ A := fun _ h ↦ h.1
  have hArea : σ univ ≤ 1 := by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hOA).trans (actualUnitNear_area_le d B n)
  let : IsFiniteMeasure σ := ⟨hArea.trans_lt ENNReal.one_lt_top⟩
  have hAreaR : σ.real univ ≤ 1 := by
    rw [measureReal_def,← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top hArea
  have hM : ∀ᵐ y ∂σ, (q y)^2 ≤ (2:ℝ)^44 :=
    (actual_serial_outer_near_density_le d B n hlam hRight).mono fun y hy ↦
      (pow_le_pow_left₀ (unitSiteDensity_nonneg d B Q hlam (n+1) y) hy 2).trans_eq (by norm_num)
  have hOInt : IntegrableOn (fun y ↦ (q y)^2) O (area) :=
    (integrable_const ((2:ℝ)^44)).mono'
      ((measurable_unitSiteDensity d B Q lam (n+1)).pow_const 2).aestronglyMeasurable
      (hM.mono fun y hy ↦ by rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)])
  have hOM := integral_mono_ae hOInt (integrable_const ((2:ℝ)^44)) hM
  rw [integral_const,smul_eq_mul] at hOM
  have hSplit : I ∪ O = A := sdiff_union_of_subset hOA
  have hDis : Disjoint I O := disjoint_sdiff_left
  have hInt := hI.union hOInt
  rw [hSplit] at hInt
  refine ⟨hInt,?_⟩
  rw [← hSplit, setIntegral_union hDis hO hI hOInt]
  have hOB : (∫ y in O, (q y)^2 ∂(area)) ≤ (2:ℝ)^44 :=
    hOM.trans (mul_le_of_le_one_left (by positivity) hAreaR)
  norm_num at hIM hOB ⊢
  linarith only [hIM,hOB]

/-- The actual shared near signed entropy follows from the actual gain
balance and the local square moment. Both densities use the same slope. -/
theorem actual_serial_near_entropy_from_inner_square (n : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hRight : let Q := serialPlacement (taperRoot d) n
      HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential (stage B 1 n)
        (Q.center+s • r42ChartNormal Q)) lam (Ici 0) 0) :
    let Q := serialPlacement (taperRoot d) n
    let old := unitSiteDensity B Q lam n
    let new := unitSiteDensity B Q lam (n+1)
    let S := actualUnitNear d B n
    let I := S \ actualUnitNearOuter d B n
    IntegrableOn (fun y ↦ (new y)^2) I (area) →
    (∫ y in I, (new y)^2 ∂(area)) ≤ (2:ℝ)^25 →
    ((∫ y in Q.chart ⁻¹' removedSurface B n, old y ∂(area)) -
      (∫ y in Q.chart ⁻¹' replacementSurface B n, new y ∂(area))) ≤
      (Certificate.coreMass:ℝ)+(Certificate.oldRim:ℝ)+(Certificate.newRim:ℝ) →
    IntegrableOn (fun y ↦ fluxEntropy (new y)-fluxEntropy (old y)) S (area) ∧
      (∫ y in S, fluxEntropy (new y)-fluxEntropy (old y) ∂(area)) ≤
        77 * max ((1:ℝ)/(2:ℝ)^27)
          ((Certificate.coreMass:ℝ)+(Certificate.oldRim:ℝ)+(Certificate.newRim:ℝ)) := by
  intro Q old new S I hI hIM hPatch
  let σ := (area).restrict S
  have hArea : σ univ ≤ 1 := by
    rw [Measure.restrict_apply_univ]
    exact actualUnitNear_area_le d B n
  let : IsFiniteMeasure σ := ⟨hArea.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨hNew2,hMoment⟩ := actual_serial_near_square_moment d B n hlam hRight hI hIM
  obtain ⟨hMono,hMass⟩ := actual_serial_near_gain d B n hlam
  have hMNew := measurable_unitSiteDensity d B Q lam (n+1)
  have hMOld := measurable_unitSiteDensity d B Q lam n
  have hN0 : 0 ≤ᵐ[σ] new := Eventually.of_forall (unitSiteDensity_nonneg d B Q hlam (n+1))
  have hO0 : 0 ≤ᵐ[σ] old := Eventually.of_forall (unitSiteDensity_nonneg d B Q hlam n)
  have hDom : Integrable (fun y ↦ 1+(new y)^2) σ := (integrable_const _).add hNew2
  have hNew : Integrable new σ := hDom.mono' hMNew.aestronglyMeasurable (hN0.mono fun y hy ↦ by
    rw [Real.norm_eq_abs,abs_of_nonneg hy]
    nlinarith only [sq_nonneg (new y-1)])
  have hOld : Integrable old σ := hNew.mono' hMOld.aestronglyMeasurable (by
    filter_upwards [hO0,hMono] with y hy h
    rw [Real.norm_eq_abs,abs_of_nonneg hy]
    exact h)
  have hE {q : Ambient 3 → ℝ} (hm : Measurable q) (hq : 0 ≤ᵐ[σ] q) (hle : q ≤ᵐ[σ] new) :
      Integrable (fun y ↦ fluxEntropy (q y)) σ := by
    refine hDom.mono' (hm.mul (Real.measurable_log.comp hm)).aestronglyMeasurable ?_
    filter_upwards [hq,hle] with y h0 hLe
    rw [Real.norm_eq_abs]
    exact (abs_fluxEntropy_le_one_add_sq h0).trans (add_le_add_right (pow_le_pow_left₀ h0 hLe 2) 1)
  have hSigned := (hE hMNew hN0 (Eventually.of_forall fun _ ↦ le_rfl)).sub (hE hMOld hO0 hMono)
  exact ⟨hSigned,shared_near_entropy_bound hOld hNew hNew2 hSigned hO0 hMono
    (hMass.trans hPatch) hMoment⟩

theorem r42MarkedHorizontal_surjective (s : Phase) : Surjective (r42MarkedHorizontal s) := by
  let C : Phase ≃ᵐ Ambient 2 :=
    (@MeasurableEquiv.finTwoArrow ℝ _).symm.trans (MeasurableEquiv.toLp 2 _)
  have hC : (C : Phase → Ambient 2) = rellichHorizontalPoint := by
    funext p
    rw [rellichHorizontalPoint_apply]
    rfl
  exact (hC ▸ C.surjective).comp (add_left_surjective s)

include B in
theorem r42Rounded_lipschitz : LipschitzWith 1 (profile d).height := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := profileSlope_of_generatorBounds B 1 0 x y
  rw [profileAt,ite_eq_left (highLabel_one 0)] at h
  rw [Real.dist_eq]
  change |(profile d).height x-(profile d).height y| ≤ 1*dist x y
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num [Certificate.slope]) dist_nonneg)

def actualSerialMarkedRim : Set Phase := r42MarkedHorizontal r42MarkedShift ⁻¹' r42ChangedRim d

theorem actualSerialMarkedRim_subset (d : PeriodicGraphData T) :
    actualSerialMarkedRim d ⊆ r42MarkedRim :=
  fun _ h ↦ r42ChangedRim_subset_r42ProjectedRim d h

/-- Exact graph projection of the replacement rim and its true area.
The analytic error is specified on the actual normalized density,
evaluated on the graph of the rounded profile. -/
theorem actual_serial_rim_budgets_with_integrability_of_projected_trace (n : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hU : R42FlatOldSiteData (r42ChartOldProfile (serialPlacement (taperRoot d) n) (stage B 1 n)
      (octadicScale (serialPlacement (taperRoot d) n).exponent * lam)))
    (model : Phase → ℝ) :
    let Q := serialPlacement (taperRoot d) n
    let A := actualSerialMarkedRim d
    let F := r42ProfileGraph (profile d) ∘ r42MarkedHorizontal r42MarkedShift
    let old := unitSiteDensity B Q lam n
    let new := unitSiteDensity B Q lam (n+1)
    let q := new ∘ F
    let R := r42Horizontal ⁻¹' PhysicalEdgeStrip.projectedCoreᶜ
    let O := Q.chart ⁻¹' removedSurface B n ∩ R
    let N := Q.chart ⁻¹' replacementSurface B n ∩ R
    AEStronglyMeasurable model (volume.restrict A) →
    (∀ᵐ p ∂volume.restrict A, model p ∈ Icc 0 2048) →
    IntegrableOn (fun p ↦ (q p-model p)^2) A →
    (∫ p in A, (q p-model p)^2) ≤ (Certificate.Q:ℝ)^2 →
    (IntegrableOn (fun y ↦ fluxEntropy (old y)) O (area) ∧
      IntegrableOn (fun y ↦ fluxEntropy (new y)) N (area)) ∧
    (∫ y in O, old y ∂(area)) ≤ (Certificate.oldRim:ℝ) ∧
    (∫ y in N, new y ∂(area)) ≤ (Certificate.newRim:ℝ) ∧
    |∫ y in O, fluxEntropy (old y) ∂(area)| ≤ (Certificate.rim:ℝ)+90*(Certificate.oldRim:ℝ) ∧
    |∫ y in N, fluxEntropy (new y) ∂(area)| ≤ (Certificate.rim:ℝ)+90*(Certificate.newRim:ℝ) := by
  intro Q A F old new q R O N hMm hMb hErr2 hErr
  let P := profile d
  let μ := volume.restrict A
  let f := r42MarkedHorizontal r42MarkedShift
  have hEmb := measurableEmbedding_r42MarkedHorizontal r42MarkedShift
  have hA : MeasurableSet A := hEmb.measurable (measurableSet_r42ChangedRim d)
  have hSub : A ⊆ r42MarkedRim := actualSerialMarkedRim_subset d
  have hBase : f '' A = r42ChangedRim d :=
    Set.image_preimage_eq _ (r42MarkedHorizontal_surjective _)
  have hN : N = F '' A := by
    calc
      _ = r42ProfileGraph P '' r42ChangedRim d := (actual_serial_unit_rim_surfaces d B n).2
      _ = _ := by
        change _ = (r42ProfileGraph P ∘ f) '' A
        rw [Set.image_comp,hBase]
  have hA1 : μ univ ≤ 1 := by
    change volume.restrict A univ ≤ _
    rw [Measure.restrict_apply_univ]
    apply (measure_mono hSub).trans
    rw [volume_r42MarkedRim]
    exact volume_r42ProjectedRim_le.trans (by norm_num [Certificate.rim,Certificate.w])
  let : IsFiniteMeasure μ := ⟨hA1.trans_lt ENNReal.one_lt_top⟩
  have hAre : μ.real univ ≤ 1 := by
    rw [measureReal_def,← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top hA1
  have hMeasQ : Measurable q := (measurable_unitSiteDensity d B Q lam (n+1)).comp
    ((measurableEmbedding_r42ProfileGraph P).comp hEmb).measurable
  have hErr1 : IntegrableOn (fun p ↦ q p-model p) A := by
    refine ((integrable_const (1:ℝ)).add hErr2).mono' (hMeasQ.aestronglyMeasurable.sub hMm) ?_
    exact Eventually.of_forall fun x ↦ by
      change ‖q x-model x‖ ≤ 1+(q x-model x)^2
      rw [Real.norm_eq_abs,← sq_abs]
      nlinarith only [sq_nonneg (|q x-model x|-1)]
  have hModel : Integrable model μ := (integrable_const (2048:ℝ)).mono' hMm
    (hMb.mono fun y hy ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg hy.1]; exact hy.2)
  have hQ1 : IntegrableOn q A := by
    convert hErr1.add hModel using 1
    funext p
    simp
  have hDom : Integrable (fun p ↦ 2*(q p-model p)^2 + 2*2048^2) μ :=
    (hErr2.const_mul 2).add (integrable_const _)
  have hSq : ∀ᵐ p ∂μ, (q p)^2 ≤ 2*(q p-model p)^2 + 2*2048^2 := by
    filter_upwards [hMb] with x hx
    have hx2 := pow_le_pow_left₀ hx.1 hx.2 2
    nlinarith only [hx2,sq_nonneg (q x-2*model x)]
  have hQ2 : IntegrableOn (fun p ↦ (q p)^2) A :=
    hDom.mono' (hMeasQ.pow_const 2).aestronglyMeasurable
      (hSq.mono fun x hx ↦ by rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)])
  have hQM := integral_mono_ae hQ2 hDom hSq
  rw [integral_add (hErr2.const_mul 2) (integrable_const _),integral_const_mul,integral_const,smul_eq_mul] at hQM
  have hBound : (∫ p in A, (q p)^2) ≤ (2:ℝ)^25 := by
    have hSmall : (Certificate.Q:ℝ)^2 ≤ 1 := by
      norm_num [Certificate.Q,Certificate.sqrtRellich,Certificate.eps,Certificate.delta]
    linarith only [hQM,hAre,hErr.trans hSmall]
  obtain ⟨hOldInt,hOldMass,hOldEnt⟩ := actual_serial_old_rim_budget_with_integrability d B n hlam hU
  obtain ⟨hNewArea,hNew,hNew2,hNewMass,hNewMoment⟩ := r42_new_rim_mass_and_moment
    P (r42Rounded_lipschitz d B) hA hSub
    (f := new) hQ1 hQ2 hErr1 hErr2 (hMb.mono fun _ hx ↦ hx.2) hErr hBound
  let σ := (area).restrict (F '' A)
  have hσ : σ univ ≤ ENNReal.ofReal (Certificate.rim:ℝ) := by
    rw [Measure.restrict_apply_univ]
    exact r42_marked_surface_area_le P (r42Rounded_lipschitz d B) hSub
  let : IsFiniteMeasure σ := ⟨hσ.trans_lt ENNReal.ofReal_lt_top⟩
  have hM : (1:ℝ)/(2:ℝ)^46 ≤ (Certificate.newRim:ℝ) := by
    norm_num [Certificate.newRim,Certificate.rim,Certificate.w,Certificate.Q,
      Certificate.sqrtRellich,Certificate.eps,Certificate.delta]
  have hNE := rim_entropy_bound (σ := σ) hNew hNew2
    (Eventually.of_forall (unitSiteDensity_nonneg d B Q hlam (n+1))) hM hNewArea hNewMass
    (hNewMoment.trans (by norm_num))
  rw [hN]
  have hNewInt := integrable_fluxEntropy_of_sq (measurable_unitSiteDensity d B Q lam (n+1))
    (Eventually.of_forall (unitSiteDensity_nonneg d B Q hlam (n+1))) hNew2
  exact ⟨⟨hOldInt,hNewInt⟩,hOldMass,hNewMass,hOldEnt,hNE⟩

/-- Exact graph projection of the replacement rim and its true area.
The analytic error is specified on the actual normalized density,
evaluated on the graph of the rounded profile. -/
theorem actual_serial_rim_budgets_of_projected_trace (n : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hU : R42FlatOldSiteData (r42ChartOldProfile (serialPlacement (taperRoot d) n) (stage B 1 n)
      (octadicScale (serialPlacement (taperRoot d) n).exponent * lam)))
    (model : Phase → ℝ) :
    let Q := serialPlacement (taperRoot d) n
    let A := actualSerialMarkedRim d
    let F := r42ProfileGraph (profile d) ∘ r42MarkedHorizontal r42MarkedShift
    let old := unitSiteDensity B Q lam n
    let new := unitSiteDensity B Q lam (n+1)
    let q := new ∘ F
    let R := r42Horizontal ⁻¹' PhysicalEdgeStrip.projectedCoreᶜ
    let O := Q.chart ⁻¹' removedSurface B n ∩ R
    let N := Q.chart ⁻¹' replacementSurface B n ∩ R
    AEStronglyMeasurable model (volume.restrict A) →
    (∀ᵐ p ∂volume.restrict A, model p ∈ Icc 0 2048) →
    IntegrableOn (fun p ↦ (q p-model p)^2) A →
    (∫ p in A, (q p-model p)^2) ≤ (Certificate.Q:ℝ)^2 →
    (∫ y in O, old y ∂(area)) ≤ (Certificate.oldRim:ℝ) ∧
    (∫ y in N, new y ∂(area)) ≤ (Certificate.newRim:ℝ) ∧
    |∫ y in O, fluxEntropy (old y) ∂(area)| ≤ (Certificate.rim:ℝ)+90*(Certificate.oldRim:ℝ) ∧
    |∫ y in N, fluxEntropy (new y) ∂(area)| ≤ (Certificate.rim:ℝ)+90*(Certificate.newRim:ℝ) := by
  intro Q A F old new q R O N hMm hMb hErr₂ hErr
  exact (actual_serial_rim_budgets_with_integrability_of_projected_trace d B n hlam hU
    model hMm hMb hErr₂ hErr).2

/-- The projection of the actual shared inner plate in the marked phase
window, whose graph agrees with the rounded replacement graph there. -/
def actualSerialMarkedNearInner (n : ℕ) : Set Phase :=
  (r42ProfileGraph CapProfile.flat ∘ r42MarkedHorizontal r42MarkedShift) ⁻¹'
    (actualUnitNear d B n \ actualUnitNearOuter d B n)

theorem measurableSet_actualSerialMarkedNearInner (n : ℕ) :
    MeasurableSet (actualSerialMarkedNearInner d B n) :=
  ((measurableSet_actualUnitNear d B n).diff (measurableSet_actualUnitNearOuter d B n)).preimage
    (((measurableEmbedding_r42ProfileGraph CapProfile.flat).comp
      (measurableEmbedding_r42MarkedHorizontal r42MarkedShift)).measurable)

theorem actualSerialMarkedNearInner_subset_plateau (n : ℕ) :
    actualSerialMarkedNearInner d B n ⊆ r42RimPlateau := by
  intro p hp
  let x := r42MarkedHorizontal r42MarkedShift p
  let z := r42ProfileGraph CapProfile.flat x
  change z ∈ actualUnitNear d B n \ actualUnitNearOuter d B n at hp
  have hx : r42Horizontal z = x := r42TracePoint_horizontal _ _
  have hb (i : Fin 2) : |x i| ≤ 51/200 := by
    rw [← hx]
    by_contra! h
    exact hp.2 ⟨hp.1,⟨i,h.le⟩⟩
  have h₀ : x 0 = p.1-3/10 := by
    change (-3/10:ℝ)+p.1 = _
    ring
  have h₁ : x 1 = p.2-3/10 := by
    change (-3/10:ℝ)+p.2 = _
    ring
  exact ⟨h₀ ▸ hb 0,h₁ ▸ hb 1⟩

/-- On the shared inner part, the true area integral equals the marked
projected integral with Jacobian one, and the rounded graph point
coincides with the old plane point. -/
theorem actual_serial_near_inner_projected_square (n : ℕ) (lam : ℝ) :
    let Q := serialPlacement (taperRoot d) n
    let q := unitSiteDensity B Q lam (n+1)
    let F := r42ProfileGraph (profile d) ∘ r42MarkedHorizontal r42MarkedShift
    let A := actualSerialMarkedNearInner d B n
    let I := actualUnitNear d B n \ actualUnitNearOuter d B n
    (IntegrableOn (fun y ↦ (q y)^2) I (area) ↔ IntegrableOn (fun p ↦ (q (F p))^2) A) ∧
      (∫ y in I, (q y)^2 ∂(area)) = ∫ p in A, (q (F p))^2 := by
  intro Q q F A I
  let f := r42MarkedHorizontal r42MarkedShift
  let F₀ := r42ProfileGraph CapProfile.flat ∘ f
  have hA := measurableSet_actualSerialMarkedNearInner d B n
  have hIm : F₀ '' A = I := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨x,hx,rfl⟩
      exact hx
    · intro y hy
      have hNear := hy.1
      rw [actualUnitNear_eq d B n] at hNear
      obtain ⟨p,hp⟩ := r42MarkedHorizontal_surjective r42MarkedShift (r42Horizontal y)
      have he : F₀ p = y := by
        change r42TracePoint (f p) (CapProfile.flat.height (f p)) = y
        rw [CapProfile.flat_height,show f p = r42Horizontal y from hp,← hNear.1.1]
        ext j
        fin_cases j <;>
          norm_num [r42TracePoint,r42Plate,r42Normal,r42Horizontal,cartCoordinates,
            rellichHorizontalPoint,EuclideanSpace.basisFun_apply,EuclideanSpace.single]
      exact ⟨p,show F₀ p ∈ I from he.symm ▸ hy,he⟩
  have hF : ∀ p ∈ A, F₀ p = F p := by
    intro p hp
    have hr : F₀ p ∈ actualUnitNear d B n := (show F₀ p ∈ I from hp).1
    rw [actualUnitNear_eq d B n] at hr
    have hH : (profile d).height (f p) = 0 := by
      exact (congrArg (profile d).height (r42TracePoint_horizontal (f p) _)).symm.trans hr.1.2
    change r42TracePoint (f p) (CapProfile.flat.height (f p)) = r42TracePoint (f p) ((profile d).height (f p))
    rw [CapProfile.flat_height,hH]
  let g := fun y : Ambient 3 ↦ (q y)^2
  have hLip : LipschitzWith 1 CapProfile.flat.height := by
    rw [show CapProfile.flat.height = fun _ ↦ 0 from funext CapProfile.flat_height]
    exact LipschitzWith.const' 0
  have hZero : (r42TranslatedProfile CapProfile.flat (rellichHorizontalPoint r42MarkedShift)).height ∘
      rellichHorizontalPoint = fun _ ↦ 0 := by
    funext p
    simp only [Function.comp_apply,r42TranslatedProfile_height,CapProfile.flat_height]
  have hJ : ∀ p, rellichGraphJacobian
      ((r42TranslatedProfile CapProfile.flat (rellichHorizontalPoint r42MarkedShift)).height ∘
        rellichHorizontalPoint) p = 1 := by
    intro p
    rw [hZero]
    norm_num [rellichGraphJacobian,rellichSlopeSq,fderiv_const]
  have hAe : (fun p ↦ g (F₀ p)) =ᵐ[volume.restrict A] fun p ↦ g (F p) := by
    filter_upwards [ae_restrict_mem hA] with p hp
    rw [hF p hp]
  have hI := r42_marked_profile_integrable_iff CapProfile.flat hLip r42MarkedShift hA g
  have hM := r42_marked_profile_integral CapProfile.flat hLip r42MarkedShift hA g
  change IntegrableOn g (F₀ '' A) (area) ↔ IntegrableOn (fun p ↦ _ * g (F₀ p)) A at hI
  change (∫ y in F₀ '' A, g y ∂(area)) = ∫ p in A, _ * g (F₀ p) at hM
  simp only [hJ,one_mul,hIm] at hI hM
  exact ⟨hI.trans (integrable_congr hAe),hM.trans (integral_congr_ae hAe)⟩

/-- A certified core mass comparison and the independently bounded old
rim control the total loss across the two physical changed surfaces. -/
theorem actual_serial_patch_mass_le_of_core (n : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hU : R42FlatOldSiteData (r42ChartOldProfile (serialPlacement (taperRoot d) n) (stage B 1 n)
      (octadicScale (serialPlacement (taperRoot d) n).exponent * lam))) :
    let Q := serialPlacement (taperRoot d) n
    let old := unitSiteDensity B Q lam n
    let new := unitSiteDensity B Q lam (n+1)
    let O := Q.chart ⁻¹' removedSurface B n
    let N := Q.chart ⁻¹' replacementSurface B n
    let C := r42Horizontal ⁻¹' PhysicalEdgeStrip.projectedCore
    |(∫ y in N ∩ C, new y ∂(area)) - (∫ y in O ∩ C, old y ∂(area))| ≤ (Certificate.coreMass:ℝ) →
    ((∫ y in O, old y ∂(area)) - (∫ y in N, new y ∂(area))) ≤
      (Certificate.coreMass:ℝ)+(Certificate.oldRim:ℝ)+(Certificate.newRim:ℝ) := by
  intro Q old new O N C hCore
  have hC : MeasurableSet C :=
    PhysicalEdgeStrip.measurableSet_projectedCore.preimage r42Horizontal.continuous.measurable
  obtain ⟨hO,hN,_,_⟩ := unitSiteDensity_mass_balance B n Q hlam
  have hOld := integral_inter_add_sdiff hC hO
  have hNew := integral_inter_add_sdiff hC hN
  have hRim := (actual_serial_old_rim_budget d B n hlam hU).1
  have hPos : 0 ≤ ∫ y in N \ C, new y ∂(area) :=
    integral_nonneg (unitSiteDensity_nonneg d B Q hlam (n+1))
  have hCore' := (neg_le_abs _).trans hCore
  have hRim' : (∫ y in O \ C, old y ∂(area)) ≤ (Certificate.oldRim:ℝ) := hRim
  have hNewRim : 0 ≤ (Certificate.newRim:ℝ) := by
    norm_num [Certificate.newRim,Certificate.rim,Certificate.w,Certificate.Q,
      Certificate.sqrtRellich,Certificate.eps,Certificate.delta]
  linarith only [hOld,hNew,hPos,hCore',hRim',hNewRim]

/-- Actual unit-site near entropy in the projected trace interface. Only
the inner projected density moment and the weighted physical core mass
comparison remain as inputs. -/
theorem actual_serial_shared_near_of_projected_trace (n : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hRight : let Q := serialPlacement (taperRoot d) n
      HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential (stage B 1 n)
        (Q.center+s • r42ChartNormal Q)) lam (Ici 0) 0) :
    let Q := serialPlacement (taperRoot d) n
    let old := unitSiteDensity B Q lam n
    let new := unitSiteDensity B Q lam (n+1)
    let C := r42Horizontal ⁻¹' PhysicalEdgeStrip.projectedCore
    let O := Q.chart ⁻¹' removedSurface B n
    let N := Q.chart ⁻¹' replacementSurface B n
    let S := actualUnitNear d B n
    let F := r42ProfileGraph (profile d) ∘ r42MarkedHorizontal r42MarkedShift
    let A := actualSerialMarkedNearInner d B n
    IntegrableOn (fun p ↦ (new (F p))^2) A →
    (∫ p in A, (new (F p))^2) ≤ (2:ℝ)^25 →
    |(∫ y in N ∩ C, new y ∂(area)) - (∫ y in O ∩ C, old y ∂(area))| ≤ (Certificate.coreMass:ℝ) →
    IntegrableOn (fun y ↦ fluxEntropy (new y)-fluxEntropy (old y)) S (area) ∧
      (∫ y in S, fluxEntropy (new y)-fluxEntropy (old y) ∂(area)) ≤
        77 * max ((1:ℝ)/(2:ℝ)^27)
          ((Certificate.coreMass:ℝ)+(Certificate.oldRim:ℝ)+(Certificate.newRim:ℝ)) := by
  intro Q old new C O N S F A hL2 hMoment hCore
  have hFlat := (r42_actual_serial_orientedComparisonGeometry d B n).2.2.2.1
  obtain ⟨hD,_,hUpper,hLower,hCont,_⟩ := r42_finite_stage_geometry B 1 n
  have hU := r42_chartOldProfile_data Q hD hUpper hLower hCont hFlat hlam hRight
  have hPatch := actual_serial_patch_mass_le_of_core d B n hlam hU hCore
  obtain ⟨hInt,hEq⟩ := actual_serial_near_inner_projected_square d B n lam
  exact actual_serial_near_entropy_from_inner_square d B n hlam hRight (hInt.mpr hL2)
    (hEq.trans_le hMoment) hPatch

end

end ABG4.ActualSerialSiteNearFlux
