module

public import ABG4.ActualSerialSiteNearFlux

@[expose] public section

namespace ABG4.ActualSerialSiteGraphTrace

open ActualSerialSiteAffine ActualSerialSiteNearGeometry ActualSerialSiteNormalization
open Filter Function Harmonic InnerProductSpace MeasureTheory Metric MixedPhaseGeometry Periodic
open PhysicalMixedLayout PhysicalStage ReflectedKernel Rellich Set TaperedGenerator
open scoped ContDiff ENNReal InnerProductSpace RealInnerProductSpace Topology

noncomputable section

local notation "area" => (μHE[2] : Measure (Ambient 3))

private theorem ae_r42_marked_graph_iff (P : CapProfile) (hLip : LipschitzWith 1 P.height)
    (s : Phase) {A : Set Phase} (hA : MeasurableSet A) {p : Ambient 3 → Prop} :
    let F := r42ProfileGraph P ∘ r42MarkedHorizontal s
    (∀ᵐ y ∂(area).restrict (F '' A), p y) ↔ ∀ᵐ x ∂volume.restrict A, p (F x) := by
  intro F
  let ψ := r42MarkedHorizontal s
  let J := r42ProfileJacobian P
  let μ := volume.restrict (ψ '' A)
  let w := fun x ↦ ENNReal.ofReal (J x)
  have hψ := measurableEmbedding_r42MarkedHorizontal s
  have he := measurableEmbedding_r42ProfileGraph P
  have hPres := (measurePreserving_r42MarkedHorizontal s).restrict_image_emb hψ A
  have hW : Measurable w := (measurable_r42ProfileJacobian P).ennreal_ofReal
  have hPos (x : Ambient 2) : w x ≠ 0 := by
    change ENNReal.ofReal (Real.sqrt (1+‖fderiv ℝ P.height x‖^2)) ≠ 0
    exact (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.2 (by positivity))).ne'
  change (∀ᵐ y ∂(area).restrict ((r42ProfileGraph P ∘ ψ) '' A), p y) ↔ _
  rw [Set.image_comp,r42_profile_area_restrict_eq_map P hLip (hψ.measurableSet_image.mpr hA),
    he.ae_map_iff, ae_withDensity_iff hW]
  rw [← hPres.map_eq, hψ.ae_map_iff]
  exact ⟨fun h ↦ h.mono fun x hx ↦ hx (hPos (ψ x)),fun h ↦ h.mono fun _ hx _ ↦ hx⟩

private theorem actual_serial_local_affine_normal {T : Phase → ℝ}
    (d : PeriodicGraphData T) (B : GeneratorBounds (taperRoot d)) (n : ℕ) {y : Ambient 3}
    (hyBall : y ∈ ball 0 (469/1000:ℝ)) (hyGraph : y 2 = (profile d).height (r42Horizontal y))
    (hReg : ∃ i, (profile d).height =ᶠ[𝓝 (r42Horizontal y)] (profile d).affineHeight i) :
    ∃ (L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3) (r k : ℝ), 0 < r ∧ 0 < k ∧
      (∀ z ∈ ball y r, (serialPlacement (taperRoot d) n).chart z ∈ stage B 1 (n+1) ↔
        0 < ⟪z-y,affineFaceNormal L⟫_ℝ) ∧
      ∀ z ∈ ball y r, ⟪z-y,affineFaceNormal L⟫_ℝ =
        k * (z 2-(profile d).height (r42Horizontal z)) := by
  obtain ⟨i,hi⟩ := hReg
  let f := (profile d).affineHeight i
  let A := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2 -
    f.linear.toContinuousLinearMap.comp r42Horizontal
  let v := (toDual ℝ (Ambient 3)).symm A
  have hVert : r42Horizontal r42Normal = 0 := by
    have he := r42TracePoint_horizontal (0 : Ambient 2) 1
    simpa [r42TracePoint] using he
  have hv : 0 < ‖v‖ := by
    apply norm_pos_iff.mpr
    intro h
    have hA : A = 0 := by
      have he := congrArg (toDual ℝ (Ambient 3)) h
      rwa [LinearIsometryEquiv.apply_symm_apply,map_zero] at he
    have hB := congrArg (fun C : Ambient 3 →L[ℝ] ℝ ↦ C r42Normal) hA
    change r42Normal 2-f.linear.toContinuousLinearMap (r42Horizontal r42Normal) = 0 at hB
    rw [hVert,map_zero,sub_zero] at hB
    have hZ : r42Normal 2 = 1 := by
      norm_num [r42Normal,EuclideanSpace.basisFun_apply,EuclideanSpace.single]
    rw [hZ] at hB
    exact one_ne_zero hB
  let k := ‖v‖⁻¹
  let N := k • v
  have hk : 0 < k := inv_pos.mpr hv
  have hNorm : ‖N‖ = 1 := by
    rw [show N = k • v from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos hk]
    exact inv_mul_cancel₀ hv.ne'
  obtain ⟨L,hL⟩ := exists_affineFaceNormal_eq hNorm
  have hEq : ∀ᶠ z in 𝓝 y, (profile d).height (r42Horizontal z) = f (r42Horizontal z) :=
    r42Horizontal.continuous.continuousAt.tendsto.eventually hi
  have hE₀ : ∀ᶠ z in 𝓝 y, z ∈ ball (0:Ambient 3) (469/1000:ℝ) :=
    isOpen_ball.mem_nhds hyBall
  have hEv := hE₀.and hEq
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp hEv
  have hPlane (z : Ambient 3) (hz : z ∈ ball y r) :
      ⟪z-y,affineFaceNormal L⟫_ℝ = k * (z 2-(profile d).height (r42Horizontal z)) := by
    have hDual : ⟪z-y,v⟫_ℝ = A (z-y) := by
      rw [real_inner_comm]
      exact congrArg (fun C : Ambient 3 →L[ℝ] ℝ ↦ C (z-y))
        ((toDual ℝ (Ambient 3)).apply_symm_apply A)
    have hf := f.map_vadd (r42Horizontal y) (r42Horizontal z-r42Horizontal y)
    change f ((r42Horizontal z-r42Horizontal y)+r42Horizontal y) =
      f.linear (r42Horizontal z-r42Horizontal y)+f (r42Horizontal y) at hf
    rw [sub_add_cancel] at hf
    rw [hL,show N = k • v from rfl,real_inner_smul_right,hDual]
    congr 1
    change z 2-y 2 - f.linear (r42Horizontal (z-y)) = _
    rw [map_sub,hyGraph,(hB hz).2,hi.eq_of_nhds]
    linarith only [hf]
  refine ⟨L,r,k,hr,hk,?_,hPlane⟩
  intro z hz
  rw [hPlane z hz,mul_pos_iff_of_pos_left hk,sub_pos]
  exact actual_serial_new_unit_domain d B n (hB hz).1

private theorem r42_marked_point_eq (P : CapProfile) (s : Phase) (p : Phase) :
    r42TranslatedCartesianChart s
      (p,(r42TranslatedProfile P (rellichHorizontalPoint s)).height (rellichHorizontalPoint p)) =
      r42ProfileGraph P (r42MarkedHorizontal s p) := by
  rw [r42TranslatedCartesianChart_apply,← r42TracePoint_cartesian,
    r42TranslatedProfile_height,← map_add]
  rfl

private theorem actual_serial_local_graph_density {T : Phase → ℝ}
    (d : PeriodicGraphData T) (B : GeneratorBounds (taperRoot d)) (n : ℕ)
    {lam : ℝ} (hlam : 0 < lam) {A : Set Phase} (hA : MeasurableSet A)
    (hAS : A ⊆ rellichSquare (3/5))
    {c : Ambient 3} {r k : ℝ} (hr : 0 < r) (hk : 0 < k) (L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3)
    (hDom : ∀ z ∈ ball c r, (serialPlacement (taperRoot d) n).chart z ∈ stage B 1 (n+1) ↔
      0 < ⟪z-c,affineFaceNormal L⟫_ℝ)
    (hPlane : ∀ z ∈ ball c r, ⟪z-c,affineFaceNormal L⟫_ℝ =
      k*(z 2-(profile d).height (r42Horizontal z)))
    (hSmall : (r42ProfileGraph (profile d) ∘ r42MarkedHorizontal r42MarkedShift) '' A ⊆ ball c (r/4))
    (hBall : (r42ProfileGraph (profile d) ∘ r42MarkedHorizontal r42MarkedShift) '' A ⊆ ball 0 (469/1000:ℝ))
    (hLip : LipschitzWith 1 (profile d).height) :
    let Q := serialPlacement (taperRoot d) n
    let F := r42ProfileGraph (profile d) ∘ r42MarkedHorizontal r42MarkedShift
    let P := (r42TranslatedProfile (profile d) (rellichHorizontalPoint r42MarkedShift)).height ∘
      rellichHorizontalPoint
    let K := rellichGraphCap P (3/5) (1/10)
    let U := unitSitePotential B Q lam (n+1) ∘ r42TranslatedCartesianChart r42MarkedShift
    ∀ᵐ p ∂volume.restrict A, unitSiteDensity B Q lam (n+1) (F p) =
      ‖cartDerivativeVector (fderivWithin ℝ U K (p,P p))‖ := by
  intro Q F P K U
  let E := stage B 1 (n+1)
  let a := octadicScale Q.exponent
  let N := affineFaceNormal L
  let S := Q.chart '' (F '' A)
  let s := r42MarkedShift
  let b := r42Plate (rellichHorizontalPoint s)
  let C := r42TranslatedCartesianChart s
  let V := ball c (r/4)
  have ha : 0 < a := octadicScale_pos _
  have hR : 0 < a*r := mul_pos ha hr
  have hS : MeasurableSet S := Q.chart.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
    (((measurableEmbedding_r42ProfileGraph (profile d)).comp
      (measurableEmbedding_r42MarkedHorizontal s)).measurableSet_image.mpr hA)
  have hVeq : Q.chart ⁻¹' ball (Q.chart c) (a*r/4) = V := by
    ext y
    change dist (Q.place y) (Q.place c) < a*r/4 ↔ dist y c < r/4
    rw [Q.dist_place,mul_div_assoc,mul_lt_mul_iff_right₀ ha]
  have hIn : S ⊆ ball (Q.chart c) (a*r/4) := by
    rintro _ ⟨y,hy,rfl⟩
    change y ∈ Q.chart ⁻¹' ball (Q.chart c) (a*r/4)
    rw [hVeq]
    exact hSmall hy
  have hFront : S ⊆ frontier E := by
    rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    apply (actual_serial_new_unit_frontier d B n (hBall (mem_image_of_mem F hp))).mpr
    simp only [F,Function.comp_apply,r42ProfileGraph,r42TracePoint_normal,r42TracePoint_horizontal]
  have hHalf (z : Ambient 3) (hz : z ∈ ball (Q.chart c) (a*r)) :
      z ∈ E ↔ 0 < ⟪z-Q.chart c,Q.frame N⟫_ℝ := by
    obtain ⟨y,rfl⟩ := Q.chart.surjective z
    have hh := mem_ball.mp hz
    change dist (Q.place y) (Q.place c) < a*r at hh
    rw [Q.dist_place,mul_lt_mul_iff_right₀ ha] at hh
    have he : ⟪Q.chart y-Q.chart c,Q.frame N⟫_ℝ = a*⟪y-c,N⟫_ℝ := by
      change ⟪Q.center+a • Q.frame y-(Q.center+a • Q.frame c),Q.frame N⟫_ℝ = _
      rw [add_sub_add_left_eq_sub,← smul_sub,← map_sub,real_inner_smul_left,Q.frame.inner_map_map]
    rw [he,mul_pos_iff_of_pos_left ha]
    exact hDom y (mem_ball.mpr hh)
  obtain ⟨G,hG,hAgree,hRN⟩ := unitSiteDensity_eq_affine_derivative B Q (n+1) hlam hR L
    hHalf hS hFront hIn
  have hPre : Q.chart ⁻¹' S = F '' A := Q.chart.injective.preimage_image _
  rw [hPre] at hRN
  have hrn := (ae_r42_marked_graph_iff (profile d) hLip s hA).mp hRN
  have hP₀ (p : Phase) : P p ≤ 0 := (r42TranslatedProfile (profile d) _).height_nonpos _
  have hPLip := (r42TranslatedProfile_lipschitz (profile d) (rellichHorizontalPoint s) hLip).comp
    rellichHorizontalPoint.lipschitzWith
  have hUniq : ∀ᵐ p ∂volume.restrict A, UniqueDiffWithinAt ℝ K (p,P p) :=
    ae_restrict_of_ae_restrict_of_subset hAS
      (ae_uniqueDiffWithinAt_rellichGraphCap hPLip (fun p _ ↦ (hP₀ p).trans_lt (by norm_num)))
  have hC : Continuous (C : Phase × ℝ → Space) := by
    rw [show (C : Phase × ℝ → Space) = (b + ·) ∘ rellichCartesianPoint from
      funext (r42TranslatedCartesianChart_eq_add s)]
    exact (continuous_const.add continuous_id).comp contDiff_rellichCartesianPoint.continuous
  have hVsub : V ⊆ ball c r := ball_subset_ball (by linarith)
  obtain ⟨hE,_,hUpper,hLower,_,_⟩ := r42_finite_stage_geometry B 1 (n+1)
  have hGzero (z : Ambient 3) (hz : z ∈ V) (hZ : ⟪z-c,N⟫_ℝ = 0) : G z = 0 := by
    have hNEM : Q.chart z ∉ E := by
      intro hE'
      have hp := (hDom z (hVsub hz)).mp hE'
      rw [hZ] at hp
      exact (lt_irrefl _ hp)
    have hz' : z ∈ Q.chart ⁻¹' ball (Q.chart c) (a*r/4) := hVeq.symm ▸ hz
    rw [hAgree ⟨hz',hZ.ge⟩]
    change planarFluxPotential E (Q.chart z)/(a*lam) = 0
    rw [planarFluxPotential_eq_zero_of_notMem hE hNEM,zero_div]
  filter_upwards [hrn,hUniq,ae_restrict_mem hA] with p hpRN hpU hpA
  let w : Phase × ℝ := (p,P p)
  let y := F p
  let y₀ := rellichCartesianPoint w
  have hy : C w = y := r42_marked_point_eq (profile d) s p
  have hShift : b+y₀ = y := (r42TranslatedCartesianChart_eq_add s w).symm.trans hy
  have hW : w ∈ K := ⟨hAS hpA,le_rfl,(hP₀ p).trans (by norm_num)⟩
  have hyV : y ∈ V := hSmall (mem_image_of_mem F hpA)
  have hyP : ⟪y-c,N⟫_ℝ = 0 := by
    rw [hPlane _ (hVsub hyV)]
    simp only [y,F,Function.comp_apply,r42ProfileGraph,r42TracePoint_normal,
      r42TracePoint_horizontal,sub_self,mul_zero]
  have hGD : DifferentiableAt ℝ G y := hG.differentiable (by simp) y
  have hPos : 0 ≤ fderiv ℝ G y N := by
    apply fderiv_apply_nonneg_of_eventually_nonneg_ray hGD (hGzero y hyV hyP)
    have hV₀ : y+(0:ℝ) • N ∈ V := by simpa only [zero_smul,add_zero] using hyV
    have hNV : ∀ᶠ t : ℝ in 𝓝 0, y+t • N ∈ V :=
      (show Continuous (fun t : ℝ ↦ y+t • N) by fun_prop).continuousAt.tendsto
        (isOpen_ball.mem_nhds hV₀)
    filter_upwards [hNV.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht htp
    have hP : ⟪y+t • N-c,N⟫_ℝ = t := by
      rw [add_sub_right_comm,inner_add_left,hyP,zero_add,real_inner_smul_left,
        real_inner_self_eq_norm_sq,norm_affineFaceNormal L,one_pow,mul_one]
    rw [hAgree ⟨hVeq.symm ▸ ht,by change 0 ≤ ⟪y+t • N-c,N⟫_ℝ; rw [hP]; exact (show (0:ℝ) < t from htp).le⟩]
    exact div_nonneg (planarFluxPotential_nonneg hE hUpper hLower _) (mul_nonneg ha.le hlam.le)
  let g : Space → ℝ := fun z ↦ G (b+z)
  let u : Space → ℝ := fun z ↦ unitSitePotential B Q lam (n+1) (b+z)
  have hg : DifferentiableAt ℝ g y₀ := by
    have hGD' : DifferentiableAt ℝ G (b+y₀) := hShift.symm ▸ hGD
    exact hGD'.comp y₀ (by fun_prop)
  have hgD : fderiv ℝ g y₀ N = fderiv ℝ G y N := by
    rw [show g = (fun z ↦ G (b+z)) from rfl,fderiv_comp_add_left,hShift]
  have hNV : ∀ᶠ w' in 𝓝 w, C w' ∈ V :=
    hC.continuousAt (isOpen_ball.mem_nhds (hy.symm ▸ hyV))
  have hGerm : u ∘ rellichCartesianPoint =ᶠ[𝓝[K] w] g ∘ rellichCartesianPoint := by
    filter_upwards [hNV.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w' hwV hwK
    have hUp : 0 ≤ ⟪C w'-c,N⟫_ℝ := by
      rw [hPlane _ (hVsub hwV)]
      apply mul_nonneg hk.le (sub_nonneg.mpr ?_)
      obtain ⟨p',t'⟩ := w'
      rw [show C (p',t') = rellichCartesianPoint (s+p',t') from
        r42TranslatedCartesianChart_apply s _,← r42TracePoint_cartesian,
        r42TracePoint_horizontal,r42TracePoint_normal,map_add,← r42TranslatedProfile_height]
      exact hwK.2.1
    change unitSitePotential B Q lam (n+1) (b+rellichCartesianPoint w') =
      G (b+rellichCartesianPoint w')
    rw [← r42TranslatedCartesianChart_eq_add s w']
    exact (hAgree ⟨hVeq.symm ▸ hwV,hUp⟩).symm
  have hZero : ∀ᶠ z in 𝓝[{z | ⟪z-y₀,N⟫_ℝ = 0}] y₀, g z = 0 := by
    have hNear₀ : b+y₀ ∈ V := hShift.symm ▸ hyV
    have hNear : ∀ᶠ z in 𝓝 y₀, b+z ∈ V :=
      (show Continuous (fun z : Ambient 3 ↦ b+z) by fun_prop).continuousAt
        (isOpen_ball.mem_nhds hNear₀)
    filter_upwards [hNear.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hzP
    apply hGzero (b+z) hz
    rw [show b+z-c = (z-y₀)+(y-c) by rw [← hShift]; abel,inner_add_left,hzP,hyP,add_zero]
  have he := r42_oneSided_flux_eq_of_flat_extension hW hpU (norm_affineFaceNormal L)
    hg hGerm hZero (hgD.symm ▸ hPos)
  have hUeq : u ∘ rellichCartesianPoint = U := by
    funext z
    change unitSitePotential B Q lam (n+1) (b+rellichCartesianPoint z) =
      unitSitePotential B Q lam (n+1) (C z)
    rw [r42TranslatedCartesianChart_eq_add]
  change ‖cartDerivativeVector (fderivWithin ℝ (u ∘ rellichCartesianPoint) K w)‖ =
    fderiv ℝ g y₀ N at he
  rw [hUeq,hgD] at he
  change unitSiteDensity B Q lam (n+1) y = max 0 (fderiv ℝ G y N) at hpRN
  exact hpRN.trans ((max_eq_right hPos).trans he.symm)

/-- The actual normalized serial Radon--Nikodym density is the one-sided
Cartesian gradient norm on every measurable piece of the marked graph.
The finite affine seams and the cap sides are discarded through the
projected almost-everywhere statements. -/
theorem ae_actual_serial_marked_graph_density {T : Phase → ℝ}
    (d : PeriodicGraphData T) (B : GeneratorBounds (taperRoot d)) (n : ℕ)
    {lam : ℝ} (hlam : 0 < lam) {A : Set Phase} (hA : MeasurableSet A)
    (hAS : A ⊆ rellichSquare (3/5)) :
    let Q := serialPlacement (taperRoot d) n
    let F := r42ProfileGraph (profile d) ∘ r42MarkedHorizontal r42MarkedShift
    let P := (r42TranslatedProfile (profile d) (rellichHorizontalPoint r42MarkedShift)).height ∘
      rellichHorizontalPoint
    let K := rellichGraphCap P (3/5) (1/10)
    let U := unitSitePotential B Q lam (n+1) ∘ r42TranslatedCartesianChart r42MarkedShift
    ∀ᵐ p ∂volume.restrict A, unitSiteDensity B Q lam (n+1) (F p) =
      ‖cartDerivativeVector (fderivWithin ℝ U K (p,P p))‖ := by
  intro Q F P K U
  let s := r42MarkedShift
  let f := r42MarkedHorizontal s
  let R := fun p : Phase ↦
    ∃ i, (profile d).height =ᶠ[𝓝 (f p)] (profile d).affineHeight i
  let D : Set Phase := {p ∈ A | R p}
  let Target := fun p : Phase ↦ unitSiteDensity B Q lam (n+1) (F p) =
    ‖cartDerivativeVector (fderivWithin ℝ U K (p,P p))‖
  have hLip : LipschitzWith 1 (profile d).height := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := profileSlope_of_generatorBounds B 1 0 x y
    rw [profileAt,ite_eq_left (highLabel_one 0)] at h
    rw [Real.dist_eq]
    change |(profile d).height x-(profile d).height y| ≤ 1*dist x y
    exact h.trans (mul_le_mul_of_nonneg_right (by norm_num [Certificate.slope]) dist_nonneg)
  have hFcont : Continuous F := (r42ProfileGraph_lipschitz (profile d) hLip).continuous.comp
    (rellichHorizontalPoint.continuous.comp (continuous_const.add continuous_id))
  have hFball : F '' A ⊆ ball 0 (469/1000:ℝ) := by
    rintro _ ⟨p,hp,rfl⟩
    have h := r42MarkedCap_radius d (w := (p,P p)) ⟨hAS hp,le_rfl,
      ((r42TranslatedProfile (profile d) _).height_nonpos _).trans (by norm_num)⟩
    have hEq : r42TranslatedCartesianChart s (p,P p) = F p :=
      r42_marked_point_eq (profile d) s p
    rw [hEq] at h
    rw [mem_ball,dist_zero_right]
    exact h.trans_lt (by norm_num)
  have hReg : ∀ᵐ p ∂volume.restrict A, R p := ae_restrict_of_ae
    ((measurePreserving_r42MarkedHorizontal s).quasiMeasurePreserving.ae
      (ae_eventuallyEq_affine_capProfile (profile d)))
  have hLoc (p : D) := actual_serial_local_affine_normal d B n
    (hFball (mem_image_of_mem F p.property.1))
    (by simp only [F,Function.comp_apply,r42ProfileGraph,r42TracePoint_normal,r42TracePoint_horizontal])
    (by simpa only [F,Function.comp_apply,r42ProfileGraph,r42TracePoint_horizontal] using p.property.2)
  choose L r k hr hk hDom hPlane using hLoc
  let V (p : D) : Set Phase := F ⁻¹' ball (F p) (r p/4)
  have hVo (p : D) : IsOpen (V p) := isOpen_ball.preimage hFcont
  have hVC : D ⊆ ⋃ p : D, V p := by
    intro p hp
    refine mem_iUnion.mpr ⟨⟨p,hp⟩,?_⟩
    exact mem_ball_self (div_pos (hr _) (by norm_num))
  obtain ⟨J,hJ,hJC⟩ := (HereditarilyLindelofSpace.isLindelof D).elim_countable_subcover V hVo hVC
  let Patch (j : J) := A ∩ V j
  let : Countable J := hJ.to_subtype
  have hPatchM (j : J) : MeasurableSet (Patch j) := hA.inter (hVo j).measurableSet
  have hp (j : J) : ∀ᵐ p ∂volume.restrict (Patch j), Target p :=
    actual_serial_local_graph_density d B n hlam (hPatchM j) (inter_subset_left.trans hAS)
      (hr j) (hk j) (L j) (hDom j) (hPlane j)
      (by rintro _ ⟨p,hp,rfl⟩; exact hp.2)
      ((image_mono inter_subset_left).trans hFball) hLip
  let W := ⋃ j : J, Patch j
  have hWM : MeasurableSet W := MeasurableSet.iUnion hPatchM
  have hAW : ∀ᵐ p ∂volume.restrict A, p ∈ W := by
    filter_upwards [hReg,ae_restrict_mem hA] with p hp hpA
    obtain ⟨j,hj,hpj⟩ := mem_iUnion₂.mp (hJC (show p ∈ D from ⟨hpA,hp⟩))
    exact mem_iUnion.mpr ⟨⟨j,hj⟩,hpA,hpj⟩
  have hAll : ∀ᵐ p ∂volume.restrict W, Target p := (ae_restrict_iUnion_iff _ _).mpr hp
  apply (ae_restrict_iff' hA).mpr
  filter_upwards [(ae_restrict_iff' hA).mp hAW,(ae_restrict_iff' hWM).mp hAll] with p h₁ h₂ hpA
  exact h₂ (h₁ hpA)

end

end ABG4.ActualSerialSiteGraphTrace
