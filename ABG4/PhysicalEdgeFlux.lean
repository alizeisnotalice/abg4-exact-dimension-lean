module

public import ABG4.PhysicalEdgeStrip
public import ABG4.PhysicalEntropyNear

@[expose] public section
namespace ABG4.PhysicalEdgeFlux
open Set Filter MeasureTheory Metric Harmonic PhysicalStage RoundedGenerator PhysicalEdgeStrip
  PhysicalAge SixFaces
open scoped ENNReal BigOperators

abbrev MeshTileIndex := Fin meshSize × Fin meshSize

noncomputable def completeTiles (cells : Finset MeshTileIndex) : Set (Ambient 2) :=
  ⋃ k ∈ cells, meshTile k

theorem measurableSet_completeTiles (cells : Finset MeshTileIndex) : MeasurableSet (completeTiles cells) :=
  cells.measurableSet_biUnion fun k _ => measurableSet_meshTile k

private theorem tau_pos : 0 < (Certificate.tau : ℝ) := by
  norm_num [Certificate.tau, Certificate.eps, Certificate.delta]

/-- The exact normalized radius and area fraction from the fine return
estimate in physical-ages.tex. -/
noncomputable def fineRadius (j : ℕ) : ℝ := 25*octadicScale j + (Certificate.rho : ℝ)
noncomputable def fineFraction (j : ℕ) : ℝ := 7*fineRadius j / (Certificate.tau : ℝ)

theorem fineRadius_pos (j : ℕ) : 0 < fineRadius j := by
  have hr : 0 < (Certificate.rho : ℝ) := by norm_num [Certificate.rho]
  exact add_pos (by positivity [octadicScale_pos j]) hr

theorem fineFraction_pos (j : ℕ) : 0 < fineFraction j :=
  div_pos (mul_pos (by norm_num) (fineRadius_pos j)) tau_pos

theorem fineFraction_lt_one {j : ℕ} (hj : 56 ≤ j) : fineFraction j < 1 := by
  have h56 : fineFraction 56 < 1 := by
    norm_num [fineFraction, fineRadius, octadicScale, Certificate.rho, Certificate.tau,
      Certificate.eps, Certificate.delta]
  apply lt_of_le_of_lt _ h56
  unfold fineFraction fineRadius
  gcongr
  · exact tau_pos.le
  · exact OctadicWhitney.width_antitone hj

private theorem tile_disjoint_strip (r : ℝ) :
    Pairwise (fun i j => Disjoint (meshTile i ∩ planarMarkedStrip r) (meshTile j ∩ planarMarkedStrip r)) :=
  fun _ _ h => (pairwise_disjoint_meshTile h).mono inter_subset_left inter_subset_left

private theorem biUnion_inter_strip (cells : Finset MeshTileIndex) (r : ℝ) :
    completeTiles cells ∩ planarMarkedStrip r = ⋃ k ∈ cells, meshTile k ∩ planarMarkedStrip r := by
  ext x
  simp only [completeTiles, mem_inter_iff, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨⟨k, hk, hTile⟩, hStrip⟩
    exact ⟨k, hk, hTile, hStrip⟩
  · rintro ⟨k, hk, hTile, hStrip⟩
    exact ⟨⟨k, hk, hTile⟩, hStrip⟩

theorem planarMarkedStrip_area_meshTile (k : MeshTileIndex) {r : ℝ} (hr : 0 ≤ r) :
    volume (meshTile k ∩ planarMarkedStrip r) ≤
      ENNReal.ofReal (7*r/(Certificate.tau : ℝ)) * volume (meshTile k) := by
  have h := measure_mono (μ := (volume : Measure (Ambient 2))) (inter_subset_inter_left (planarMarkedStrip r) (meshTile_subset_meshSquare k))
  apply h.trans ((planarMarkedStrip_area_meshSquare k.1 k.2 hr).trans_eq ?_)
  rw [volume_meshTile, ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (by norm_num) hr) tau_pos.le)]
  congr 1
  field_simp [tau_pos.ne']

/-- Summing over the complete eligible tiles bounds projected strip area
by the fraction of the core area. -/
theorem planarMarkedStrip_area_core (cells : Finset MeshTileIndex) {r : ℝ} (hr : 0 ≤ r)
    (hCore : completeTiles cells ⊆ projectedCore) :
    volume (completeTiles cells ∩ planarMarkedStrip r) ≤ ENNReal.ofReal (7*r/(Certificate.tau : ℝ)/4) := by
  let u := 7*r/(Certificate.tau : ℝ)
  have hu : 0 ≤ u := div_nonneg (mul_nonneg (by norm_num) hr) tau_pos.le
  calc
    _ = ∑ k ∈ cells, volume (meshTile k ∩ planarMarkedStrip r) := by
      rw [biUnion_inter_strip, measure_biUnion_finset (fun _ _ _ _ h => tile_disjoint_strip _ h)
        (fun k _ => (measurableSet_meshTile k).inter (isOpen_planarMarkedStrip r).measurableSet)]
    _ ≤ ∑ k ∈ cells, ENNReal.ofReal u * volume (meshTile k) :=
      Finset.sum_le_sum fun k _ => planarMarkedStrip_area_meshTile k hr
    _ = ENNReal.ofReal u * volume (completeTiles cells) := by
      rw [← Finset.mul_sum]
      congr 1
      exact (measure_biUnion_finset (fun _ _ _ _ h => pairwise_disjoint_meshTile h)
        (fun k _ => measurableSet_meshTile k)).symm
    _ ≤ ENNReal.ofReal u * ENNReal.ofReal (1/4 : ℝ) := by
      gcongr
      exact (measure_mono hCore).trans volume_projectedCore
    _ = _ := by
      rw [← ENNReal.ofReal_mul hu]
      congr 1
      dsimp [u]
      ring

private theorem tile_strip_model_bound {f : Ambient 2 → ℝ} {K r : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r)
    (k : MeshTileIndex) (hF : IntegrableOn f (meshTile k))
    {m : ℝ} (hm : 0 ≤ m) (osc : ∀ᵐ x ∂volume.restrict (meshTile k), m ≤ f x ∧ f x ≤ K*m) :
    (∫ x in meshTile k ∩ planarMarkedStrip r, f x) ≤
      K*(7*r/(Certificate.tau : ℝ))*(∫ x in meshTile k, f x) := by
  let S := meshTile k ∩ planarMarkedStrip r
  let u := 7*r/(Certificate.tau : ℝ)
  have hu : 0 ≤ u := div_nonneg (mul_nonneg (by norm_num) hr) tau_pos.le
  have hS : S ⊆ meshTile k := inter_subset_left
  have vt : volume (meshTile k) ≠ ⊤ := by rw [volume_meshTile]; exact ENNReal.ofReal_ne_top
  have vs : volume S ≠ ⊤ := ne_top_of_le_ne_top vt (measure_mono hS)
  have hvs : volume.real S ≤ u * volume.real (meshTile k) := by
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top vt) (planarMarkedStrip_area_meshTile k hr)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hu] at hh
  let : IsFiniteMeasure (volume.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact vs.lt_top⟩
  let : IsFiniteMeasure (volume.restrict (meshTile k)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact vt.lt_top⟩
  have ho := osc.filter_mono (ae_mono (Measure.restrict_mono hS le_rfl))
  have up : (∫ x in S, f x) ≤ volume.real S * (K*m) := by
    have hh := integral_mono_ae (hF.mono_set hS) (integrable_const _)
      (ho.mono fun x h => h.2)
    simpa only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ] using hh
  have lo : volume.real (meshTile k) * m ≤ (∫ x in meshTile k, f x) := by
    have hh := integral_mono_ae (integrable_const _) hF (osc.mono fun x h => h.1)
    simpa only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ] using hh
  calc
    _ ≤ (u * volume.real (meshTile k))*(K*m) := up.trans
      (mul_le_mul_of_nonneg_right hvs (mul_nonneg hK hm))
    _ = K*u*(volume.real (meshTile k)*m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left lo (mul_nonneg hK hu)

/-- A cellwise density ratio `K` transfers the geometric area fraction
to the periodic projected model mass. -/
theorem model_strip_mass_bound (cells : Finset MeshTileIndex) {f : Ambient 2 → ℝ} {K r : ℝ}
    (hK : 0 ≤ K) (hr : 0 ≤ r) (hCore : completeTiles cells ⊆ projectedCore)
    (hF : IntegrableOn f projectedCore)
    (hf : 0 ≤ᵐ[volume.restrict projectedCore] f)
    (osc : ∀ k ∈ cells, ∃ m ≥ 0, ∀ᵐ x ∂volume.restrict (meshTile k), m ≤ f x ∧ f x ≤ K*m) :
    (∫ x in completeTiles cells ∩ planarMarkedStrip r, f x) ≤
      K*(7*r/(Certificate.tau : ℝ))*(∫ x in projectedCore, f x) := by
  have hTile (k : MeshTileIndex) (hk : k ∈ cells) : meshTile k ⊆ completeTiles cells :=
    fun _ hx => mem_iUnion₂.mpr ⟨k, hk, hx⟩
  rw [biUnion_inter_strip, integral_biUnion_finset cells
    (fun k _ => (measurableSet_meshTile k).inter (isOpen_planarMarkedStrip r).measurableSet)
    (fun _ _ _ _ h => tile_disjoint_strip _ h)
    (fun k hk => hF.mono_set (inter_subset_left.trans ((hTile k hk).trans hCore)))]
  calc
    _ ≤ ∑ k ∈ cells, (K*(7*r/(Certificate.tau : ℝ))*(∫ x in meshTile k, f x)) := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨m, hm, hosc⟩ := osc k hk
      exact tile_strip_model_bound hK hr k (hF.mono_set ((hTile k hk).trans hCore)) hm hosc
    _ = K*(7*r/(Certificate.tau : ℝ))*(∫ x in completeTiles cells, f x) := by
      rw [← Finset.mul_sum]
      congr 1
      exact (integral_biUnion_finset cells (fun k _ => measurableSet_meshTile k)
        (fun _ _ _ _ h => pairwise_disjoint_meshTile h)
        (fun k hk => hF.mono_set ((hTile k hk).trans hCore))).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (setIntegral_mono_set hF hf (Eventually.of_forall hCore))
      (mul_nonneg hK (div_nonneg (mul_nonneg (by norm_num) hr) tau_pos.le))


/-- Inputs for the projected core comparison. The normal flux and Jacobian
are separate, so the error measures the actual projected density. -/
structure CoreFluxBounds (normal modelNormal jac modelJac : Ambient 2 → ℝ) : Prop where
  actualInt : IntegrableOn (fun x => jac x * normal x) projectedCore
  actualNonnegative : 0 ≤ᵐ[volume.restrict projectedCore] (fun x => jac x * normal x)
  modelInt : IntegrableOn (fun x => modelJac x * modelNormal x) projectedCore
  modelNonnegative : 0 ≤ᵐ[volume.restrict projectedCore] (fun x => modelJac x * modelNormal x)
  diffInt : IntegrableOn (fun x => normal x - modelNormal x) projectedCore
  diffSqInt : IntegrableOn (fun x => (normal x - modelNormal x)^2) projectedCore
  trace : (∫ x in projectedCore, (normal x - modelNormal x)^2) ≤ (Certificate.Q : ℝ)^2
  modelNormalBounds : ∀ᵐ x ∂volume.restrict projectedCore, 0 ≤ modelNormal x ∧ modelNormal x ≤ 2048
  jacBounds : ∀ᵐ x ∂volume.restrict projectedCore, 0 ≤ jac x ∧ jac x ≤ 2
  jacErr : ∀ᵐ x ∂volume.restrict projectedCore, |jac x - modelJac x| ≤ (Certificate.J : ℝ)

/-- The projected flux error on a set of area at most `u/4` is
`Qₑ√u + 512 Jₑu`, with the stated constants. -/
theorem projected_flux_error {normal modelNormal jac modelJac : Ambient 2 → ℝ}
    (flux : CoreFluxBounds normal modelNormal jac modelJac)
    {S : Set (Ambient 2)} (hS : S ⊆ projectedCore)
    {u : ℝ} (hu : 0 < u) (hArea : volume S ≤ ENNReal.ofReal (u/4)) :
    |(∫ x in S, jac x * normal x) - (∫ x in S, modelJac x * modelNormal x)| ≤
      (Certificate.Q : ℝ)*Real.sqrt u + 512*(Certificate.J : ℝ)*u := by
  let σ := volume.restrict S
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hArea
  let : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  let a := Real.sqrt u/2
  have hα : 0 < a := half_pos (Real.sqrt_pos.2 hu)
  have hαsq : a^2 = u/4 := by
    dsimp [a]
    rw [div_pow, Real.sq_sqrt hu.le]
    norm_num
  have hQ : 0 < (Certificate.Q : ℝ) := by
    exact_mod_cast (show (0:ℚ) < Certificate.Q by decide +kernel)
  have hJ : 0 ≤ (Certificate.J : ℝ) := by norm_num [Certificate.J, Certificate.delta]
  have hArea' : σ.real univ ≤ u/4 := by
    rw [measureReal_restrict_apply_univ, measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hArea).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hSq : (∫ x in S, (normal x - modelNormal x)^2) ≤ (Certificate.Q : ℝ)^2 :=
    (setIntegral_mono_set flux.diffSqInt (Eventually.of_forall fun x => sq_nonneg _) (Eventually.of_forall hS)).trans
      flux.trace
  have hL1 := PhysicalEntropyNear.trace_L1_le (flux.diffInt.mono_set hS) (flux.diffSqInt.mono_set hS)
    hQ hα hSq (hαsq.symm ▸ hArea')
  have hPoint : ∀ᵐ x ∂σ, |jac x*normal x - modelJac x * modelNormal x| ≤
      2*|normal x-modelNormal x|+2048*(Certificate.J:ℝ) := by
    have hμ := ae_mono (Measure.restrict_mono hS (le_rfl : (volume : Measure (Ambient 2)) ≤ volume))
    filter_upwards [hμ flux.modelNormalBounds, hμ flux.jacBounds, hμ flux.jacErr] with x hm hj he
    exact PhysicalEntropyNear.core_mass_pointwise hm.1 hm.2 hj.1 hj.2 he
  rw [← integral_sub (flux.actualInt.mono_set hS) (flux.modelInt.mono_set hS)]
  calc
    _ ≤ (∫ x in S, |jac x*normal x - modelJac x*modelNormal x|) := abs_integral_le_integral_abs
    _ ≤ (∫ x in S, (2*|normal x-modelNormal x|+2048*(Certificate.J:ℝ))) :=
      integral_mono_ae ((flux.actualInt.mono_set hS).sub (flux.modelInt.mono_set hS)).abs
        (((flux.diffInt.mono_set hS).abs.const_mul 2).add (integrable_const _)) hPoint
    _ = 2*(∫ x in S, |normal x-modelNormal x|)+2048*(Certificate.J:ℝ)*σ.real univ := by
      rw [integral_add ((flux.diffInt.mono_set hS).abs.const_mul 2) (integrable_const _),
        integral_const_mul, integral_const, smul_eq_mul, mul_comm (σ.real univ)]
    _ ≤ 2*((Certificate.Q:ℝ)*a) + 2048*(Certificate.J:ℝ)*(u/4) := by
      gcongr
    _ = _ := by dsimp [a]; ring

/-- The two normalized flux charges in the fine waiting-time step.
The full tile union is used for the exceptional post-site return. -/
theorem fine_projected_flux_bounds (cells : Finset MeshTileIndex) (j : ℕ)
    (hCore : completeTiles cells ⊆ projectedCore)
    {normal modelNormal jac modelJac : Ambient 2 → ℝ}
    (flux : CoreFluxBounds normal modelNormal jac modelJac)
    (osc : ∀ k ∈ cells, ∃ m ≥ 0, ∀ᵐ x ∂volume.restrict (meshTile k),
      m ≤ modelJac x * modelNormal x ∧
      modelJac x * modelNormal x ≤ (Certificate.ratio : ℝ)*m)
    (mActual : ℝ)
    (periodMass : (∫ x in projectedCore, modelJac x * modelNormal x) ≤ mActual+(Certificate.P : ℝ)) :
    (∫ x in completeTiles cells ∩ planarMarkedStrip (fineRadius j), jac x * normal x) ≤
      (Certificate.ratio : ℝ)*fineFraction j*(mActual+(Certificate.P : ℝ)) +
        (Certificate.Q : ℝ)*Real.sqrt (fineFraction j) + 512*(Certificate.J:ℝ)*fineFraction j ∧
    (∫ x in completeTiles cells, jac x*normal x) ≤
      mActual+(Certificate.Q : ℝ)+512*(Certificate.J : ℝ)+(Certificate.P : ℝ) := by
  have hK : 0 ≤ (Certificate.ratio : ℝ) := by
    norm_num [Certificate.ratio, Certificate.delta, Certificate.tau, Certificate.eps]
  have hM := model_strip_mass_bound cells hK (fineRadius_pos j).le hCore
    flux.modelInt flux.modelNonnegative osc
  have hS : completeTiles cells ∩ planarMarkedStrip (fineRadius j) ⊆ projectedCore :=
    inter_subset_left.trans hCore
  have hArea := planarMarkedStrip_area_core cells (fineRadius_pos j).le hCore
  have hFlux := projected_flux_error flux hS (fineFraction_pos j) hArea
  have hModel := mul_le_mul_of_nonneg_left periodMass
    (mul_nonneg hK (fineFraction_pos j).le)
  have hRing := projected_flux_error flux hCore (show (0:ℝ) < 1 by norm_num)
    ((measure_mono hCore).trans volume_projectedCore)
  have hModelWhole := (setIntegral_mono_set flux.modelInt flux.modelNonnegative
    (Eventually.of_forall hCore)).trans periodMass
  constructor
  · have h := (le_abs_self _).trans hFlux
    change _ ≤ (Certificate.ratio : ℝ)*fineFraction j*(∫ x in projectedCore, modelJac x*modelNormal x) at hM
    linarith only [h, hM, hModel]
  · have h := (le_abs_self _).trans hRing
    rw [Real.sqrt_one, mul_one, mul_one] at h
    linarith only [h, hModelWhole]


/-- Project the actual post-site hit to the planar coordinates of the
selected site's oriented frame. -/
noncomputable def normalizedPostHit (post : Set (Ambient 3)) (Q : OctadicPlacement)
    (w : Ambient 2 × Path (Ambient 3)) : Ambient 2 :=
  dropLast (Q.chart.symm (rootObservation post w))

theorem measurable_normalizedPostHit {post : Set (Ambient 3)} (hPost : IsOpen post)
    (Q : OctadicPlacement) : Measurable (normalizedPostHit post Q) :=
  (((continuous_dropLast 2).comp Q.chart.symm.continuous).measurable).comp
    (measurable_rootObservation hPost)

/-- The physical projected law of the incoming hits on the observable
eligible post-site patch. -/
noncomputable def eligibleProjectedPostLaw (post E : Set (Ambient 3)) (Q : OctadicPlacement) :
    Measure (Ambient 2) :=
  (rootExperiment.restrict (rootObservation post ⁻¹' E)).map (normalizedPostHit post Q)

private theorem rootExitFinite {D : Set (Ambient 3)} (hD : IsOpen D) {a : ℝ}
    (below : ∀ y ∈ D, a ≤ y.ofLp 2) :
    ∀ᵐ w ∂rootExperiment, exitTime D (translatePath (planeEmbed w.1) w.2) ≠ ⊤ := by
  let path (w : Ambient 2 × Path (Ambient 3)) := translatePath (planeEmbed w.1) w.2
  have hm : Measurable path := measurable_translatePath.comp
    (((continuous_planeEmbed 2).measurable.comp measurable_fst).prodMk measurable_snd)
  have hs : MeasurableSet {w | exitTime D (path w) ≠ ⊤} :=
    ((measurable_exitTime hD).comp hm) (measurableSet_singleton ⊤).compl
  apply (Measure.ae_prod_iff_ae_ae hs).2
  exact Eventually.of_forall fun x => by
    have ht : Measurable (translatePath (planeEmbed x)) :=
      measurable_translatePath.comp (measurable_const.prodMk measurable_id)
    have hf := euclideanWiener_ae_finiteExit_of_lower_coordinate_bound (planeEmbed x) 2 below
    rw [← map_translatePath_euclideanWiener (planeEmbed x)] at hf
    exact (ae_map_iff ht.aemeasurable ((measurable_exitTime hD) (measurableSet_singleton ⊤).compl)).mp hf

private theorem fineReturnConeInput {D : Set (Ambient 3)} {t : ℝ} (ht : 0 < t)
    {x : Ambient 3} (h : NearTranslatedCone D ((Certificate.rho : ℝ)*t)
      (20*(Certificate.eps : ℝ)*(Certificate.tau : ℝ)*t) x) :
    ∃ a ∉ D, ∃ L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3,
      dist x a ≤ ((Certificate.rho : ℝ)*t)*octadicScale 24 ∧
      D ∩ ball a (((Certificate.rho : ℝ)*t)/2) ⊆ L ⁻¹' Cone.coneSector (L a) := by
  let r := (Certificate.rho : ℝ)*t
  have hr : 0 < r := mul_pos (by norm_num [Certificate.rho]) ht
  have hsmall : 20*(Certificate.eps : ℝ)*(Certificate.tau : ℝ)*t ≤ (r/2)*octadicScale 24 := by
    calc
      _ ≤ (((Certificate.rho : ℝ)/2)*octadicScale 24)*t := mul_le_mul_of_nonneg_right
        (by norm_num [Certificate.rho, Certificate.eps, Certificate.tau, Certificate.delta, octadicScale]) ht.le
      _ = _ := by dsimp [r]; ring
  obtain ⟨y, _, a, ha, L, hxy, hya, hcone⟩ := h
  refine ⟨a, ha, L, ?_, ?_⟩
  · exact (dist_triangle x y a).trans (by linarith only [hsmall, hxy, hya])
  · intro z hz
    apply hcone
    refine ⟨hz.1, mem_ball.mpr ?_⟩
    have hy : dist a y ≤ r/2 := by
      rw [dist_comm]
      exact hya.trans (mul_le_of_le_one_right (half_pos hr).le (by norm_num [octadicScale]))
    linarith only [dist_triangle z a y, mem_ball.mp hz.2, hy]

noncomputable def fineAgeCharge (j : ℕ) (m : ℝ) : ℝ :=
  (Certificate.ratio : ℝ)*fineFraction j*(m+(Certificate.P : ℝ)) +
    (Certificate.Q : ℝ)*Real.sqrt (fineFraction j) + 512*(Certificate.J : ℝ)*fineFraction j +
    (Certificate.theta : ℝ)*(m+(Certificate.Q : ℝ)+512*(Certificate.J : ℝ)+(Certificate.P : ℝ))

/-- The physical age charge for a deep eligible site. The proposed
density is the normalized inward normal derivative times the actual graph
Jacobian. The remaining inputs are its representation of the Brownian
law, the Rellich/Jacobian and model estimates, and the local cone geometry. -/
theorem physical_fine_flux_age_bound (p : ℝ) (cap : CapProfile) (sites : ℕ → Site)
    (inside : ∀ n, siteWindow (sites n) ⊆ horizontalPyramid)
    (n : ℕ) (h : NodeIndex → ℝ) {j : ℕ} (hj : 56 ≤ j)
    (cells : Finset MeshTileIndex) (hCore : completeTiles cells ⊆ projectedCore)
    {E : Set (Ambient 3)} (hE : MeasurableSet E)
    {normal modelNormal jac modelJac : Ambient 2 → ℝ}
    (flux : CoreFluxBounds normal modelNormal jac modelJac)
    (osc : ∀ k ∈ cells, ∃ m ≥ 0, ∀ᵐ x ∂volume.restrict (meshTile k),
      m ≤ modelJac x*modelNormal x ∧ modelJac x*modelNormal x ≤ (Certificate.ratio : ℝ)*m)
    (mActual centralDerivative : ℝ) (hDerivative : 0 ≤ centralDerivative)
    (periodMass : (∫ x in projectedCore, modelJac x*modelNormal x) ≤ mActual+(Certificate.P : ℝ)) :
    let D := horizontalRoot (graft p cap sites)
    let post := fluidStage p cap sites (n+1)
    let Q := (sites n).placement
    let t := octadicScale Q.exponent
    (∀ x ∈ E, NearTranslatedCone D ((Certificate.rho : ℝ)*t)
      (20*(Certificate.eps : ℝ)*(Certificate.tau : ℝ)*t) x) →
    (eligibleProjectedPostLaw post E Q =
      (volume.restrict (completeTiles cells)).withDensity
        (fun x => ENNReal.ofReal ((centralDerivative*t^2)*(jac x*normal x)))) →
    rootExperiment ((rootObservation D ⁻¹' lateChildWindows h Q j) ∩
      (rootObservation post ⁻¹' E)) ≤
      ENNReal.ofReal ((centralDerivative*t^2)*fineAgeCharge j mActual) := by
  dsimp only
  intro hNear density
  let D := horizontalRoot (graft p cap sites)
  let post := fluidStage p cap sites (n+1)
  let Q := (sites n).placement
  let t := octadicScale Q.exponent
  let r := (Certificate.rho : ℝ)*t
  let scale := centralDerivative*t^2
  have hScale : 0 ≤ scale := mul_nonneg hDerivative (sq_nonneg _)
  have hD : IsOpen D := by
    rw [show D = ⋃ m, fluidStage p cap sites m from (fluidStage_union _ _ _).symm]
    exact isOpen_iUnion (fluidStage_open p cap sites)
  have hPost : IsOpen post := fluidStage_open p cap sites _
  have hSub : post ⊆ D := by
    rw [show D = ⋃ m, fluidStage p cap sites m from (fluidStage_union _ _ _).symm]
    exact subset_iUnion (fluidStage p cap sites) (n+1)
  have hBelow : ∀ y ∈ D, -(1/10 : ℝ) ≤ y.ofLp 2 :=
    horizontalRoot_bounded_below (graft_subset_horizontalPyramid p cap sites inside)
  have ht : 0 < t := octadicScale_pos _
  have hr : 0 < r := mul_pos (by norm_num [Certificate.rho]) ht
  let incoming := rootObservation post ⁻¹' E
  let fail := incoming ∩ (rootStageContinuation post ⁻¹' coneExcursion D r)
  let band := planarMarkedStrip (fineRadius j)
  let bandHit := normalizedPostHit post Q ⁻¹' band
  let lag := (rootObservation D ⁻¹' lateChildWindows h Q j) ∩ incoming
  have hm : Measurable (normalizedPostHit post Q) := measurable_normalizedPostHit hPost Q
  have he : MeasurableSet incoming := measurable_rootObservation hPost hE
  have hb : MeasurableSet band := (isOpen_planarMarkedStrip _).measurableSet
  have charge : rootExperiment fail ≤ ENNReal.ofReal (Certificate.theta : ℝ)*rootExperiment incoming :=
    root_cone_excursion_charge hD hPost (fun y hy => hBelow y (hSub hy)) hE hr
      (fun x hx => fineReturnConeInput ht (hNear x hx))
  have cover : lag ≤ᵐ[rootExperiment] (bandHit ∩ incoming) ∪ fail := by
    filter_upwards [rootExitFinite hD hBelow] with w hw wlag
    by_cases hbad : rootStageContinuation post w ∈ coneExcursion D r
    · exact Or.inr ⟨wlag.2, hbad⟩
    · left
      refine ⟨?_, wlag.2⟩
      obtain ⟨i, q, hq, hqj, hwin⟩ := wlag.1
      obtain ⟨y, hy, hyTube⟩ :=
        root_late_child_post_site_edge hD hSub hw hbad h i hq (by omega) hqj Q hwin
      have hm : rootObservation post w ∈ markedEdgeTube h Q (fineRadius j*t) := by
        apply mem_iUnion.mpr
        refine ⟨i, mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball.mpr ?_⟩⟩
        simpa only [fineRadius, add_mul] using hyTube
      exact markedEdgeTube_subset_projected h Q _ hm
  have mapBand : rootExperiment (bandHit ∩ incoming) = eligibleProjectedPostLaw post E Q band := by
    rw [eligibleProjectedPostLaw, Measure.map_apply hm hb, Measure.restrict_apply (hm hb)]
  have mapFull : rootExperiment incoming = eligibleProjectedPostLaw post E Q univ := by
    rw [eligibleProjectedPostLaw, Measure.map_apply hm MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ]
  have hFluxEq (S : Set (Ambient 2)) (hS : MeasurableSet S) :
      eligibleProjectedPostLaw post E Q S =
        ENNReal.ofReal (scale*(∫ x in completeTiles cells ∩ S, jac x*normal x)) := by
    have hall : completeTiles cells ∩ S ⊆ projectedCore := inter_subset_left.trans hCore
    have hint := (flux.actualInt.mono_set hall).const_mul scale
    have hnonneg : 0 ≤ᵐ[volume.restrict (completeTiles cells ∩ S)] (fun x => jac x*normal x) :=
      ae_mono (Measure.restrict_mono hall (le_rfl : (volume : Measure (Ambient 2)) ≤ volume))
        flux.actualNonnegative
    have hpos : 0 ≤ᵐ[volume.restrict (completeTiles cells ∩ S)] fun x => scale*(jac x*normal x) :=
      hnonneg.mono (fun x hx => mul_nonneg hScale hx)
    rw [density, withDensity_apply _ hS, Measure.restrict_restrict hS, inter_comm S,
      ← ofReal_integral_eq_lintegral_ofReal hint hpos, integral_const_mul]
  obtain ⟨hStrip, hFull⟩ := fine_projected_flux_bounds cells j hCore flux osc mActual periodMass
  let stripCharge := (Certificate.ratio : ℝ)*fineFraction j*(mActual+(Certificate.P : ℝ)) +
    (Certificate.Q : ℝ)*Real.sqrt (fineFraction j) + 512*(Certificate.J : ℝ)*fineFraction j
  let fullCharge := mActual+(Certificate.Q : ℝ)+512*(Certificate.J : ℝ)+(Certificate.P : ℝ)
  have hStripNonneg : 0 ≤ stripCharge :=
    (integral_nonneg_of_ae ((ae_mono (Measure.restrict_mono
      (inter_subset_left.trans hCore) (le_rfl : (volume : Measure (Ambient 2)) ≤ volume)))
      flux.actualNonnegative)).trans hStrip
  have hFullNonneg : 0 ≤ fullCharge :=
    (integral_nonneg_of_ae ((ae_mono (Measure.restrict_mono hCore
      (le_rfl : (volume : Measure (Ambient 2)) ≤ volume))) flux.actualNonnegative)).trans hFull
  have hθ : 0 ≤ (Certificate.theta : ℝ) := by norm_num [Certificate.theta]
  have hEntryBand : rootExperiment (bandHit ∩ incoming) ≤ ENNReal.ofReal (scale*stripCharge) := by
    rw [mapBand, hFluxEq band hb]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hStrip hScale)
  have hEntryTotal : rootExperiment incoming ≤ ENNReal.ofReal (scale*fullCharge) := by
    rw [mapFull, hFluxEq univ MeasurableSet.univ, inter_univ]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hFull hScale)
  calc
    _ ≤ rootExperiment (bandHit ∩ incoming) + rootExperiment fail :=
      (measure_mono_ae cover).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (scale*stripCharge) +
        ENNReal.ofReal (Certificate.theta : ℝ)*ENNReal.ofReal (scale*fullCharge) := by
      exact add_le_add hEntryBand (charge.trans (by gcongr))
    _ = _ := by
      rw [← ENNReal.ofReal_mul hθ, ← ENNReal.ofReal_add (mul_nonneg hScale hStripNonneg)
        (mul_nonneg hθ (mul_nonneg hScale hFullNonneg))]
      congr 1
      dsimp [fineAgeCharge, stripCharge, fullCharge, scale, t, Q]
      ring


private theorem finite_geometric_bound {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) (n : ℕ) :
    (∑ k ∈ Finset.range n, r^k) ≤ (1-r)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hr hr₁]
  exact (summable_geometric_of_lt_one hr hr₁).sum_le_tsum _ (fun k _ => pow_nonneg hr k)

private theorem fineFraction_add (k : ℕ) :
    fineFraction (56+k) = (Certificate.firstStrip : ℝ)*(1/8 : ℝ)^k + (Certificate.floorStrip : ℝ) := by
  unfold fineFraction fineRadius
  rw [octadicScale_add]
  have h1 : (Certificate.firstStrip : ℝ) = (175/8^56)/(Certificate.tau : ℝ) := by
    simp [Certificate.firstStrip]
  have h2 : (Certificate.floorStrip : ℝ) = 7*(Certificate.rho : ℝ)/(Certificate.tau : ℝ) := by
    simp [Certificate.floorStrip]
  rw [h1, h2]
  simp only [octadicScale, div_eq_mul_inv, one_mul, inv_pow]
  ring

/-- The two finite sums appearing in the recorded fine-age coefficient. -/
theorem fine_age_fraction_sums :
    (∑ k ∈ Finset.range 8136, fineFraction (56+k)) ≤ (Certificate.stripSum : ℝ) ∧
    (∑ k ∈ Finset.range 8136, Real.sqrt (fineFraction (56+k))) ≤ (Certificate.stripRoots : ℝ) := by
  let A := (Certificate.firstStrip : ℝ)
  let B := (Certificate.floorStrip : ℝ)
  have hA : 0 ≤ A := by dsimp [A]; norm_num [Certificate.firstStrip, Certificate.tau,
    Certificate.eps, Certificate.delta]
  have hB : 0 ≤ B := by dsimp [B]; norm_num [Certificate.floorStrip, Certificate.rho,
    Certificate.tau, Certificate.eps, Certificate.delta]
  have hFirstSq : A ≤ (585/1000 : ℝ)^2 := by
    dsimp [A]
    have h : (Certificate.firstStrip : ℝ) ≤ (((585/1000 : ℚ)^2 : ℚ) : ℝ) :=
      Rat.cast_le.mpr Certificate.age_and_loss_bounds.1.le
    push_cast at h
    exact h
  have hFloorSq : B ≤ (646/1000000 : ℝ)^2 := by
    dsimp [B]
    have h : (Certificate.floorStrip : ℝ) ≤ (((646/1000000 : ℚ)^2 : ℚ) : ℝ) :=
      Rat.cast_le.mpr Certificate.age_and_loss_bounds.2.1.le
    push_cast at h
    exact h
  have hFirst : Real.sqrt A ≤ 585/1000 := by
    have h := Real.sqrt_le_sqrt hFirstSq
    rwa [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 585/1000)] at h
  have hFloor : Real.sqrt B ≤ 646/1000000 := by
    have h := Real.sqrt_le_sqrt hFloorSq
    rwa [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 646/1000000)] at h
  have hterm k : Real.sqrt (fineFraction (56+k)) ≤ (585/1000:ℝ)*(3/8:ℝ)^k+646/1000000 := by
    rw [fineFraction_add]
    have hpow : (0:ℝ) ≤ (1/8:ℝ)^k := by positivity
    have hsplit : Real.sqrt (A*(1/8:ℝ)^k+B) ≤ Real.sqrt (A*(1/8:ℝ)^k)+Real.sqrt B := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt (add_nonneg (mul_nonneg hA hpow) hB)]
      nlinarith [Real.sq_sqrt (mul_nonneg hA hpow), Real.sq_sqrt hB,
        mul_nonneg (Real.sqrt_nonneg (A*(1/8:ℝ)^k)) (Real.sqrt_nonneg B)]
    have hroot : Real.sqrt ((1/8:ℝ)^k) ≤ (3/8:ℝ)^k := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt hpow, ← pow_mul, Nat.mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
    refine hsplit.trans ?_
    rw [Real.sqrt_mul hA]
    exact add_le_add (mul_le_mul hFirst hroot (Real.sqrt_nonneg _) (by norm_num)) hFloor
  constructor
  · simp_rw [fineFraction_add]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h := finite_geometric_bound (show 0 ≤ (1/8:ℝ) by norm_num) (by norm_num) 8136
    calc
      _ ≤ A*(1-(1/8 : ℝ))⁻¹ + (8136:ℝ)*B := by
        gcongr
        norm_num
      _ = _ := by
        unfold Certificate.stripSum
        push_cast
        rfl
  · refine (Finset.sum_le_sum (fun k _ => hterm k)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h := finite_geometric_bound (show 0 ≤ (3/8:ℝ) by norm_num) (by norm_num) 8136
    calc
      _ ≤ (585/1000:ℝ)*(1-(3/8 : ℝ))⁻¹ + (8136:ℝ)*(646/1000000) := by
        gcongr
        norm_num
      _ = _ := by norm_num [Certificate.stripRoots]


/-- Sum the complete fine-return flux bounds from age 56 through 8191.
The normalized actual core mass is at least `aMin`. -/
theorem fine_age_total (m : ℝ) (hm : (Certificate.aMin : ℝ) ≤ m) :
    (∑ k ∈ Finset.range 8136, fineAgeCharge (56+k) m) ≤ (Certificate.actualAge : ℝ)*m := by
  let a := (Certificate.aMin : ℝ)
  let P := (Certificate.P : ℝ)
  let Qe := (Certificate.Q : ℝ)
  let Je := (Certificate.J : ℝ)
  let K := (Certificate.ratio : ℝ)
  let θ := (Certificate.theta : ℝ)
  let U := (Certificate.stripSum : ℝ)
  let V := (Certificate.stripRoots : ℝ)
  have ha : 0 < a := by norm_num [a, Certificate.aMin]
  have hP : 0 ≤ P := by norm_num [P, Certificate.P, Certificate.eps]
  have hQ : 0 ≤ Qe := by
    dsimp [Qe]
    exact_mod_cast (show (0:ℚ) ≤ Certificate.Q by decide +kernel)
  have hJ : 0 ≤ Je := by norm_num [Je, Certificate.J, Certificate.delta]
  have hK : 0 ≤ K := by norm_num [K, Certificate.ratio, Certificate.delta, Certificate.tau, Certificate.eps]
  have hθ : 0 ≤ θ := by norm_num [θ, Certificate.theta]
  have hU : 0 ≤ U := (Finset.sum_nonneg fun k _ => (fineFraction_pos (56+k)).le).trans
    fine_age_fraction_sums.1
  have hV : 0 ≤ V := (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _).trans
    fine_age_fraction_sums.2
  have hma : 1 ≤ m/a := (le_div_iff₀ ha).mpr (by simpa using hm)
  have h₁ : m+P ≤ (1+P/a)*m := by
    have h := mul_le_mul_of_nonneg_left hma hP
    calc
      _ ≤ m+P*(m/a) := by linarith only [h]
      _ = _ := by ring
  have hTrace : Qe*V+512*Je*U ≤ ((Qe*V+512*Je*U)/a)*m := by
    have h := mul_le_mul_of_nonneg_left hma
      (show 0 ≤ Qe*V+512*Je*U from by positivity)
    calc
      _ ≤ (Qe*V+512*Je*U)*(m/a) := by simpa only [mul_one] using h
      _ = _ := by ring
  have hFailure : m+Qe+512*Je+P ≤ (1+(Qe+512*Je+P)/a)*m := by
    have h := mul_le_mul_of_nonneg_left hma (show 0 ≤ Qe+512*Je+P from by positivity)
    calc
      _ ≤ m+(Qe+512*Je+P)*(m/a) := by linarith only [h]
      _ = _ := by ring
  calc
    _ = K*(m+P)*(∑ k ∈ Finset.range 8136, fineFraction (56+k)) +
        Qe*(∑ k ∈ Finset.range 8136, Real.sqrt (fineFraction (56+k))) +
        (512*Je)*(∑ k ∈ Finset.range 8136, fineFraction (56+k)) +
        (8136:ℝ)*(θ*(m+Qe+512*Je+P)) := by
      have eq (k : ℕ) : fineAgeCharge (56+k) m =
          K*(m+P)*fineFraction (56+k) + Qe*Real.sqrt (fineFraction (56+k)) +
            (512*Je)*fineFraction (56+k) + θ*(m+Qe+512*Je+P) := by
        dsimp [fineAgeCharge, K, P, Qe, Je, θ]
        ring
      simp_rw [eq]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    _ ≤ K*(m+P)*U + Qe*V + 512*Je*U + (8136:ℝ)*(θ*(m+Qe+512*Je+P)) := by
      have hu : (∑ k ∈ Finset.range 8136, fineFraction (56+k)) ≤ U :=
        fine_age_fraction_sums.1
      have hv : (∑ k ∈ Finset.range 8136, Real.sqrt (fineFraction (56+k))) ≤ V :=
        fine_age_fraction_sums.2
      have h₁ := mul_le_mul_of_nonneg_left hu (mul_nonneg hK (add_nonneg (ha.le.trans hm) hP))
      have h₂ := mul_le_mul_of_nonneg_left hv hQ
      have h₃ := mul_le_mul_of_nonneg_left hu (mul_nonneg (by norm_num : 0 ≤ (512:ℝ)) hJ)
      exact add_le_add (add_le_add (add_le_add h₁ h₂) h₃) le_rfl
    _ ≤ K*((1+P/a)*m)*U + ((Qe*V+512*Je*U)/a)*m +
        (8136:ℝ)*(θ*((1+(Qe+512*Je+P)/a)*m)) := by
      have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hK) hU
      have hf := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFailure hθ)
        (show (0:ℝ) ≤ 8136 by norm_num)
      linarith only [ha, hTrace, hf]
    _ = _ := by
      unfold Certificate.actualAge
      push_cast
      change _ = (K*(1+P/a)*U+(Qe*V+512*Je*U)/a+8136*θ*(1+(Qe+512*Je+P)/a))*m
      ring


private theorem fineAgeCharge_nonnegative (j : ℕ) {m : ℝ} (hMass : 0 ≤ m) :
    0 ≤ fineAgeCharge j m := by
  have hP : 0 ≤ (Certificate.P : ℝ) := by norm_num [Certificate.P, Certificate.eps]
  have hQ : 0 ≤ (Certificate.Q : ℝ) := by exact_mod_cast (show (0:ℚ) ≤ Certificate.Q by decide +kernel)
  have hJ : 0 ≤ (Certificate.J : ℝ) := by norm_num [Certificate.J, Certificate.delta]
  have hK : 0 ≤ (Certificate.ratio : ℝ) := by
    norm_num [Certificate.ratio, Certificate.delta, Certificate.tau, Certificate.eps]
  have hθ : 0 ≤ (Certificate.theta : ℝ) := by norm_num [Certificate.theta]
  have hu := (fineFraction_pos j).le
  unfold fineAgeCharge
  positivity

/-- All fine ages at the site, with the exact recorded coefficient on the
actual central mass `(centralDerivative * t²) * mActual`. -/
theorem physical_fine_flux_age_total (p : ℝ) (cap : CapProfile) (sites : ℕ → Site)
    (inside : ∀ n, siteWindow (sites n) ⊆ horizontalPyramid)
    (n : ℕ) (h : NodeIndex → ℝ)
    (cells : Finset MeshTileIndex) (hCore : completeTiles cells ⊆ projectedCore)
    {E : Set (Ambient 3)} (hE : MeasurableSet E)
    {normal modelNormal jac modelJac : Ambient 2 → ℝ}
    (flux : CoreFluxBounds normal modelNormal jac modelJac)
    (osc : ∀ k ∈ cells, ∃ m ≥ 0, ∀ᵐ x ∂volume.restrict (meshTile k),
      m ≤ modelJac x*modelNormal x ∧ modelJac x*modelNormal x ≤ (Certificate.ratio : ℝ)*m)
    (mActual centralDerivative : ℝ) (hDerivative : 0 ≤ centralDerivative)
    (hMass : (Certificate.aMin : ℝ) ≤ mActual)
    (periodMass : (∫ x in projectedCore, modelJac x*modelNormal x) ≤ mActual+(Certificate.P : ℝ)) :
    let D := horizontalRoot (graft p cap sites)
    let post := fluidStage p cap sites (n+1)
    let Q := (sites n).placement
    let t := octadicScale Q.exponent
    (∀ x ∈ E, NearTranslatedCone D ((Certificate.rho : ℝ)*t)
      (20*(Certificate.eps : ℝ)*(Certificate.tau : ℝ)*t) x) →
    (eligibleProjectedPostLaw post E Q =
      (volume.restrict (completeTiles cells)).withDensity
        (fun x => ENNReal.ofReal ((centralDerivative*t^2)*(jac x*normal x)))) →
    (∑ k ∈ Finset.range 8136,
      rootExperiment.real ((rootObservation D ⁻¹' lateChildWindows h Q (56+k)) ∩
        (rootObservation post ⁻¹' E))) ≤
      (Certificate.actualAge : ℝ)*((centralDerivative*t^2)*mActual) := by
  dsimp only
  intro hNear hDensity
  let scale := centralDerivative * (octadicScale (sites n).placement.exponent)^2
  have hs : 0 ≤ scale := mul_nonneg hDerivative (sq_nonneg _)
  have hm0 : 0 ≤ mActual := (by norm_num [Certificate.aMin] : (0:ℝ) ≤ (Certificate.aMin : ℝ)).trans hMass
  calc
    _ ≤ ∑ k ∈ Finset.range 8136, scale*fineAgeCharge (56+k) mActual := by
      apply Finset.sum_le_sum
      intro k _
      have h := physical_fine_flux_age_bound p cap sites inside n h (by omega : 56 ≤ 56+k)
        cells hCore hE flux osc mActual centralDerivative hDerivative periodMass hNear hDensity
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hs (fineAgeCharge_nonnegative (56+k) hm0)))
    _ = scale * (∑ k ∈ Finset.range 8136, fineAgeCharge (56+k) mActual) := (Finset.mul_sum ..).symm
    _ ≤ scale * ((Certificate.actualAge : ℝ)*mActual) :=
      mul_le_mul_of_nonneg_left (fine_age_total mActual hMass) hs
    _ = _ := by dsimp [scale]; ring


/-- Exact summation of the long-age majorant starting at age 8192. The
per-age majorant itself comes from the geometric cone and flux cover. -/
theorem long_age_majorant_sum :
    (∑' k : ℕ, (2:ℝ≥0∞)^6000 *
      (ENNReal.ofReal (Certificate.theta : ℝ))^((8192+k-4)/24)) ≤
      ENNReal.ofReal (Certificate.tail : ℝ) := by
  let θ := ENNReal.ofReal (Certificate.theta : ℝ)
  have hθ₀ : 0 ≤ (Certificate.theta : ℝ) := by norm_num [Certificate.theta]
  have hθ₁ : (Certificate.theta : ℝ) < 1 := by norm_num [Certificate.theta]
  have hθ : θ ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hθ₁.le
  have grouped : (∑' k : ℕ, θ^(k/24)) = 24*(1-θ)⁻¹ := by
    let f := fun z : ℕ × Fin 24 => θ^z.1
    have hsplit : (∑' k : ℕ, θ^(k/24)) = ∑' z : ℕ × Fin 24, f z :=
      (Nat.divModEquiv 24).tsum_eq f
    rw [hsplit, tsum_prod']
    simp only [f, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  calc
    _ ≤ ∑' k : ℕ, (2:ℝ≥0∞)^6000 * θ^(341+k/24) := by
      apply tsum_le_tsum
      intro k
      have hk : 341+k/24 ≤ (8192+k-4)/24 := by omega
      exact mul_le_mul_right (pow_le_pow_right_of_le_one' hθ hk) _
    _ = (2:ℝ≥0∞)^6000 * θ^341 * (24*(1-θ)⁻¹) := by
      simp only [pow_add, ← mul_assoc, ENNReal.tsum_mul_left, grouped]
    _ = _ := by
      unfold Certificate.tail
      push_cast
      have hpos : 0 < 1-(Certificate.theta : ℝ) := sub_pos.mpr hθ₁
      rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_sub _ hθ₀, ENNReal.ofReal_one]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_pow hθ₀]
      norm_num only [ENNReal.ofReal_ofNat]
      change _ = (2:ℝ≥0∞)^6000 * 24 * θ^341 / (1-θ)
      rw [div_eq_mul_inv]
      ac_rfl


private theorem tsum_split_age (f : ℕ → ℝ≥0∞) (B : ℕ) :
    (∑' j, f j) = (∑ j ∈ Finset.range B, f j) + (∑' j, f (B+j)) := by
  let T := (↑(Finset.range B) : Set ℕ)ᶜ
  let e : ℕ ≃ T :=
    { toFun := fun j => ⟨B+j, by
        change B+j ∉ (Finset.range B)
        rw [Finset.mem_range]
        omega⟩
      invFun := fun k => k.val-B
      left_inv := fun j => by simp
      right_inv := fun k => Subtype.ext (by
        have h : B ≤ k.val := by
          have hn : k.val ∉ Finset.range B := k.property
          rw [Finset.mem_range] at hn
          omega
        change B+(k.val-B) = k.val
        omega) }
  have hT : (∑' j : T, f j) = ∑' j : ℕ, f (B+j) := (e.tsum_eq (fun j : T => f j)).symm
  rw [← sum_add_tsum_compl (Finset.range B) f]
  exact congrArg ((∑ j ∈ Finset.range B, f j) + ·) hT

/-- Summing the last-activation identity over the first `N` widths gives
the paper's physical age budget. The short-age bound includes the single
pre-group charge per age; the post-site fine charge is supplied by
`physical_fine_flux_age_total`. The per-age long tail is a separate
geometric flux estimate. -/
theorem physical_age_sum_of_charges (lag : ℕ → ℕ → ℝ≥0∞) (M : ℝ≥0∞)
    (groupCore actualCore preRoot : ℕ → ℝ≥0∞)
    (lastActivation : ∀ m, (∑ k ∈ Finset.range (m+1), lag k (m-k)) = M)
    (short : ∀ k, (∑ j ∈ Finset.range 8192, lag k j) ≤
      ENNReal.ofReal (Certificate.groupAge : ℝ)*groupCore k +
      ENNReal.ofReal (Certificate.actualAge : ℝ)*actualCore k +
      8192*ENNReal.ofReal (Certificate.theta : ℝ)*preRoot k)
    (long : ∀ k j, lag k (8192+j) ≤
      M*((2:ℝ≥0∞)^6000*(ENNReal.ofReal (Certificate.theta : ℝ))^((8192+j-4)/24)))
    (N : ℕ) :
    (N : ℝ≥0∞)*M ≤
      ENNReal.ofReal (Certificate.groupAge : ℝ)*(∑ k ∈ Finset.range N, groupCore k) +
      ENNReal.ofReal (Certificate.actualAge : ℝ)*(∑ k ∈ Finset.range N, actualCore k) +
      8192*ENNReal.ofReal (Certificate.theta : ℝ)*(∑ k ∈ Finset.range N, preRoot k) +
      (N : ℝ≥0∞)*M*ENNReal.ofReal (Certificate.tail : ℝ) := by
  have hRow (m : ℕ) (hm : m ∈ Finset.range N) :
      (∑ k ∈ Finset.range N, if k ≤ m then lag k (m-k) else 0) = M := by
    have hset : (Finset.range N).filter (· ≤ m) = Finset.range (m+1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
      omega
    rw [← Finset.sum_filter, hset, lastActivation]
  have hAge (k : ℕ) :
      (∑ m ∈ Finset.range N, if k ≤ m then lag k (m-k) else 0) ≤ ∑' j, lag k j := by
    let S := (Finset.range N).filter (k ≤ ·)
    have hInj : Set.InjOn (fun m : ℕ => m-k) (↑S : Set ℕ) := by
      intro i hi j hj he
      have hi' : k ≤ i := (Finset.mem_filter.mp hi).2
      have hj' : k ≤ j := (Finset.mem_filter.mp hj).2
      change i-k = j-k at he
      omega
    rw [← Finset.sum_filter]
    calc
      _ = ∑ j ∈ S.image (· - k), lag k j := (Finset.sum_image hInj).symm
      _ ≤ _ := sum_le_tsum _
  have hLong (k : ℕ) : (∑' j, lag k (8192+j)) ≤ M*ENNReal.ofReal (Certificate.tail : ℝ) := by
    calc
      _ ≤ ∑' j : ℕ, M*((2:ℝ≥0∞)^6000*(ENNReal.ofReal (Certificate.theta : ℝ))^((8192+j-4)/24)) :=
        tsum_le_tsum (long k)
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right long_age_majorant_sum _
  calc
    (N : ℝ≥0∞)*M = ∑ _ ∈ Finset.range N, M := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range N, if k ≤ m then lag k (m-k) else 0 :=
      Finset.sum_congr rfl fun m hm => (hRow m hm).symm
    _ = ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range N, if k ≤ m then lag k (m-k) else 0 :=
      Finset.sum_comm
    _ ≤ ∑ k ∈ Finset.range N, ∑' j, lag k j := Finset.sum_le_sum fun k _ => hAge k
    _ ≤ ∑ k ∈ Finset.range N,
      (ENNReal.ofReal (Certificate.groupAge : ℝ)*groupCore k +
        ENNReal.ofReal (Certificate.actualAge : ℝ)*actualCore k +
        8192*ENNReal.ofReal (Certificate.theta : ℝ)*preRoot k +
        M*ENNReal.ofReal (Certificate.tail : ℝ)) := by
      apply Finset.sum_le_sum
      intro k _
      rw [tsum_split_age _ 8192]
      exact add_le_add (short k) (hLong k)
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_assoc]
      congr 1
      rw [← mul_assoc, ← mul_assoc, mul_comm M (N : ℝ≥0∞)]

end ABG4.PhysicalEdgeFlux
