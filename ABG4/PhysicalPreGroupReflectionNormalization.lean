module

public import ABG4.PhysicalPreGroupReflectionData
public import ABG4.PhysicalCoarseAge

@[expose] public section
namespace ABG4.PhysicalPreGroupReflectionNormalization
open Set Metric Filter MeasureTheory Harmonic PhysicalStage WidthAgeGeometry PhysicalMixedLayout
  PhysicalMixedPreGroup RoundedGenerator SixFaces PhysicalGroupFlatBall MixedPhaseGeometry
  ReflectedKernel InnerProductSpace PhysicalPreGroupReflectionData PhysicalCoarseAge
open scoped ENNReal Laplacian InnerProductSpace RealInnerProductSpace ContDiff Topology

noncomputable section

private theorem reflected_center_derivative_pos {R : ℝ} (hR : 0 < R)
    {n : Ambient 3} (hn : ‖n‖ = 1) {u : Ambient 3 → ℝ}
    (hu : Continuous u) (hu0 : ∀ x, 0 ≤ u x) (hZero : ∀ x, plateHeight n x = 0 → u x = 0)
    (hC : ContDiffOn ℝ 3 u (ball 0 R ∩ {x | 0 < plateHeight n x}))
    (hLap : ∀ x ∈ ball 0 R ∩ {x | 0 < plateHeight n x}, (Δ u) x = 0)
    {x : Ambient 3} (hx : x ∈ ball 0 R) (hxUp : 0 < plateHeight n x) (hxPos : 0 < u x) :
    ∃ a : ℝ, 0 < a ∧
      HasDerivAt (fun s : ℝ => oddHalfBallData (plateReflection n) (plateHeight n) u (s • n)) a 0 := by
  let σ := (unitSphereProbability 3).restrict (upperHemisphere n)
  let w := reflectedNormalWeight R n u
  let a := ∫ z, w z ∂σ
  let := Harmonic.BallPoisson.unitSphereProbability_three
  let : CompactSpace (UnitSphere 3) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have hScale : Continuous (fun z : UnitSphere 3 => R • (z : Ambient 3)) :=
    continuous_subtype_val.const_smul R
  have hwC : Continuous w :=
    ((continuous_const.mul (hScale.inner continuous_const)).div_const _).mul (hu.comp hScale)
  have hwI : Integrable w σ := hwC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hwNonneg : 0 ≤ᵐ[σ] w := by
    filter_upwards [ae_restrict_mem (measurableSet_upperHemisphere n)] with z hz
    have hz0 : 0 < ⟪(z : Ambient 3), n⟫_ℝ := hz
    dsimp only [w,reflectedNormalWeight]
    rw [real_inner_smul_left]
    exact mul_nonneg (by positivity) (hu0 _)
  have ha : 0 < a := by
    by_contra! hA
    have h0 : a = 0 := le_antisymm hA (integral_nonneg_of_ae hwNonneg)
    have hW0 := (integral_eq_zero_iff_of_nonneg_ae hwNonneg hwI).mp h0
    have hU0 : ∀ᵐ z : UnitSphere 3 ∂σ, u (R • (z : Ambient 3)) = 0 := by
      filter_upwards [hW0,ae_restrict_mem (measurableSet_upperHemisphere n)] with z hw hz
      have hz0 : 0 < ⟪(z : Ambient 3), n⟫_ℝ := hz
      have hwz : 6 * ⟪R • (z : Ambient 3), n⟫_ℝ / R^2 * u (R • (z : Ambient 3)) = 0 := hw
      rw [real_inner_smul_left] at hwz
      have hpos : 0 < 6 * (R * ⟪(z : Ambient 3), n⟫_ℝ) / R^2 := by positivity
      exact (mul_eq_zero.mp hwz).resolve_left hpos.ne'
    have hP : reflectedBallPoissonIntegral R n u x = 0 := by
      unfold reflectedBallPoissonIntegral
      rw [← integral_zero (G := ℝ) (μ := σ)]
      apply integral_congr_ae
      filter_upwards [hU0] with z hz
      rw [hz,mul_zero]
    have hRep := oddHalfBallData_eq_reflectedBallPoissonIntegral hR hn hu hu0 hZero hC hLap hx
    rw [oddHalfBallData,ite_eq_left hxUp.le,hP] at hRep
    exact hxPos.ne' hRep
  refine ⟨a,ha,?_⟩
  have hDeriv := hasDerivAt_oddHalfBallData_normal hR hn hu hu0 hZero hC hLap
    (x := 0) (by simp) (mem_ball_self hR)
  simpa only [zero_add,smul_zero,platePoissonNormalKernel_zero,mul_one] using hDeriv

theorem actual_preGroupReflectionData_center_pos {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) {k n : ℕ}
    (hn : n ∈ widthSites (layout (roundedNodeHeight tapered) p) k) :
    ∃ a : ℝ, 0 < a ∧ HasDerivAt (fun s : ℝ =>
      oddHalfBallData (plateReflection groupNormal) (plateHeight groupNormal)
        (preGroupReflectionData B p k n) (s • groupNormal)) a 0 := by
  let T := tree tapered p
  let Q := (T.site n).placement
  let D := preGroupFluid B p k
  let m := widthStart (layout (roundedNodeHeight tapered) p) k
  have hD := preGroup_isOpen B p k
  have hLo := horizontalRoot_bounded_below (preGroupGraft_subset_pyramid B p k)
  have hConn : IsConnected D := by
    refine ⟨?_,fluidStage_preconnected p (positiveProfile B) T.site (actual_stage_flat B p) m⟩
    exact oldFluid_nonempty.mono (show oldFluid ⊆ D from fun _ hx => Or.inl hx.2)
  obtain ⟨hu,hu0,hZero,hC,hLap⟩ := actual_preGroupReflectionData B p hn
  have hBall : groupNormal ∈ ball (0 : Ambient 3) (12/5) := by
    rw [mem_ball,dist_zero_right,norm_groupNormal]
    norm_num
  have hUp : 0 < plateHeight groupNormal groupNormal := by
    rw [plateHeight_apply,real_inner_self_eq_norm_sq,norm_groupNormal]
    norm_num
  have hSite : Q.chart groupNormal ∈ D := by
    have H := actual_preGroup_comparison_ball B p hn
    have h := hUp
    rw [plateHeight_groupNormal] at h
    have hx : groupNormal ∈ upperHalfSpace 2 ∩ ball (0 : Ambient 3) (12/5) := ⟨h,hBall⟩
    rw [← H] at hx
    exact hx.1
  have hPos : 0 < preGroupReflectionData B p k n groupNormal := by
    rw [preGroupReflectionData_eq_potential B p k n (by rw [norm_groupNormal]; norm_num)]
    exact planarFluxPotential_pos hD hConn subset_union_left hLo hSite
  exact reflected_center_derivative_pos (by norm_num) norm_groupNormal hu hu0 hZero hC hLap
    hBall hUp hPos

private theorem oddHalfBallData_smul (u : Ambient 3 → ℝ) (a : ℝ) (x : Ambient 3) :
    oddHalfBallData (plateReflection groupNormal) (plateHeight groupNormal) (a • u) x =
      a * oddHalfBallData (plateReflection groupNormal) (plateHeight groupNormal) u x := by
  unfold oddHalfBallData
  split <;> simp only [Pi.smul_apply,smul_eq_mul,mul_neg]

/-- The actual pre-group odd extension has a strictly positive scale and a
probability mixture supported on normalized poles of norm at most one. -/
theorem actual_preGroup_reflected_density {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) {k n : ℕ}
    (hn : n ∈ widthSites (layout (roundedNodeHeight tapered) p) k) :
    let u := preGroupReflectionData B p k n
    ∃ (ν : Measure (Ambient 3)) (a : ℝ), IsProbabilityMeasure ν ∧ 0 < a ∧
      (∀ᵐ z ∂ν, ‖z‖ ≤ 1) ∧
      ∀ x : Ambient 2, ‖x‖^2 ≤ 2*(1/2+(Certificate.eta:ℝ))^2 →
        HasDerivAt (fun t : ℝ =>
          oddHalfBallData (plateReflection groupNormal) (plateHeight groupNormal) u
            (planeEmbed x+t • groupNormal)) (a*groupDensity ν x) 0 := by
  dsimp only
  let u := preGroupReflectionData B p k n
  obtain ⟨hu,hu0,hZero,hC,hLap⟩ := actual_preGroupReflectionData B p hn
  obtain ⟨a,ha,haD⟩ := actual_preGroupReflectionData_center_pos B p hn
  let w : Ambient 3 → ℝ := a⁻¹ • u
  have hA : IsOpen (ball (0 : Ambient 3) (12/5) ∩ {x | 0 < plateHeight groupNormal x}) :=
    isOpen_ball.inter (isOpen_lt continuous_const (plateHeight groupNormal).continuous)
  change (∀ x, plateHeight groupNormal x = 0 → u x = 0) at hZero
  change (∀ x ∈ ball 0 (12/5) ∩ {x | 0 < plateHeight groupNormal x}, (Δ u) x = 0) at hLap
  have hw : Continuous w := hu.const_smul (a⁻¹)
  have hw0 (x : Ambient 3) : 0 ≤ w x := mul_nonneg (inv_nonneg.mpr ha.le) (hu0 x)
  have hwZ (x : Ambient 3) (hx : plateHeight groupNormal x = 0) : w x = 0 := by
    change a⁻¹*u x = 0
    rw [hZero x hx,mul_zero]
  have hwC : ContDiffOn ℝ 3 w (ball 0 (12/5) ∩ {x | 0 < plateHeight groupNormal x}) :=
    hC.const_smul (a⁻¹)
  have hwL : ∀ x ∈ ball 0 (12/5) ∩ {x | 0 < plateHeight groupNormal x}, (Δ w) x = 0 := by
    intro x hx
    have hh := ((hC.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)) x hx).contDiffAt (hA.mem_nhds hx)
    rw [show w = a⁻¹ • u from rfl,laplacian_smul _ hh,hLap x hx,smul_zero]
  have hwD : HasDerivAt (fun t : ℝ => oddHalfBallData (plateReflection groupNormal)
      (plateHeight groupNormal) w (t • groupNormal)) 1 0 := by
    simp_rw [show w = a⁻¹ • u from rfl,oddHalfBallData_smul]
    simpa only [inv_mul_cancel₀ ha.ne'] using haD.const_mul a⁻¹
  obtain ⟨hM,hD⟩ := reflected_group_density norm_groupNormal hw hw0 hwZ hwC hwL hwD
  let μ := reflectedNormalMeasure (12/5) groupNormal w
  let F := platePoleDirection (12/5) groupNormal
  have hF : Measurable F := by
    unfold F platePoleDirection
    fun_prop
  let ν := μ.map F
  have hν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr hM
  have hPole : ∀ᵐ z ∂ν, ‖z‖ ≤ 1 := by
    apply (ae_map_iff hF.aemeasurable (isClosed_le continuous_norm continuous_const).measurableSet).mpr
    exact ae_of_all _ fun z => norm_platePoleDirection_le_one (by norm_num) norm_groupNormal z
  refine ⟨ν,a,hν,ha,hPole,fun x hx => ?_⟩
  have hPlane : plateHeight groupNormal (planeEmbed x) = 0 := by
    rw [plateHeight_groupNormal]
    change Fin.snoc (α := fun _ : Fin 3 => ℝ) x.ofLp 0 (Fin.last 2) = 0
    exact Fin.snoc_last _ _
  have hd := (hD x hx hPlane).const_mul a
  convert hd using 1
  funext t
  change _ = a * oddHalfBallData (plateReflection groupNormal) (plateHeight groupNormal)
    (a⁻¹ • u) (planeEmbed x + t • groupNormal)
  rw [oddHalfBallData_smul,← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]

end

end ABG4.PhysicalPreGroupReflectionNormalization
