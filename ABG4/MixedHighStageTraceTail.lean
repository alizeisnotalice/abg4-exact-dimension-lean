module

public import ABG4.MixedHighStageNormalBound
public import ABG4.MixedHighStageSeamTube
public import ABG4.SurfaceEntropyTail
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

namespace ABG4.MixedHighStageTraceTail

open Filter Harmonic MeasureTheory Metric MixedHighGridCoupling MixedHighStageArea MixedHighStageEntropy
open MixedHighStageFluxGrowth MixedHighStageNormalBound MixedHighStageTrace MixedHighStageTraceGeometry
open MixedHighStageSeamTube
open MixedPhaseGeometry OctadicWhitney OrganizedSites PhysicalMixedLayout PhysicalStage RoundedGenerator Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace RealInnerProductSpace Topology

noncomputable section

variable {t : Ambient 2 → ℝ}

private theorem levelWidth_preGrid (t : Ambient 2 → ℝ) (m j : ℕ) (hj : j < preGridStageIndex t m) :
    octadicScale m ≤ octadicScale ((tree t 1).site j).placement.exponent := by
  cases m with
  | zero => exact (Nat.not_lt_zero _ hj).elim
  | succ n =>
    apply OctadicWhitney.width_antitone
    exact ((cutoff_spec t 1 n j).mp hj).trans (Nat.le_succ n)

private theorem planarFluxPotential_le_of_height {D : Set (Ambient 3)} (hD : IsOpen D)
    (hUp : upperHalfSpace 2 ⊆ D) (hLow : ∀ x ∈ D, -(1/10:ℝ) ≤ planarHeight x)
    {x : Ambient 3} (hHeight : planarHeight x ≤ 3/2) : planarFluxPotential D x ≤ 2 := by
  by_cases hx : x ∈ D
  · let _ : IsProbabilityMeasure (harmonicMeasure D x) := by
      rw [harmonicMeasure_eq_firstExitLaw]
      exact firstExitLaw_isProbabilityMeasure hD _ (planar_ae_finiteExit x hLow)
    have hInt := integrable_planarHeight_harmonicMeasure hD hUp hLow x
    have hMean : -(1/10:ℝ) ≤ meanExitHeight D x := by
      have hl : ∀ᵐ y ∂harmonicMeasure D x, -(1/10:ℝ) ≤ planarHeight y := by
        filter_upwards [planar_harmonicMeasure_ae_height_bounds hD hUp hLow x] with y hy
        simpa only [min_eq_left (hLow x hx)] using hy.1
      simpa only [integral_const,probReal_univ,one_smul,meanExitHeight] using
        integral_mono_ae (integrable_const (-(1/10:ℝ))) hInt hl
    unfold planarFluxPotential
    linarith only [hMean,hHeight]
  · rw [planarFluxPotential_eq_zero_of_notMem hD hx]
    norm_num

private theorem affine_halfspace_frontier_normal_zero {D : Set (Ambient 3)} (hD : IsOpen D)
    {z : Ambient 3} {r : ℝ} {L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3}
    (h : ∀ x ∈ ball z r, x ∈ D ↔ 0 < ⟪x-z,affineFaceNormal L⟫_ℝ)
    {y : Ambient 3} (hy : y ∈ frontier D) (hyB : y ∈ ball z r) :
    ⟪y-z,affineFaceNormal L⟫_ℝ = 0 := by
  let F := fun y : Ambient 3 => ⟪y-z,affineFaceNormal L⟫_ℝ
  apply le_antisymm
  · exact le_of_not_gt fun hpos => hy.2 (hD.interior_eq.symm ▸ (h y hyB).mpr hpos)
  · by_contra! hn
    let V := ball z r ∩ {x | F x < 0}
    have hF : Continuous F := (continuous_id.sub continuous_const).inner continuous_const
    have hV : IsOpen V := isOpen_ball.inter (isOpen_lt hF continuous_const)
    obtain ⟨x,hx,hxV⟩ := (closure_inter_open_nonempty_iff hV).mp
      ⟨y,frontier_subset_closure hy,hyB,hn⟩
    exact (not_lt_of_ge hxV.2.le) ((h x hxV.1).mp hx)

private theorem local_stage_trace_upper_on_chart (B : GeneratorBounds t) (m : ℕ)
    {f : Ambient 3 → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (hDensity : stageGridExitLaw B m =
      (stageSurfaceMeasure B m).withDensity (fun x => ENNReal.ofReal (f x)))
    {z : Ambient 3} {R : ℝ} (hR : 0 < R) (hR₁ : R ≤ 1) (L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3)
    (h : ∀ x ∈ ball z R, x ∈ preGridStage B m ↔ 0 < ⟪x-z,affineFaceNormal L⟫_ℝ) :
    ∀ᵐ y ∂(stageSurfaceMeasure B m).restrict (ball z (R/8)), f y ≤ 48/R := by
  let D := preGridStage B m
  let σ := stageSurfaceMeasure B m
  let S := stageSurface B m
  let V := ball z (R/8)
  obtain ⟨g,hg,hAgree,hfLocal⟩ := actual_stage_trace_eq_inward_derivative B m hf h0 hDensity hR L h
  have hBV : V ⊆ ball z (R/4) := ball_subset_ball (by linarith)
  have hNear := ae_mono (Measure.restrict_mono hBV le_rfl) hfLocal
  have hae : ∀ᵐ y ∂σ.restrict V, y ∈ V ∩ S := by
    change ∀ᵐ y ∂(stageSurfaceMeasure B m).restrict V, y ∈ V ∩ S
    rw [stageSurfaceMeasure,Measure.restrict_restrict isOpen_ball.measurableSet]
    exact ae_restrict_mem (isOpen_ball.measurableSet.inter (measurableSet_stageSurface B m))
  filter_upwards [hae,hNear] with y hy hfy
  have hYPlane := affine_halfspace_frontier_normal_zero (isOpen_preGridStage B m) h
    hy.2.1 (ball_subset_ball (by linarith) hy.1)
  have hYDiff (x : Ambient 3) : ⟪x-y,affineFaceNormal L⟫_ℝ = ⟪x-z,affineFaceNormal L⟫_ℝ := by
    rw [show x-z = (x-y)+(y-z) by abel,inner_add_left,hYPlane,add_zero]
  have hyDist := mem_ball.mp hy.1
  have hLocal (x : Ambient 3) (hx : x ∈ ball y (R/2)) :
      x ∈ D ↔ 0 < ⟪x-y,affineFaceNormal L⟫_ℝ := by
    rw [hYDiff]
    apply h
    exact mem_ball.mpr (by linarith only [hR,mem_ball.mp hx,hyDist,dist_triangle x y z])
  have hBound (x : Ambient 3) (hx : x ∈ closedBall y ((R/2)/2)) : planarFluxPotential D x ≤ 2 := by
    apply planarFluxPotential_le_of_height (isOpen_preGridStage B m) (preGridStage_contains_upper B m)
      (preGridStage_lowerHeight B m)
    have hyH : y.ofLp 2 < 1 := ((stageSurface_subset_cube B m hy.2) 2).2
    have hxH := (PiLp.dist_apply_le x y (2 : Fin 3)).trans (mem_closedBall.mp hx)
    rw [Real.dist_eq] at hxH
    change x.ofLp 2 ≤ (3/2:ℝ)
    linarith only [le_abs_self (x.ofLp 2-y.ofLp 2),hxH,hyH,hR₁]
  have hAgree' : EqOn g (planarFluxPotential D)
      (closedBall y ((R/2)/4) ∩ {x | 0 ≤ ⟪x-y,affineFaceNormal L⟫_ℝ}) := by
    intro x hx
    apply hAgree
    refine ⟨mem_closedBall.mpr ?_,?_⟩
    · linarith only [dist_triangle x y z,mem_closedBall.mp hx.1,hyDist]
    · change 0 ≤ ⟪x-z,affineFaceNormal L⟫_ℝ
      rw [← hYDiff]
      exact hx.2
  have hGrad := actual_affine_normal_derivative_le (isOpen_preGridStage B m)
    (preGridStage_contains_upper B m) (preGridStage_lowerHeight B m)
    (continuous_planarFluxPotential_preGridStage B m) (show 0<R/2 by positivity)
    (M := 2) (by norm_num) L hLocal hBound (hg.differentiable (by simp) _) hAgree'
  rw [hfy]
  apply max_le (by positivity)
  exact hGrad.trans_eq (by ring)

/-- The positive stage density is uniformly bounded outside an `r`-tube by
`48 K/r`. The chart radius depends only on the installed finite arrangement. -/
theorem stage_density_tail_le_seam_tube (B : GeneratorBounds t) (m : ℕ)
    {f : Ambient 3 → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (hDensity : stageGridExitLaw B m =
      (stageSurfaceMeasure B m).withDensity (fun x => ENNReal.ofReal (f x))) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ r > 0, 160*r ≤ octadicScale m →
      stageGridExitLaw B m {x | 48*K/r < f x} ≤
        stageGridExitLaw B m (stageSeamTube B m r) := by
  let D := preGridStage B m
  let S := stageSurface B m
  let Z := finiteStageSeams B 1 (preGridStageIndex t m)
  let σ := stageSurfaceMeasure B m
  let ν := stageGridExitLaw B m
  obtain ⟨K,hK,hClear⟩ := affine_chart_of_stage_seam_clearance B 1 (preGridStageIndex t m)
  refine ⟨K,hK,?_⟩
  intro r hr hrW
  let T := stageSeamTube B m r
  let R := r/K
  have hR : 0 < R := div_pos hr (zero_lt_one.trans_le hK)
  have hR₁ : R ≤ 1 := (div_le_self hr.le hK).trans (by
    linarith only [hrW,OctadicWhitney.width_antitone (Nat.zero_le m),show octadicScale 0 = 1 by norm_num [octadicScale]])
  let Good := S \ T
  have hStage : D = stage B 1 (preGridStageIndex t m) := by cases m <;> rfl
  have hChart (z : Good) : ∃ L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3,
      ∀ x ∈ ball (z : Ambient 3) R, x ∈ D ↔ 0 < ⟪x-(z : Ambient 3),affineFaceNormal L⟫_ℝ := by
    rw [hStage]
    apply hClear (z : Ambient 3) (hStage ▸ z.property.1.1) r hr
    · intro j hj
      exact hrW.trans (levelWidth_preGrid t m j hj)
    · intro x hx hxZ
      exact z.property.2 (mem_stageSeamTube B m |>.mpr ⟨x,hxZ,by rw [dist_comm]; exact mem_ball.mp hx⟩)
  choose L hL using hChart
  let V (z : Good) := ball (z : Ambient 3) (R/8)
  have hCover : Good ⊆ ⋃ z, V z := fun z hz =>
    mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (div_pos hR (by norm_num))⟩
  obtain ⟨I,hI,hICover⟩ := (HereditarilyLindelofSpace.isLindelof Good).elim_countable_subcover V
    (fun _ => isOpen_ball) hCover
  have hBad (z : Good) : σ ({x | 48*K/r < f x} ∩ V z) = 0 := by
    have hLocal := local_stage_trace_upper_on_chart B m hf h0 hDensity hR hR₁ (L z) (hL z)
    rw [show 48*K/r = 48/R by dsimp [R]; field_simp]
    rw [← Measure.restrict_apply' (isOpen_ball.measurableSet : MeasurableSet (V z))]
    have hNull := ae_iff.mp hLocal
    simpa only [not_le] using hNull
  have hExcluded : σ ({x | 48*K/r < f x} \ T) = 0 := by
    have hOutside : σ Sᶜ = 0 := by
      change stageSurfaceMeasure B m Sᶜ = 0
      rw [stageSurfaceMeasure,Measure.restrict_apply (measurableSet_stageSurface B m).compl,
        compl_inter_self,measure_empty]
    apply measure_mono_null (t := Sᶜ ∪ ⋃ z ∈ I, {x | 48*K/r < f x} ∩ V z) _
      (measure_union_null hOutside ?_)
    · intro x hx
      by_cases hxS : x ∈ S
      · obtain ⟨z,hzI,hz⟩ := mem_iUnion₂.mp (hICover ⟨hxS,hx.2⟩)
        exact Or.inr (mem_iUnion₂.mpr ⟨z,hzI,hx.1,hz⟩)
      · exact Or.inl hxS
    · let _ := hI.to_subtype
      rw [biUnion_eq_iUnion]
      exact measure_iUnion_null fun z => hBad z
  have hνExcluded : ν ({x | 48*K/r < f x} \ T) = 0 :=
    stageGridExitLaw_absolutelyContinuous B m hExcluded
  have hνGood : ∀ᵐ x ∂ν, x ∉ {x | 48*K/r < f x} \ T := by
    apply ae_iff.mpr
    convert hνExcluded using 2
    ext x
    exact not_not
  apply measure_mono_ae
  filter_upwards [hνGood] with x hx hBad
  by_contra hNo
  exact hx ⟨hBad,hNo⟩

/-- Every genuine finite pre-grid aperture has an integrable physical trace
and integrable entropy density. Seam tube decay and the inverse affine
chart radius give summable level masses for the weighted law. -/
theorem actual_preGridStage_entropy_trace (B : GeneratorBounds t) (m : ℕ) :
    ∃ f : Ambient 3 → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧
      Integrable f (stageSurfaceMeasure B m) ∧
      Integrable (fun x => f x * Real.log (f x)) (stageSurfaceMeasure B m) ∧
      stageGridExitLaw B m = (stageSurfaceMeasure B m).withDensity (fun x => ENNReal.ofReal (f x)) ∧
      0 < ∫ x, f x ∂stageSurfaceMeasure B m := by
  obtain ⟨f,hf,h₀,hInt,hDensity,hM⟩ := actual_preGridStage_integrable_trace B m
  refine ⟨f,hf,h₀,hInt,?_,hDensity,hM⟩
  obtain ⟨K,hK,hTraceTails⟩ := stage_density_tail_le_seam_tube B m hf h₀ hDensity
  obtain ⟨C,L,hC,hL,q,hq₀,hq₁,hTube⟩ := actual_stage_seam_tube_mass B m
  let ν := stageGridExitLaw B m
  let A := 192*K
  let b := L^2
  have hb : 1 < b := one_lt_pow₀ hL (by decide)
  have hA : 1 ≤ A := by dsimp [A]; linarith only [hK]
  let τ (n : ℕ) := {x | A*b^n < f x}
  apply integrable_surface_entropy_of_summable_density_tails _ hf h₀ hA hb
  rw [← hDensity]
  change ∑' n, ν (τ n) < ⊤
  let r (n : ℕ) := ((L^n)^2)⁻¹ / 4
  have hL₀ : 0 < L := zero_lt_one.trans hL
  have hR (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hRt : Tendsto r atTop (𝓝 0) := by
    have hPow : Tendsto (fun n : ℕ => (L⁻¹ ^ 2)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hL) (by decide))
    simpa only [r,← inv_pow,pow_right_comm,zero_div] using hPow.div_const 4
  have hRt' : Tendsto (fun n => 160*r n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hRt.const_mul 160
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (hRt'.eventually_le_const (octadicScale_pos m))
  have hCut (n : ℕ) (hn : N ≤ n) : ν (τ n) ≤ ENNReal.ofReal (C*(4/L^n+(1/10)*(q^n).toReal)) := by
    have hEq : 48*K/(r n) = A*b^n := by
      dsimp [r,A,b]
      rw [pow_right_comm L 2 n]
      field_simp
      ring
    have hTail := hTraceTails (r n) (hR n) (hN n hn)
    rw [hEq] at hTail
    have hTube' := hTube n
    apply hTail.trans
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]
    exact ENNReal.ofReal_le_ofReal hTube'
  have hSum : ∑' n : ℕ, ENNReal.ofReal (C*(4/L^n+(1/10)*(q^n).toReal)) < ⊤ := by
    let s := ENNReal.ofReal L⁻¹
    have hs : s < 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (inv_lt_one_of_one_lt₀ hL)
    have hq (n : ℕ) : q^n ≠ ⊤ := ENNReal.pow_ne_top (ne_of_lt (hq₁.trans_le le_top))
    have he (n : ℕ) : ENNReal.ofReal (C*(4/L^n+(1/10)*(q^n).toReal)) =
        ENNReal.ofReal (4*C)*s^n + ENNReal.ofReal (C/10)*q^n := by
      rw [show C*(4/L^n+(1/10)*(q^n).toReal) = (4*C)*(L⁻¹)^n + (C/10)*(q^n).toReal by
        rw [inv_pow]; ring]
      rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by positivity : 0 ≤ 4*C),
        ENNReal.ofReal_mul (by positivity : 0 ≤ C/10),ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_toReal (hq n)]
    simp_rw [he]
    rw [tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left,
      ENNReal.tsum_geometric,ENNReal.tsum_geometric]
    have h1 : (1-s) ≠ 0 := (tsub_pos_of_lt hs).ne'
    have h2 : (1-q) ≠ 0 := (tsub_pos_of_lt hq₁).ne'
    finiteness [h1,h2]
  let Head (n : ℕ) := if n < N then ν univ else 0
  have hHead : ∑' n, Head n < ⊤ := by
    rw [tsum_eq_sum (s := Finset.range N)]
    · apply ENNReal.sum_lt_top.mpr
      intro n _
      exact (show Head n ≤ ν univ by dsimp [Head]; split <;> simp).trans_lt (measure_lt_top _ _)
    · intro n hn
      simp [Head,show ¬ n < N from fun h => hn (Finset.mem_range.mpr h)]
  have hDom (n : ℕ) : ν (τ n) ≤ Head n + ENNReal.ofReal (C*(4/L^n+(1/10)*(q^n).toReal)) := by
    by_cases hn : n < N
    · exact (measure_mono (subset_univ _)).trans (by simp [Head,hn])
    · exact (hCut n (le_of_not_gt hn)).trans_eq (by simp [Head,hn])
  refine (tsum_le_tsum hDom).trans_lt ?_
  rw [tsum_add]
  exact ENNReal.add_lt_top.mpr ⟨hHead,hSum⟩

end
end ABG4.MixedHighStageTraceTail
