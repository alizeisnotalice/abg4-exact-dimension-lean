module

public import ABG4.MixedHighStageTrace
import Harmonic.BallPoisson
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section

namespace ABG4.MixedHighStageNormalBound

open ABG4.ReflectedKernel Filter Harmonic Harmonic.BallPoisson InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Laplacian RealInnerProductSpace Topology

noncomputable section

private theorem fderiv_translate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Ambient 3 → F} {c x : Ambient 3} (hf : DifferentiableAt ℝ f (x+c)) :
    fderiv ℝ (fun y => f (y+c)) x = fderiv ℝ f (x+c) := by
  have ht := (hasFDerivAt_id (𝕜 := ℝ) x).add_const c
  simpa [Function.comp_def] using (hf.hasFDerivAt.comp x ht).fderiv

private theorem laplacian_translate {f : Ambient 3 → ℝ} {c x : Ambient 3}
    (hf : ContDiffAt ℝ 2 f (x+c)) : (Δ (fun y => f (y+c))) x = (Δ f) (x+c) := by
  have hNear : (fun y => fderiv ℝ (fun z => f (z+c)) y) =ᶠ[𝓝 x] fun y => fderiv ℝ f (y+c) := by
    have ht : Tendsto (fun y : Ambient 3 => y+c) (𝓝 x) (𝓝 (x+c)) :=
      (continuous_id.add continuous_const).continuousAt
    filter_upwards [ht.eventually (hf.eventually (by norm_num))] with y hy
    exact fderiv_translate (hy.differentiableAt (by norm_num))
  have hF : DifferentiableAt ℝ (fderiv ℝ f) (x+c) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply,iteratedFDeriv_two_apply,hNear.fderiv_eq,fderiv_translate hF]

/-- Differentiating the reflected Poisson representation at the center
bounds the normal derivative by six times the hemispherical sup over radius. -/
private theorem local_odd_normal_derivative_le {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    {n : Ambient 3} (hn : ‖n‖ = 1) {u : Ambient 3 → ℝ} (hu : Continuous u)
    (hu0 : ∀ x, 0 ≤ u x) (hZero : ∀ x, plateHeight n x = 0 → u x = 0)
    (hC : ContDiffOn ℝ 3 u (ball 0 R ∩ {x | 0 < plateHeight n x}))
    (hLap : ∀ x ∈ ball 0 R ∩ {x | 0 < plateHeight n x}, (Δ u) x = 0)
    (hMbound : ∀ x ∈ closedBall 0 R, u x ≤ M) :
    ∃ d ≤ 6*M/R, HasDerivAt (fun t : ℝ =>
      oddHalfBallData (plateReflection n) (plateHeight n) u (t • n)) d 0 := by
  let w := reflectedNormalWeight R n u
  let μ := (unitSphereProbability 3).restrict (upperHemisphere n)
  let _ := unitSphereProbability_three
  let _ : CompactSpace (UnitSphere 3) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hwCont : Continuous w := by
    change Continuous (fun z : UnitSphere 3 => 6*⟪R • (z : Ambient 3),n⟫_ℝ/R^2 * u (R • (z : Ambient 3)))
    exact ((continuous_const.mul ((continuous_subtype_val.const_smul R).inner continuous_const)).div_const _).mul
      (hu.comp (continuous_subtype_val.const_smul R))
  have hWi : Integrable w μ :=
    hwCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hDer := hasDerivAt_oddHalfBallData_normal hR hn hu hu0 hZero hC hLap
    (x := 0) (by simp) (mem_ball_self hR)
  refine ⟨∫ z, w z ∂μ,?_,?_⟩
  · have hw (z : UnitSphere 3) : w z ≤ 6*M/R := by
      let y := R • (z : Ambient 3)
      have hy : ‖y‖ = R := by
        rw [show y = R • (z : Ambient 3) from rfl,norm_smul,Real.norm_of_nonneg hR.le,
          mem_sphere_zero_iff_norm.mp z.property,mul_one]
      have hInner : ⟪y,n⟫_ℝ ≤ R := (real_inner_le_norm _ _).trans_eq (by rw [hy,hn,mul_one])
      have hyM := hMbound y (mem_closedBall.mpr (by rw [dist_zero_right,hy]))
      change (6*⟪y,n⟫_ℝ/R^2)*u y ≤ _
      calc
        _ ≤ (6*R/R^2)*u y := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hInner (by norm_num)) (sq_nonneg _)) (hu0 y)
        _ ≤ (6*R/R^2)*M := mul_le_mul_of_nonneg_left hyM (by positivity)
        _ = _ := by field_simp
    calc
      _ ≤ ∫ _ : UnitSphere 3, (6*M/R) ∂μ := integral_mono hWi (integrable_const _) hw
      _ = μ.real univ * (6*M/R) := by rw [integral_const,smul_eq_mul]
      _ ≤ 6*M/R := by
        have hm : μ.real univ ≤ 1 := by
          rw [measureReal_def,← ENNReal.toReal_one]
          apply ENNReal.toReal_mono ENNReal.one_ne_top
          exact (Measure.restrict_le_self _).trans_eq measure_univ
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 6*M/R)
  · simpa only [zero_add,smul_zero,platePoissonNormalKernel_zero,mul_one] using hDer

/-- On a genuine affine boundary chart the smooth continuation's inward
normal derivative is bounded by the actual Brownian potential at chart scale. -/
theorem actual_affine_normal_derivative_le {D : Set (Ambient 3)} (hD : IsOpen D)
    (hUpper : upperHalfSpace 2 ⊆ D) {H : ℝ} (hLower : ∀ x ∈ D, -H ≤ planarHeight x)
    (hCont : Continuous (planarFluxPotential D)) {z : Ambient 3} {R M : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3)
    (hHalf : ∀ x ∈ ball z R, x ∈ D ↔ 0 < ⟪x-z,affineFaceNormal L⟫_ℝ)
    (hBound : ∀ x ∈ closedBall z (R/2), planarFluxPotential D x ≤ M)
    {g : Ambient 3 → ℝ} (hg : DifferentiableAt ℝ g z)
    (hAgree : EqOn g (planarFluxPotential D)
      (closedBall z (R/4) ∩ {x | 0 ≤ ⟪x-z,affineFaceNormal L⟫_ℝ})) :
    fderiv ℝ g z (affineFaceNormal L) ≤ 12*M/R := by
  let n := affineFaceNormal L
  let U := planarFluxPotential D
  let b : ContDiffBump (0 : Ambient 3) := ⟨R/2,3*R/4,by positivity,by linarith⟩
  let u₀ (x : Ambient 3) := U (x+z)
  let u (x : Ambient 3) := b x * u₀ x
  have hn : ‖n‖ = 1 := norm_affineFaceNormal L
  have hMove (x : Ambient 3) (hx : x ∈ ball 0 R) : x+z ∈ ball z R := by
    simpa [mem_ball,dist_eq_norm] using hx
  have hDom (x : Ambient 3) (hx : x ∈ ball 0 R) : x+z ∈ D ↔ 0 < plateHeight n x := by
    simpa only [add_sub_cancel_right,plateHeight_apply] using hHalf (x+z) (hMove x hx)
  have hu : Continuous u := b.continuous.mul (hCont.comp (continuous_id.add continuous_const))
  have huNonneg (x : Ambient 3) : 0 ≤ u x :=
    mul_nonneg b.nonneg (planarFluxPotential_nonneg hD hUpper hLower _)
  have huZero (x : Ambient 3) (hx : plateHeight n x = 0) : u x = 0 := by
    by_cases hxB : x ∈ ball 0 R
    · have hOut : x+z ∉ D := by rw [hDom x hxB,hx]; exact lt_irrefl _
      simp [u,u₀,U,planarFluxPotential_eq_zero_of_notMem hD hOut]
    · have hb : b.rOut ≤ dist x 0 := by
        have hh : R ≤ dist x 0 := le_of_not_gt hxB
        dsimp [b]
        linarith
      rw [show u x = b x * u₀ x from rfl,b.zero_of_le_dist hb,zero_mul]
  have hNear (x : Ambient 3) (hx : x ∈ ball 0 (R/2)) : u =ᶠ[𝓝 x] u₀ := by
    filter_upwards [b.eventuallyEq_one_of_mem_ball hx] with y hy
    change b y = 1 at hy
    exact show b y * u₀ y = u₀ y from by rw [hy,one_mul]
  have hPos {x : Ambient 3} (hx : x ∈ ball 0 (R/2) ∩ {x | 0 < plateHeight n x}) : x+z ∈ D :=
    (hDom x (ball_subset_ball (by linarith) hx.1)).mpr hx.2
  have hC : ContDiffOn ℝ 3 u (ball 0 (R/2) ∩ {x | 0 < plateHeight n x}) := by
    intro x hx
    have h := ((contDiffOn_planarFluxPotential hD hUpper hLower).of_le
      (by simp : (3:WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))
      (x+z) (hPos hx)
    have hComp := (h.contDiffAt (hD.mem_nhds (hPos hx))).comp x
      (show ContDiffAt ℝ 3 (fun y : Ambient 3 => y+z) x by fun_prop)
    exact (hComp.congr_of_eventuallyEq (hNear x hx.1)).contDiffWithinAt
  have hLap : ∀ x ∈ ball 0 (R/2) ∩ {x | 0 < plateHeight n x}, (Δ u) x = 0 := by
    intro x hx
    have hHarm := harmonicOnNhd_planarFluxPotential hD hUpper hLower (x+z) (hPos hx)
    calc
      (Δ u) x = (Δ u₀) x := (laplacian_congr_nhds (hNear x hx.1)).self_of_nhds
      _ = (Δ U) (x+z) := laplacian_translate hHarm.1
      _ = (0:ℝ) := hHarm.2.self_of_nhds
  have huM (x : Ambient 3) (hx : x ∈ closedBall 0 (R/2)) : u x ≤ M := by
    have hy : x+z ∈ closedBall z (R/2) := by simpa [mem_closedBall,dist_eq_norm] using hx
    have hy0 := planarFluxPotential_nonneg hD hUpper hLower (x+z)
    exact (mul_le_of_le_one_left hy0 b.le_one).trans (hBound _ hy)
  obtain ⟨d,hd,hDer⟩ := local_odd_normal_derivative_le
    (show 0<R/2 by positivity) hM hn hu huNonneg huZero hC hLap huM
  have hRight : HasDerivWithinAt (fun t : ℝ => U (z+t • n)) d (Ici 0) 0 := by
    have hNear0 : ∀ᶠ t : ℝ in 𝓝 0, t • n ∈ ball 0 (R/2) :=
      (continuous_id.smul continuous_const).continuousAt.tendsto
        (by simpa using ball_mem_nhds (0 : Ambient 3) (show 0<R/2 by positivity))
    apply hDer.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ self_mem_Ici
    filter_upwards [hNear0.filter_mono nhdsWithin_le_nhds,
      (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[Ici 0] 0, 0 ≤ t)] with t ht ht0
    have hp : 0 ≤ plateHeight n (t • n) := by
      rw [plateHeight_apply,real_inner_smul_left,real_inner_self_eq_norm_sq,hn,one_pow,mul_one]
      exact ht0
    have hb : b (t • n) = 1 := b.one_of_mem_closedBall (ball_subset_closedBall ht)
    rw [oddHalfBallData,ite_eq_left hp,show u (t•n) = b (t•n) * U (t•n+z) from rfl,hb,one_mul,add_comm]
  have hGRight := hasDerivWithinAt_affineFace_inward_of_eqOn z L (V := ball z (R/4)) isOpen_ball
    (mem_ball_self (show 0<R/4 by positivity)) (by rw [sub_self,inner_zero_left]) hg
    (fun x hx => hAgree ⟨ball_subset_closedBall hx.1,hx.2⟩)
  have hEq := (hGRight.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hRight.derivWithin (uniqueDiffWithinAt_Ici 0))
  rw [hEq]
  exact hd.trans_eq (by ring)

end
end ABG4.MixedHighStageNormalBound
