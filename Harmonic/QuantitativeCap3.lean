module

public import Harmonic.BallPoisson
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
namespace Harmonic
open Set Metric MeasureTheory BallPoisson
open scoped ENNReal Pointwise

/-- A closed cap of the ordinary normalized sphere measure. -/
def lowerCap3 : Set (UnitSphere 3) :=
  {x | (x.val.ofLp 2) ≤ -(7/10:ℝ)}

theorem measurableSet_lowerCap3 : MeasurableSet lowerCap3 := by
  exact isClosed_le ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp
    continuous_subtype_val) continuous_const |>.measurableSet

private noncomputable def capBox3 : Set (Ambient 3) :=
  (WithLp.ofLp (p := 2)) ⁻¹' univ.pi (fun i : Fin 3 =>
    if i = 2 then Icc (-(13/16:ℝ)) (-(15/32:ℝ)) else Icc (-(5/16:ℝ)) (5/16:ℝ))

private theorem volume_capBox3 : volume capBox3 = ENNReal.ofReal (275/2048) := by
  rw [capBox3, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi (fun i => by split_ifs <;> exact measurableSet_Icc)).nullMeasurableSet,
    volume_pi_pi, Fin.prod_univ_three]
  norm_num [Real.volume_Icc, ← ENNReal.ofReal_mul]

private theorem capBox3_subset_radial :
    capBox3 ⊆ Ioo (0:ℝ) 1 • ((↑) '' lowerCap3 : Set (Ambient 3)) := by
  rintro y hy
  rw [capBox3, mem_preimage, mem_univ_pi] at hy
  have h0 := abs_le.mpr (show y.ofLp 0 ∈ Icc (-(5/16:ℝ)) (5/16:ℝ) from hy 0)
  have h1 := abs_le.mpr (show y.ofLp 1 ∈ Icc (-(5/16:ℝ)) (5/16:ℝ) from hy 1)
  have h2 : y.ofLp 2 ∈ Icc (-(13/16:ℝ)) (-(15/32:ℝ)) := hy 2
  have hNeg : y.ofLp 2 < 0 := h2.2.trans_lt (by norm_num)
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr (fun h => by simp [h] at hNeg)
  have hRad : ‖y‖^2 = y.ofLp 0^2+y.ofLp 1^2+y.ofLp 2^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hS0 := pow_le_pow_left₀ (abs_nonneg _) h0 2
  have hS1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hAbs : |y.ofLp 2| ≤ 13/16 := by
    rw [abs_of_neg hNeg]
    linarith only [h2.1]
  have hS2 := pow_le_pow_left₀ (abs_nonneg _) hAbs 2
  have hZ := pow_le_pow_left₀ (show (0:ℝ) ≤ 15/32 by norm_num)
    (show 15/32 ≤ -(y.ofLp 2) by linarith only [h2.2]) 2
  simp only [sq_abs, neg_sq] at hS0 hS1 hS2 hZ
  have hN : ‖y‖ < 1 := by nlinarith only [hRad,hS0,hS1,hS2,hn.le]
  let u : Ambient 3 := ‖y‖⁻¹ • y
  have hUnorm : ‖u‖ = 1 := by
    rw [show u = ‖y‖⁻¹ • y from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  let v : UnitSphere 3 := ⟨u, mem_sphere_zero_iff_norm.mpr hUnorm⟩
  have hV : v ∈ lowerCap3 := by
    change ‖y‖⁻¹ * y.ofLp 2 ≤ -(7/10:ℝ)
    rw [← div_eq_inv_mul, div_le_iff₀ hn]
    have hh : (7/10:ℝ)*‖y‖ ≤ -(y.ofLp 2) := by
      apply (sq_le_sq₀ (by positivity) (by linarith only [hNeg])).mp
      rw [mul_pow, neg_sq]
      nlinarith only [hRad,hS0,hS1,hZ]
    linarith only [hh]
  refine ⟨‖y‖, ⟨hn,hN⟩, u, ⟨v,hV,rfl⟩, ?_⟩
  change ‖y‖ • (‖y‖⁻¹ • y) = y
  rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]

/-- A rational lower bound obtained from an explicit interior box in the
radial sector of the cap. This estimate uses only (pi<4). -/
theorem lowerCap3_mass : ENNReal.ofReal (1/40) ≤ unitSphereProbability 3 lowerCap3 := by
  let μ := (volume : Measure (Ambient 3))
  let S := Ioo (0:ℝ) 1 • ((↑) '' lowerCap3 : Set (Ambient 3))
  have hVol : μ capBox3 ≤ μ S := measure_mono capBox3_subset_radial
  rw [volume_capBox3] at hVol
  have hBall : μ (ball 0 1) = ENNReal.ofReal (4*Real.pi/3) := by
    rw [EuclideanSpace.volume_ball_fin_three]
    norm_num
    congr 1
    ring
  have hUpper : μ (ball 0 1) ≤ ENNReal.ofReal (16/3) := by
    rw [hBall]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.pi_lt_four])
  have hCoeff : ENNReal.ofReal (1/40) * μ.toSphere univ ≤
      (3:ℝ≥0∞) * ENNReal.ofReal (275/2048) := by
    rw [Measure.toSphere_apply_univ, show Module.finrank ℝ (Ambient 3) = 3 by simp]
    calc
      _ ≤ ENNReal.ofReal (1/40) * ((3:ℝ≥0∞) * ENNReal.ofReal (16/3)) := by
        exact mul_le_mul_right (mul_le_mul_right hUpper _) _
      _ ≤ _ := by
        rw [show (3:ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3),
          ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/40),
          ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hNe : μ.toSphere univ ≠ 0 := by
    rw [Measure.toSphere_apply_univ, show Module.finrank ℝ (Ambient 3) = 3 by simp, hBall]
    exact mul_ne_zero (by norm_num) (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
  have hFin : μ.toSphere univ ≠ ⊤ := measure_ne_top _ _
  rw [unitSphereProbability, smul_apply, smul_eq_mul, mul_comm, ← div_eq_mul_inv]
  apply (ENNReal.le_div_iff_mul_le (Or.inl hNe) (Or.inl hFin)).2
  calc
    _ ≤ (3:ℝ≥0∞) * ENNReal.ofReal (275/2048) := hCoeff
    _ ≤ (3:ℝ≥0∞) * μ S := mul_le_mul_right hVol _
    _ = _ := by rw [μ.toSphere_apply' measurableSet_lowerCap3]; simp [S]

/-- At relative distance at most (1/8), the normalized exit density is
uniformly at least (56/81), including at points of the exterior cap. -/
theorem ballPoissonKernel_eighth_lower {R : ℝ} (hR : 0 < R)
    {p ξ : Ambient 3} (hp : ‖p‖ ≤ R/8) (hξ : ‖ξ‖ = R) :
    56/81 ≤ ballPoissonKernel R p ξ := by
  have hp' : ‖p‖ < R := hp.trans_lt (by linarith)
  have hl : 0 < ‖p-ξ‖ := by
    apply norm_pos_iff.mpr
    intro hz
    exact hp'.ne (congrArg norm (sub_eq_zero.mp hz) |>.trans hξ)
  have hu : ‖p-ξ‖ ≤ (9/8)*R := by
    have h := norm_sub_le p ξ
    rw [hξ] at h
    linarith only [h,hp]
  have hFrac : (8/9:ℝ) ≤ R/‖p-ξ‖ := (le_div_iff₀ hl).mpr (by linarith only [hu])
  have hP : ‖p‖^2 / R^2 ≤ 1/64 := by
    apply (div_le_iff₀ (sq_pos_of_pos hR)).2
    exact (pow_le_pow_left₀ (norm_nonneg p) hp 2).trans_eq (by ring)
  unfold ballPoissonKernel
  calc
    _ = (63/64:ℝ)*(8/9)^3 := by norm_num
    _ ≤ _ := mul_le_mul (by linarith only [hP])
      (pow_le_pow_left₀ (by norm_num) hFrac _) (by norm_num) (by linarith only [hP])

/-- The corresponding exterior test cap of a sphere of radius (R). -/
noncomputable def lowerCapRadius3 (R : ℝ) : Set (Ambient 3) :=
  sphere 0 R ∩ {x | x.ofLp 2 ≤ -(7/10:ℝ)*R}

theorem measurableSet_lowerCapRadius3 (R : ℝ) : MeasurableSet (lowerCapRadius3 R) :=
  isClosed_sphere.measurableSet.inter
    (isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2) continuous_const).measurableSet

theorem harmonicMeasure_lowerCapRadius3_of_mass {R : ℝ} (hR : 0 < R) {p : Ambient 3}
    (hp : ‖p‖ ≤ R/8) {m : ℝ≥0∞} (hMass : m ≤ unitSphereProbability 3 lowerCap3) :
    ENNReal.ofReal (56/81)*m ≤ harmonicMeasure (ball 0 R) p (lowerCapRadius3 R) := by
  have hp' : p ∈ ball 0 R := by
    rw [mem_ball, dist_zero_right]
    exact hp.trans_lt (by linarith)
  let toSphere (x : UnitSphere 3) := R • (x : Ambient 3)
  have hTo : Measurable toSphere := (continuous_subtype_val.const_smul R).measurable
  have hNorm (x : UnitSphere 3) : ‖toSphere x‖ = R := by
    rw [show toSphere x = R • (x : Ambient 3) from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos hR, mem_sphere_zero_iff_norm.mp x.property, mul_one]
  have hSet : toSphere ⁻¹' lowerCapRadius3 R = lowerCap3 := by
    ext x
    change (toSphere x ∈ sphere 0 R ∧ (toSphere x).ofLp 2 ≤ -(7/10:ℝ)*R) ↔ _
    simp only [mem_sphere_zero_iff_norm, hNorm, true_and]
    change R*(x.val.ofLp 2) ≤ -(7/10:ℝ)*R ↔ x.val.ofLp 2 ≤ -(7/10:ℝ)
    rw [mul_comm R, mul_le_mul_iff_left₀ hR]
  have hDen : ∀ x : UnitSphere 3, ENNReal.ofReal (56/81) ≤
      ENNReal.ofReal (ballPoissonKernel R p (toSphere x)) :=
    fun x => ENNReal.ofReal_le_ofReal (ballPoissonKernel_eighth_lower hR hp (hNorm x))
  rw [harmonicMeasure_ball_eq_map_withDensity_ballPoissonKernel hR hp',
    Measure.map_apply hTo (measurableSet_lowerCapRadius3 R), hSet,
    withDensity_apply _ measurableSet_lowerCap3]
  calc
    _ ≤ ENNReal.ofReal (56/81)*unitSphereProbability 3 lowerCap3 := mul_le_mul_right hMass _
    _ = ∫⁻ x in lowerCap3, ENNReal.ofReal (56/81) ∂unitSphereProbability 3 := by
      rw [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ _ := lintegral_mono hDen

theorem harmonicMeasure_lowerCapRadius3 {R : ℝ} (hR : 0 < R) {p : Ambient 3}
    (hp : ‖p‖ ≤ R/8) :
    ENNReal.ofReal (7/405) ≤ harmonicMeasure (ball 0 R) p (lowerCapRadius3 R) := by
  have h := harmonicMeasure_lowerCapRadius3_of_mass hR hp lowerCap3_mass
  rwa [← ENNReal.ofReal_mul (by norm_num), show (56/81:ℝ)*(1/40) = 7/405 by norm_num] at h

end Harmonic
