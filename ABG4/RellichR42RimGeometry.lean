module

public import ABG4.RellichR42GraphArea
public import ABG4.PhysicalEdgeStrip

@[expose] public section

namespace ABG4.Periodic

open Finset Harmonic MeasureTheory Metric PhysicalEdgeStrip PhysicalStage Set
open scoped ENNReal

noncomputable section

/-- The closed support square of the rounded R42 profile. -/
def r42ProjectedSupport : Set (Ambient 2) :=
  {x | x 0 ∈ Icc (-(Certificate.c : ℝ)) (Certificate.c : ℝ) ∧
       x 1 ∈ Icc (-(Certificate.c : ℝ)) (Certificate.c : ℝ)}

/-- The projected band between the rounded support and the certified core. -/
def r42ProjectedRim : Set (Ambient 2) := r42ProjectedSupport \ projectedCore

private def r42Pair (x : Ambient 2) : ℝ × ℝ := (x 0, x 1)

private theorem measurePreserving_r42Pair : MeasurePreserving r42Pair volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private theorem r42_square_volume {r : ℝ} (hr : 0 ≤ r) :
    volume (r42Pair ⁻¹' (Icc (-r) r ×ˢ Icc (-r) r)) = ENNReal.ofReal (4*r^2) := by
  rw [measurePreserving_r42Pair.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    Measure.prod_prod, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

theorem measurableSet_r42ProjectedRim : MeasurableSet r42ProjectedRim :=
  (measurePreserving_r42Pair.measurable (measurableSet_Icc.prod measurableSet_Icc)).diff
    measurableSet_projectedCore

theorem volume_r42ProjectedRim :
    volume r42ProjectedRim =
      ENNReal.ofReal (4*((Certificate.c : ℝ)^2-(Certificate.d : ℝ)^2)) := by
  have hDC : (Certificate.d : ℝ) ≤ Certificate.c := by
    norm_num [Certificate.c, Certificate.d, Certificate.a, Certificate.w]
  have hSub : projectedCore ⊆ r42ProjectedSupport :=
    fun _ hx ↦ ⟨Icc_subset_Icc (neg_le_neg hDC) hDC hx.1,
      Icc_subset_Icc (neg_le_neg hDC) hDC hx.2⟩
  have hC : volume r42ProjectedSupport = ENNReal.ofReal (4*(Certificate.c : ℝ)^2) :=
    r42_square_volume (by norm_num [Certificate.c, Certificate.a, Certificate.w])
  have hD : volume projectedCore = ENNReal.ofReal (4*(Certificate.d : ℝ)^2) :=
    r42_square_volume (by norm_num [Certificate.d, Certificate.a, Certificate.w])
  unfold r42ProjectedRim
  rw [measure_sdiff hSub measurableSet_projectedCore.nullMeasurableSet
    (hD.trans_ne ENNReal.ofReal_ne_top), hC, hD]
  rw [show 4*((Certificate.c : ℝ)^2-(Certificate.d : ℝ)^2) =
    4*(Certificate.c : ℝ)^2-4*(Certificate.d : ℝ)^2 by ring,
    ENNReal.ofReal_sub _ (by positivity)]

theorem volume_r42ProjectedRim_le :
    volume r42ProjectedRim ≤ ENNReal.ofReal ((Certificate.rim : ℝ)/4) := by
  rw [volume_r42ProjectedRim]
  apply ENNReal.ofReal_le_ofReal
  norm_num [Certificate.rim, Certificate.c, Certificate.d, Certificate.a, Certificate.w]

/-- The normalized graph of a site profile in orthonormal coordinates. -/
def r42ProfileGraph (P : CapProfile) (x : Ambient 2) : Space :=
  r42TracePoint x (P.height x)

private theorem r42ProfileGraph_dist_sq (P : CapProfile) (x y : Ambient 2) :
    dist (r42ProfileGraph P x) (r42ProfileGraph P y)^2 =
      dist x y^2 + |P.height x-P.height y|^2 := by
  rw [dist_eq_norm, dist_eq_norm]
  have hd : r42ProfileGraph P x - r42ProfileGraph P y =
      r42TracePoint (x-y) (P.height x-P.height y) := by
    simp only [r42ProfileGraph, r42TracePoint, map_sub, sub_smul]
    abel
  rw [hd, r42TracePoint_norm_sq, sq_abs]

theorem r42ProfileGraph_lipschitz (P : CapProfile) (h : LipschitzWith 1 P.height) :
    LipschitzWith 2 (r42ProfileGraph P) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hxy : |P.height x-P.height y| ≤ dist x y := by
    simpa [Real.dist_eq] using h.dist_le_mul x y
  change dist _ _ ≤ (2:ℝ)*dist x y
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  rw [r42ProfileGraph_dist_sq]
  have hs := pow_le_pow_left₀ (abs_nonneg _) hxy 2
  nlinarith only [hs, sq_nonneg (dist x y)]

theorem r42_profile_rim_surface_area_le (P : CapProfile) (h : LipschitzWith 1 P.height)
    {R : Set Space} (hR : R ⊆ r42ProfileGraph P '' r42ProjectedRim) :
    μHE[2] R ≤ ENNReal.ofReal (Certificate.rim : ℝ) := by
  apply (measure_mono hR).trans
  have hArea : μHE[2] (r42ProfileGraph P '' r42ProjectedRim) ≤ (2:ℝ≥0∞)^2 * μHE[2] r42ProjectedRim := by
    simp only [Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul]
    rw [mul_left_comm]
    gcongr
    simpa only [Nat.cast_ofNat, ENNReal.rpow_ofNat, ENNReal.coe_ofNat] using
      (r42ProfileGraph_lipschitz P h).hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 2) r42ProjectedRim
  have hProj : (μHE[2] : Measure (Ambient 2)) = volume := by
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  rw [hProj] at hArea
  refine hArea.trans ((mul_le_mul_right volume_r42ProjectedRim_le _).trans_eq ?_)
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num : 0 ≤ (2:ℝ)),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end

end ABG4.Periodic
