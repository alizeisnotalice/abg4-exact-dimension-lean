module

public import ABG4.RellichR42OrientedSite
public import ABG4.RellichR42CenteredForcing

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalStage ABG4.PhysicalPotentialCorrection ABG4.ReflectedKernel
open ABG4.Rellich ABG4.RoundedGenerator ABG4.TaperedGenerator
open ContinuousLinearMap Filter Function Harmonic InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Gradient Laplacian RealInnerProductSpace Topology

noncomputable section

/-- The odd continuation of a normalized flat old profile, in local coordinates. -/
def r42FlatOdd (u : Space → ℝ) : Space → ℝ :=
  oddHalfBallData (plateReflection r42Normal) (plateHeight r42Normal) u

/-- The local comparator formed from the normalized old profile. -/
def r42FlatComparison (u : Space → ℝ) (y : Space) : ℝ :=
  r42FlatOdd u y + r42TaperedAlpha (r42FlatOdd u) (r42Horizontal y) * r42B y

/-- The residual of the physically normalized potential in the actual marked chart. -/
def r42ChartResidual (Q : OctadicPlacement) (D E : Set Space) (lam : ℝ) : Space → ℝ :=
  let scale := octadicScale Q.exponent * lam
  r42ChartPotential Q E scale - r42FlatComparison (r42ChartOldProfile Q D scale)

private theorem flatNormal_norm : ‖r42Normal‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 2

private theorem flatPlate_height (x : Ambient 2) : plateHeight r42Normal (r42Plate x) = 0 := by
  rw [r42_normal_height]
  rfl

theorem R42FlatOldSiteData.trace_regular {u : Space → ℝ} (data : R42FlatOldSiteData u) :
    let U := r42FlatOdd u
    (∀ x, U (r42Plate x) = 0) ∧
    ∀ y, ‖y‖ ≤ 47/100 → ContDiffAt ℝ 3 U y ∧
      ‖iteratedFDeriv ℝ 2 U y‖ ≤ (2 : ℝ)^24 ∧ ‖iteratedFDeriv ℝ 3 U y‖ ≤ (2 : ℝ)^28 := by
  obtain ⟨hc,h0,hz,hs,hl,hNorm⟩ := data
  have hS := (R42FlatOldSiteData.odd_harmonic ⟨hc,h0,hz,hs,hl,hNorm⟩).2
  refine ⟨fun x ↦ ?_, fun y hy ↦ ?_⟩
  · rw [r42FlatOdd, oddHalfBallData, flatPlate_height, ite_eq_left le_rfl]
    exact hz _ (flatPlate_height x)
  · have hy' : y ∈ ball 0 (74/100 : ℝ) := by
      rw [mem_ball, dist_zero_right]
      exact hy.trans_lt (by norm_num)
    refine ⟨((hS y hy').contDiffAt (isOpen_ball.mem_nhds hy')).of_le (by simp), ?_, ?_⟩
    · exact (norm_iteratedFDeriv_oddHalfBallData_le_at_47_100 flatNormal_norm hc h0 hz hs hl
        hNorm hy (by norm_num : 2 ≤ 3)).trans (by norm_num)
    · exact (norm_iteratedFDeriv_oddHalfBallData_le_at_47_100 flatNormal_norm hc h0 hz hs hl
        hNorm hy (by norm_num : 3 ≤ 3)).trans (by norm_num)

theorem R42FlatOldSiteData.alpha_abs_le {u : Space → ℝ} (data : R42FlatOldSiteData u)
    {x : Ambient 2} (hx : ‖r42Plate x‖ ≤ 47/100) :
    |r42Alpha (r42FlatOdd u) x| ≤ 128 := by
  let U := r42FlatOdd u
  obtain ⟨hc,h0,hz,hs,hl,hNorm⟩ := data
  have hUpperBound := (oddHalfBallData_normal_bounds_at_47_100_and_355_1000
    flatNormal_norm hc h0 hz hs hl hNorm).1 (r42Plate x) hx (flatPlate_height x)
  have hS := (R42FlatOldSiteData.odd_harmonic ⟨hc,h0,hz,hs,hl,hNorm⟩).2
  have hp : r42Plate x ∈ ball 0 (74/100 : ℝ) := by
    rw [mem_ball, dist_zero_right]
    exact hx.trans_lt (by norm_num)
  have hU : DifferentiableAt ℝ U (r42TracePoint x 0) := by
    rw [r42TracePoint_zero]
    exact ((hS _ hp).contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp)
  have hPath : HasDerivAt (r42TracePoint x) r42Normal 0 := by
    unfold r42TracePoint
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0:ℝ)).smul_const r42Normal).const_add (r42Plate x)
  have hDeriv : HasDerivAt (U ∘ r42TracePoint x) (r42Alpha U x) 0 := by
    simpa only [r42TracePoint_zero, r42Alpha] using
      hU.hasFDerivAt.comp_hasDerivAt 0 hPath
  have hz₀ : U (r42TracePoint x 0) = 0 := by
    dsimp only [U]
    rw [r42TracePoint_zero, r42FlatOdd, oddHalfBallData, flatPlate_height, ite_eq_left le_rfl]
    exact hz _ (flatPlate_height x)
  have hNonneg : 0 ≤ r42Alpha U x := by
    apply ge_of_tendsto hDeriv.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    have hPlate : (0 : ℝ) ≤ plateHeight r42Normal (r42TracePoint x s) := by
      rw [r42TracePoint, map_add, map_smul, flatPlate_height, zero_add, plateHeight_apply,
        real_inner_self_eq_norm_sq, flatNormal_norm]
      simpa using hs'.le
    have hPos : 0 ≤ U (r42TracePoint x s) := by
      dsimp only [U]
      rw [r42FlatOdd, oddHalfBallData, ite_eq_left hPlate]
      exact h0 _
    simpa only [Function.comp_apply, zero_add, hz₀, sub_zero, smul_eq_mul] using
      mul_nonneg (inv_nonneg.mpr hs'.le) hPos
  rw [abs_of_nonneg hNonneg, ← hDeriv.deriv]
  exact hUpperBound

theorem R42FlatOldSiteData.comparison_extension {u : Space → ℝ} (data : R42FlatOldSiteData u) :
    ∃ G : Space → ℝ, ContDiff ℝ 2 G ∧
      ∀ y, ‖y‖ ≤ 47/100 → G =ᶠ[𝓝 y] r42FlatComparison u := by
  let K := closedBall (0:Space) (47/100)
  let U := r42FlatOdd u
  let f := r42FlatComparison u
  obtain ⟨hU, hU'⟩ := data.odd_harmonic
  have hLoc (y : Space) (hy : y ∈ K) : ContDiffAt ℝ 2 f y := by
    let p := r42Plate (r42Horizontal y)
    have hyN : ‖y‖ ≤ 47/100 := by simpa [K, mem_closedBall, dist_zero_right] using hy
    have hyB : y ∈ ball 0 (74/100 : ℝ) := by
      rw [mem_ball, dist_zero_right]
      exact hyN.trans_lt (by norm_num)
    have hp : p ∈ ball 0 (74/100 : ℝ) := by
      rw [mem_ball, dist_zero_right]
      dsimp only [p]
      rw [r42Plate_norm_for_lift]
      exact (r42Horizontal_norm_le y).trans_lt (hyN.trans_lt (by norm_num))
    have hOld : ContDiffAt ℝ 3 U p :=
      ((hU' _ hp).contDiffAt (isOpen_ball.mem_nhds hp)).of_le (by simp)
    have hA : ContDiffAt ℝ 2 (r42Alpha U ∘ r42Horizontal) y :=
      (((hOld.fderiv_right (m := 2) (by norm_num)).comp y
        (r42Plate.comp r42Horizontal).contDiff.contDiffAt).clm_apply contDiffAt_const)
    have hχ : ContDiffAt ℝ 2 (cutoff ∘ r42Horizontal) y :=
      (cutoff_contDiff.comp r42Horizontal.contDiff).contDiffAt
    exact (hU y hyB).1.add ((hA.mul hχ).mul r42B_contDiff.contDiffAt)
  obtain ⟨O, hO, hKO, G, hG, hEq⟩ :=
    ABG4.Rellich.exists_contDiff_two_extension_of_localAt (A := univ) (v := f)
      (isCompact_closedBall _ _) (fun y hy ↦ ⟨f,hLoc y hy,EventuallyEq.rfl⟩)
  refine ⟨G, hG, ?_⟩
  intro y hy
  have hyK : y ∈ K := by simpa [K, mem_closedBall, dist_zero_right] using hy
  have hNear : ∀ᶠ q in 𝓝 y, q ∈ O := hO.mem_nhds (hKO hyK)
  exact hNear.mono fun q hq ↦ hEq ⟨mem_univ _, hq⟩

private theorem flat_reflect_height (y : Space) :
    plateHeight r42Normal (plateReflection r42Normal y) = -plateHeight r42Normal y := by
  rw [plateReflection_apply flatNormal_norm, map_sub, map_smul, smul_eq_mul,
    plateHeight_apply r42Normal r42Normal, real_inner_self_eq_norm_sq, flatNormal_norm]
  rw [← plateHeight_apply]
  ring

theorem r42_chartPhysical_correction
    (Q : OctadicPlacement) {D E : Set Space} (hD : IsOpen D) (hE : IsOpen E) (hDE : D ⊆ E)
    (hUpper : upperHalfSpace 2 ⊆ D) {H : ℝ} (hLower : ∀ x ∈ E, -H ≤ planarHeight x)
    (hContD : Continuous (planarFluxPotential D)) (hContE : Continuous (planarFluxPotential E))
    (hGraft : Bornology.IsBounded (E \ D))
    {lam : ℝ} (hlam : 0 < lam)
    (hTraceGeometry : ∀ p ∈ frontier (r42ChartDomain Q D) ∩ r42ChartDomain Q E,
      ‖p‖ ≤ (355/1000:ℝ) ∧ p 2 = 0)
    (hFlat : r42ChartDomain Q D ∩ closedBall 0 (74/100) =
      upperHalfSpace 2 ∩ closedBall 0 (74/100))
    (hDepth : ∀ x ∈ r42ChartDomain Q E, ‖x‖ ≤ 39/100 → -(2 * epsilon) < x 2)
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D
      (Q.center + s • r42ChartNormal Q)) lam (Ici 0) 0) :
    let scale := octadicScale Q.exponent * lam
    0 ≤ traceBound D E scale ∧ traceBound D E scale < (2:ℝ)^13 * epsilon ∧
      (∀ p ∈ D,
        0 ≤ normalizedPotential E scale p - normalizedPotential D scale p ∧
        normalizedPotential E scale p - normalizedPotential D scale p ≤ traceBound D E scale) ∧
      (∀ p ∈ E \ D, 0 ≤ normalizedPotential E scale p ∧
        normalizedPotential E scale p ≤ traceBound D E scale) := by
  let t := octadicScale Q.exponent
  have ht : 0 < t := octadicScale_pos _
  have hεsmall : epsilon < 1/(2 : ℝ)^12 := by norm_num [epsilon, Certificate.eps]
  have hWorldFlat := r42_chart_world_flat Q hFlat
  have hWorldTrace : ∀ p ∈ frontier D ∩ E,
      ‖p - Q.center‖ ≤ (355/1000:ℝ)*t ∧ plateHeight (r42ChartNormal Q) (p-Q.center) = 0 := by
    intro p hp
    let x := Q.chart.symm p
    have hxp : Q.chart x = p := Q.chart.apply_symm_apply p
    have hx : x ∈ frontier (r42ChartDomain Q D) ∩ r42ChartDomain Q E := by
      rw [r42_chartDomain_frontier]
      change Q.chart x ∈ frontier D ∧ Q.chart x ∈ E
      rwa [hxp]
    obtain ⟨hR,hPlane⟩ := hTraceGeometry x hx
    rw [← hxp, r42_chart_dist_center, r42_chart_plateHeight, hPlane, mul_zero]
    exact ⟨(mul_le_mul_of_nonneg_left hR ht.le).trans_eq (mul_comm _ _), rfl⟩
  have hWorldDepth : ∀ x ∈ E, ‖x - Q.center‖ ≤ (39/100:ℝ)*t →
      -(2*epsilon*t) < plateHeight (r42ChartNormal Q) (x-Q.center) := by
    intro x hx hN
    let v := Q.chart.symm x
    have hvx : Q.chart v = x := Q.chart.apply_symm_apply x
    have hv : v ∈ r42ChartDomain Q E := by
      change Q.chart v ∈ E
      rwa [hvx]
    rw [← hvx, r42_chart_dist_center, mul_comm (39/100:ℝ)] at hN
    rw [← hvx, r42_chart_plateHeight]
    have hD := mul_lt_mul_of_pos_left (hDepth v hv (le_of_mul_le_mul_left hN ht)) ht
    linarith only [hD, show t * -(2*epsilon) = -(2*epsilon*t) by ring]
  exact traceBound_lt_two_pow_thirteen_eps_of_physical_site
    hD hE hDE hUpper hLower hContD hContE hGraft Q.center (r42ChartNormal Q)
    (r42_chartNormal_norm Q) ht hlam epsilon_pos hεsmall hWorldTrace hWorldFlat hWorldDepth hRight

theorem r42_chartResidual_value_bound
    (Q : OctadicPlacement) {D E : Set Space} (hD : IsOpen D) (hE : IsOpen E) (hDE : D ⊆ E)
    (hUpper : upperHalfSpace 2 ⊆ D) {H : ℝ} (hLower : ∀ x ∈ E, -H ≤ planarHeight x)
    (hContD : Continuous (planarFluxPotential D)) (hContE : Continuous (planarFluxPotential E))
    (hGraft : Bornology.IsBounded (E \ D))
    {lam : ℝ} (hlam : 0 < lam)
    (hTraceGeometry : ∀ p ∈ frontier (r42ChartDomain Q D) ∩ r42ChartDomain Q E,
      ‖p‖ ≤ (355/1000:ℝ) ∧ p 2 = 0)
    (hFlat : r42ChartDomain Q D ∩ closedBall 0 (74/100) =
      upperHalfSpace 2 ∩ closedBall 0 (74/100))
    (hDepth : ∀ x ∈ r42ChartDomain Q E, ‖x‖ ≤ 39/100 → -(2 * epsilon) < x 2)
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D
      (Q.center + s • r42ChartNormal Q)) lam (Ici 0) 0)
    {y : Space} (hy : ‖y‖ ≤ 47/100) (hyE : y ∈ r42ChartDomain Q E)
    (hyDepth : -2 * epsilon ≤ y 2) :
    |r42ChartResidual Q D E lam y| ≤ (2:ℝ)^15 * epsilon := by
  let t := octadicScale Q.exponent
  have ht : 0 < t := octadicScale_pos _
  have hOldLower : ∀ x ∈ D, -H ≤ planarHeight x := fun x hx ↦ hLower x (hDE hx)
  have hWorldFlat := r42_chart_world_flat Q hFlat
  obtain ⟨_, hM, hOld, hNew⟩ := r42_chartPhysical_correction Q hD hE hDE hUpper hLower
    hContD hContE hGraft hlam hTraceGeometry hFlat hDepth hRight
  let V := r42ChartPotential Q E (t * lam) y
  let Uo := r42ChartOddOld Q D lam
  let u := r42ChartOldProfile Q D (t * lam)
  have hData := r42_chartOldProfile_data Q hD hUpper hOldLower hContD hFlat hlam hRight
  obtain ⟨huc, hu₀, huz, huc3, hΔu, hNorm⟩ := hData
  have hyD : Q.chart y ∈ D ↔ 0 < y 2 := by
    have hDist : ‖Q.chart y - Q.center‖ ≤ (74/100:ℝ)*t := by
      rw [r42_chart_dist_center, mul_comm (74/100:ℝ)]
      exact mul_le_mul_of_nonneg_left (hy.trans (by norm_num)) ht.le
    rw [hWorldFlat _ hDist, r42_chart_plateHeight, mul_pos_iff_of_pos_left ht]
  have hCorrection : |V - Uo y| ≤ (2^13 + 512) * epsilon := by
    by_cases hySign : 0 < y 2
    · obtain ⟨h₀, h₁⟩ := hOld _ (hyD.2 hySign)
      have heq : Uo y = r42ChartPotential Q D (t * lam) y := by
        unfold Uo r42ChartOddOld oddHalfBallData
        rw [ite_eq_left (by rw [r42_normal_height]; exact hySign.le),
          r42_chartOldProfile_matches Q D _ (hy.trans (by norm_num))]
      rw [heq]
      change |normalizedPotential E (t * lam) (Q.chart y) -
        normalizedPotential D (t * lam) (Q.chart y)| ≤ _
      rw [abs_of_nonneg h₀]
      exact h₁.trans (hM.le.trans (by linarith only [epsilon_pos.le]))
    · have hNew' := hNew _ ⟨hyE, mt hyD.1 hySign⟩
      have hOldSmall : |Uo y| ≤ 512 * epsilon := by
        by_cases hzero : y 2 = 0
        · have hz : plateHeight r42Normal y = 0 := (r42_normal_height y).trans hzero
          change |oddHalfBallData (plateReflection r42Normal) (plateHeight r42Normal) u y| ≤ _
          rw [oddHalfBallData, ite_eq_left hz.ge]
          change |r42ChartOldProfile Q D (t * lam) y| ≤ _
          rw [huz y hz, abs_zero]
          exact mul_nonneg (by norm_num) epsilon_pos.le
        · have hz : plateHeight r42Normal y < 0 := by rw [r42_normal_height]; exact lt_of_le_of_ne (le_of_not_gt hySign) hzero
          let p := plateReflection r42Normal y
          have hp : 0 < plateHeight r42Normal p := by rw [flat_reflect_height]; exact neg_pos.mpr hz
          have hpNorm : ‖p‖ / (74/100 : ℝ) ≤ 47/74 := by
            rw [(plateReflection r42Normal).norm_map]
            exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 74/100)).2 (hy.trans_eq (by norm_num))
          have hpCap := (halfBallProfile_div_height_bounds (by norm_num) flatNormal_norm
            huc hu₀ huz huc3 hΔu hNorm hpNorm (by norm_num) hp).2
          have hUp : u p ≤ 256 * plateHeight r42Normal p := by
            apply (div_le_iff₀ hp).1
            exact hpCap.trans (by norm_num)
          change |oddHalfBallData (plateReflection r42Normal) (plateHeight r42Normal) u y| ≤ _
          rw [oddHalfBallData, ite_eq_right (not_le.mpr hz), abs_neg, abs_of_nonneg (hu₀ p)]
          refine hUp.trans ?_
          rw [flat_reflect_height, r42_normal_height]
          linarith only [hyDepth]
      calc
        _ ≤ |V| + |Uo y| := abs_sub _ _
        _ ≤ (2^13 + 512) * epsilon := by
          change |normalizedPotential E (t * lam) (Q.chart y)| + |Uo y| ≤ _
          rw [abs_of_nonneg hNew'.1]
          linarith only [hNew'.2, hM, hOldSmall]
  have hRadius : ‖r42Plate (r42Horizontal y)‖ ≤ 47/100 := by
    rw [r42Plate_norm_for_lift]
    exact (r42Horizontal_norm_le y).trans hy
  have hA : |r42TaperedAlpha Uo (r42Horizontal y)| ≤ 128 := by
    have hχ := cutoff_bounds (r42Horizontal y)
    rw [r42TaperedAlpha, abs_mul, abs_of_nonneg hχ.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hχ.2).trans ((R42FlatOldSiteData.alpha_abs_le ⟨huc,hu₀,huz,huc3,hΔu,hNorm⟩ hRadius))
  have hB : |r42B y| ≤ 6*epsilon := scaledG_sub_height_bound _ hyDepth
  have hAB : |r42TaperedAlpha Uo (r42Horizontal y) * r42B y| ≤ 128 * (6*epsilon) := by
    rw [abs_mul]
    exact mul_le_mul hA hB (abs_nonneg _) (by norm_num)
  have heq : r42ChartResidual Q D E lam y =
      (V - Uo y) - r42TaperedAlpha Uo (r42Horizontal y) * r42B y := by
    change V - (Uo y + r42TaperedAlpha Uo (r42Horizontal y) * r42B y) = _
    ring
  rw [heq]
  exact (abs_sub _ _).trans (by linarith only [hCorrection, hAB, epsilon_pos.le])


theorem r42_chartPotential_near_le
    (Q : OctadicPlacement) {D E : Set Space} (hD : IsOpen D) (hE : IsOpen E) (hDE : D ⊆ E)
    (hUpper : upperHalfSpace 2 ⊆ D) {H : ℝ} (hLower : ∀ x ∈ E, -H ≤ planarHeight x)
    (hContD : Continuous (planarFluxPotential D)) (hContE : Continuous (planarFluxPotential E))
    (hGraft : Bornology.IsBounded (E \ D))
    {lam : ℝ} (hlam : 0 < lam)
    (hTraceGeometry : ∀ p ∈ frontier (r42ChartDomain Q D) ∩ r42ChartDomain Q E,
      ‖p‖ ≤ (355/1000:ℝ) ∧ p 2 = 0)
    (hFlat : r42ChartDomain Q D ∩ closedBall 0 (74/100) =
      upperHalfSpace 2 ∩ closedBall 0 (74/100))
    (hDepth : ∀ x ∈ r42ChartDomain Q E, ‖x‖ ≤ 39/100 → -(2 * epsilon) < x 2)
    (hRight : HasDerivWithinAt (fun s : ℝ ↦ planarFluxPotential D
      (Q.center + s • r42ChartNormal Q)) lam (Ici 0) 0)
    {y : Space} (hy : ‖y‖ ≤ 47/100) :
    r42ChartPotential Q E (octadicScale Q.exponent * lam) y ≤ 257 := by
  let t := octadicScale Q.exponent
  obtain ⟨_,hM,hOld,hNew⟩ := r42_chartPhysical_correction Q hD hE hDE hUpper hLower
    hContD hContE hGraft hlam hTraceGeometry hFlat hDepth hRight
  have hSmall : (2:ℝ)^13 * epsilon ≤ 1 := by norm_num [epsilon, Certificate.eps]
  by_cases hyD : Q.chart y ∈ D
  · have hNorm : ‖Q.chart y - Q.center‖ ≤ (74/100:ℝ)*t := by
      rw [r42_chart_dist_center, mul_comm (74/100:ℝ)]
      exact mul_le_mul_of_nonneg_left (hy.trans (by norm_num)) (octadicScale_pos _).le
    have hyPos := (r42_chart_world_flat Q hFlat _ hNorm).mp hyD
    rw [r42_chart_plateHeight, mul_pos_iff_of_pos_left (octadicScale_pos _), ← r42_normal_height] at hyPos
    obtain ⟨hc,h0,hz,hs,hl,hNorm⟩ := r42_chartOldProfile_data Q hD hUpper
      (fun p hp ↦ hLower p (hDE hp)) hContD hFlat hlam hRight
    have hBall := (halfBallProfile_div_height_bounds (by norm_num) flatNormal_norm
      hc h0 hz hs hl hNorm
      ((div_le_iff₀ (by norm_num : (0:ℝ) < 74/100)).2
        (hy.trans_eq (by norm_num : (47:ℝ)/100 = 47/74*(74/100)))) (by norm_num) hyPos).2
    have hCap := (div_le_iff₀ hyPos).mp
      (hBall.trans (by norm_num : (1+(47:ℝ)/74)/(1-47/74)^4 ≤ 256))
    rw [r42_chartOldProfile_matches Q D _ (hy.trans (by norm_num))] at hCap
    have hH : plateHeight r42Normal y ≤ 1 := by
      rw [r42_normal_height]
      exact (le_abs_self _).trans ((PiLp.norm_apply_le y (2 : Fin 3)).trans (hy.trans (by norm_num)))
    have h := (hOld _ hyD).2
    change normalizedPotential D (t*lam) (Q.chart y) ≤ _ at hCap
    change normalizedPotential E (t*lam) (Q.chart y) ≤ _
    linarith only [hCap,hH,h,hM,hSmall]
  · change normalizedPotential E (t*lam) (Q.chart y) ≤ _
    by_cases hyE : Q.chart y ∈ E
    · have h := (hNew _ ⟨hyE,hyD⟩).2
      linarith only [h,hM,hSmall]
    · rw [normalizedPotential_eq_zero_of_notMem hE _ hyE]
      norm_num

#print axioms R42FlatOldSiteData.trace_regular
#print axioms R42FlatOldSiteData.alpha_abs_le
#print axioms R42FlatOldSiteData.comparison_extension
#print axioms r42_chartPhysical_correction
#print axioms r42_chartResidual_value_bound
#print axioms r42_chartPotential_near_le

end

end ABG4.Periodic
