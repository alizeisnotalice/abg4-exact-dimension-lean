module

public import ABG4.RellichGraphCollarValue
public import ABG4.RellichGraphCone
public import ABG4.RellichTrueSeamCharts
public import ABG4.RellichWedgeCylinderFit

/-!
# Brownian values in the collar of the actual polyhedral seam
-/

@[expose] public section

namespace ABG4.Rellich

open Filter MeasureTheory Metric Set Harmonic
open ABG4.PhysicalStage ABG4.Periodic
open scoped Topology

noncomputable section

private theorem wedgeChart_longitudinal_shift (e : WedgePoint ≃ᵃⁱ[ℝ] Space)
    (c : Space) (t : ℝ) :
    e (e.symm c + t • WithLp.toLp 2 ((0 : ℂ),(1 : ℝ))) =
      c + t • wedgeAxisDirection e := by
  have h := e.map_vadd (e.symm c) (t • WithLp.toLp 2 ((0 : ℂ),(1 : ℝ)))
  change e (t • WithLp.toLp 2 ((0 : ℂ),(1 : ℝ)) + e.symm c) =
    e.linearIsometryEquiv (t • WithLp.toLp 2 ((0 : ℂ),(1 : ℝ))) + e (e.symm c) at h
  simpa only [map_smul, AffineIsometryEquiv.apply_symm_apply, wedgeAxisDirection, add_comm] using h

private theorem wedgeChart_midplane_cylinder (e : WedgePoint ≃ᵃⁱ[ℝ] Space)
    {D : Set Space} {x c : Space} {r θ : ℝ} (hr : 0 < r) (he : e 0 = c)
    (hθ : θ ≤ 3*Real.pi/4) (hDist : dist x c < r) (hxD : x ∈ D)
    (hMid : (e.symm x).snd = 0)
    (hChart : ∀ y, e y ∈ ball c (4*r) →
      (e y ∈ D ↔ 0 < ‖y.fst‖ ∧ |y.fst.arg| < θ)) :
    let y := r⁻¹ • e.symm x
    y ∈ wedgeCylinderClosed θ 0 ∧ y.snd = 0 ∧ e (r • y) = x := by
  intro y
  have hSource : r • y = e.symm x := smul_inv_smul₀ hr.ne' _
  have hy : e (r • y) = x := by rw [hSource,e.apply_symm_apply]
  have hs : y.snd = 0 := by simp [y, hMid]
  have hN : ‖y‖ < 1 := by
    have h₁ : ‖e.symm x‖ = dist x c := by
      calc
        ‖e.symm x‖ = dist (e.symm x) 0 := (dist_zero_right _).symm
        _ = dist (e (e.symm x)) (e 0) := (e.dist_map _ _).symm
        _ = dist x c := by rw [e.apply_symm_apply,he]
    rw [show y = r⁻¹ • e.symm x from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),h₁]
    simpa only [div_eq_inv_mul, div_self hr.ne', inv_mul_cancel₀ hr.ne'] using
      (div_lt_div_of_pos_right hDist hr)
  have hradius : ‖y.fst‖ < 1 := by
    apply lt_of_le_of_lt _ hN
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hBall : e (r • y) ∈ ball c (4*r) := by rw [hy,mem_ball]; linarith
  have ha := (hChart (r • y) hBall).mp (hy ▸ hxD)
  have hcos := (wedgeAngularCondition_strict_iff ((abs_nonneg _).trans ha.2.le)
    (by linarith [Real.pi_pos]) _).2 ha
  rw [WithLp.smul_fst,norm_smul,Real.norm_of_nonneg hr.le,
    Complex.real_smul,Complex.mul_re] at hcos
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_assoc] at hcos
  exact ⟨wedgeCylinderOpen_subset_closed θ 0
    ⟨hradius,by simp [hs],(mul_lt_mul_iff_of_pos_left hr).mp hcos⟩,hs,hy⟩

private theorem pow_two_rpow {x : ℝ} (hx : 0 ≤ x) (a : ℝ) :
    (x^a)^2 = x^(2*a) := by
  rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hx]
  congr 1
  norm_num [mul_comm]

/-- For a compact part of the graph chart the actual Brownian potential
obeys the cubic collar little-o. The chart radius comes from the finite
affine line arrangement and its true seam. -/
theorem tendsto_planarFluxPotential_trueSeam_collar_value
    (P : CapProfile) (hLip : LipschitzWith 1 P.height)
    (hSlope : ∀ i, ‖(P.affineHeight i).linear.toContinuousLinearMap‖ ≤ 1)
    {D O K : Set Space} {H : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ x ∈ D, -H ≤ planarHeight (n := 2) x)
    (hUcont : Continuous (planarFluxPotential (n := 2) D))
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (hGraph : ∀ y ∈ O, y ∈ D ↔ P.height (dropLast y) < planarHeight (n := 2) y)
    (hNonempty : (capProfileTrueGraphSeams P).Nonempty) :
    Tendsto (fun ρ ↦ (∫ x in K ∩ {x | infDist x (capProfileTrueGraphSeams P) ≤ 16*ρ},
      (planarFluxPotential (n := 2) D x)^2) / ρ^3) (𝓝[>] 0) (𝓝 0) := by
  classical
  let U := planarFluxPotential (n := 2) D
  let S := capProfileTrueGraphSeams P
  let J := capProfileAffineJunctions P
  let v (p : Ambient 2) := horizontalLayer (P.height p) p
  have hU₀ := planarFluxPotential_nonneg hD hUpper hLower
  have hUharm := harmonicOnNhd_planarFluxPotential hD hUpper hLower
  obtain ⟨ε,hε,hεO⟩ := hK.exists_cthickening_subset_open hO hKO
  let K₁ := cthickening (ε/2) K
  let K₂ := cthickening ε K
  let O₁ := thickening ε K
  have hK₁ : IsCompact K₁ := hK.cthickening
  have hK₂ : IsCompact K₂ := hK.cthickening
  have hKK₂ : K ⊆ K₂ := self_subset_cthickening K
  have hO₁K₂ : O₁ ⊆ K₂ := thickening_subset_cthickening ε K
  have hK₁O₁ : K₁ ⊆ O₁ := cthickening_subset_thickening' hε (by linarith) K
  have hex (i : CapProfilePhysicalSeamIndex P) :=
    exists_wedgeChart_axis_of_affineSeam (capProfilePhysicalSeam P i)
      (finrank_capProfilePhysicalSeam P i)
  choose axes hAxes using hex
  obtain ⟨k,hk,hk₁,hCharts⟩ := capProfile_uniform_wedgeChart_of_trueSeam P hSlope axes hAxes
    isOpen_thickening hK₁ hK₁O₁ (fun y hy ↦ hGraph y (hεO (hO₁K₂ hy)))
  obtain ⟨C,hC,hCone⟩ := exists_planarFluxPotential_graphJunction_holder_on_compact P hLip
    hD hUpper hLower hUcont hO hK₂ hεO hGraph
  obtain ⟨M₀,hM₀⟩ := hK₂.exists_bound_of_continuousOn hUcont.continuousOn
  let M := max 0 M₀
  have hM : 0 ≤ M := le_max_left ..
  have hMb (y : Space) (hy : y ∈ K₂) : U y ≤ M :=
    (le_abs_self _).trans ((by simpa only [Real.norm_eq_abs] using hM₀ y hy :
      |U y| ≤ M₀).trans (le_max_right _ _))
  let E := max M (C * 4^(1/8 : ℝ))
  have hE : 0 ≤ E := hM.trans (le_max_left _ _)
  have hAmp (c : Space) (hc : c ∈ S) (y : Space) (hy : y ∈ K₂)
      (hyc : dist y c ≤ 2 * (k * lineJunctionRadius J (dropLast c))) :
      U y ≤ E * (lineJunctionRadius J (dropLast c))^(1/8 : ℝ) := by
    let d := lineJunctionRadius J (dropLast c)
    change U y ≤ E * d^(1/8 : ℝ)
    by_cases hd : d = 1
    · simpa only [hd, Real.one_rpow, mul_one] using (hMb y hy).trans (le_max_left M _)
    have hne : J.Nonempty := by
      by_contra hn
      exact hd (by simp [d,lineJunctionRadius,hn])
    obtain ⟨p,hp,hpc,_⟩ := exists_nearest_seam_point
      (finite_capProfileAffineJunctions P).isClosed hne (dropLast c)
    have hmin : d = min 1 (dist (dropLast c) p) := by
      dsimp [d]
      rw [lineJunctionRadius,ite_eq_left hne,← hpc]
    have heq : d = dist (dropLast c) p :=
      hmin.trans (min_eq_right (le_of_not_ge (fun h ↦ hd (hmin.trans (min_eq_left h)))))
    have hd₀ : 0 ≤ d := heq.symm ▸ dist_nonneg
    have hv : planarHeight (n := 2) (v p) = P.height (dropLast (v p)) := by
      simp only [v,planarHeight,horizontalLayer_height,dropLast_horizontalLayer]
    have hcv := dist_le_two_horizontal_of_on_capProfile_graph P hLip
      (planarHeight_eq_of_mem_capProfileTrueGraphSeams P hc) hv
    rw [show dropLast (v p) = p from dropLast_horizontalLayer _ _, ← heq] at hcv
    have hyv : dist y (v p) ≤ 4*d := (dist_triangle y c (v p)).trans (by
      have hkd : k*d ≤ d := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hk₁ hd₀
      change dist y c ≤ 2*(k*d) at hyc
      linarith)
    calc
      U y ≤ C * (dist y (v p))^(1/8 : ℝ) := hCone p hp y hy
      _ ≤ C * (4*d)^(1/8 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hyv (by norm_num)) hC
      _ ≤ E * d^(1/8 : ℝ) := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hd₀,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hd₀ _)
  let A := 16/k
  let Q := E * (2 / wedgeAngularMin)
  let Ce := (Q / k^(3/5 : ℝ))^2 * 16^(6/5 : ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  apply tendsto_graph_trueSeam_collar_value_of_local_bounds P hLip axes hAxes hK
    hNonempty hUcont.measurable hA (rv := 1) (Cv := C^2) (Ce := Ce) zero_lt_one
    (sq_nonneg _) (by dsimp [Ce]; positivity)
  · intro p hp x hx _
    have hb := hCone p hp x (hKK₂ hx)
    have hs := (sq_le_sq₀ (hU₀ x) ((hU₀ x).trans hb)).mpr hb
    rw [mul_pow,pow_two_rpow dist_nonneg,show (2 * (1/8 : ℝ)) = 1/4 by norm_num] at hs
    exact hs
  · have hρ₀ : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
    have hρ₁ : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ < ε/32 :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const (by positivity)
    filter_upwards [hρ₀,hρ₁] with ρ hρ hρε
    intro x hx c hc hxc hx16 hFar
    let d := lineJunctionRadius J (dropLast c)
    have hd : 0 < d := (mul_pos hA hρ).trans hFar
    have hcJ : dropLast c ∉ J := fun h ↦
      hd.not_ge (by simpa only [dist_self] using lineJunctionRadius_le_dist (x := dropLast c) h)
    have hck : c ∈ K₁ :=
      mem_cthickening_of_dist_le c x _ _ hx (by rw [dist_comm]; linarith)
    let r := k*d
    have hDist : dist x c < r := by
      have h' := mul_lt_mul_of_pos_left hFar hk
      have hcancel : k*A = 16 := by dsimp [A]; field_simp
      rw [← mul_assoc,hcancel] at h'
      exact hx16.trans_lt h'
    obtain ⟨hr,hBall,i,θ,e,hci,hθ₀,hθ,he,hAxis,hSeg,hChart,hWall⟩ :=
      hCharts c hck hc hcJ
    have hn : ∀ y ∈ S, dist x c ≤ dist x y := fun y hy ↦ hxc.le.trans (infDist_le_dist_of_mem hy)
    have hMid := wedgeVolumeChart_snd_eq_of_nearest_segment (axes i) hr hn
      (fun t ht ↦ by
        rw [wedgeChart_longitudinal_shift]
        exact hSeg t (by linarith))
    refine ⟨i,hci,hMid,?_⟩
    by_cases hxD : x ∈ D
    swap
    · rw [planarFluxPotential_eq_zero_of_notMem hD hxD,zero_pow (by decide : (2:ℕ) ≠ 0)]
      change 0 ≤ Ce * ρ^(6/5 : ℝ) * d^(-19/20 : ℝ)
      dsimp only [Ce]
      positivity
    have heMid : (e.symm x).snd = 0 := by
      have h := wedgeVolumeChart_snd_eq_of_nearest_segment e hr hn
        (fun t ht ↦ by
          rw [← he,e.symm_apply_apply,zero_add]
          have ht' : t • WithLp.toLp 2 ((0 : ℂ),(1 : ℝ)) = WithLp.toLp 2 ((0 : ℂ),t) := by
            apply WithLp.ofLp_injective
            simp [smul_eq_mul]
          rw [ht',hAxis]
          exact hSeg t (by linarith))
      change (e.symm x).snd = (e.symm c).snd at h
      rw [← he,e.symm_apply_apply] at h
      exact h
    obtain ⟨hy,hy₀,hyx⟩ := wedgeChart_midplane_cylinder e hr he hθ hDist hxD heMid hChart
    obtain ⟨hY,hInt,hBoundary⟩ :=
      wedgeCylinder_mapsTo_of_local_chart e he hr (show 2*r < 4*r by linarith)
        hθ₀.le hθ hChart hWall
    let I := (fun y : WedgePoint ↦ e (r • y)) '' wedgeCylinderClosed θ 0
    have hI : MapsTo (fun y : WedgePoint ↦ e (r • y)) (wedgeCylinderClosed θ 0) I :=
      fun y hy ↦ ⟨y,hy,rfl⟩
    have hIb : ∀ y ∈ I, U y ≤ E * d^(1/8 : ℝ) := by
      rintro _ ⟨y,hy,rfl⟩
      apply hAmp c hc _ (hO₁K₂ (hBall (hY hy)))
      have hdistY : dist (e (r • y)) c = r * ‖y‖ := by
        rw [← he,e.dist_map,dist_zero_right,norm_smul,Real.norm_of_nonneg (mul_nonneg hk.le hd.le)]
      rw [hdistY]
      change r * ‖y‖ ≤ 2*r
      rw [mul_comm (2 : ℝ) r]
      exact mul_le_mul_of_nonneg_left (norm_le_two_of_mem_centered_wedgeCylinder hy)
        (show 0 ≤ r from hr.le)
    have hEstimate := wedgeChart_decay_on_midplane e hr hθ₀.le hθ
      (by positivity : 0 ≤ E * d^(1/8 : ℝ)) hI hInt hBoundary hUcont.continuousOn hUharm hIb
      (fun y hy ↦ (planarFluxPotential_eq_zero_of_notMem hD hy).le) hy hy₀
    rw [hyx] at hEstimate
    have hcAx : c ∈ wedgeChartAxis e := by
      refine ⟨0,?_⟩
      change e (WithLp.toLp 2 ((0 : ℂ),(0 : ℝ))) = c
      rw [show ((0 : ℂ),(0 : ℝ)) = (0 : ℂ × ℝ) from rfl, WithLp.toLp_zero]
      exact he
    have hAxisDist := (infDist_le_dist_of_mem (x := x) hcAx).trans hx16
    have hRpow := Real.rpow_le_rpow (div_nonneg infDist_nonneg hr.le)
      (div_le_div_of_nonneg_right hAxisDist hr.le) (by norm_num : (0:ℝ) ≤ 3/5)
    have hEst : U x ≤ Q * d^(1/8 : ℝ) * ((16*ρ)/(k*d))^(3/5 : ℝ) := by
      refine hEstimate.trans ((mul_le_mul_of_nonneg_left hRpow ?_).trans_eq ?_)
      · positivity [wedgeAngularMin_pos]
      · dsimp only [Q,r]; ring
    have hs := (sq_le_sq₀ (hU₀ x) ((hU₀ x).trans hEst)).mpr hEst
    have hf : Q * d^(1/8 : ℝ) * ((16*ρ)/(k*d))^(3/5 : ℝ) =
        (Q / k^(3/5 : ℝ)) * (16*ρ)^(3/5 : ℝ) * d^(-19/40 : ℝ) := by
      rw [Real.div_rpow (by positivity) (mul_nonneg hk.le hd.le), Real.mul_rpow hk.le hd.le,
        show (-19/40 : ℝ) = 1/8 - 3/5 by norm_num, Real.rpow_sub hd]
      ring
    rw [hf,mul_pow,mul_pow,pow_two_rpow hd.le,pow_two_rpow (by positivity : 0 ≤ 16*ρ),
      show 2 * (-19/40 : ℝ) = -19/20 by norm_num,
      show 2 * (3/5 : ℝ) = 6/5 by norm_num,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 16) hρ.le] at hs
    exact hs.trans_eq (by dsimp only [Ce,d]; ring)

#print axioms tendsto_planarFluxPotential_trueSeam_collar_value

end
end ABG4.Rellich
