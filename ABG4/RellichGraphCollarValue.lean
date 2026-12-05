module

public import ABG4.RellichCollarMajorant
public import ABG4.RellichJunctionWeight

/-!
# Assembling the edge and vertex values on the actual seam collar
-/

@[expose] public section

namespace ABG4.Rellich

open Filter MeasureTheory Metric Set Harmonic
open ABG4.PhysicalStage ABG4.Periodic
open scoped Topology

noncomputable section

/-- The edge and vertex pointwise powers imply the needed collar limit on
the actual graph seam set. The edge premise is a local midpoint estimate
away from the junction balls, at a nearest point of the true seam. -/
theorem tendsto_graph_trueSeam_collar_value_of_local_bounds
    (P : CapProfile) (hLip : LipschitzWith 1 P.height)
    (e : CapProfilePhysicalSeamIndex P → WedgePoint ≃ᵃⁱ[ℝ] Space)
    (he : ∀ i, wedgeChartAxis (e i) = (capProfilePhysicalSeam P i).carrier)
    {K : Set Space} (hK : IsCompact K)
    (hNonempty : (capProfileTrueGraphSeams P).Nonempty)
    {u : Space → ℝ} (hu : Measurable u)
    {A rv Cv Ce : ℝ} (hA : 0 < A) (hrv : 0 < rv) (hCv : 0 ≤ Cv) (hCe : 0 ≤ Ce)
    (hVertex : ∀ p ∈ capProfileAffineJunctions P,
      ∀ x ∈ K, x ∈ ball (horizontalLayer (P.height p) p) rv →
        (u x)^2 ≤ Cv * (dist x (horizontalLayer (P.height p) p))^(1/4 : ℝ))
    (hEdge : ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      ∀ x ∈ K, ∀ c ∈ capProfileTrueGraphSeams P,
        dist x c = infDist x (capProfileTrueGraphSeams P) →
        dist x c ≤ 16*ρ →
        A*ρ < lineJunctionRadius (capProfileAffineJunctions P) (dropLast c) →
        ∃ i, c ∈ (capProfilePhysicalSeam P i).carrier ∧
          ((wedgeVolumeChart (e i)).symm x).2 = ((wedgeVolumeChart (e i)).symm c).2 ∧
          (u x)^2 ≤ Ce * ρ^(6/5 : ℝ) *
            (lineJunctionRadius (capProfileAffineJunctions P) (dropLast c))^(-19/20 : ℝ)) :
    Tendsto (fun ρ ↦ (∫ x in K ∩ {x | infDist x (capProfileTrueGraphSeams P) ≤ 16*ρ},
      (u x)^2) / ρ^3) (𝓝[>] 0) (𝓝 0) := by
  classical
  let J := capProfileAffineJunctions P
  let V := (finite_capProfileAffineJunctions P).toFinset
  let S := capProfileTrueGraphSeams P
  let collar (ρ : ℝ) := K ∩ {x | infDist x S ≤ 16*ρ}
  let vertex (p : V) := horizontalLayer (P.height p) (p : Ambient 2)
  let B := 16+2*A
  let s : ℝ := -19/20
  let w (i : CapProfilePhysicalSeamIndex P) (t : ℝ) :=
    (Ce * 2^(-s)) * graphJunctionAxisWeight P (e i) s t
  have hB : 0 < B := by dsimp [B]; positivity
  have hR (i : CapProfilePhysicalSeamIndex P) :
      ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ K, |((wedgeVolumeChart (e i)).symm x).2| ≤ R := by
    have h := continuous_snd.comp (wedgeVolumeChart (e i)).symm.continuous
    obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn h.continuousOn
    exact ⟨max 0 R,le_max_left _ _,fun x hx ↦
      ((by simpa only [Real.norm_eq_abs,Function.comp_apply] using hR x hx :
        |((wedgeVolumeChart (e i)).symm x).2| ≤ R)).trans (le_max_right _ _)⟩
  choose R hR₀ hRb using hR
  let R₀ := ∑ i, R i
  have hRle (i : CapProfilePhysicalSeamIndex P) : R i ≤ R₀ :=
    Finset.single_le_sum (fun j _ ↦ hR₀ j) (Finset.mem_univ i)
  have hSm (ρ : ℝ) : MeasurableSet (collar ρ) := hK.measurableSet.inter
    (isClosed_le (lipschitz_infDist_pt S).continuous continuous_const).measurableSet
  have hOff : ∀ᵐ x : Space, ∀ i p, p ∈ J →
      ((wedgeVolumeChart (e i)).symm x).2 ≠
        ((wedgeVolumeChart (e i)).symm (horizontalLayer (P.height p) p)).2 :=
    ae_all_iff.mpr fun i ↦ ae_off_graphJunctionAxis_slices P (e i)
  have hp : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  have hSmall₁ : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ < 1 / A :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const (div_pos zero_lt_one hA)
  have hSmall₂ : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ < rv / B :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const (div_pos hrv hB)
  apply tendsto_collar_value_of_wedge_and_vertex_majorants e vertex
    (A := 16) (a := -R₀) (b := R₀) (γ := 6/5) (B := B) (β := 1/8)
    (C := Cv * B^(1/4 : ℝ)) (by norm_num) (by norm_num) hB.le (by norm_num) w
    (fun i ↦ (integrableOn_graphJunctionAxisWeight P (e i) (s := s)
      (by dsimp [s]; norm_num) _ _).const_mul _)
    (fun i t ↦ mul_nonneg (by positivity) (graphJunctionAxisWeight_nonneg P (e i) s t))
    collar hu (Eventually.of_forall hSm)
  filter_upwards [hp,hSmall₁,hSmall₂,hEdge] with ρ hρ hρ₁ hρ₂ hE
  filter_upwards [hOff] with x hx
  let edge i := edgeTubeMajorant (e i) 16 (-R₀) R₀ (6/5) (w i) ρ x
  let cone j := vertexBallMajorant (vertex j) B (1/8) (Cv * B^(1/4 : ℝ)) ρ x
  have hne₁ (i : CapProfilePhysicalSeamIndex P) : 0 ≤ edge i := by
    unfold edge edgeTubeMajorant
    apply indicator_nonneg
    intro y _
    unfold w
    exact mul_nonneg (Real.rpow_nonneg hρ.le _)
      (mul_nonneg (by positivity) (graphJunctionAxisWeight_nonneg P (e i) s _))
  have hne₂ (j : V) : 0 ≤ cone j := indicator_nonneg (fun _ _ ↦ by positivity) _
  change (collar ρ).indicator (fun y ↦ (u y)^2) x ≤ (∑ i, edge i) + ∑ j, cone j
  by_cases hs : x ∈ collar ρ
  · rw [indicator_of_mem hs]
    obtain ⟨c,hc,hxc,_⟩ := exists_nearest_seam_point (isClosed_capProfileTrueGraphSeams P)
      hNonempty x
    have hdist : dist x c ≤ 16*ρ := hxc.trans_le hs.2
    let d := lineJunctionRadius J (dropLast c)
    by_cases hNear : d ≤ A*ρ
    · have h1 : A*ρ < 1 := by
        have q := (lt_div_iff₀ hA).mp hρ₁
        simpa only [mul_comm] using q
      have hJ : J.Nonempty := by
        by_contra hn
        dsimp [d,lineJunctionRadius] at hNear
        rw [ite_eq_right hn] at hNear
        linarith
      obtain ⟨q,hq,hnq,_⟩ := exists_nearest_seam_point (finite_capProfileAffineJunctions P).isClosed
        hJ (dropLast c)
      have hmin : min 1 (dist (dropLast c) q) = d := by
        dsimp [d]
        rw [lineJunctionRadius,ite_eq_left hJ]
        exact congrArg (min 1) hnq
      have hqNear : dist (dropLast c) q ≤ A*ρ := by
        by_contra h
        have hh : A*ρ < min 1 (dist (dropLast c) q) := lt_min h1 (lt_of_not_ge h)
        linarith
      let j : V := ⟨q,(finite_capProfileAffineJunctions P).mem_toFinset.mpr hq⟩
      have hLift : dist x (vertex j) ≤ B*ρ :=
        dist_le_lifted_junction_of_near_seam P hLip hc hdist hqNear
      have hLift' : x ∈ ball (vertex j) rv :=
        hLift.trans_lt (by simpa only [mul_comm] using (lt_div_iff₀ hB).mp hρ₂)
      have hpow : (dist x (vertex j))^(1/4 : ℝ) ≤ (B*ρ)^(1/4 : ℝ) :=
        Real.rpow_le_rpow dist_nonneg hLift (by norm_num)
      have hv : (u x)^2 ≤ cone j := by
        unfold cone vertexBallMajorant
        rw [indicator_of_mem (show x ∈ closedBall (vertex j) (B*ρ) from hLift)]
        have h := (hVertex q hq x hs.1 hLift').trans (mul_le_mul_of_nonneg_left hpow hCv)
        rw [Real.mul_rpow hB.le hρ.le] at h
        simpa only [show (2*(1/8):ℝ) = 1/4 by norm_num,mul_assoc] using h
      exact hv.trans ((Finset.single_le_sum (fun i _ ↦ hne₂ i) (Finset.mem_univ j)).trans
        (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ hne₁ i)))
    · obtain ⟨i,hi,hAx,hPow⟩ := hE x hs.1 c hc hxc hdist (lt_of_not_ge hNear)
      have hiAx : c ∈ wedgeChartAxis (e i) := by rw [he]; exact hi
      have hover := (infDist_le_dist_of_mem (x := x) hiAx).trans hdist
      have hdisk := infDist_wedgeChartAxis (e i) (by norm_num : 0 < (1:ℝ)) ((e i).symm x)
      simp only [one_smul,AffineIsometryEquiv.apply_symm_apply,one_mul] at hdisk
      have hRect : (wedgeVolumeChart (e i)).symm x ∈ closedBall (0 : ℂ) (16*ρ) ×ˢ Icc (-R₀) R₀ := by
        refine ⟨?_,abs_le.mp ((hRb i x hs.1).trans (hRle i))⟩
        rw [mem_closedBall,dist_zero_right]
        change ‖((e i).symm x).fst‖ ≤ 16*ρ
        rwa [← hdisk]
      have hTube : x ∈ wedgeVolumeChart (e i) '' (closedBall (0 : ℂ) (16*ρ) ×ˢ Icc (-R₀) R₀) :=
        ⟨_,hRect,(wedgeVolumeChart (e i)).apply_symm_apply x⟩
      have hJ := junctionRadius_rpow_le_graphJunctionAxisWeight P hLip (e i) hc hAx (hx i)
        (s := s) (by dsimp [s]; norm_num)
      have hE' : (u x)^2 ≤ edge i := by
        unfold edge edgeTubeMajorant
        rw [indicator_of_mem hTube]
        have hb := hPow.trans (mul_le_mul_of_nonneg_left hJ
          (mul_nonneg hCe (Real.rpow_nonneg hρ.le _)))
        dsimp [w,s] at hb ⊢
        convert hb using 1
        ring
      exact hE'.trans ((Finset.single_le_sum (fun i _ ↦ hne₁ i) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hne₂ i)))
  · rw [indicator_of_notMem hs]
    exact add_nonneg (Finset.sum_nonneg fun i _ ↦ hne₁ i) (Finset.sum_nonneg fun i _ ↦ hne₂ i)

#print axioms tendsto_graph_trueSeam_collar_value_of_local_bounds

end
end ABG4.Rellich
