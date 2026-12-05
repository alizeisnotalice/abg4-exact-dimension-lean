module

public import ABG4.RellichConeBarrier
public import ABG4.RellichTrueGraphSeams

/-!
# Cone comparison on a physical slope-one epigraph
-/

@[expose] public section

namespace ABG4.Rellich

open Filter MeasureTheory Metric Set Harmonic
open ABG4.PhysicalStage ABG4.Periodic ABG4.RellichCone
open scoped Topology

noncomputable section

/-- A local slope-one epigraph lies in the three-dimensional comparison
cone about each actual graph point. -/
theorem capProfile_local_epigraph_subset_cone
    (P : CapProfile) (hLip : LipschitzWith 1 P.height)
    {D : Set Space} {c : Space} {R : ℝ}
    (hc : planarHeight (n := 2) c = P.height (dropLast c))
    (hGraph : ∀ y ∈ ball c R, y ∈ D ↔ P.height (dropLast y) < planarHeight (n := 2) y) :
    D ∩ ball c R ⊆ closedCone c := by
  intro x hx
  have h₁ := (hGraph x hx.2).mp hx.1
  have h₂ := hLip.dist_le_mul (dropLast x) (dropLast c)
  rw [NNReal.coe_one,one_mul,Real.dist_eq,← hc] at h₂
  have hrad : dist (dropLast x) (dropLast c) =
      √((x-c).ofLp 0 ^ 2 + (x-c).ofLp 1 ^ 2) := by
    apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
    rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,Real.sq_sqrt (by positivity)]
    rfl
  rw [hrad] at h₂
  have hh := (abs_le.mp h₂).1
  apply mem_closedCone_of_slope_one
  change -(√((x-c).ofLp 0 ^ 2 + (x-c).ofLp 1 ^ 2)) ≤
    planarHeight (n := 2) x - planarHeight (n := 2) c
  linarith

/-- The actual Brownian flux potential has the required Hölder value
bound throughout a physical ball with an exact slope-one epigraph. -/
theorem planarFluxPotential_le_local_graph_holder
    (P : CapProfile) (hLip : LipschitzWith 1 P.height)
    {D : Set Space} {c : Space} {H R : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ x ∈ D, -H ≤ planarHeight (n := 2) x)
    (hUcont : Continuous (planarFluxPotential (n := 2) D)) (hR : 0 < R)
    (hc : planarHeight (n := 2) c = P.height (dropLast c))
    (hGraph : ∀ y ∈ ball c R, y ∈ D ↔ P.height (dropLast y) < planarHeight (n := 2) y) :
    ∀ x ∈ ball c R, planarFluxPotential (n := 2) D x ≤
      6*(max H 0 + R) * (dist x c / R)^(1/8 : ℝ) := by
  let U := planarFluxPotential (n := 2) D
  have hcOut : c ∉ D := by
    intro h
    exact lt_irrefl (P.height (dropLast c)) (hc ▸ (hGraph c (mem_ball_self hR)).mp h)
  have hCone := capProfile_local_epigraph_subset_cone P hLip hc hGraph
  have hM : 0 ≤ max H 0 + R := add_nonneg (le_max_right ..) hR.le
  have hB : ∀ x ∈ closure (D ∩ ball c R), U x ≤ max H 0 + R := by
    intro x hx
    by_cases hxD : x ∈ D
    · have hcH : planarHeight (n := 2) c ≤ 0 := hc.trans_le (P.height_nonpos _)
      have hCL : closure (D ∩ ball c R) ⊆ closedBall c R :=
        closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall
      have hxR := mem_closedBall.mp (hCL hx)
      have hAbs : |planarHeight (n := 2) x - planarHeight (n := 2) c| ≤ dist x c := by
        rw [dist_eq_norm]
        exact PiLp.norm_apply_le (x-c) (Fin.last 2)
      have hHeight := (le_abs_self _).trans (hAbs.trans hxR)
      let μ := harmonicMeasure D x
      let : IsProbabilityMeasure μ :=
        firstExitLaw_isProbabilityMeasure hD _ (planar_ae_finiteExit x hLower)
      have hMean : -H ≤ meanExitHeight (n := 2) D x := by
        change -H ≤ ∫ y, planarHeight y ∂μ
        calc
          -H = ∫ _ : Space, -H ∂μ := by simp
          _ ≤ _ := integral_mono_ae (integrable_const _)
            (integrable_planarHeight_harmonicMeasure hD hUpper hLower x)
            (by filter_upwards [planar_harmonicMeasure_ae_height_bounds hD hUpper hLower x] with y hy
                simpa only [min_eq_left (hLower x hxD)] using hy.1)
      change planarHeight x - meanExitHeight D x ≤ _
      linarith [le_max_left H (0 : ℝ)]
    · rw [show U x = 0 from planarFluxPotential_eq_zero_of_notMem hD hxD]
      exact hM
  intro x hx
  by_cases hxD : x ∈ D
  · exact planarFluxPotential_le_cone_holder hD hUpper hLower hcOut hR hM hCone
      hUcont.continuousOn hB x (subset_closure ⟨hxD,hx⟩)
  · rw [planarFluxPotential_eq_zero_of_notMem hD hxD]
    positivity

/-- On a compact portion of the physical epigraph chart, the genuine
potential satisfies a uniform Hölder bound about every lifted affine
junction. Junctions outside the chart are handled by their positive
distance from the compact portion. -/
theorem exists_planarFluxPotential_graphJunction_holder_on_compact
    (P : CapProfile) (hLip : LipschitzWith 1 P.height)
    {D O K : Set Space} {H : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ x ∈ D, -H ≤ planarHeight (n := 2) x)
    (hUcont : Continuous (planarFluxPotential (n := 2) D))
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (hGraph : ∀ y ∈ O, y ∈ D ↔ P.height (dropLast y) < planarHeight (n := 2) y) :
    ∃ C ≥ 0, ∀ p ∈ capProfileAffineJunctions P, ∀ x ∈ K,
      planarFluxPotential (n := 2) D x ≤
        C * (dist x (horizontalLayer (P.height p) p))^(1/8 : ℝ) := by
  classical
  let V := (finite_capProfileAffineJunctions P).toFinset
  let U := planarFluxPotential (n := 2) D
  let v (p : Ambient 2) := horizontalLayer (P.height p) p
  obtain ⟨M₀,hM₀⟩ := hK.exists_bound_of_continuousOn hUcont.continuousOn
  let M := max 0 M₀
  have hM : 0 ≤ M := le_max_left ..
  have hMbd (x : Space) (hx : x ∈ K) : U x ≤ M :=
    (le_abs_self _).trans ((by simpa only [Real.norm_eq_abs] using hM₀ x hx :
      |U x| ≤ M₀).trans (le_max_right _ _))
  have hNear (p : V) : ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧
      ∀ x ∈ K, x ∈ ball (v p) R → U x ≤ C * (dist x (v p))^(1/8 : ℝ) := by
    by_cases hp : v p ∈ O
    · obtain ⟨R,hR,hSubset⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hp)
      have hG := planarFluxPotential_le_local_graph_holder P hLip hD hUpper hLower
        hUcont hR (c := v p) (by simp only [v,planarHeight,horizontalLayer_height,dropLast_horizontalLayer])
        (fun y hy ↦ hGraph y (hSubset hy))
      refine ⟨R,6*(max H 0+R)/R^(1/8 : ℝ),hR,by positivity,fun x _ hx ↦ ?_⟩
      have hx' := hG x hx
      rw [Real.div_rpow dist_nonneg hR.le] at hx'
      exact hx'.trans_eq (by ring)
    · have hpK : v p ∉ K := fun h ↦ hp (hKO h)
      obtain ⟨R,hR,hKc⟩ := Metric.mem_nhds_iff.mp (hK.isClosed.isOpen_compl.mem_nhds hpK)
      exact ⟨R,0,hR,le_rfl,fun x hx hxr ↦ False.elim (hKc hxr hx)⟩
  choose R C hR hC hCb using hNear
  let A (p : V) := max (C p) (M/(R p)^(1/8 : ℝ))
  have hA (p : V) : 0 ≤ A p := (hC p).trans (le_max_left _ _)
  let C₀ := ∑ p, A p
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun i _ ↦ hA i
  refine ⟨C₀,hC₀,?_⟩
  intro p hp x hx
  let j : V := ⟨p,(finite_capProfileAffineJunctions P).mem_toFinset.mpr hp⟩
  have hAj : A j ≤ C₀ := Finset.single_le_sum (fun i _ ↦ hA i) (Finset.mem_univ j)
  have hpow : 0 ≤ (dist x (v p))^(1/8 : ℝ) := Real.rpow_nonneg dist_nonneg _
  have hJ : U x ≤ A j * (dist x (v p))^(1/8 : ℝ) := by
    by_cases hB : x ∈ ball (v p) (R j)
    · exact (hCb j x hx hB).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow)
    · have hdist : R j ≤ dist x (v p) := le_of_not_gt (fun h ↦ hB (mem_ball.mpr h))
      have hRpt : 0 < (R j)^(1/8 : ℝ) := Real.rpow_pos_of_pos (hR j) _
      have hRp := Real.rpow_le_rpow (hR j).le hdist (by norm_num : (0:ℝ) ≤ 1/8)
      calc
        U x ≤ M := hMbd x hx
        _ = (M / (R j)^(1/8 : ℝ)) * (R j)^(1/8 : ℝ) := (div_mul_cancel₀ _ hRpt.ne').symm
        _ ≤ _ := (mul_le_mul_of_nonneg_left hRp (div_nonneg hM hRpt.le)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hpow)
  exact hJ.trans (mul_le_mul_of_nonneg_right hAj hpow)

#print axioms capProfile_local_epigraph_subset_cone
#print axioms planarFluxPotential_le_local_graph_holder
#print axioms exists_planarFluxPotential_graphJunction_holder_on_compact

end
end ABG4.Rellich
