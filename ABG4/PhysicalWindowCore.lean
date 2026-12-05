module

public import ABG4.MixedPhaseGeometry
public import ABG4.PhysicalChildFlux

@[expose] public section

namespace ABG4.PhysicalMixedLayout

open Harmonic Metric MixedPhaseGeometry OrganizedSites PhysicalStage RoundedGenerator Set SixFaces
open scoped Topology

private theorem unit_core_ball : ball (0 : Ambient 3) (1/20) ⊆ horizontalPyramid := by
  intro x hx j
  have hnorm : ‖x‖ < 1/20 := by simpa [mem_ball, dist_zero_right] using hx
  have hc (i : Fin 3) : |x.ofLp i| ≤ ‖x‖ := PiLp.norm_apply_le x i
  change |x.ofLp 2| < (1/5:ℝ)*(1/2-|x.ofLp j.castSucc|)
  linarith only [hnorm, hc 2, hc j.castSucc]

/-- Every physical installation has a central ball on the true limiting
frontier. The entire ball lies in its pyramid, uniformly in the schedule
and all previous installations. -/
theorem mixed_site_frontier_core_with_center {t : Ambient 2 → ℝ} (B : GeneratorBounds t)
    (p : ℝ) (n : ℕ) :
    ∃ x ∈ frontier (horizontalRoot (mixedGraft B p)),
      dist x ((tree t p).site n).placement.center ≤ octadicScale (exponent t p n)/100 ∧
      ball x (octadicScale (exponent t p n)/40) ⊆ window t p n := by
  let site := (tree t p).site n
  let w := octadicScale (exponent t p n)
  let center := site.placement.chart 0
  let D := horizontalRoot (mixedGraft B p)
  have hw : 0 < w := octadicScale_pos _
  have hzero : (0 : Ambient 3) ∈ horizontalPyramid := unit_core_ball (mem_ball_self (by norm_num))
  have hcenter : center ∉ stage B p n := by
    intro hz
    have hin : center ∈ stage B p n ∩ siteWindow site := ⟨hz, ⟨0,hzero,rfl⟩⟩
    rw [actual_stage_flat B p n] at hin
    obtain ⟨y,hy,he⟩ := hin
    have hy0 : y = 0 := site.placement.chart.injective he
    have h := (hy0 ▸ hy : (0 : Ambient 3) ∈ oldFluid).2
    simp [upperHalfSpace] at h
  let u : Ambient 3 := PiLp.single 2 (2 : Fin 3) (1/200 : ℝ)
  have hu_norm : ‖u‖ = 1/200 := by simp [u, PiLp.norm_single]
  have hu : u ∈ oldFluid := by
    refine ⟨unit_core_ball (mem_ball.mpr ?_),?_⟩
    · rw [dist_zero_right,hu_norm]
      norm_num
    · change 0 < u.ofLp 2
      norm_num [u,PiLp.single_apply]
  let y := site.placement.chart u
  have hy : y ∈ stage B p n := by
    have h : y ∈ siteOldFluid site := ⟨u,hu,rfl⟩
    exact (show y ∈ stage B p n ∩ siteWindow site from (actual_stage_flat B p n).symm ▸ h).1
  have hyclose : y ∈ closedBall center (w/100) := by
    apply mem_closedBall.mpr
    change dist (site.placement.place u) (site.placement.place 0) ≤ w/100
    rw [site.placement.dist_place,dist_zero_right,hu_norm]
    change w*(1/200) ≤ w/100
    linarith
  let N := exponent t p n
  let m := cutoff t p N
  have hnm : n ≤ m := ((cutoff_spec t p N n).mpr le_rfl).le
  have hlev : ∀ i, n ≤ i → i < m → exponent t p i = N := by
    intro i hni him
    exact le_antisymm ((cutoff_spec t p N i).mp him)
      ((layout (roundedNodeHeight t) p).physical_exponent_monotone hni)
  have hphase := (width_group_phase B p hnm hlev).trans (limiting_tail_phase B p N)
  have hyD : y ∈ D := hphase.fluid_subset hy
  obtain ⟨z,hz,hzd⟩ := hphase.outward center hcenter
  have hzclose : z ∈ closedBall center (w/100) := by
    apply mem_closedBall.mpr
    rw [dist_comm]
    apply hzd.trans
    have hH : H₀ + H₀/7 ≤ (1:ℝ)/100 := by norm_num [H₀_exact]
    change H₀*w+H₀*w/7 ≤ w/100
    calc
      _ = (H₀+H₀/7)*w := by ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hH hw.le]
  have hDopen : IsOpen D := (mixedGraft_topology B p).2.2.2.1
  have hex : ∃ x ∈ frontier D, x ∈ closedBall center (w/100) := by
    by_contra! hn
    apply hz
    apply (convex_closedBall center (w/100)).isPreconnected.subset_of_closure_inter_subset
      hDopen ⟨y,hyclose,hyD⟩ _ hzclose
    intro x hx
    by_contra hxD
    exact hn x (by rw [frontier,hDopen.interior_eq]; exact ⟨hx.1,hxD⟩) hx.2
  obtain ⟨x,hx,hxc⟩ := hex
  refine ⟨x,hx,?_,?_⟩
  · simpa [center,site,OctadicPlacement.chart,OctadicPlacement.place] using mem_closedBall.mp hxc
  · intro a ha
    let v := site.placement.chart.symm a
    have he : site.placement.chart v = a := site.placement.chart.apply_symm_apply a
    have hav : dist a center < w*(1/20) := by
      have h1 : dist a x < w/40 := mem_ball.mp ha
      have h2 : dist x center ≤ w/100 := mem_closedBall.mp hxc
      linarith only [dist_triangle a x center,h1,h2,hw]
    change dist a (site.placement.chart 0) < w*(1/20) at hav
    rw [← he] at hav
    change dist (site.placement.place v) (site.placement.place 0) < w*(1/20) at hav
    rw [site.placement.dist_place] at hav
    exact ⟨v,unit_core_ball (mem_ball.mpr (lt_of_mul_lt_mul_left hav hw.le)),he⟩

/-- The smaller central aperture used by the existing coding interfaces. -/
theorem mixed_site_frontier_core {t : Ambient 2 → ℝ} (B : GeneratorBounds t)
    (p : ℝ) (n : ℕ) :
    ∃ x ∈ frontier (horizontalRoot (mixedGraft B p)),
      ball x (octadicScale (exponent t p n)/80) ⊆ window t p n := by
  obtain ⟨x,hx,_,hwin⟩ := mixed_site_frontier_core_with_center B p n
  exact ⟨x,hx,(ball_subset_ball (by linarith [octadicScale_pos (exponent t p n)])).trans hwin⟩

set_option maxHeartbeats 800000 in
/-- Frontier core-ball geometry stated in the validity-indexed layout
used by the physical coding laws. -/
theorem mixed_address_frontier_core {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ)
    (a : (rules (roundedNodeHeight t) p).Address) :
    ∃ x ∈ frontier (horizontalRoot (mixedGraft B p)),
      ball x ((1/80) * octadicScale (level a.val)) ⊆
        (layout (roundedNodeHeight t) p).window a := by
  let L := layout (roundedNodeHeight t) p
  let n := (rules (roundedNodeHeight t) p).index a
  obtain ⟨x,hx,hs⟩ := mixed_site_frontier_core B p n
  have hw : exponent t p n = level a.val := (L.site_metrics a).1
  refine ⟨x,hx,?_⟩
  change ball x (1/80 * octadicScale (level a.val)) ⊆ window t p n
  rw [← hw, mul_comm, ← div_eq_mul_one_div]
  exact hs

end ABG4.PhysicalMixedLayout
