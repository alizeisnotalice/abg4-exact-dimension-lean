module

public import ABG4.PhysicalMixedFiniteAge

@[expose] public section
namespace ABG4.PhysicalMixedDeepAge
open Set Filter MeasureTheory Metric Harmonic PhysicalStage PhysicalAge PhysicalMixedLayout
  PhysicalMixedPreGroup PhysicalMixedFiniteAge WidthAgeGeometry RoundedGenerator OrientedFacetWindows
  OctadicWhitney SixFaces
open scoped ENNReal

/-- The deep observation belongs to the actual freshly installed graph
inside the site window, as well as to the projected inner square. -/
noncomputable def deepPostPatch {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered)
    (p : ℝ) (n : ℕ) : Set (Ambient 3) :=
  let s := (tree tapered p).site n
  let P := profileAt p (positiveProfile B) s.generation
  s.placement.chart '' {y | y ∈ horizontalPyramid ∧
    dropLast y ∈ square ((Certificate.a : ℝ)-2*(Certificate.eta : ℝ)) ∧
    P.height (dropLast y) = y.ofLp 2}

private theorem rootExperiment_start : ∀ᵐ w ∂rootExperiment, w.2 0 = 0 := by
  have hM := (ContinuousMap.measurable_eval (0 : Time)).comp
    (measurable_snd : Measurable (fun w : Ambient 2 × Path (Ambient 3) => w.2))
  apply (Measure.ae_prod_iff_ae_ae (hM (measurableSet_singleton 0))).2
  exact Eventually.of_forall fun _ => euclideanWiener_ae_start (0 : Ambient 3)

private theorem normalized_terminal_half_pyramid {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) {Q : OctadicPlacement} {z : Ambient 3} {j : ℕ}
    (h : z ∈ lateChildWindows (roundedNodeHeight tapered) Q j) :
    ∀ i : Fin 2, |(Q.chart.symm z).ofLp 2| <
      (Certificate.b : ℝ)*(1/2-|(Q.chart.symm z).ofLp i.castSucc|) := by
  obtain ⟨f,q,hq,_,y,hy,rfl⟩ := h
  rw [Homeomorph.symm_apply_apply]
  cases f with
  | inl f =>
    exact central_window_half_pyramid _ f hq (B.centralSlope f)
      (rounded_central_depth tapered B.depth B.nonpos f) hy
  | inr f =>
    exact ring_window_half_pyramid _ f hq hy

private theorem site_coordinate_dist {Q : OctadicPlacement} {x y : Ambient 3} {r : ℝ}
    (h : dist x y ≤ r*octadicScale Q.exponent) :
    dist (Q.chart.symm x) (Q.chart.symm y) ≤ r := by
  apply (mul_le_mul_iff_right₀ (octadicScale_pos Q.exponent)).mp
  have hLeft := Q.dist_place (Q.chart.symm x) (Q.chart.symm y)
  change dist (Q.chart (Q.chart.symm x)) (Q.chart (Q.chart.symm y)) =
    octadicScale Q.exponent*dist (Q.chart.symm x) (Q.chart.symm y) at hLeft
  rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply] at hLeft
  rw [← hLeft,mul_comm]
  exact h

private theorem mem_closure_open_inter {S W : Set (Ambient 3)} {x : Ambient 3}
    (hW : IsOpen W) (hx : x ∈ W) (hS : x ∈ closure S) : x ∈ closure (S ∩ W) := by
  apply _root_.mem_closure_iff.mpr
  intro V hV hxV
  obtain ⟨y,⟨hyV,hyW⟩,hyS⟩ :=
    _root_.mem_closure_iff.mp hS (V ∩ W) (hV.inter hW) ⟨hxV,hx⟩
  exact ⟨y,hyV,hyS,hyW⟩

/-- On the actual deep finite-age branch, the coarse success forces
the intermediate exit onto the graph of the current site. This holds for
all numbered sites before making a projected fine-flux estimate. -/
theorem ae_deepPostAgeEvent_in_actual_graph {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (n j : ℕ) :
    deepPostAgeEvent B p n j ≤ᵐ[rootExperiment]
      rootObservation (fluidStage p (positiveProfile B) (tree tapered p).site (n+1)) ⁻¹'
        deepPostPatch B p n := by
  let L := layout (roundedNodeHeight tapered) p
  let T := tree tapered p
  let s := T.site n
  let Q := s.placement
  let P := profileAt p (positiveProfile B) s.generation
  let post := fluidStage p (positiveProfile B) T.site (n+1)
  let pre := preGroupFluid B p Q.exponent
  let D := horizontalRoot (mixedGraft B p)
  let η := (Certificate.eta : ℝ)
  let r := η*octadicScale Q.exponent
  have hD : IsOpen D := (mixedGraft_topology B p).2.2.2.1
  have hPost : IsOpen post := fluidStage_open _ _ _ _
  have hPre : pre ⊆ post := preWidth_at_site_subset_post p (positiveProfile B) L n
  have hPostSub : post ⊆ D := by
    rw [show D = ⋃ m, fluidStage p (positiveProfile B) T.site m from (fluidStage_union _ _ _).symm]
    exact subset_iUnion (fun m => fluidStage p (positiveProfile B) T.site m) (n+1)
  have hBound := horizontalRoot_bounded_below (mixedGraft_topology B p).1
  filter_upwards [rootExperiment_start,rootExit_finite hD hBound] with w hw hFin hMem
  by_cases hj : 56 ≤ j
  · rw [deepPostAgeEvent,ite_eq_left hj] at hMem
    have hLate : rootObservation D w ∈ lateChildWindows (roundedNodeHeight tapered) Q j := hMem.1.1.2
    have hDeep : projectedHit post Q w ∈ square ((Certificate.a : ℝ)-2*η) := hMem.1.2
    have hGood : rootStageContinuation pre w ∉ coneExcursion D r := hMem.2
    let x := rootObservation post w
    let u := Q.chart.symm x
    let v := Q.chart.symm (rootObservation D w)
    have hprePost := stage_observations_close hD hPre hPostSub hFin hGood
    have hpreTerm := stage_observations_close hD (hPre.trans hPostSub) Subset.rfl hFin hGood
    have hD0 : dist x (rootObservation D w) ≤ (2*η)*octadicScale Q.exponent := by
      rw [dist_comm] at hpreTerm
      exact (dist_triangle x (rootObservation pre w) (rootObservation D w)).trans
        (by dsimp [r] at hprePost hpreTerm; linarith only [hprePost,hpreTerm])
    have hD1 : dist u v ≤ 2*η := site_coordinate_dist hD0
    have hCoord (f : Fin 3) : |u.ofLp f-v.ofLp f| ≤ 2*η := by
      have hh := (PiLp.dist_apply_le u v f).trans hD1
      rwa [Real.dist_eq] at hh
    have hV := normalized_terminal_half_pyramid B hLate
    have hU : u ∈ horizontalPyramid := by
      intro i
      have hP : |u.ofLp i.castSucc| ≤ (Certificate.a : ℝ)-2*η := hDeep i
      have h_i := hCoord i.castSucc
      have h_2 := hCoord 2
      have hh := abs_sub_abs_le_abs_sub (u.ofLp i.castSucc) (v.ofLp i.castSucc)
      have hh2 := abs_sub_abs_le_abs_sub (u.ofLp 2) (v.ofLp 2)
      have hHalf : |v.ofLp 2| < (1/10:ℝ)*(1/2-|v.ofLp i.castSucc|) := by
        simpa only [show (Certificate.b : ℝ) = 1/10 by norm_num [Certificate.b]] using hV i
      have hη : η = 1/16777216 := by norm_num [η,Certificate.eta]
      have ha : (Certificate.a : ℝ) = 1/4 := by norm_num [Certificate.a]
      change |u.ofLp 2| < (1/5:ℝ)*(1/2-|u.ofLp i.castSucc|)
      linarith only [hP,h_i,h_2,hh,hh2,hHalf,hη,ha]
    have hWin : x ∈ siteWindow s := ⟨u,hU,Q.chart.apply_symm_apply x⟩
    have hFront : x ∈ frontier post := rootObservation_frontier hPost subset_union_left hw
      (ne_top_of_le_ne_top hFin (exitTime_mono_domain hPostSub _))
    have hEq := fluidStage_succ_inter_window p (positiveProfile B) T.site n (actual_stage_flat B p n)
    have hOp : IsOpen (siteWindow s) := Q.chart.isOpenMap _ isOpen_horizontalPyramid
    have hCl : x ∈ closure (siteCap p (positiveProfile B) s) := hEq ▸
      mem_closure_open_inter hOp hWin hFront.1
    have hLe := closure_minimal (s := graphCap P)
      (fun z hz => show P.height (dropLast z) ≤ z.ofLp 2 from hz.2.le)
      (isClosed_le (P.continuous_height.comp (continuous_dropLast 2))
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2))
    have hUC : u ∈ closure (graphCap P) := by
      change x ∈ closure (Q.chart '' graphCap P) at hCl
      rw [← Q.chart.image_closure] at hCl
      obtain ⟨z,hz,hz'⟩ := hCl
      change Q.chart.symm x ∈ closure (graphCap P)
      rw [← Q.chart.injective (hz'.trans (Q.chart.apply_symm_apply x).symm)]
      exact hz
    have hGe : u.ofLp 2 ≤ P.height (dropLast u) := by
      apply le_of_not_gt
      intro h
      have hz : x ∈ siteCap p (positiveProfile B) s :=
        ⟨u,⟨hU,h⟩,Q.chart.apply_symm_apply x⟩
      have hPostMem : x ∈ post := (show x ∈ post ∩ siteWindow s from hEq.symm ▸ hz).1
      exact hFront.2 (hPost.interior_eq.symm ▸ hPostMem)
    exact ⟨u,⟨hU,hDeep,(hLe hUC).antisymm hGe⟩,Q.chart.apply_symm_apply x⟩
  · rw [deepPostAgeEvent,ite_eq_right hj] at hMem
    exact hMem.elim

end ABG4.PhysicalMixedDeepAge
