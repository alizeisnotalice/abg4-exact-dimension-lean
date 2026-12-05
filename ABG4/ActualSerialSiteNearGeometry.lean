module

public import ABG4.ActualSerialSiteNormalization
public import ABG4.PhysicalGroupFlatBall
public import ABG4.RellichR42RimGeometry
public import ABG4.RellichR42LiftCutoffs

@[expose] public section

namespace ABG4.ActualSerialSiteNearGeometry

open ActualSerialSiteNormalization ActualStageEntropyBalance Harmonic MeasureTheory Metric
open MixedPhaseGeometry OrganizedSites Periodic PhysicalMixedLayout PhysicalStage Set SixFaces TaperedGenerator
open scoped ENNReal Topology

noncomputable section

private theorem r42Horizontal_eq_dropLast (y : Ambient 3) : r42Horizontal y = dropLast y := by
  ext i
  fin_cases i <;> rfl

private theorem r42TracePoint_reconstruct (y : Ambient 3) : r42TracePoint (r42Horizontal y) (y 2) = y := by
  ext i
  fin_cases i <;>
    norm_num [r42TracePoint, r42Plate, r42Normal, r42Horizontal, cartCoordinates, rellichHorizontalPoint,
      EuclideanSpace.basisFun_apply, EuclideanSpace.single]

private def siteEpigraph (P : CapProfile) : Set (Ambient 3) :=
  {z | P.height (r42Horizontal z) < z 2}

private theorem siteEpigraph_frontier (P : CapProfile) :
    frontier (siteEpigraph P) = {z | z 2 = P.height (r42Horizontal z)} := by
  have hc : Continuous (fun z : Ambient 3 ↦ P.height (r42Horizontal z)) :=
    P.continuous_height.comp r42Horizontal.continuous
  have hv := PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) (2 : Fin 3)
  have hs : IsOpen (siteEpigraph P) := isOpen_lt hc hv
  rw [frontier, hs.interior_eq]
  ext z
  constructor
  · rintro ⟨hz, hz'⟩
    have h₁ : P.height (r42Horizontal z) ≤ z 2 :=
      closure_minimal (fun _ h ↦ le_of_lt h) (isClosed_le hc hv) hz
    exact le_antisymm (le_of_not_gt hz') h₁
  · intro hz
    let x := r42Horizontal z
    let g := r42TracePoint x
    have hg : Continuous g := by change Continuous (fun a : ℝ ↦ r42Plate x + a • r42Normal); fun_prop
    have hImage : g '' Ioi (P.height x) ⊆ siteEpigraph P := by
      rintro _ ⟨a,ha,rfl⟩
      change P.height (r42Horizontal (r42TracePoint x a)) < r42TracePoint x a 2
      simpa only [r42TracePoint_horizontal,r42TracePoint_normal] using Set.mem_Ioi.mp ha
    change z 2 = P.height (r42Horizontal z) at hz
    refine ⟨closure_mono hImage (image_closure_subset_closure_image hg ?_),?_⟩
    · exact ⟨z 2,by rw [closure_Ioi]; exact (le_of_eq hz.symm),r42TracePoint_reconstruct z⟩
    · intro h
      change P.height (r42Horizontal z) < z 2 at h
      exact (lt_irrefl _) (hz ▸ h)

private theorem chart_frontier (Q : OctadicPlacement) (S : Set (Ambient 3)) :
    Q.chart ⁻¹' frontier S = frontier (Q.chart ⁻¹' S) :=
  Q.chart.isOpenMap.preimage_frontier_eq_frontier_preimage Q.chart.continuous S

private theorem profile_height_zero_of_notMem_support {T : Phase → ℝ} (d : PeriodicGraphData T)
    {x : Ambient 2} (hx : x ∉ r42ProjectedSupport) : (profile d).height x = 0 := by
  apply RoundedGenerator.roundedProfile_height_outer
  contrapose! hx
  exact ⟨⟨hx.1.le,hx.2.1.le⟩,⟨hx.2.2.1.le,hx.2.2.2.le⟩⟩

private theorem norm_r42TracePoint_lt_of_support {x : Ambient 2} (hx : x ∈ r42ProjectedSupport)
    {z : ℝ} (hz : |z| ≤ 2*epsilon) : ‖r42TracePoint x z‖ < (355/1000:ℝ) := by
  have h₀ := pow_le_pow_left₀ (abs_nonneg (x 0)) (abs_le.mpr hx.1) 2
  have h₁ := pow_le_pow_left₀ (abs_nonneg (x 1)) (abs_le.mpr hx.2) 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg z) hz 2
  rw [sq_abs] at h₀ h₁ h₂
  have hB : 2*(Certificate.c:ℝ)^2 + (2*epsilon)^2 < ((355:ℝ)/1000)^2 := by
    norm_num [Certificate.c,Certificate.a,Certificate.w,epsilon,Certificate.eps]
  apply (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [r42TracePoint_norm_sq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  linarith only [h₀,h₁,h₂,hB]

variable {T : Phase → ℝ} (d : PeriodicGraphData T) (B : GeneratorBounds (taperRoot d))

/-- The serial old patch is flat throughout the actual 37/50 ball of the
placement, independently of the orientation accumulated by ancestors. -/
theorem actual_serial_old_unit_domain (n : ℕ) {z : Ambient 3} (hz : z ∈ ball 0 (37/50:ℝ)) :
    (serialPlacement (taperRoot d) n).chart z ∈ stage B 1 n ↔ 0 < z 2 := by
  change ((tree (taperRoot d) 1).site n).placement.chart z ∈
    fluidStage 1 (positiveProfile B) (tree (taperRoot d) 1).site n ↔ z ∈ upperHalfSpace 2
  have h := PhysicalGroupFlatBall.actual_serial_old_comparison_ball B 1 n
  have he := congrArg (fun A : Set (Ambient 3) ↦ z ∈ A) h
  exact iff_of_eq (by simpa only [mem_inter_iff,mem_preimage,hz,and_true] using he)

/-- The added fluid is contained in the 0.355 unit ball. Its signed height
is between the rounded graph and the old plane. -/
theorem actual_serial_added_unit_geometry (n : ℕ) {z : Ambient 3}
    (hz : (serialPlacement (taperRoot d) n).chart z ∈ stage B 1 (n+1) \ stage B 1 n) :
    ‖z‖ < 355/1000 ∧ (profile d).height (r42Horizontal z) < z 2 ∧ z 2 ≤ 0 := by
  let Q := serialPlacement (taperRoot d) n
  have hCap : Q.chart z ∈ siteCap 1 (positiveProfile B) ((tree (taperRoot d) 1).site n) := by
    have h := hz.1
    change Q.chart z ∈ fluidStage 1 (positiveProfile B) (tree (taperRoot d) 1).site (n+1) at h
    rw [fluidStage_succ] at h
    exact h.resolve_left hz.2
  have hc : z ∈ graphCap (profile d) := by
    change Q.chart z ∈ Q.chart '' graphCap _ at hCap
    rw [profileAt, ite_eq_left (highLabel_one _)] at hCap
    exact (Q.chart.injective.mem_set_image).mp hCap
  have hZ : z 2 ≤ 0 := by
    by_contra! hp
    apply hz.2
    have hOld : Q.chart z ∈ siteOldFluid ((tree (taperRoot d) 1).site n) :=
      ⟨z,⟨hc.1,hp⟩,rfl⟩
    rw [← actual_stage_flat B 1 n] at hOld
    exact hOld.1
  have hGraph : (profile d).height (r42Horizontal z) < z 2 := by
    rw [r42Horizontal_eq_dropLast]
    exact hc.2
  have hSupp : r42Horizontal z ∈ r42ProjectedSupport := by
    by_contra h
    rw [profile_height_zero_of_notMem_support d h] at hGraph
    exact (not_lt_of_ge hZ) hGraph
  have hDepth := (profile_height_depth d (r42Horizontal z)).1
  refine ⟨?_,hGraph,hZ⟩
  have hNorm := norm_r42TracePoint_lt_of_support hSupp (z := z 2)
    (by rw [abs_of_nonpos hZ]; linarith only [hGraph,hDepth])
  rwa [r42TracePoint_reconstruct] at hNorm

/-- The literal post-installation domain agrees with the rounded epigraph
throughout the larger Rellich comparison ball. -/
theorem actual_serial_new_unit_domain (n : ℕ) {z : Ambient 3} (hz : z ∈ ball 0 (469/1000:ℝ)) :
    (serialPlacement (taperRoot d) n).chart z ∈ stage B 1 (n+1) ↔
      (profile d).height (r42Horizontal z) < z 2 := by
  let Q := serialPlacement (taperRoot d) n
  have hzOld := actual_serial_old_unit_domain d B n (ball_subset_ball (by norm_num) hz)
  constructor
  · intro hz'
    by_cases hp : Q.chart z ∈ stage B 1 n
    · exact ((profile d).height_nonpos _).trans_lt (hzOld.mp hp)
    · exact (actual_serial_added_unit_geometry d B n ⟨hz',hp⟩).2.1
  · intro h
    change Q.chart z ∈ fluidStage 1 (positiveProfile B) (tree (taperRoot d) 1).site (n+1)
    rw [fluidStage_succ]
    by_cases hp : 0 < z 2
    · exact Or.inl (hzOld.mpr hp)
    · right
      have hZ := le_of_not_gt hp
      have hDepth := (profile_height_depth d (r42Horizontal z)).1
      have hCoord (i : Fin 2) : |z i.castSucc| < (469:ℝ)/1000 :=
        (PiLp.norm_apply_le z i.castSucc).trans_lt (by simpa [dist_zero_right] using hz)
      have hPyr : z ∈ horizontalPyramid := by
        intro i
        change |z 2| < 1/5*(1/2-|z i.castSucc|)
        rw [abs_of_nonpos hZ]
        have hE : 2*epsilon < (1:ℝ)/5*(1/2-469/1000) := by
          norm_num [epsilon,Certificate.eps]
        linarith only [h,hDepth,hE,hCoord i]
      change Q.chart z ∈ Q.chart '' graphCap _
      rw [profileAt, ite_eq_left (highLabel_one _)]
      refine mem_image_of_mem _ ⟨hPyr,?_⟩
      change (profile d).height (dropLast z) < z 2
      rwa [← r42Horizontal_eq_dropLast]

private theorem chart_frontier_eq_of_unit_local (Q : OctadicPlacement) {D F : Set (Ambient 3)} {r : ℝ}
    (h : Q.chart ⁻¹' D ∩ ball 0 r = F ∩ ball 0 r) :
    Q.chart ⁻¹' frontier D ∩ ball 0 r = frontier F ∩ ball 0 r := by
  rw [chart_frontier, ← frontier_inter_open_inter isOpen_ball,
    ← frontier_inter_open_inter isOpen_ball (s := F),h]

/-- On the near ball the old frontier is the plate. -/
theorem actual_serial_old_unit_frontier (n : ℕ) {z : Ambient 3} (hz : z ∈ ball 0 (469/1000:ℝ)) :
    (serialPlacement (taperRoot d) n).chart z ∈ frontier (stage B 1 n) ↔ z 2 = 0 := by
  let Q := serialPlacement (taperRoot d) n
  have h := PhysicalGroupFlatBall.actual_serial_old_comparison_ball B 1 n
  have h' := chart_frontier_eq_of_unit_local Q h
  have hz' : z ∈ ball 0 (37/50:ℝ) := ball_subset_ball (by norm_num) hz
  have hFlat : upperHalfSpace 2 = siteEpigraph CapProfile.flat := by
    ext y
    change 0 < y 2 ↔ CapProfile.flat.height (r42Horizontal y) < y 2
    rw [CapProfile.flat_height]
  rw [hFlat,siteEpigraph_frontier] at h'
  have hZ := congrArg (fun S : Set (Ambient 3) ↦ z ∈ S) h'
  exact iff_of_eq (by simpa only [mem_inter_iff,mem_preimage,mem_ofPred_eq,hz',and_true,CapProfile.flat_height] using hZ)

/-- On the near ball the new frontier is the true rounded graph. -/
theorem actual_serial_new_unit_frontier (n : ℕ) {z : Ambient 3} (hz : z ∈ ball 0 (469/1000:ℝ)) :
    (serialPlacement (taperRoot d) n).chart z ∈ frontier (stage B 1 (n+1)) ↔
      z 2 = (profile d).height (r42Horizontal z) := by
  let Q := serialPlacement (taperRoot d) n
  have h : Q.chart ⁻¹' stage B 1 (n+1) ∩ ball 0 (469/1000:ℝ) =
      siteEpigraph (profile d) ∩ ball 0 (469/1000:ℝ) := by
    ext y
    constructor
    · exact fun h ↦ ⟨(actual_serial_new_unit_domain d B n h.2).mp h.1,h.2⟩
    · exact fun h ↦ ⟨(actual_serial_new_unit_domain d B n h.2).mpr h.1,h.2⟩
  have h' := chart_frontier_eq_of_unit_local Q h
  rw [siteEpigraph_frontier] at h'
  have hZ := congrArg (fun S : Set (Ambient 3) ↦ z ∈ S) h'
  exact iff_of_eq (by simpa only [mem_inter_iff,mem_preimage,mem_ofPred_eq,hz,and_true] using hZ)

private theorem actual_serial_unit_frontiers_agree_off_near (n : ℕ) {z : Ambient 3}
    (hz : z ∉ ball 0 (469/1000:ℝ)) :
    (serialPlacement (taperRoot d) n).chart z ∈ frontier (stage B 1 n) ↔
    (serialPlacement (taperRoot d) n).chart z ∈ frontier (stage B 1 (n+1)) := by
  let Q := serialPlacement (taperRoot d) n
  let U := (closedBall (0:Ambient 3) (355/1000:ℝ))ᶜ
  have hU : IsOpen U := isClosed_closedBall.isOpen_compl
  have hzU : z ∈ U := by
    intro h
    exact hz (closedBall_subset_ball (by norm_num) h)
  have he : Q.chart ⁻¹' stage B 1 n ∩ U = Q.chart ⁻¹' stage B 1 (n+1) ∩ U := by
    ext y
    constructor
    · exact fun h ↦ ⟨fluidStage_monotone _ _ _ (Nat.le_succ n) h.1,h.2⟩
    · rintro ⟨h,hU⟩
      refine ⟨?_,hU⟩
      by_contra hy
      have hc := (actual_serial_added_unit_geometry d B n ⟨h,hy⟩).1
      exact hU (mem_closedBall.mpr (by rw [dist_zero_right]; exact hc.le))
  have h : Q.chart ⁻¹' frontier (stage B 1 n) ∩ U =
      Q.chart ⁻¹' frontier (stage B 1 (n+1)) ∩ U := by
    rw [chart_frontier, chart_frontier, ← frontier_inter_open_inter hU (s := Q.chart ⁻¹' stage B 1 n),
      ← frontier_inter_open_inter hU (s := Q.chart ⁻¹' stage B 1 (n+1)), he]
  have hs := congrArg (fun A : Set (Ambient 3) ↦ z ∈ A) h
  exact iff_of_eq (by simpa only [mem_inter_iff,mem_preimage,hzU,and_true] using hs)

/-- The projected support of the removed and replacement surfaces is
exactly the negative-height locus of the rounded profile. -/
def r42ChangedBase : Set (Ambient 2) := {x | (profile d).height x < 0}

theorem measurableSet_r42ChangedBase : MeasurableSet (r42ChangedBase d) :=
  isOpen_lt (profile d).continuous_height continuous_const |>.measurableSet

theorem r42ChangedBase_subset_projectedSupport : r42ChangedBase d ⊆ r42ProjectedSupport := by
  intro x hx
  by_contra h
  change (profile d).height x < 0 at hx
  rw [profile_height_zero_of_notMem_support d h] at hx
  exact (lt_irrefl _) hx

theorem actual_serial_removed_unit_surface (n : ℕ) :
    (serialPlacement (taperRoot d) n).chart ⁻¹' removedSurface B n =
      r42ProfileGraph CapProfile.flat '' r42ChangedBase d := by
  ext z
  constructor
  · intro hz
    have hzB : z ∈ ball 0 (469/1000:ℝ) := by
      by_contra h
      exact hz.2 ((actual_serial_unit_frontiers_agree_off_near d B n h).mp hz.1)
    have h0 := (actual_serial_old_unit_frontier d B n hzB).mp hz.1
    have hN : z 2 ≠ (profile d).height (r42Horizontal z) :=
      fun h ↦ hz.2 ((actual_serial_new_unit_frontier d B n hzB).mpr h)
    refine ⟨r42Horizontal z, lt_of_le_of_ne ((profile d).height_nonpos _) ?_,?_⟩
    · exact fun h ↦ hN (h0.trans h.symm)
    · exact (congrArg (r42TracePoint (r42Horizontal z)) ((CapProfile.flat_height _).trans h0.symm)).trans
        (r42TracePoint_reconstruct z)
  · rintro ⟨x,hx,rfl⟩
    have hZ : r42ProfileGraph CapProfile.flat x 2 = 0 := by
      rw [r42ProfileGraph,r42TracePoint_normal,CapProfile.flat_height]
    have hB : r42ProfileGraph CapProfile.flat x ∈ ball 0 (469/1000:ℝ) := by
      rw [r42ProfileGraph,CapProfile.flat_height,mem_ball,dist_zero_right]
      exact (norm_r42TracePoint_lt_of_support (r42ChangedBase_subset_projectedSupport d hx)
        (by simpa only [abs_zero] using mul_nonneg (by norm_num : (0:ℝ) ≤ 2) epsilon_pos.le)).trans
        (by norm_num)
    refine ⟨(actual_serial_old_unit_frontier d B n hB).mpr hZ,?_⟩
    intro hN
    have h := (actual_serial_new_unit_frontier d B n hB).mp hN
    rw [hZ,r42ProfileGraph,r42TracePoint_horizontal] at h
    exact (ne_of_lt hx) h.symm

theorem actual_serial_replacement_unit_surface (n : ℕ) :
    (serialPlacement (taperRoot d) n).chart ⁻¹' replacementSurface B n =
      r42ProfileGraph (profile d) '' r42ChangedBase d := by
  ext z
  constructor
  · intro hz
    have hzB : z ∈ ball 0 (469/1000:ℝ) := by
      by_contra h
      exact hz.2 ((actual_serial_unit_frontiers_agree_off_near d B n h).mpr hz.1)
    have hGraph := (actual_serial_new_unit_frontier d B n hzB).mp hz.1
    have hZ := fun h ↦ hz.2 ((actual_serial_old_unit_frontier d B n hzB).mpr h)
    exact ⟨r42Horizontal z,
      lt_of_le_of_ne ((profile d).height_nonpos _) (fun h ↦ hZ (hGraph.trans h)),
      (congrArg (r42TracePoint (r42Horizontal z)) hGraph.symm).trans (r42TracePoint_reconstruct z)⟩
  · rintro ⟨x,hx,rfl⟩
    have hDepth := profile_height_depth d x
    have hB : r42ProfileGraph (profile d) x ∈ ball 0 (469/1000:ℝ) := by
      rw [r42ProfileGraph,mem_ball,dist_zero_right]
      refine (norm_r42TracePoint_lt_of_support (r42ChangedBase_subset_projectedSupport d hx)
        ?_).trans (by norm_num)
      rw [abs_of_nonpos hDepth.2]
      linarith only [hDepth.1]
    refine ⟨(actual_serial_new_unit_frontier d B n hB).mpr ?_,?_⟩
    · rw [r42ProfileGraph,r42TracePoint_horizontal,r42TracePoint_normal]
    · intro ho
      have h := (actual_serial_old_unit_frontier d B n hB).mp ho
      rw [r42ProfileGraph,r42TracePoint_normal] at h
      exact (ne_of_lt hx) h

/-- The shared near surface is the actual shared frontier restricted to
the closed unit-site radius 0.42. It is a subset of the old plate. -/
def actualUnitNear (n : ℕ) : Set (Ambient 3) :=
  (serialPlacement (taperRoot d) n).chart ⁻¹' sharedSurface B n ∩ closedBall 0 (42/100:ℝ)

theorem actualUnitNear_eq (n : ℕ) :
    actualUnitNear d B n =
      {z | z 2 = 0 ∧ (profile d).height (r42Horizontal z) = 0} ∩ closedBall 0 (42/100:ℝ) := by
  ext z
  constructor
  · rintro ⟨hz,hB⟩
    have hb := closedBall_subset_ball (by norm_num : (42:ℝ)/100 < 469/1000) hB
    have h₀ := (actual_serial_old_unit_frontier d B n hb).mp hz.1
    have hn := (actual_serial_new_unit_frontier d B n hb).mp hz.2
    exact ⟨⟨h₀,hn.symm.trans h₀⟩,hB⟩
  · rintro ⟨⟨h₀,hn⟩,hB⟩
    have hb := closedBall_subset_ball (by norm_num : (42:ℝ)/100 < 469/1000) hB
    exact ⟨⟨(actual_serial_old_unit_frontier d B n hb).mpr h₀,
      (actual_serial_new_unit_frontier d B n hb).mpr (h₀.trans hn.symm)⟩,hB⟩

/-- The common projected base of the actual, changed rim portions. -/
def r42ChangedRim : Set (Ambient 2) := r42ChangedBase d \ PhysicalEdgeStrip.projectedCore

theorem r42ChangedRim_subset_r42ProjectedRim : r42ChangedRim d ⊆ r42ProjectedRim :=
  fun _ hx ↦ ⟨r42ChangedBase_subset_projectedSupport d hx.1,hx.2⟩

theorem measurableSet_r42ChangedRim : MeasurableSet (r42ChangedRim d) :=
  (measurableSet_r42ChangedBase d).diff PhysicalEdgeStrip.measurableSet_projectedCore

/-- The actual unit rim portions, on the old plate and the new rounded
graph, respectively. Their common horizontal projection is literal. -/
theorem actual_serial_unit_rim_surfaces (n : ℕ) :
    let Q := serialPlacement (taperRoot d) n
    let R := r42Horizontal ⁻¹' PhysicalEdgeStrip.projectedCoreᶜ
    (Q.chart ⁻¹' removedSurface B n ∩ R = r42ProfileGraph CapProfile.flat '' r42ChangedRim d) ∧
      (Q.chart ⁻¹' replacementSurface B n ∩ R = r42ProfileGraph (profile d) '' r42ChangedRim d) := by
  intro Q R
  rw [actual_serial_removed_unit_surface d B n,actual_serial_replacement_unit_surface d B n]
  have h (P : CapProfile) :
      r42ProfileGraph P '' r42ChangedBase d ∩ R =
      r42ProfileGraph P '' r42ChangedRim d := by
    ext z
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hCore⟩
      exact ⟨x,⟨hx,by simpa only [R,mem_preimage,mem_compl_iff,r42ProfileGraph,
        r42TracePoint_horizontal] using hCore⟩,rfl⟩
    · rintro ⟨x,⟨hx,hCore⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,by simpa only [R,mem_preimage,mem_compl_iff,r42ProfileGraph,
        r42TracePoint_horizontal] using hCore⟩
  exact ⟨h _,h _⟩

/-- The same comparison for a flat reflection ball centered on the outer
shared near surface. The conclusion is in oriented chart coordinates. -/
theorem actual_serial_outer_unit_halfBall (n : ℕ) {z : Ambient 3}
    (hz : z ∈ actualUnitNear d B n)
    (hOut : ∃ i : Fin 2, (51:ℝ)/200 ≤ |r42Horizontal z i|)
    {y : Ambient 3} (hy : y ∈ ball z (1/1024:ℝ)) :
    (serialPlacement (taperRoot d) n).chart y ∈ stage B 1 (n+1) ↔ 0 < (y-z) 2 := by
  rw [actualUnitNear_eq d B n] at hz
  have hzNorm : ‖z‖ ≤ 42/100 := by simpa only [mem_closedBall,dist_zero_right] using hz.2
  have hyB : y ∈ ball 0 (469/1000:ℝ) := by
    rw [mem_ball,dist_zero_right]
    have h := norm_le_insert' y z
    rw [← dist_eq_norm] at h
    linarith only [h,mem_ball.mp hy,hzNorm]
  have hHeight : (profile d).height (r42Horizontal y) = 0 := by
    apply profile_height_zero_of_notMem_support d
    intro hSupp
    obtain ⟨i,hi⟩ := hOut
    have hCoord : |r42Horizontal z i - r42Horizontal y i| ≤ dist y z := by
      calc
        _ = ‖(r42Horizontal (z-y)) i‖ := by rw [map_sub, Real.norm_eq_abs]; rfl
        _ ≤ ‖r42Horizontal (z-y)‖ := PiLp.norm_apply_le _ _
        _ ≤ ‖z-y‖ := r42Horizontal_norm_le _
        _ = _ := by rw [← dist_eq_norm,dist_comm]
    have hBound : |r42Horizontal y i| ≤ (Certificate.c:ℝ) := by
      apply abs_le.mpr
      fin_cases i
      · exact hSupp.1
      · exact hSupp.2
    have hAbs := abs_sub_abs_le_abs_sub (r42Horizontal z i) (r42Horizontal y i)
    have hGap : (Certificate.c:ℝ) < 51/200-1/1024 := by
      norm_num [Certificate.c,Certificate.a,Certificate.w]
    linarith only [hi,hCoord,hBound,hAbs,hGap,mem_ball.mp hy]
  rw [actual_serial_new_unit_domain d B n hyB,hHeight]
  change 0 < y 2 ↔ 0 < y 2-z 2
  rw [hz.1.1,sub_zero]

theorem measurableSet_actualUnitNear (n : ℕ) : MeasurableSet (actualUnitNear d B n) :=
  ((isClosed_frontier.measurableSet.inter isClosed_frontier.measurableSet).preimage
    (serialPlacement (taperRoot d) n).chart.continuous.measurable).inter
    isClosed_closedBall.measurableSet

private theorem r42FlatGraph_eq_affine : r42ProfileGraph CapProfile.flat = r42AffineGraph 0 0 0 := by
  funext x
  ext i
  fin_cases i <;>
    norm_num [r42ProfileGraph,CapProfile.flat_height,r42TracePoint,r42AffineGraph,r42Plate]

/-- The true two-dimensional area of the common near plate is at most one. -/
theorem actualUnitNear_area_le (n : ℕ) : μHE[2] (actualUnitNear d B n) ≤ 1 := by
  let b : ℝ := 42/100
  let xy (x : Ambient 2) := ((x 0),(x 1))
  let A : Set (Ambient 2) := xy ⁻¹' (Icc (-b) b ×ˢ Icc (-b) b)
  have hA : actualUnitNear d B n ⊆ r42ProfileGraph CapProfile.flat '' A := by
    intro z hz
    rw [actualUnitNear_eq d B n] at hz
    have hNorm : ‖z‖ ≤ b := by simpa only [mem_closedBall,dist_zero_right] using hz.2
    have hProj (i : Fin 2) : |r42Horizontal z i| ≤ b :=
      (PiLp.norm_apply_le (r42Horizontal z) i).trans ((r42Horizontal_norm_le z).trans hNorm)
    refine ⟨r42Horizontal z,⟨abs_le.mp (hProj 0),abs_le.mp (hProj 1)⟩,?_⟩
    rw [r42ProfileGraph,CapProfile.flat_height,← hz.1.1,r42TracePoint_reconstruct]
  have hp : MeasurePreserving xy volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hV : volume A ≤ 1 := by
    change volume (xy ⁻¹' _) ≤ _
    rw [hp.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
      show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      Measure.prod_prod,Real.volume_Icc]
    norm_num [b]
  refine (measure_mono hA).trans ?_
  rw [r42FlatGraph_eq_affine,r42_affineGraph_euclideanHausdorffMeasure]
  simpa using hV

end

end ABG4.ActualSerialSiteNearGeometry
