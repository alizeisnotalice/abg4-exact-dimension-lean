module

public import ABG4.PhysicalGroupBallCoordinates
public import ABG4.MixedPhaseGeometryIntegration
public import ABG4.PhysicalPotentialCorrection
public import ABG4.ReflectedKernel

@[expose] public section
namespace ABG4.PhysicalPreGroupReflectionData
open Set Metric Filter MeasureTheory Harmonic PhysicalStage WidthAgeGeometry PhysicalMixedLayout
  PhysicalMixedPreGroup RoundedGenerator SixFaces PhysicalGroupFlatBall MixedPhaseGeometry
  ReflectedKernel InnerProductSpace PhysicalPotentialCorrection
open scoped ENNReal Laplacian InnerProductSpace RealInnerProductSpace ContDiff Topology

noncomputable section

/-- The upward unit normal in the site's normalized coordinates. -/
def groupNormal : Ambient 3 := (EuclideanSpace.basisFun (Fin 3) ℝ) (Fin.last 2)

theorem norm_groupNormal : ‖groupNormal‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one _

theorem plateHeight_groupNormal (x : Ambient 3) :
    plateHeight groupNormal x = x.ofLp (2 : Fin 3) := by
  rw [plateHeight_apply,groupNormal,real_inner_comm,EuclideanSpace.basisFun_inner]
  rfl

theorem actual_preGroup_potential_continuous {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (k : ℕ) :
    Continuous (planarFluxPotential (preGroupFluid B p k)) := by
  let m := widthStart (layout (roundedNodeHeight tapered) p) k
  have hD := preGroup_isOpen B p k
  apply continuous_planarFluxPotential_of_exteriorBalls hD subset_union_left
    (horizontalRoot_bounded_below (preGroupGraft_subset_pyramid B p k))
  intro x hx
  refine ⟨1/8,1,by norm_num,by norm_num,?_⟩
  intro r hr _
  obtain ⟨M⟩ := actual_finite_bilateral_graph B p m hx hr
  obtain ⟨_,z,_,hDist,_,hOut⟩ := M.corkscrews_with_dist hD hx hr
  refine ⟨z,?_,fun y hy => ?_⟩
  · rw [hDist]
    linarith only [hr]
  · have hp := (hOut (show y ∈ ball z (r/8) by simpa only [div_eq_mul_inv,one_mul,mul_comm] using hy)).1
    exact fun h => hp (subset_closure h)

def radialClip (R : ℝ) (x : Ambient 3) : Ambient 3 :=
    (max 1 (‖x‖/R))⁻¹ • x

private theorem continuous_radialClip (R : ℝ) : Continuous (radialClip R) := by
  have hC : Continuous (fun x : Ambient 3 => max (1:ℝ) (‖x‖/R)) :=
    continuous_const.max (continuous_norm.div_const R)
  have hNZ (x : Ambient 3) : max (1:ℝ) (‖x‖/R) ≠ 0 :=
    ne_of_gt (zero_lt_one.trans_le (le_max_left _ _))
  exact (hC.inv₀ hNZ).smul continuous_id

private theorem radialClip_eq {R : ℝ} (hR : 0 < R) {x : Ambient 3} (hx : ‖x‖ ≤ R) :
    radialClip R x = x := by
  have hx' : ‖x‖/R ≤ 1 := (div_le_iff₀ hR).mpr (by simpa only [one_mul] using hx)
  rw [radialClip,max_eq_left hx',inv_one,one_smul]

private theorem norm_radialClip_le {R : ℝ} (hR : 0 < R) (x : Ambient 3) :
    ‖radialClip R x‖ ≤ R := by
  have hP : 0 < max (1:ℝ) (‖x‖/R) := zero_lt_one.trans_le (le_max_left _ _)
  rw [radialClip,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hP.le),inv_mul_eq_div]
  apply (div_le_iff₀ hP).mpr
  rw [mul_comm R]
  exact (div_le_iff₀ hR).mp (le_max_right _ _)

private theorem coord_radialClip_zero {R : ℝ} {x : Ambient 3} (hx : x.ofLp (2 : Fin 3) = 0) :
    (radialClip R x).ofLp (2 : Fin 3) = 0 := by
  change (max 1 (‖x‖/R))⁻¹*x.ofLp (2 : Fin 3) = 0
  rw [hx,mul_zero]

private theorem actual_potential_zero_closed_plate {D : Set (Ambient 3)} (hD : IsOpen D)
    (hC : Continuous (planarFluxPotential D)) (Q : OctadicPlacement)
    (hHalf : Q.chart ⁻¹' D ∩ ball (0 : Ambient 3) (12/5) =
      upperHalfSpace 2 ∩ ball (0 : Ambient 3) (12/5))
    {x : Ambient 3} (hx : ‖x‖ ≤ 12/5) (hX : x.ofLp (2 : Fin 3) = 0) :
    planarFluxPotential D (Q.chart x) = 0 := by
  let f : ℝ → ℝ := fun s => planarFluxPotential D (Q.chart (s • x))
  have hf : Continuous f := hC.comp (Q.chart.continuous.comp (continuous_id.smul continuous_const))
  have hI : Ioo (0:ℝ) 1 ⊆ f ⁻¹' {0} := by
    intro s hs
    have hBall : s • x ∈ ball (0 : Ambient 3) (12/5) := by
      rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hs.1.le]
      have H := mul_lt_mul_of_pos_right hs.2 (show (0:ℝ) < 12/5 by norm_num)
      exact (mul_le_mul_of_nonneg_left hx hs.1.le).trans_lt (by simpa only [one_mul] using H)
    have hOut : Q.chart (s • x) ∉ D := by
      intro hY
      have hm : s • x ∈ Q.chart ⁻¹' D ∩ ball (0 : Ambient 3) (12/5) := ⟨hY,hBall⟩
      rw [hHalf] at hm
      have hPos := hm.1
      change 0 < s*x.ofLp (2 : Fin 3) at hPos
      rw [hX,mul_zero] at hPos
      exact (lt_irrefl _) hPos
    exact planarFluxPotential_eq_zero_of_notMem hD hOut
  have hClosed : IsClosed (f ⁻¹' ({0}:Set ℝ)) := isClosed_singleton.preimage hf
  have hOne : (1:ℝ) ∈ closure (Ioo (0:ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
    exact ⟨zero_le_one,le_rfl⟩
  have hF : f 1 = 0 := closure_minimal hI hClosed hOne
  simpa only [f,one_smul] using hF

/-- The literal group-start Brownian potential in unit site coordinates,
extended continuously outside the closed comparison ball. -/
def preGroupReflectionData {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered)
    (p : ℝ) (k n : ℕ) (x : Ambient 3) : ℝ :=
  planarFluxPotential (preGroupFluid B p k)
    (((tree tapered p).site n).placement.chart (radialClip (12/5) x))

theorem preGroupReflectionData_eq_potential {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered)
    (p : ℝ) (k n : ℕ) {x : Ambient 3} (hx : ‖x‖ ≤ 12/5) :
    preGroupReflectionData B p k n x = planarFluxPotential (preGroupFluid B p k)
      (((tree tapered p).site n).placement.chart x) := by
  rw [preGroupReflectionData,radialClip_eq (by norm_num) hx]

set_option maxHeartbeats 800000 in
/-- The exact data and regularity hypotheses for reflected Poisson at
radius 12/5, obtained from the actual finite pre-group domain. -/
theorem actual_preGroupReflectionData {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered)
    (p : ℝ) {k n : ℕ} (hn : n ∈ widthSites (layout (roundedNodeHeight tapered) p) k) :
    let u := preGroupReflectionData B p k n
    let A := ball (0 : Ambient 3) (12/5) ∩ {x | 0 < plateHeight groupNormal x}
    Continuous u ∧ (∀ x, 0 ≤ u x) ∧ (∀ x, plateHeight groupNormal x = 0 → u x = 0) ∧
      ContDiffOn ℝ 3 u A ∧ (∀ x ∈ A, (Δ u) x = 0) := by
  dsimp only
  let Q := ((tree tapered p).site n).placement
  let D := preGroupFluid B p k
  let U := planarFluxPotential D
  let u := preGroupReflectionData B p k n
  let A := ball (0 : Ambient 3) (12/5) ∩ {x | 0 < plateHeight groupNormal x}
  let t := octadicScale Q.exponent
  have hD := preGroup_isOpen B p k
  have hC := actual_preGroup_potential_continuous B p k
  have hLo := horizontalRoot_bounded_below (preGroupGraft_subset_pyramid B p k)
  have hHalf := actual_preGroup_comparison_ball B p hn
  have hQ : ContDiff ℝ 3 (Q.chart : Ambient 3 → Ambient 3) := by
    change ContDiff ℝ 3 (fun x ↦ Q.center+t • Q.frame x)
    fun_prop
  have hNear (x : Ambient 3) (hx : x ∈ A) : u =ᶠ[𝓝 x] U ∘ Q.chart := by
    filter_upwards [isOpen_ball.mem_nhds hx.1] with y hy
    apply preGroupReflectionData_eq_potential
    exact (by simpa only [mem_ball,dist_zero_right] using hy : ‖y‖ < 12/5).le
  have hIn (x : Ambient 3) (hx : x ∈ A) : Q.chart x ∈ D := by
    have hX := hx.2
    change 0 < plateHeight groupNormal x at hX
    rw [plateHeight_groupNormal] at hX
    have hz : x ∈ upperHalfSpace 2 ∩ ball (0 : Ambient 3) (12/5) := ⟨hX,hx.1⟩
    rw [← hHalf] at hz
    exact hz.1
  change Continuous u ∧ (∀ x, 0 ≤ u x) ∧ (∀ x, plateHeight groupNormal x = 0 → u x = 0) ∧
    ContDiffOn ℝ 3 u A ∧ (∀ x ∈ A, (Δ u) x = 0)
  refine ⟨hC.comp (Q.chart.continuous.comp (continuous_radialClip _)),
    fun _ => planarFluxPotential_nonneg hD subset_union_left hLo _,?_,?_,?_⟩
  · intro x hx
    rw [plateHeight_groupNormal] at hx
    exact actual_potential_zero_closed_plate hD hC Q hHalf
      (norm_radialClip_le (by norm_num) x) (coord_radialClip_zero hx)
  · intro x hx
    have hc := ((contDiffOn_planarFluxPotential hD subset_union_left hLo).of_le
      (show (3 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by decide) _ (hIn x hx)).contDiffAt
      (hD.mem_nhds (hIn x hx))
    exact ((hc.comp x hQ.contDiffAt).congr_of_eventuallyEq (hNear x hx)).contDiffWithinAt
  · intro x hx
    have hU := harmonicOnNhd_planarFluxPotential hD subset_union_left hLo _ (hIn x hx)
    let f := U ∘ affineFaceChart Q.center Q.frame
    have hEq : (fun y : Ambient 3 ↦ f (0+t • y)) = U ∘ Q.chart := by
      funext y
      change U (Q.center+Q.frame (0+t • y)) = U (Q.center+t • Q.frame y)
      rw [zero_add,map_smul]
    rw [(laplacian_congr_nhds (hNear x hx)).eq_of_nhds,← hEq,
      laplacian_comp_site_dilation 0 x (octadicScale_pos Q.exponent).ne',
      laplacian_comp_affineFaceChart]
    have hX : affineFaceChart Q.center Q.frame (0+t • x) = Q.chart x := by
      change Q.center+Q.frame (0+t • x) = Q.center+t • Q.frame x
      rw [zero_add,map_smul]
    rw [hX,Filter.EventuallyEq.eq_of_nhds hU.2,Pi.zero_apply,mul_zero]

end

end ABG4.PhysicalPreGroupReflectionData
