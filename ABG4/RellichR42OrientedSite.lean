module

public import ABG4.RellichR42SiteTrace
public import Harmonic.AffineFaceFlux

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalStage ABG4.PhysicalPotentialCorrection ABG4.ReflectedKernel ABG4.Rellich
open Filter Function Harmonic InnerProductSpace Metric Set
open scoped ContDiff Gradient Laplacian RealInnerProductSpace Topology

noncomputable section

/-- The centered normalized site, in the actual marked coordinates. -/
def r42ChartDomain (Q : OctadicPlacement) (D : Set Space) : Set Space := Q.chart ⁻¹' D

/-- Pull back the physical outward potential, keeping its outward direction
in the original world coordinates. -/
def r42ChartPotential (Q : OctadicPlacement) (D : Set Space) (scale : ℝ) : Space → ℝ :=
  normalizedPotential D scale ∘ Q.chart

/-- The actual inward normal of the old site plane, in world coordinates. -/
def r42ChartNormal (Q : OctadicPlacement) : Space := Q.frame r42Normal

@[simp] theorem r42_chartNormal_norm (Q : OctadicPlacement) : ‖r42ChartNormal Q‖ = 1 := by
  rw [r42ChartNormal, Q.frame.norm_map]
  exact (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 2

theorem r42_chart_apply (Q : OctadicPlacement) (x : Space) :
    Q.chart x = Q.center + octadicScale Q.exponent • Q.frame x := rfl

theorem r42_chart_axis (Q : OctadicPlacement) (s : ℝ) :
    Q.chart (s • r42Normal) = Q.center + (octadicScale Q.exponent * s) • r42ChartNormal Q := by
  rw [r42_chart_apply, map_smul, smul_smul, r42ChartNormal]

theorem r42_chart_dist_center (Q : OctadicPlacement) (x : Space) :
    ‖Q.chart x - Q.center‖ = octadicScale Q.exponent * ‖x‖ := by
  rw [r42_chart_apply, add_sub_cancel_left, norm_smul, Q.frame.norm_map,
    Real.norm_of_nonneg (octadicScale_pos _).le]

theorem r42_normal_height (x : Space) : plateHeight r42Normal x = x 2 := by
  rw [plateHeight_apply, real_inner_comm, r42Normal, EuclideanSpace.basisFun_inner]

theorem r42_chart_plateHeight (Q : OctadicPlacement) (x : Space) :
    plateHeight (r42ChartNormal Q) (Q.chart x - Q.center) = octadicScale Q.exponent * x 2 := by
  rw [r42_chart_apply, add_sub_cancel_left, map_smul, smul_eq_mul, plateHeight_apply,
    r42ChartNormal, Q.frame.inner_map_map, ← plateHeight_apply, r42_normal_height]

theorem r42_chart_contDiff (Q : OctadicPlacement) {k : ℕ∞ω} :
    ContDiff ℝ k (Q.chart : Space → Space) := by
  have h := Q.frame.toContinuousLinearEquiv.contDiff (n := k)
  change ContDiff ℝ k (fun y : Space ↦ Q.center + octadicScale Q.exponent • Q.frame y)
  exact contDiff_const.add (h.const_smul _)

theorem r42_chartDomain_isOpen (Q : OctadicPlacement) {D : Set Space} (hD : IsOpen D) :
    IsOpen (r42ChartDomain Q D) :=
  hD.preimage Q.chart.continuous

theorem r42_chartDomain_frontier (Q : OctadicPlacement) (D : Set Space) :
    frontier (r42ChartDomain Q D) = Q.chart ⁻¹' frontier D := by
  exact (Q.chart.preimage_frontier D).symm

/-- The exact Laplacian similarity factor, valid for every scalar function. -/
theorem r42_chart_laplacian (Q : OctadicPlacement) (f : Space → ℝ) (x : Space) :
    (Δ (f ∘ Q.chart)) x = (octadicScale Q.exponent)^2 * (Δ f) (Q.chart x) := by
  let g : Space → ℝ := fun y ↦ f (Q.center + octadicScale Q.exponent • y)
  have hEq : f ∘ Q.chart = g ∘ affineFaceChart (0 : Space) Q.frame := by
    funext y
    simp [g, r42_chart_apply]
  rw [hEq]
  rw [laplacian_comp_affineFaceChart]
  simp only [affineFaceChart_apply, zero_add]
  exact laplacian_comp_site_dilation Q.center (Q.frame x) (octadicScale_pos _).ne'

private theorem r42_chart_hasFDerivAt (Q : OctadicPlacement) (x : Space) :
    HasFDerivAt (Q.chart : Space → Space)
      (octadicScale Q.exponent • Q.frame.toContinuousLinearEquiv.toContinuousLinearMap) x := by
  change HasFDerivAt (fun y ↦ Q.center +
      octadicScale Q.exponent • Q.frame.toContinuousLinearEquiv.toContinuousLinearMap y) _ _
  exact (Q.frame.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.const_smul (octadicScale Q.exponent)).const_add Q.center

theorem r42_chart_fderiv (Q : OctadicPlacement) {f : Space → ℝ} {x : Space}
    (hf : DifferentiableAt ℝ f (Q.chart x)) (v : Space) :
    fderiv ℝ (f ∘ Q.chart) x v =
      octadicScale Q.exponent * fderiv ℝ f (Q.chart x) (Q.frame v) := by
  rw [(hf.hasFDerivAt.comp x (r42_chart_hasFDerivAt Q x)).fderiv]
  simp [ContinuousLinearMap.comp_apply]

/-- The trace gradient is pulled back by the inverse marked isometry, with
one power of site width. This applies at boundary points with unique
derivatives relative to a chart domain. -/
theorem r42_chart_gradientWithin (Q : OctadicPlacement) {f : Space → ℝ} {K : Set Space}
    {x : Space} (hf : DifferentiableWithinAt ℝ f K (Q.chart x))
    (hK : UniqueDiffWithinAt ℝ (Q.chart ⁻¹' K) x) :
    gradientWithin (f ∘ Q.chart) (Q.chart ⁻¹' K) x =
      octadicScale Q.exponent • Q.frame.symm (gradientWithin f K (Q.chart x)) := by
  have hfd := (hf.hasFDerivWithinAt.comp x (r42_chart_hasFDerivAt Q x).hasFDerivWithinAt
    (mapsTo_preimage Q.chart K)).fderivWithin hK
  apply (toDual ℝ Space).injective
  ext v
  rw [toDual_gradientWithin, hfd, ContinuousLinearMap.comp_apply,
    smul_apply, map_smul, smul_eq_mul, map_smul,
    smul_apply, smul_eq_mul]
  congr 1
  rw [← inner_gradientWithin_left]
  change ⟪gradientWithin f K (Q.chart x), Q.frame v⟫_ℝ =
    ⟪Q.frame.symm (gradientWithin f K (Q.chart x)), v⟫_ℝ
  simpa only [Q.frame.apply_symm_apply] using
    Q.frame.inner_map_map (Q.frame.symm (gradientWithin f K (Q.chart x))) v

theorem r42_chartPotential_laplacian (Q : OctadicPlacement) {D : Set Space}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    {H : ℝ} (hLower : ∀ x ∈ D, -H ≤ planarHeight x) (scale : ℝ)
    {x : Space} (hx : x ∈ r42ChartDomain Q D) :
    (Δ (r42ChartPotential Q D scale)) x = 0 := by
  rw [r42ChartPotential, r42_chart_laplacian,
    laplacian_normalizedPotential hD hUpper hLower scale hx, mul_zero]

theorem r42_chartPotential_data (Q : OctadicPlacement) {D : Set Space}
    (hD : IsOpen D) (hConnected : IsConnected D) (hUpper : upperHalfSpace 2 ⊆ D)
    {H : ℝ} (hLower : ∀ x ∈ D, -H ≤ planarHeight x)
    (hCont : Continuous (planarFluxPotential D)) {scale : ℝ} (hscale : 0 < scale) :
    SiteHarmonicData (r42ChartDomain Q D) (r42ChartPotential Q D scale) := by
  have hA := r42_chartDomain_isOpen Q hD
  have hS : ContDiffOn ℝ ∞ (r42ChartPotential Q D scale) (r42ChartDomain Q D) :=
    ((Harmonic.contDiffOn_planarFluxPotential hD hUpper hLower).div_const scale).comp
      (r42_chart_contDiff Q).contDiffOn (mapsTo_preimage Q.chart D)
  refine ⟨hA, (hCont.div_const scale).comp Q.chart.continuous, ?_,
    hS.of_le (by simp), ?_, ?_⟩
  · intro x hx
    exact ⟨(hS.of_le (by simp) x hx).contDiffAt (hA.mem_nhds hx),
      Filter.Eventually.mono (hA.mem_nhds hx) (fun _ hy ↦
        r42_chartPotential_laplacian Q hD hUpper hLower scale hy)⟩
  · exact fun _ hx ↦ div_pos (planarFluxPotential_pos hD hConnected hUpper hLower hx) hscale
  · exact fun _ hx ↦ normalizedPotential_eq_zero_of_notMem hD scale hx

/-- The true flat-ball condition in world coordinates. -/
theorem r42_chart_world_flat (Q : OctadicPlacement) {D : Set Space} {R : ℝ}
    (hFlat : r42ChartDomain Q D ∩ closedBall 0 R = upperHalfSpace 2 ∩ closedBall 0 R) :
    ∀ y, ‖y - Q.center‖ ≤ R * octadicScale Q.exponent →
      (y ∈ D ↔ 0 < plateHeight (r42ChartNormal Q) (y - Q.center)) := by
  intro y hy
  let x := Q.chart.symm y
  have hxy : Q.chart x = y := Q.chart.apply_symm_apply y
  have hX : x ∈ closedBall 0 R := by
    rw [mem_closedBall, dist_zero_right]
    rw [← hxy, r42_chart_dist_center, mul_comm R] at hy
    exact le_of_mul_le_mul_left hy (octadicScale_pos _)
  have hMem : Q.chart x ∈ D ↔ 0 < x 2 := by
    have h := Set.ext_iff.mp hFlat x
    change (Q.chart x ∈ D ∧ x ∈ closedBall 0 R) ↔ 0 < x 2 ∧ x ∈ closedBall 0 R at h
    simpa only [hX, and_true] using h
  rw [← hxy, r42_chart_plateHeight, mul_pos_iff_of_pos_left (octadicScale_pos _)]
  exact hMem

theorem r42_frame_plateHeight (Q : OctadicPlacement) (x : Space) :
    plateHeight (r42ChartNormal Q) (Q.frame x) = plateHeight r42Normal x := by
  simp only [plateHeight_apply, r42ChartNormal, Q.frame.inner_map_map]

theorem r42_frame_plateReflection (Q : OctadicPlacement) (x : Space) :
    Q.frame (plateReflection r42Normal x) =
      plateReflection (r42ChartNormal Q) (Q.frame x) := by
  have hN : ‖r42Normal‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 2
  rw [plateReflection_apply hN, plateReflection_apply (r42_chartNormal_norm Q),
    map_sub, map_smul, r42ChartNormal, Q.frame.inner_map_map]

/-- A radial extension of the old normalized potential in the actual marked
frame. Its normalization is the physical right derivative in the inward
world normal direction. -/
def r42ChartOldProfile (Q : OctadicPlacement) (D : Set Space) (scale : ℝ) : Space → ℝ :=
  oldSiteProfile D Q.center (octadicScale Q.exponent) scale ∘ Q.frame

def r42ChartOddOld (Q : OctadicPlacement) (D : Set Space) (lam : ℝ) : Space → ℝ :=
  oddHalfBallData (plateReflection r42Normal) (plateHeight r42Normal)
    (r42ChartOldProfile Q D (octadicScale Q.exponent * lam))

theorem r42_chartOldProfile_matches (Q : OctadicPlacement) (D : Set Space) (scale : ℝ)
    {x : Space} (hx : ‖x‖ ≤ 37/50) :
    r42ChartOldProfile Q D scale x = r42ChartPotential Q D scale x := by
  exact oldSiteProfile_eq_of_norm_le (by rw [Q.frame.norm_map, show (74/100 : ℝ) = 37/50 by norm_num]; exact hx)

private theorem r42_chartOddOld_equivariant (Q : OctadicPlacement) (D : Set Space) (lam : ℝ)
    (x : Space) :
    r42ChartOddOld Q D lam x = oddHalfBallData (plateReflection (r42ChartNormal Q))
      (plateHeight (r42ChartNormal Q))
      (oldSiteProfile D Q.center (octadicScale Q.exponent) (octadicScale Q.exponent * lam))
      (Q.frame x) := by
  simp only [r42ChartOddOld, oddHalfBallData, r42ChartOldProfile, Function.comp_apply,
    r42_frame_plateHeight, r42_frame_plateReflection]

structure R42FlatOldSiteData (u : Space → ℝ) : Prop where
  continuous : Continuous u
  nonneg : ∀ x, 0 ≤ u x
  zero : ∀ x, plateHeight r42Normal x = 0 → u x = 0
  smooth : ContDiffOn ℝ 3 u (ball 0 (74/100) ∩ {x | 0 < plateHeight r42Normal x})
  laplacian : ∀ x ∈ ball 0 (74/100) ∩ {x | 0 < plateHeight r42Normal x}, (Δ u) x = 0
  normalized : HasDerivAt
    (fun s : ℝ ↦ oddHalfBallData (plateReflection r42Normal) (plateHeight r42Normal) u
      (s • r42Normal)) 1 0

theorem r42_chartOldProfile_data (Q : OctadicPlacement) {D : Set Space}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    {H : ℝ} (hLower : ∀ x ∈ D, -H ≤ planarHeight x)
    (hCont : Continuous (planarFluxPotential D))
    (hFlat : r42ChartDomain Q D ∩ closedBall 0 (74/100) =
      upperHalfSpace 2 ∩ closedBall 0 (74/100))
    {lam : ℝ} (hlam : 0 < lam)
    (hRight : HasDerivWithinAt
      (fun z : ℝ ↦ planarFluxPotential D (Q.center + z • r42ChartNormal Q)) lam (Ici 0) 0) :
    R42FlatOldSiteData (r42ChartOldProfile Q D (octadicScale Q.exponent * lam)) := by
  let t := octadicScale Q.exponent
  let ν := r42ChartNormal Q
  let u := oldSiteProfile D Q.center t (t * lam)
  have ht : 0 < t := octadicScale_pos _
  have hWorld := r42_chart_world_flat Q hFlat
  obtain ⟨hc,h0,hz,hs,hl⟩ := oldSiteProfile_flat_data hD hUpper hLower hCont ht
    (mul_pos ht hlam) hWorld
  have hNorm := oldSiteProfile_normalizes_of_rightDerivative (r42_chartNormal_norm Q) ht hlam
    hRight hc h0 hz hs hl
  have hMap : MapsTo Q.frame (ball 0 (74/100) ∩ {x | 0 < plateHeight r42Normal x})
      (ball 0 (74/100) ∩ {x | 0 < plateHeight ν x}) := by
    intro x hx
    have hB : Q.frame x ∈ ball 0 (74/100) := by
      rw [mem_ball, dist_zero_right, Q.frame.norm_map]
      simpa only [mem_ball, dist_zero_right] using hx.1
    refine ⟨hB, ?_⟩
    change 0 < plateHeight (r42ChartNormal Q) (Q.frame x)
    rw [r42_frame_plateHeight]
    exact hx.2
  refine ⟨hc.comp Q.frame.continuous, fun _ ↦ h0 _, fun x hx ↦ hz _ ?_,
    hs.comp Q.frame.toContinuousLinearEquiv.contDiff.contDiffOn hMap, ?_, ?_⟩
  · rwa [r42_frame_plateHeight]
  · intro x hx
    have hEq : r42ChartOldProfile Q D (t * lam) = u ∘ affineFaceChart (0 : Space) Q.frame := by
      funext y
      simp [r42ChartOldProfile, u, t]
    rw [hEq, laplacian_comp_affineFaceChart]
    simpa only [affineFaceChart_apply, zero_add] using hl _ (hMap hx)
  · have hEq : (fun z : ℝ ↦ r42ChartOddOld Q D lam (z • r42Normal)) =
        (fun z : ℝ ↦ oddHalfBallData (plateReflection ν) (plateHeight ν) u (z • ν)) := by
      funext z
      rw [r42_chartOddOld_equivariant, map_smul]
      rfl
    change HasDerivAt (fun z : ℝ ↦ r42ChartOddOld Q D lam (z • r42Normal)) 1 0
    rw [hEq]
    exact hNorm

theorem r42_chart_inwardDerivative_exists (Q : OctadicPlacement) {D : Set Space}
    (hD : IsOpen D) (hConn : IsConnected D) (hUpper : upperHalfSpace 2 ⊆ D)
    {H : ℝ} (hLower : ∀ x ∈ D, -H ≤ planarHeight x)
    (hCont : Continuous (planarFluxPotential D))
    (hFlat : r42ChartDomain Q D ∩ closedBall 0 (74/100) =
      upperHalfSpace 2 ∩ closedBall 0 (74/100)) :
    ∃ lam : ℝ, 0 < lam ∧ HasDerivWithinAt
      (fun s : ℝ ↦ planarFluxPotential D (Q.center + s • r42ChartNormal Q)) lam (Ici 0) 0 :=
  exists_positive_physical_inwardDerivative hD hConn hUpper hLower hCont Q.center
    (r42ChartNormal Q) (r42_chartNormal_norm Q) (octadicScale_pos _) (r42_chart_world_flat Q hFlat)

theorem R42FlatOldSiteData.odd_harmonic {u : Space → ℝ} (data : R42FlatOldSiteData u) :
    HarmonicOnNhd (oddHalfBallData (plateReflection r42Normal) (plateHeight r42Normal) u)
        (ball 0 (74/100)) ∧
      ContDiffOn ℝ ∞ (oddHalfBallData (plateReflection r42Normal) (plateHeight r42Normal) u)
        (ball 0 (74/100)) :=
  harmonicOnNhd_contDiffOn_oddHalfBallData (by norm_num)
    ((EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 2)
    data.continuous data.nonneg data.zero data.smooth data.laplacian

#print axioms r42_chart_laplacian
#print axioms r42_chart_gradientWithin
#print axioms r42_chartPotential_data
#print axioms r42_chartOldProfile_data
#print axioms r42_chart_inwardDerivative_exists
#print axioms R42FlatOldSiteData.odd_harmonic

end

end ABG4.Periodic
