module

public import ABG4.ActualSerialSiteNearFlux
public import ABG4.ActualSerialSiteRemovedCore
public import ABG4.RellichR42OrientedPeriod
public import ABG4.SerialCoreNormalization

@[expose] public section

namespace ABG4.ActualSerialSiteCoreArea

open ActualSerialSiteNearFlux ActualSerialSiteNearGeometry ActualSerialSiteNormalization
open ActualSerialSiteRemovedCore ActualStageEntropyBalance Harmonic MeasureTheory Metric Periodic
open MixedPhaseGeometry PhysicalEdgeStrip PhysicalGroupFluxLaw PhysicalMixedLayout PhysicalStage
open ReflectedKernel Rellich RoundedGenerator
open SerialCoreNormalization Set SixFaces TaperedGenerator WidthAgeFlux
open scoped ContDiff ENNReal

noncomputable section

local notation "area" => (μHE[2] : Measure (Ambient 3))
local notation "strip" => r42Horizontal ⁻¹' projectedCore
local notation "f" => r42MarkedHorizontal r42MarkedShift

theorem r42MarkedHorizontal_image_core : f '' r42MarkedCore = projectedCore :=
  Set.image_preimage_eq _ (r42MarkedHorizontal_surjective _)

theorem flat_graph_eq_planeEmbed : r42ProfileGraph CapProfile.flat = planeEmbed := by
  funext x
  apply WithLp.ofLp_injective 2
  funext j
  fin_cases j <;>
    norm_num [r42ProfileGraph,r42TracePoint,CapProfile.flat_height,r42Plate,planeEmbed,
      EuclideanSpace.basisFun_apply,EuclideanSpace.single]
  · rw [show (1:Fin 3) = (1:Fin 2).castSucc from rfl, Fin.snoc_castSucc]
  · rw [show (2:Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]

theorem serialUnitCore_eq_flat_graph (v : Ambient 2 → ℝ) (n : ℕ) :
    serialUnitCore v n = r42ProfileGraph CapProfile.flat '' projectedCore := by
  rw [serialUnitCore, oldPlaneHit_eq_image, flat_graph_eq_planeEmbed]
  change (serialPlacement v n).chart ⁻¹' (((serialPlacement v n).chart ∘ planeEmbed) '' projectedCore) = _
  rw [image_comp, (serialPlacement v n).chart.injective.preimage_image]

private theorem changed_graph_inter_core {T : Phase → ℝ} (d : PeriodicGraphData T) (P : CapProfile) :
    (r42ProfileGraph P '' r42ChangedBase d) ∩ strip = r42ProfileGraph P '' projectedCore := by
  ext y
  constructor
  · rintro ⟨⟨x, _, rfl⟩, hx⟩
    refine ⟨x, ?_, rfl⟩
    simpa only [mem_preimage, r42ProfileGraph, r42TracePoint_horizontal] using hx
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, projectedCore_subset_changedBase d hx, rfl⟩, ?_⟩
    simpa only [mem_preimage, r42ProfileGraph, r42TracePoint_horizontal] using hx

/-- The two changed core surfaces are the full graphs on the same square. -/
theorem actual_serial_unit_core_surfaces {T : Phase → ℝ} (d : PeriodicGraphData T)
    (B : GeneratorBounds (taperRoot d)) (n : ℕ) :
    let Q := serialPlacement (taperRoot d) n
    (Q.chart ⁻¹' removedSurface B n) ∩ strip = serialUnitCore (taperRoot d) n ∧
    (Q.chart ⁻¹' replacementSurface B n) ∩ strip =
      (r42ProfileGraph (profile d) ∘ f) '' r42MarkedCore := by
  dsimp only
  rw [actual_serial_removed_unit_surface d B n, actual_serial_replacement_unit_surface d B n,
    changed_graph_inter_core d, changed_graph_inter_core d, serialUnitCore_eq_flat_graph,
    image_comp, r42MarkedHorizontal_image_core]
  exact ⟨rfl,rfl⟩

private theorem flat_graph_radius (x : Ambient 2) (hx : x ∈ projectedCore) :
    ‖r42ProfileGraph CapProfile.flat x‖ ≤ (355:ℝ)/1000 := by
  have hd : (0:ℝ) ≤ Certificate.d := by norm_num [Certificate.d,Certificate.a,Certificate.w]
  have hx₀ := (sq_le_sq₀ (abs_nonneg (x 0)) hd).mpr (abs_le.mpr hx.1)
  have hx₁ := (sq_le_sq₀ (abs_nonneg (x 1)) hd).mpr (abs_le.mpr hx.2)
  rw [sq_abs] at hx₀ hx₁
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [r42ProfileGraph,CapProfile.flat_height,r42TracePoint_norm_sq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  have h : 2*(Certificate.d:ℝ)^2 ≤ ((355:ℝ)/1000)^2 := by norm_num [Certificate.d,Certificate.a,Certificate.w]
  linarith only [hx₀,hx₁,h]

private theorem flat_graph_lipschitz : LipschitzWith 1 CapProfile.flat.height := by
  rw [show CapProfile.flat.height = fun _ ↦ 0 from funext CapProfile.flat_height]
  exact LipschitzWith.const' 0

private theorem flat_graph_jacobian (x : Ambient 2) : r42ProfileJacobian CapProfile.flat x = 1 := by
  rw [r42ProfileJacobian, show CapProfile.flat.height = fun _ ↦ 0 from funext CapProfile.flat_height]
  norm_num [fderiv_const]

private theorem flat_graph_measure :
    MeasurePreserving (r42ProfileGraph CapProfile.flat) (volume.restrict projectedCore)
      ((area).restrict (r42ProfileGraph CapProfile.flat '' projectedCore)) := by
  refine ⟨(measurableEmbedding_r42ProfileGraph _).measurable, ?_⟩
  rw [r42_profile_area_restrict_eq_map CapProfile.flat flat_graph_lipschitz measurableSet_projectedCore]
  simp only [flat_graph_jacobian, ENNReal.ofReal_one]
  change _ = ((volume.restrict projectedCore).withDensity (1 : Ambient 2 → ℝ≥0∞)).map _
  rw [withDensity_one]

private theorem marked_core_measure : MeasurePreserving f (volume.restrict r42MarkedCore)
    (volume.restrict projectedCore) := by
  have hMap := (measurePreserving_r42MarkedHorizontal r42MarkedShift).restrict_image_emb
    (measurableEmbedding_r42MarkedHorizontal _) r42MarkedCore
  rwa [r42MarkedHorizontal_image_core] at hMap

/-- On the translated phase square, the old normalized density is the
conormal of the actual reflected old potential. -/
theorem actual_serial_unit_core_old_density {T : Phase → ℝ} (d : PeriodicGraphData T)
    (B : GeneratorBounds (taperRoot d)) (n : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hData : let Q := serialPlacement (taperRoot d) n
      R42FlatOldSiteData (r42ChartOldProfile Q (stage B 1 n) (octadicScale Q.exponent*lam))) :
    let Q := serialPlacement (taperRoot d) n
    let U := r42ChartOddOld Q (stage B 1 n) lam
    (fun p ↦ unitSiteDensity B Q lam n (r42ProfileGraph CapProfile.flat (f p)))
      =ᵐ[volume.restrict r42MarkedCore] fun p ↦ r42Alpha U (f p) := by
  let P := r42ProfileGraph CapProfile.flat
  let A := P '' projectedCore
  let Q := serialPlacement (taperRoot d) n
  let U := r42ChartOddOld Q (stage B 1 n) lam
  have hA : MeasurableSet A := (measurableEmbedding_r42ProfileGraph _).measurableSet_image.mpr
    measurableSet_projectedCore
  have hR : A ⊆ closedBall 0 (42/100:ℝ) := by
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact (flat_graph_radius x hx).trans (by norm_num)
  have hPlane (y : Ambient 3) (hy : y ∈ A) : y 2 = 0 := by
    obtain ⟨x,_,rfl⟩ := hy
    change r42ProfileGraph CapProfile.flat x 2 = 0
    rw [r42ProfileGraph,r42TracePoint_normal,CapProfile.flat_height]
  have hEq := flat_graph_measure.quasiMeasurePreserving.ae
    (actual_serial_old_near_plate_density_eq d B n hlam hData hA hR hPlane)
  have hPoint : ∀ᵐ x ∂(volume.restrict projectedCore),
      unitSiteDensity B Q lam n (P x) = r42Alpha U x := by
    filter_upwards [hEq, ae_restrict_mem measurableSet_projectedCore] with x hx hxC
    let y := P x
    have hRadius := flat_graph_radius x hxC
    have hy : y ∈ ball (0 : Ambient 3) (74/100:ℝ) := by
      rw [mem_ball,dist_zero_right]
      exact hRadius.trans_lt (by norm_num)
    have hy0 : plateHeight r42Normal y = 0 :=
      (r42_normal_height y).trans (hPlane y ⟨x,hxC,rfl⟩)
    have hSmooth : ContDiffOn ℝ (∞ : ℕ∞ω) U (ball 0 (74/100)) := hData.odd_harmonic.2
    have hDiff := ((hSmooth y hy).contDiffAt
      (isOpen_ball.mem_nhds hy)).differentiableAt (by norm_num : (∞ : ℕ∞ω) ≠ 0)
    have hFD : HasFDerivAt U (fderiv ℝ U y) (y+(0:ℝ) • r42Normal) := by
      simpa only [zero_smul,add_zero] using hDiff.hasFDerivAt
    have hLine : HasDerivAt (fun s : ℝ ↦ y+s • r42Normal) r42Normal 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const r42Normal).const_add y
    have hDeriv := (hFD.comp_hasDerivAt 0 hLine).deriv
    change deriv (fun s : ℝ ↦ U (y+s • r42Normal)) 0 = fderiv ℝ U y r42Normal at hDeriv
    have hPos := (oddHalfBallData_normal_bounds_at_47_100_and_355_1000 r42Normal_norm
      hData.continuous hData.nonneg hData.zero hData.smooth hData.laplacian hData.normalized).2
      y hRadius hy0
    change (1/16:ℝ) ≤ deriv (fun s : ℝ ↦ U (y+s • r42Normal)) 0 at hPos
    change unitSiteDensity B Q lam n y = max 0 (deriv (fun s : ℝ ↦ U (y+s • r42Normal)) 0) at hx
    rw [hx, max_eq_right ((by norm_num : (0:ℝ) ≤ 1/16).trans hPos), hDeriv]
    rw [show y = r42Plate x by simp [y,P,r42ProfileGraph,CapProfile.flat_height,r42TracePoint]]
    rfl
  exact marked_core_measure.quasiMeasurePreserving.ae hPoint

/-- Integral and integrability transport on the actual old core. -/
theorem actual_serial_old_core_transport {T : Phase → ℝ} (d : PeriodicGraphData T)
    (B : GeneratorBounds (taperRoot d)) (n : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (hData : let Q := serialPlacement (taperRoot d) n
      R42FlatOldSiteData (r42ChartOldProfile Q (stage B 1 n) (octadicScale Q.exponent*lam)))
    (g : ℝ → ℝ) :
    let Q := serialPlacement (taperRoot d) n
    let C := serialUnitCore (taperRoot d) n
    let old := unitSiteDensity B Q lam n
    let a := fun p ↦ r42PhaseAlphaOf (r42ChartOddOld Q (stage B 1 n) lam) (r42MarkedShift+p)
    ((∫ y in C, g (old y) ∂(area)) = ∫ p in r42MarkedCore, g (a p)) ∧
      (IntegrableOn (g ∘ old) C (area) ↔ IntegrableOn (g ∘ a) r42MarkedCore) := by
  intro Q C old a
  let F := r42ProfileGraph CapProfile.flat ∘ f
  have hEmb : MeasurableEmbedding F := (measurableEmbedding_r42ProfileGraph _).comp
    (measurableEmbedding_r42MarkedHorizontal _)
  have hMap : MeasurePreserving F (volume.restrict r42MarkedCore) ((area).restrict C) := by
    rw [show C = r42ProfileGraph CapProfile.flat '' projectedCore from serialUnitCore_eq_flat_graph _ _]
    exact flat_graph_measure.comp marked_core_measure
  have hEq : (g ∘ old) ∘ F =ᵐ[volume.restrict r42MarkedCore] g ∘ a :=
    (actual_serial_unit_core_old_density d B n hlam hData).mono fun _ hp ↦ congrArg g hp
  constructor
  · change (∫ y, (g ∘ old) y ∂(area).restrict C) = ∫ p, (g ∘ a) p ∂volume.restrict r42MarkedCore
    rw [← hMap.map_eq, hEmb.integral_map]
    exact integral_congr_ae hEq
  · unfold IntegrableOn
    rw [← hMap.integrable_comp_emb hEmb]
    exact integrable_congr hEq

theorem r42SerialMarkedDensity_eq_profileGraph {T : Phase → ℝ} (d : PeriodicGraphData T)
    (B : GeneratorBounds (taperRoot d)) (n : ℕ) (lam : ℝ) (p : Phase) :
    r42SerialMarkedDensity d B n lam p =
      unitSiteDensity B (serialPlacement (taperRoot d) n) lam (n+1) (r42ProfileGraph (profile d) (f p)) := by
  simp only [r42SerialMarkedDensity, Function.comp_apply, r42TranslatedCartesianChart_apply,
    ← r42TracePoint_cartesian, r42ProfileGraph, r42TranslatedProfile_height, ← map_add, r42MarkedHorizontal]

/-- Integral and integrability transport on the actual rounded core. -/
theorem actual_serial_new_core_transport {T : Phase → ℝ} (d : PeriodicGraphData T)
    (B : GeneratorBounds (taperRoot d)) (n : ℕ) (lam : ℝ) (g : ℝ → ℝ) :
    let Q := serialPlacement (taperRoot d) n
    let C := (Q.chart ⁻¹' replacementSurface B n) ∩ strip
    let new := unitSiteDensity B Q lam (n+1)
    let J := rellichGraphJacobian
      ((r42TranslatedProfile (profile d) (rellichHorizontalPoint r42MarkedShift)).height ∘ rellichHorizontalPoint)
    let q := r42SerialMarkedDensity d B n lam
    ((∫ y in C, g (new y) ∂(area)) = ∫ p in r42MarkedCore, J p*g (q p)) ∧
      (IntegrableOn (g ∘ new) C (area) ↔ IntegrableOn (fun p ↦ J p*g (q p)) r42MarkedCore) := by
  intro Q C new J q
  rw [show C = (r42ProfileGraph (profile d) ∘ f) '' r42MarkedCore from
    (actual_serial_unit_core_surfaces d B n).2]
  have hI := r42_marked_profile_integral (profile d) (r42Rounded_lipschitz d B)
    r42MarkedShift measurableSet_r42MarkedCore (g ∘ new)
  have hM := r42_marked_profile_integrable_iff (profile d) (r42Rounded_lipschitz d B)
    r42MarkedShift measurableSet_r42MarkedCore (g ∘ new)
  exact ⟨by simpa only [q, new, Q, r42SerialMarkedDensity_eq_profileGraph, Function.comp_apply] using hI,
    by simpa only [q, new, Q, r42SerialMarkedDensity_eq_profileGraph, Function.comp_apply] using hM⟩

end

end ABG4.ActualSerialSiteCoreArea
