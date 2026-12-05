module

public import ABG4.RellichR42CartesianEnergy
public import ABG4.RellichR42SiteTrace

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalPotentialCorrection ABG4.RoundedGenerator
open ABG4.PhysicalStage ABG4.ReflectedKernel ABG4.Rellich ABG4.TaperedGenerator
open Filter Function Harmonic InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Gradient Laplacian Topology

noncomputable section

/-- Translation of the finite affine graph cells in their horizontal plane.
The local affine linear parts are unchanged. -/
def r42TranslatedProfile (P : CapProfile) (b : Ambient 2) : CapProfile where
  cellCount := P.cellCount
  cell i := (b + ·) ⁻¹' P.cell i
  affineHeight i := (P.affineHeight i).comp (AffineEquiv.constVAdd ℝ (Ambient 2) b).toAffineMap
  closedCell i := (P.closedCell i).preimage (continuous_const.add continuous_id)
  covers := by
    rw [← preimage_iUnion, P.covers, preimage_univ]
  agree i j x hi hj := P.agree i j (b+x) hi hj
  downward i x hi := P.downward i (b+x) hi

@[simp] theorem r42TranslatedProfile_height (P : CapProfile) (b x : Ambient 2) :
    (r42TranslatedProfile P b).height x = P.height (b+x) := by
  obtain ⟨i,hi⟩ := P.exists_cell (b+x)
  rw [(r42TranslatedProfile P b).height_eq (i := i) hi, P.height_eq hi]
  rfl

theorem r42TranslatedProfile_lipschitz (P : CapProfile) (b : Ambient 2)
    (hLip : LipschitzWith 1 P.height) :
    LipschitzWith 1 (r42TranslatedProfile P b).height := by
  have h : (r42TranslatedProfile P b).height = P.height ∘ (b + ·) := by
    funext x
    exact r42TranslatedProfile_height P b x
  rw [h]
  simpa only [mul_one] using hLip.comp (isometry_add_left b).lipschitzWith

theorem r42TranslatedProfile_slope (P : CapProfile) (b : Ambient 2)
    (hSlope : ∀ i, ‖(P.affineHeight i).linear.toContinuousLinearMap‖ ≤ 1)
    (i : Fin (r42TranslatedProfile P b).cellCount) :
    ‖((r42TranslatedProfile P b).affineHeight i).linear.toContinuousLinearMap‖ ≤ 1 := by
  simpa [r42TranslatedProfile, AffineMap.comp_linear, AffineEquiv.constVAdd] using hSlope i

/-- The phase chart translated before mapping into orthonormal Euclidean
site coordinates. It preserves ordinary three-dimensional volume. -/
def r42TranslatedCartesianChart (s : Phase) : (Phase × ℝ) ≃ᵐ Space :=
  (MeasurableEquiv.addLeft (s,0)).trans r42CartesianMeasurableEquiv.symm

private theorem r42TranslatedCartesianChart_apply_add (s : Phase) (w : Phase × ℝ) :
    r42TranslatedCartesianChart s w = rellichCartesianPoint ((s,0)+w) := rfl

@[simp] theorem r42TranslatedCartesianChart_apply (s : Phase) (w : Phase × ℝ) :
    r42TranslatedCartesianChart s w = rellichCartesianPoint (s+w.1,w.2) := by
  change rellichCartesianPoint ((s,0)+w) = _
  obtain ⟨p,z⟩ := w
  simp only [Prod.mk_add_mk, zero_add]

theorem r42TranslatedCartesianChart_eq_add (s : Phase) (w : Phase × ℝ) :
    r42TranslatedCartesianChart s w =
      r42Plate (rellichHorizontalPoint s) + rellichCartesianPoint w := by
  calc
    _ = r42TracePoint (rellichHorizontalPoint (s+w.1)) w.2 :=
      (r42TranslatedCartesianChart_apply s w).trans (r42TracePoint_cartesian _ _).symm
    _ = r42Plate (rellichHorizontalPoint s) + r42TracePoint (rellichHorizontalPoint w.1) w.2 := by
      simp only [r42TracePoint, map_add, add_assoc]
    _ = _ := by rw [r42TracePoint_cartesian]


theorem measurePreserving_r42TranslatedCartesianChart (s : Phase) :
    MeasurePreserving (r42TranslatedCartesianChart s) volume volume := by
  have hC : MeasurePreserving r42CartesianMeasurableEquiv volume volume :=
    measurePreserving_cartCoordinates
  rw [show (r42TranslatedCartesianChart s : Phase × ℝ → Space) =
    (r42Plate (rellichHorizontalPoint s) + ·) ∘ r42CartesianMeasurableEquiv.symm from
    funext (r42TranslatedCartesianChart_eq_add s)]
  exact (measurePreserving_add_left volume (r42Plate (rellichHorizontalPoint s))).comp hC.symm

private theorem r42_cartPartial_shift (s : Phase) (v : Phase × ℝ → ℝ) (i : Fin 3) (w : Phase × ℝ) :
    cartPartial (fun x : Phase × ℝ ↦ v ((s,0)+x)) i w =
      cartPartial v i ((s,0)+w) := by
  rw [cartPartial, fderiv_comp_add_left]
  rfl

theorem r42_cartGradSq_shift (s : Phase) (v : Phase × ℝ → ℝ) (w : Phase × ℝ) :
    cartGradSq (fun x : Phase × ℝ ↦ v ((s,0)+x)) w = cartGradSq v ((s,0)+w) := by
  simp only [cartGradSq, r42_cartPartial_shift]

theorem r42_cartLaplacian_shift (s : Phase) (v : Phase × ℝ → ℝ) (w : Phase × ℝ) :
    cartLaplacian (fun x : Phase × ℝ ↦ v ((s,0)+x)) w = cartLaplacian v ((s,0)+w) := by
  unfold cartLaplacian
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show cartPartial (fun x : Phase × ℝ ↦ v ((s,0)+x)) i =
    fun x ↦ cartPartial v i ((s,0)+x) from funext (r42_cartPartial_shift s v i)]
  exact r42_cartPartial_shift s (cartPartial v i) i w

theorem r42_rellichTraceGradSq_shift (s : Phase) (P : Phase → ℝ)
    (v : Phase × ℝ → ℝ) (p : Phase) :
    rellichTraceGradSq (fun x ↦ P (s+x)) (fun x : Phase × ℝ ↦ v ((s,0)+x)) p =
      rellichTraceGradSq P v (s+p) := by
  have he : rellichGraphTrace (fun x ↦ P (s+x)) (fun x : Phase × ℝ ↦ v ((s,0)+x)) =
      fun x ↦ rellichGraphTrace P v (s+x) := by
    funext x
    simp only [rellichGraphTrace, Prod.mk_add_mk, zero_add]
  unfold rellichTraceGradSq
  rw [he]
  simp only [rellichSlopeSq, fderiv_comp_add_left]

private theorem r42_shifted_integral_le_of_ambient (s : Phase)
    {K : Set (Phase × ℝ)} {Q : Set Space} {f : Space → ℝ}
    (hQ : r42TranslatedCartesianChart s '' K ⊆ Q)
    (hI : IntegrableOn f Q) (hPos : ∀ y, 0 ≤ f y) :
    (∫ w in K, f (r42TranslatedCartesianChart s w)) ≤ ∫ y in Q, f y := by
  rw [← (measurePreserving_r42TranslatedCartesianChart s).setIntegral_image_emb
    (r42TranslatedCartesianChart s).measurableEmbedding]
  exact setIntegral_mono_set hI (Eventually.of_forall hPos) (Eventually.of_forall hQ)

private theorem r42_positiveCapRestrict_eq_open {P : Phase → ℝ} (hP : Continuous P)
    (L M : ℝ) {ψ : Phase × ℝ → ℝ} :
    volume.restrict (rellichActiveCap P L M ψ) =
      volume.restrict (rellichOpenCap P L M ∩ tsupport ψ) := by
  rw [rellichActiveCap, inter_comm, ← Measure.restrict_restrict (isClosed_tsupport ψ).measurableSet,
    restrict_rellichGraphCap_eq_open hP, Measure.restrict_restrict (isClosed_tsupport ψ).measurableSet,
    inter_comm]

private theorem r42_comparator_cartLaplacian (G : Space → ℝ) (hG : ContDiff ℝ 2 G)
    (s : Phase) (w : Phase × ℝ) :
    cartLaplacian (G ∘ r42TranslatedCartesianChart s) w =
      (Δ G) (r42TranslatedCartesianChart s w) := by
  let u := G ∘ rellichCartesianPoint
  let y := r42TranslatedCartesianChart s w
  have hh : G ∘ (r42TranslatedCartesianChart s : Phase × ℝ → Space) =
      fun x : Phase × ℝ ↦ u ((s,0)+x) := by
    funext x
    simp only [Function.comp_apply, r42TranslatedCartesianChart_apply_add, u]
  have hC : cartCoordinates y = (s,0)+w := by
    simp only [y, r42TranslatedCartesianChart_apply_add, cartCoordinates_rellichCartesianPoint]
  have hU : ContDiff ℝ 2 u := hG.comp (contDiff_rellichCartesianPoint.of_le (by simp))
  have he : u ∘ cartCoordinates = G := by
    funext x
    simp only [u, Function.comp_apply, rellichCartesianPoint_cartCoordinates]
  rw [hh, r42_cartLaplacian_shift, ← hC, cartLaplacian_eq_laplacian hU, he]

/-- Ambient centered forcing controls a shifted square cap with the exact
unit Jacobian of its chart. Only the active fluid interior is measured. -/
theorem r42_shifted_cap_forcing_of_centered_window
    {P : Phase → ℝ} (hP : Continuous P) (s : Phase) (L M : ℝ) (ψ : Phase × ℝ → ℝ)
    {G : Space → ℝ} (hG : ContDiff ℝ 2 G) {Ω : Set Space}
    (hΩ : ∀ w ∈ rellichOpenCap P L M ∩ tsupport ψ, r42TranslatedCartesianChart s w ∈ Ω)
    (hInt : IntegrableOn (fun y ↦ ((Δ G) y)^2) Ω) {F : ℝ}
    (hF : (∫ y in Ω, ((Δ G) y)^2) ≤ F) :
    (∫ w in rellichActiveCap P L M ψ, (cartLaplacian (G ∘ r42TranslatedCartesianChart s) w)^2) ≤ F := by
  rw [r42_positiveCapRestrict_eq_open hP L M]
  simp only [r42_comparator_cartLaplacian G hG s]
  exact (r42_shifted_integral_le_of_ambient s (image_subset_iff.mpr hΩ)
    hInt (fun _ ↦ sq_nonneg _)).trans hF

/-- The same centered-to-cap transfer for the ambient physical residual
gradient, with no separate assumption on energy on the bottom itself. -/
theorem r42_shifted_cap_bulk_of_centered_window
    {P : Phase → ℝ} (hP : Continuous P) (s : Phase) (L M : ℝ) (ψ : Phase × ℝ → ℝ)
    {v : Space → ℝ} {Ω : Set Space}
    (hΩ : ∀ w ∈ rellichOpenCap P L M ∩ tsupport ψ, r42TranslatedCartesianChart s w ∈ Ω)
    (hv : ∀ y ∈ Ω, DifferentiableAt ℝ v y)
    (hInt : IntegrableOn (fun y ↦ ‖∇ v y‖^2) Ω) {W : ℝ}
    (hW : (∫ y in Ω, ‖∇ v y‖^2) ≤ W) :
    (∫ w in rellichActiveCap P L M ψ, cartGradSq (v ∘ r42TranslatedCartesianChart s) w) ≤ W := by
  let K := rellichOpenCap P L M ∩ tsupport ψ
  have hK : MeasurableSet K := (isOpen_rellichOpenCap hP L M).measurableSet.inter
    (isClosed_tsupport ψ).measurableSet
  have hCart : v ∘ (r42TranslatedCartesianChart s : Phase × ℝ → Space) =
      fun x : Phase × ℝ ↦ (v ∘ rellichCartesianPoint) ((s,0)+x) := by
    funext x
    simp only [Function.comp_apply, r42TranslatedCartesianChart_apply_add]
  have he : EqOn (cartGradSq (v ∘ r42TranslatedCartesianChart s))
      (fun w ↦ ‖∇ v (r42TranslatedCartesianChart s w)‖^2) K := by
    intro w hw
    rw [hCart, r42_cartGradSq_shift]
    have hve := hv _ (hΩ _ hw)
    change cartGradSq (v ∘ rellichCartesianPoint) ((s,0)+w) =
      ‖∇ v (r42TranslatedCartesianChart s w)‖^2
    rw [r42TranslatedCartesianChart_apply_add] at hve ⊢
    exact cartGradSq_comp_cartesianPoint_eq_norm_gradient_at hve
  rw [r42_positiveCapRestrict_eq_open hP L M, setIntegral_congr_fun hK he]
  exact (r42_shifted_integral_le_of_ambient s (image_subset_iff.mpr hΩ)
    hInt (fun _ ↦ sq_nonneg _)).trans hW

#print axioms r42_shifted_cap_forcing_of_centered_window
#print axioms r42_shifted_cap_bulk_of_centered_window

theorem measurePreserving_r42_phaseShift (s : Phase) :
    MeasurePreserving (s + ·) (volume : Measure Phase) volume := by
  exact (measurePreserving_add_left (volume : Measure ℝ) s.1).prod
    (measurePreserving_add_left (volume : Measure ℝ) s.2)

private theorem r42_centered_shifted_height (P : CapProfile) (s p : Phase) :
    (r42TranslatedProfile P (rellichHorizontalPoint s)).height (rellichHorizontalPoint p) =
      P.height (rellichHorizontalPoint (s+p)) := by
  rw [r42TranslatedProfile_height, map_add]

set_option maxHeartbeats 1000000 in
/-- Tangential (U_1) on an arbitrary translated cap bottom. Here the
centered comparison extension agrees in ambient germs on the entire bottom. -/
theorem r42_actual_shifted_comparison_trace_of_centered_extension
    {D : Set Space} {o : Space} {t lam H L : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ y ∈ D, -H ≤ planarHeight y) (hCont : Continuous (planarFluxPotential D))
    (ht : 0 < t) (hlam : 0 < lam)
    (hOldGeometry : ∀ y, ‖y - o‖ ≤ (74/100 : ℝ) * t →
      (y ∈ D ↔ 0 < plateHeight r42Normal (y - o)))
    (hRight : HasDerivWithinAt (fun r : ℝ ↦ planarFluxPotential D (o + r • r42Normal))
      lam (Ici 0) 0)
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    (hRootSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5 : ℝ))
    (hRootVertical : ∀ x, (1/8 : ℝ) ≤ fieldVertical x (taperRoot d x))
    (hRise : RoundedRiseBudget (ABG4.RoundedGenerator.roundedNodeHeight (taperRoot d)))
    (s : Phase)
    {G : Space → ℝ}
    (hGerm : ∀ y, ‖y‖ ≤ 47/100 → G =ᶠ[𝓝 y] r42ComparisonField D o t lam)
    (hRadius : ∀ p ∈ rellichSquare L, ‖r42TranslatedCartesianChart s
      (p,(r42TranslatedProfile (profile d) (rellichHorizontalPoint s)).height
        (rellichHorizontalPoint p))‖ ≤ 47/100) :
    let P := (r42TranslatedProfile (profile d) (rellichHorizontalPoint s)).height ∘ rellichHorizontalPoint
    ∀ᵐ p ∂volume.restrict (rellichSquare L),
      rellichTraceGradSq P (G ∘ r42TranslatedCartesianChart s) p ≤ (Certificate.U₁ : ℝ)^2 := by
  let A := (s + ·) '' rellichSquare L
  let P := (profile d).height ∘ rellichHorizontalPoint
  let Pₛ := (r42TranslatedProfile (profile d) (rellichHorizontalPoint s)).height ∘ rellichHorizontalPoint
  let F := r42ComparisonField D o t lam
  have hA : MeasurableSet A :=
    (measurableEmbedding_addLeft s).measurableSet_image.mpr measurableSet_Icc
  have hPₛ : Pₛ = fun p ↦ P (s+p) := funext (r42_centered_shifted_height (profile d) s)
  have hR : ∀ q ∈ A, ‖rellichCartesianPoint (q,P q)‖ ≤ 47/100 := by
    rintro _ ⟨p,hp,rfl⟩
    simpa only [Pₛ, Function.comp_apply, r42_centered_shifted_height, P,
      r42TranslatedCartesianChart_apply] using hRadius p hp
  have hPre := r42_actual_comparison_trace_budget_on hD hUpper hLower hCont ht hlam
    hOldGeometry hRight d hT hRootSlope hRootVertical hRise hA hR
  have hAE := ((measurePreserving_r42_phaseShift s).restrict_image_emb
    (measurableEmbedding_addLeft s) (rellichSquare L)).quasiMeasurePreserving.ae hPre
  have hcP : Continuous Pₛ := (r42TranslatedProfile (profile d) _).continuous_height.comp
    rellichHorizontalPoint.continuous
  have hChart : Continuous (r42TranslatedCartesianChart s : Phase × ℝ → Space) := by
    rw [show (r42TranslatedCartesianChart s : Phase × ℝ → Space) =
      (r42Plate (rellichHorizontalPoint s) + ·) ∘ rellichCartesianPoint from
      funext (r42TranslatedCartesianChart_eq_add s)]
    exact (continuous_const.add continuous_id).comp contDiff_rellichCartesianPoint.continuous
  have hC : Continuous (fun p : Phase ↦ r42TranslatedCartesianChart s (p,Pₛ p)) :=
    hChart.comp (continuous_id.prodMk hcP)
  change ∀ᵐ p ∂volume.restrict (rellichSquare L),
      rellichTraceGradSq Pₛ (G ∘ r42TranslatedCartesianChart s) p ≤ _
  filter_upwards [hAE, ae_restrict_mem (μ := volume) (measurableSet_Icc : MeasurableSet (rellichSquare L))]
    with p hB hp
  have hE : rellichGraphTrace Pₛ (G ∘ r42TranslatedCartesianChart s) =ᶠ[𝓝 p]
      rellichGraphTrace Pₛ (F ∘ r42TranslatedCartesianChart s) :=
    hC.continuousAt.tendsto.eventually (hGerm _ (hRadius p hp))
  have he : rellichTraceGradSq Pₛ (G ∘ r42TranslatedCartesianChart s) p =
      rellichTraceGradSq Pₛ (F ∘ r42TranslatedCartesianChart s) p := by
    simp only [rellichTraceGradSq, rellichSlopeSq, hE.fderiv_eq]
  have hFshift : F ∘ (r42TranslatedCartesianChart s : Phase × ℝ → Space) =
      fun x : Phase × ℝ ↦ (F ∘ rellichCartesianPoint) ((s,0)+x) := by
    funext x
    simp only [Function.comp_apply, r42TranslatedCartesianChart_apply_add]
  rw [he, hPₛ, hFshift, r42_rellichTraceGradSq_shift]
  exact hB

#print axioms r42_actual_shifted_comparison_trace_of_centered_extension

set_option maxHeartbeats 1500000 in
/-- The normalized physical residual on any translated marked cap inside
radius .46 satisfies the full R42 square trace bound. Both interior
budgets come from the centered physical window. -/
theorem r42_actual_centered_site_rellich_trace
    {D E : Set Space} {o : Space} {t lam H L M : ℝ}
    (hD : IsOpen D) (hE : IsOpen E) (hDE : D ⊆ E)
    (hConnected : IsConnected E) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ y ∈ E, -H ≤ planarHeight y)
    (hContD : Continuous (planarFluxPotential D)) (hContE : Continuous (planarFluxPotential E))
    (hGraft : Bornology.IsBounded (E \ D)) (ht : 0 < t) (hlam : 0 < lam)
    (hTraceGeometry : ∀ y ∈ frontier D ∩ E,
      ‖y - o‖ ≤ (355/1000:ℝ)*t ∧ plateHeight r42Normal (y-o) = 0)
    (hOldGeometry : ∀ y, ‖y - o‖ ≤ (74/100 : ℝ) * t →
      (y ∈ D ↔ 0 < plateHeight r42Normal (y - o)))
    (hDepth : ∀ y ∈ E, ‖y - o‖ ≤ (39/100:ℝ)*t →
      -(2*epsilon*t) < plateHeight r42Normal (y-o))
    (hRight : HasDerivWithinAt (fun r : ℝ ↦ planarFluxPotential D (o + r • r42Normal))
      lam (Ici 0) 0)
    {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    (hRootSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5 : ℝ))
    (hRootVertical : ∀ x, (1/8 : ℝ) ≤ fieldVertical x (taperRoot d x))
    (hRise : RoundedRiseBudget (ABG4.RoundedGenerator.roundedNodeHeight (taperRoot d)))
    (hGraph : ∀ y ∈ ball 0 (469/1000:ℝ),
      y ∈ r42PostSiteDomain E o t ↔ (profile d).height (r42Horizontal y) < y 2)
    (s : Phase) (hL : 0 ≤ L) (hM : 0 < M)
    {ψ : Phase × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψTop : ∀ p ∈ rellichSquare L, ψ (p,M) = 0)
    (hψx : ∀ y z, ψ ((L,y),z) = 0 ∧ ψ ((0,y),z) = 0)
    (hψy : ∀ x z, ψ ((x,L),z) = 0 ∧ ψ ((x,0),z) = 0)
    (hArea : volume.real (rellichSquare L) ≤ 1) :
    let P := (r42TranslatedProfile (profile d) (rellichHorizontalPoint s)).height ∘ rellichHorizontalPoint
    (∀ w ∈ rellichGraphCap P L M, ‖r42TranslatedCartesianChart s w‖ ≤ 46/100) →
    (∀ w ∈ rellichGraphCap P L M, 0 ≤ ψ w ∧ ψ w ≤ 1) →
    (∀ w ∈ rellichActiveCap P L M ψ, Real.sqrt (cartGradSq ψ w) ≤ 512) →
    let A := rellichTraceWindow P L ψ
    let q := fun p ↦ cartGradSqWithin (rellichGraphCap P L M)
      (r42Residual D E o t lam ∘ r42TranslatedCartesianChart s) (p,P p)
    IntegrableOn q A ∧ IntegrableOn (fun p ↦ rellichGraphJacobian P p * q p) A ∧
      (∫ p in A, rellichGraphJacobian P p * q p) ≤ (Certificate.sqrtRellich : ℝ)^2 ∧
      (∫ p in A, q p) ≤ (Certificate.sqrtRellich : ℝ)^2 := by
  let P₀ := r42TranslatedProfile (profile d) (rellichHorizontalPoint s)
  let P := P₀.height ∘ rellichHorizontalPoint
  let K := rellichGraphCap P L M
  let B := rellichActiveCap P L M ψ
  let B₀ := rellichOpenCap P L M ∩ tsupport ψ
  let A := rellichTraceWindow P L ψ
  let C := r42TranslatedCartesianChart s
  let v := r42Residual D E o t lam ∘ C
  let o₀ := o+t • r42Plate (rellichHorizontalPoint s)
  let U := r42PostSitePotential E o₀ t lam
  let O := C ⁻¹' ball 0 (469/1000:ℝ)
  let Q := r42PostSiteDomain E o t ∩ closedBall 0 (46/100:ℝ)
  let R := r42PostSiteDomain E o t ∩ ball 0 (469/1000:ℝ)
  intro _ hRadius hψBounds hψGrad
  have hcP : Continuous P := P₀.continuous_height.comp rellichHorizontalPoint.continuous
  have hOldLower : ∀ y ∈ D, -H ≤ planarHeight y := fun y hy ↦ hLower y (hDE hy)
  obtain ⟨G,hG,hGerm⟩ :=
    exists_r42_centered_comparison_extension hD hUpper hOldLower hContD ht hlam hOldGeometry
  let g := G ∘ C
  have hCart : ContDiff ℝ 2 rellichCartesianPoint := contDiff_rellichCartesianPoint.of_le (by simp)
  have hC : ContDiff ℝ 2 C := by
    rw [show (C : Phase × ℝ → Space) = (r42Plate (rellichHorizontalPoint s) + ·) ∘ rellichCartesianPoint
      from funext (r42TranslatedCartesianChart_eq_add s)]
    exact contDiff_const.add hCart
  have hgc : ContDiff ℝ 2 g := hG.comp hC
  have hO : IsOpen O := isOpen_ball.preimage hC.continuous
  have hKO : K ⊆ O := by
    intro w hw
    change C w ∈ ball 0 (469/1000:ℝ)
    rw [mem_ball, dist_zero_right]
    exact (hRadius w hw).trans_lt (by norm_num)
  have hPhysical (w : Phase × ℝ) :
      o₀+t • rellichCartesianPoint w = o+t • C w := by
    rw [r42TranslatedCartesianChart_eq_add, smul_add, ← add_assoc]
  have hGraph₀ (w : Phase × ℝ) (hw : w ∈ O) :
      rellichCartesianPoint w ∈ r42PostSiteDomain E o₀ t ↔ P w.1 < w.2 := by
    obtain ⟨p,z⟩ := w
    have hDom : rellichCartesianPoint (p,z) ∈ r42PostSiteDomain E o₀ t ↔
        C (p,z) ∈ r42PostSiteDomain E o t := by
      simp only [r42PostSiteDomain, mem_preimage, hPhysical]
    rw [hDom, hGraph (C (p,z)) hw, r42TranslatedCartesianChart_apply,
      ← r42TracePoint_cartesian, r42TracePoint_horizontal, r42TracePoint_normal]
    rw [show P p = (profile d).height (rellichHorizontalPoint (s+p)) from
      r42_centered_shifted_height (profile d) s p]
  have hInterior (w : Phase × ℝ) (hw : w ∈ B₀) : C w ∈ Q := by
    have hK : w ∈ K := rellichOpenCap_subset P L M hw.1
    have hOld := hGraph₀ w (hKO hK)
    have hx := hOld.mpr hw.1.2.1
    have hx' : C w ∈ r42PostSiteDomain E o t := by
      change o₀+t • rellichCartesianPoint w ∈ E at hx
      change o+t • C w ∈ E
      rwa [hPhysical] at hx
    exact ⟨hx', by simpa only [mem_closedBall, dist_zero_right] using hRadius w hK⟩
  have hSub : Q ⊆ R := fun _ hy ↦ ⟨hy.1, closedBall_subset_ball (by norm_num) hy.2⟩
  have hTrace' := r42_actual_shifted_comparison_trace_of_centered_extension hD hUpper
    hOldLower hContD ht hlam hOldGeometry hRight d hT hRootSlope hRootVertical hRise s hGerm
    (fun p hp ↦ (hRadius (p,P p)
      ⟨hp,le_rfl,(P₀.height_nonpos _).trans hM.le⟩).trans (by norm_num))
  obtain ⟨hWI,hW⟩ := r42_actual_centered_bulk_energy hD hE hDE hConnected hUpper hLower hContD
    hContE hGraft o ht hlam hTraceGeometry hOldGeometry hDepth hRight d hT hRootSlope hRootVertical hGraph
  have hDiff (y : Space) (hy : y ∈ Q) : DifferentiableAt ℝ (r42Residual D E o t lam) y :=
    r42Residual_differentiableAt hE (hUpper.trans hDE) hLower hy.1 hG
      (hGerm y ((by simpa only [mem_closedBall,dist_zero_right] using hy.2 :
        ‖y‖ ≤ (46/100:ℝ)).trans (by norm_num)))
  have hWB := r42_shifted_cap_bulk_of_centered_window hcP s L M ψ hInterior hDiff hWI hW
  have hF := r42_actual_centered_forcing_budget hD hE hUpper hOldLower hContD ht hlam
    hOldGeometry hRight d hGraph hGerm
  have hFC : Continuous (Δ G) := by
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    exact continuous_finsetSum _ (fun i _ ↦
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Space) ℝ
        ![stdOrthonormalBasis ℝ Space i,stdOrthonormalBasis ℝ Space i]).continuous.comp
        (hG.continuous_iteratedFDeriv (by norm_num)))
  have hFI : IntegrableOn (fun y ↦ ((Δ G) y)^2) R :=
    ((hFC.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 (469/1000 : ℝ))).mono_set
      (inter_subset_right.trans ball_subset_closedBall)
  have hFB := r42_shifted_cap_forcing_of_centered_window hcP s L M ψ hG
    (fun w hw ↦ hSub (hInterior w hw)) hFI hF
  have hData : SiteHarmonicData (r42PostSiteDomain E o₀ t) U :=
    r42_siteHarmonicData hE hConnected (hUpper.trans hDE) hLower hContE o₀ ht hlam
  have hEq (w : Phase × ℝ) (hw : w ∈ K) : siteGraphCorrection U g =ᶠ[𝓝 w] -v := by
    have hGerm' := hC.continuous.continuousAt.tendsto.eventually
      (hGerm (C w) ((hRadius w hw).trans (by norm_num)))
    filter_upwards [hGerm'] with x hx
    change g x-U (rellichCartesianPoint x) = -v x
    change G (C x) = r42ComparisonField D o t lam (C x) at hx
    change G (C x)-U (rellichCartesianPoint x) = _
    rw [hx]
    simp only [U, v, Function.comp_apply, Pi.neg_apply, r42PostSitePotential, hPhysical,
      r42Residual, r42ComparisonField]
    ring
  have hBmeas : MeasurableSet B :=
    ((isCompact_rellichGraphCap hcP L M).inter_right (isClosed_tsupport ψ)).measurableSet
  have hWb' : (∫ w in B, cartGradSq (siteGraphCorrection U g) w) ≤ (Certificate.W : ℝ) := by
    refine Eq.trans_le (setIntegral_congr_fun hBmeas ?_) hWB
    intro w hw
    have hd := (hEq w hw.1).fderiv_eq (𝕜 := ℝ)
    rw [fderiv_neg] at hd
    simp only [cartGradSq, cartPartial, hd, neg_apply, neg_sq]
    rfl
  have hW₀ : 0 ≤ (Certificate.W : ℝ) := by
    exact_mod_cast (show 0 ≤ Certificate.W by decide +kernel)
  have hF₀ : 0 ≤ (Certificate.forcing : ℝ) := by
    exact_mod_cast (show 0 ≤ Certificate.forcing by decide +kernel)
  have hLip := r42TranslatedProfile_lipschitz (profile d) (rellichHorizontalPoint s)
    (taperedProfile_lipschitz_one_of_rise_budget d hRise)
  have hSlope := r42TranslatedProfile_slope (profile d) (rellichHorizontalPoint s)
    (taperedProfile_affineSlope_le_one_of_rise_budget d hRise)
  have hBound := capProfile_siteCorrection_R42_trace_bound_of_marked_slopes P₀
    hLip hSlope graphMollifier tendsto_rOut_graphMollifier hData
    hO hKO hGraph₀ hgc hL hM hψ hW₀ hF₀ hψTop hψx hψy hψBounds hψGrad hArea
    hTrace' hWb' hFB
  have hA : IsCompact A := isCompact_Icc.inter_left
    (isClosed_eq (hψ.continuous.comp (continuous_id.prodMk hcP)) continuous_const)
  let q := fun p : Phase ↦ cartGradSqWithin K (siteGraphCorrection U g) (p,P p)
  let q' := fun p : Phase ↦ cartGradSqWithin K v (p,P p)
  have hAE : q =ᵐ[volume.restrict A] q' := by
    filter_upwards [ae_uniqueDiffWithinAt_capProfile_traceWindow P₀ hLip hM ψ,
      ae_restrict_mem hA.measurableSet] with p hp hq
    have hw : (p,P p) ∈ K := ⟨hq.2,le_rfl,(P₀.height_nonpos _).trans hM.le⟩
    have hd := ((hEq _ hw).filter_mono nhdsWithin_le_nhds).fderivWithin_eq_of_mem (𝕜 := ℝ) hw
    rw [fderivWithin_neg hp] at hd
    simp only [q, q', cartGradSqWithin, hd, neg_apply, neg_sq]
    rfl
  have hWeighted : (fun p ↦ rellichGraphJacobian P p * q p) =ᵐ[volume.restrict A]
      (fun p ↦ rellichGraphJacobian P p * q' p) :=
    hAE.mono fun p hp ↦ congrArg (rellichGraphJacobian P p * ·) hp
  have hConst : 64 * ((Certificate.U₁ : ℝ)^2 + 512*(Certificate.W : ℝ) +
      2*Real.sqrt (Certificate.W : ℝ)*(Certificate.forcing : ℝ)) ≤
      (Certificate.sqrtRellich : ℝ)^2 := by
    obtain ⟨_,_,hSB,_,_,_,_,hWlt,hRlt,_⟩ := Certificate.positive_root_majorants
    have hSB' : 0 ≤ (Certificate.sqrtBulk : ℝ) := by exact_mod_cast hSB.le
    have hWlt' : (Certificate.W : ℝ) ≤ (Certificate.sqrtBulk : ℝ)^2 := by exact_mod_cast hWlt.le
    have hm := mul_le_mul_of_nonneg_right ((Real.sqrt_le_left hSB').mpr hWlt') hF₀
    have hRlt' : (Certificate.rellich : ℝ) ≤ (Certificate.sqrtRellich : ℝ)^2 := by
      exact_mod_cast hRlt.le
    refine le_trans ?_ hRlt'
    unfold Certificate.rellich
    push_cast
    norm_num
    linarith only [hm]
  obtain ⟨hqi,hqwi,hqwb,hqb⟩ := hBound
  exact ⟨hqi.congr hAE, hqwi.congr hWeighted,
    (integral_congr_ae hWeighted).symm.trans_le (hqwb.trans hConst),
    (integral_congr_ae hAE).symm.trans_le (hqb.trans hConst)⟩

#print axioms r42_actual_centered_site_rellich_trace

#print axioms r42TranslatedProfile_height
#print axioms measurePreserving_r42TranslatedCartesianChart
#print axioms r42_rellichTraceGradSq_shift

end

end ABG4.Periodic
