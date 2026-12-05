module

public import ABG4.WidthAgeGeometry
public import ABG4.PhysicalCoarseAge
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace ABG4.WidthAgeFlux
open Set Metric Filter MeasureTheory Harmonic PhysicalStage PhysicalAge WidthAgeGeometry
  PhysicalCoarseAge RoundedGenerator OrientedFacetWindows OrganizedSites SixFaces
open scoped ENNReal

private def xy (x : Ambient 2) : ℝ × ℝ := (x.ofLp 0, x.ofLp 1)

private theorem xy_volumePreserving : MeasurePreserving xy volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private theorem square_eq (r : ℝ) : square r = xy ⁻¹' (Icc (-r) r ×ˢ Icc (-r) r) := by
  ext x
  simp [square, xy, Fin.forall_fin_two, abs_le]
  tauto

theorem measurableSet_square (r : ℝ) : MeasurableSet (square r) := by
  rw [square_eq]
  exact xy_volumePreserving.measurable (measurableSet_Icc.prod measurableSet_Icc)

theorem volume_square {r : ℝ} (hr : 0 ≤ r) : volume (square r) = ENNReal.ofReal (4*r^2) := by
  rw [square_eq, xy_volumePreserving.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    Measure.prod_prod, Real.volume_Icc]
  rw [← ENNReal.ofReal_mul (show 0 ≤ r - -r by linarith)]
  congr 1
  ring

theorem square_norm_sq {r : ℝ} (_hr : 0 ≤ r) {x : Ambient 2} (hx : x ∈ square r) :
    ‖x‖^2 ≤ 2*r^2 := by
  have h0 := pow_le_pow_left₀ (abs_nonneg _) (hx 0) 2
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (hx 1) 2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [sq_abs] at h0 h1
  linarith only [h0, h1]

private theorem square_mono {a b : ℝ} (h : a ≤ b) : square a ⊆ square b :=
  fun _ hx i => (hx i).trans h

/-- The collar losses are paid by the actual square annuli, with area
differences and the upper density bound 6. -/
theorem collar_group_mass (ν : Measure (Ambient 3)) [IsProbabilityMeasure ν]
    (hv : ∀ᵐ v ∂ν, ‖v‖ ≤ 1) {r R : ℝ} (hr : 0 ≤ r) (hle : r ≤ R)
    (hPad : R ≤ 1/2+(Certificate.eta : ℝ)) :
    (∫ x in square R \ square r, groupDensity ν x) ≤ 24*(R^2-r^2) := by
  have hR := hr.trans hle
  have hS := MeasurableSet.diff (measurableSet_square R) (measurableSet_square r)
  have hFin : volume (square R) ≠ ⊤ := by
    rw [volume_square hR]
    exact ENNReal.ofReal_ne_top
  have hSmallFin : volume (square r) ≠ ⊤ := by
    rw [volume_square hr]
    exact ENNReal.ofReal_ne_top
  have hFin' : volume (square R \ square r) ≠ ⊤ :=
    ne_top_of_le_ne_top hFin (measure_mono sdiff_subset)
  have hX : ∀ x ∈ square R \ square r, ‖x‖^2 ≤ 2*(1/2+(Certificate.eta : ℝ))^2 := by
    intro x hx
    exact square_norm_sq (hR.trans hPad) (square_mono hPad hx.1)
  have h := groupDensity_outer_mass ν hv hS hFin' hX
  rw [measureReal_def, measure_sdiff (square_mono hle) (measurableSet_square r).nullMeasurableSet
    hSmallFin,
    volume_square hR, volume_square hr, ENNReal.toReal_sub_of_le
      (ENNReal.ofReal_le_ofReal (by nlinarith [pow_le_pow_left₀ hr hle 2])) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h
  linarith only [h]

private theorem ring_frame_quarterTurn (r : Fin 4) (x : Ambient 2) :
    ringP (r+1) (quarterTurn x) = ringP r x ∧ ringQ (r+1) (quarterTurn x) = ringQ r x := by
  have h0 : (quarterTurn x).ofLp 0 = -(x.ofLp 1) := rfl
  have h1 : (quarterTurn x).ofLp 1 = x.ofLp 0 := rfl
  fin_cases r <;> norm_num [ringP, ringQ, xCoord, yCoord, h0, h1, Fin.isValue, Fin.reduceAdd]

private theorem ringCell_quarterTurn (r : Fin 4) (b : Bool) :
    quarterTurn ⁻¹' ringCell (r+1,b) = ringCell (r,b) := by
  ext x
  obtain ⟨hP,hQ⟩ := ring_frame_quarterTurn r x
  change quarterTurn x ∈ ringCell (r+1,b) ↔ x ∈ ringCell (r,b)
  simp only [ringCell, mem_ofPred_eq, ringDiagonal, hP, hQ]

private theorem ring_frontier_quarterTurn (r : Fin 4) (b : Bool) :
    quarterTurn ⁻¹' frontier (ringCell (r+1,b)) = frontier (ringCell (r,b)) := by
  change quarterTurn.toHomeomorph ⁻¹' frontier _ = frontier _
  rw [quarterTurn.toHomeomorph.preimage_frontier]
  exact congrArg frontier (ringCell_quarterTurn r b)

/-- Fourfold averaging applies on the actual marked inner bands since
rotating the cell and its own frontier preserves both conditions. -/
theorem quarterTurn_ringInnerBand (r : ℝ) :
    quarterTurn ⁻¹' ringInnerBand r = ringInnerBand r := by
  ext x
  constructor
  · intro h
    obtain ⟨⟨i,b⟩, hi, hEdge⟩ := mem_iUnion.mp h
    obtain ⟨y, hy⟩ := mem_iUnion.mp hEdge
    have hEq : (i-1)+1 = i := sub_add_cancel _ _
    have hx : x ∈ ringCell (i-1,b) := by
      rw [← ringCell_quarterTurn, hEq]
      exact hi
    have hy' : quarterTurn.symm y ∈ frontier (ringCell (i-1,b)) := by
      rw [← ring_frontier_quarterTurn, hEq]
      change quarterTurn (quarterTurn.symm y) ∈ frontier (ringCell (i,b))
      simpa only [LinearIsometryEquiv.apply_symm_apply] using y.property
    exact mem_iUnion.mpr ⟨(i-1,b), hx, mem_iUnion.mpr
      ⟨⟨quarterTurn.symm y,hy'⟩, mem_ball.mpr (by
        rw [← quarterTurn.dist_map, LinearIsometryEquiv.apply_symm_apply]
        exact mem_ball.mp hy)⟩⟩
  · intro h
    obtain ⟨⟨i,b⟩, hi, hEdge⟩ := mem_iUnion.mp h
    obtain ⟨y, hy⟩ := mem_iUnion.mp hEdge
    have hx : quarterTurn x ∈ ringCell (i+1,b) := by
      change x ∈ quarterTurn ⁻¹' ringCell (i+1,b)
      rw [ringCell_quarterTurn]
      exact hi
    have hy' : quarterTurn y ∈ frontier (ringCell (i+1,b)) := by
      change (y : Ambient 2) ∈ quarterTurn ⁻¹' frontier (ringCell (i+1,b))
      rw [ring_frontier_quarterTurn]
      exact y.property
    exact mem_iUnion.mpr ⟨(i+1,b), hx, mem_iUnion.mpr
      ⟨⟨quarterTurn y,hy'⟩, mem_ball.mpr (by
        change dist (quarterTurn x) (quarterTurn y) < r
        rw [quarterTurn.dist_map]
        exact mem_ball.mp hy)⟩⟩

private theorem ringCell_in_square {i : Fin 4 × Bool} {x : Ambient 2} (hx : x ∈ ringCell i) :
    x ∈ square (1/2) := by
  obtain ⟨r,b⟩ := i
  obtain ⟨_, hp, hl, hu, _⟩ := hx
  intro j
  apply abs_le.mpr
  fin_cases r <;> fin_cases j <;> simp [ringP, ringQ, xCoord, yCoord] at hp hl hu ⊢ <;>
    constructor <;> linarith only [hp,hl,hu]

theorem integral_inner_ring_mass (ν : Measure (Ambient 3)) [IsProbabilityMeasure ν]
    (hv : ∀ᵐ v ∂ν, ‖v‖ ≤ 1) (r : ℝ) :
    (∫ x in ringInnerBand r, groupDensity ν x) ≤ (19/10)*volume.real (ringInnerBand r) := by
  have hSub : ringInnerBand r ⊆ square (1/2) := by
    intro x hx
    obtain ⟨i, hCell, _⟩ := mem_iUnion.mp hx
    exact ringCell_in_square hCell
  apply groupDensity_inner_mass ν hv (measurableSet_ringInnerBand r)
    (ne_top_of_le_ne_top (by rw [volume_square (by norm_num : 0 ≤ (1/2:ℝ))]; exact ENNReal.ofReal_ne_top)
      (measure_mono hSub))
    (quarterTurn_ringInnerBand r)
  intro x hx
  exact (square_norm_sq (by norm_num) (hSub hx)).trans_eq (by norm_num)

private theorem isCompact_square_half : IsCompact (square (1/2)) := by
  have hCont : Continuous xy :=
    (PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)
  have hClosed : IsClosed (square (1/2)) := by
    rw [square_eq]
    exact (isClosed_Icc.prod isClosed_Icc).preimage hCont
  apply (isCompact_closedBall (0 : Ambient 2) 1).of_isClosed_subset hClosed
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  have hNorm := square_norm_sq (by norm_num : 0 ≤ (1/2:ℝ)) hx
  nlinarith [norm_nonneg x]

private theorem square_half_rotate : quarterTurn ⁻¹' square (1/2) = square (1/2) := by
  ext x
  have h0 : (quarterTurn x).ofLp 0 = -(x.ofLp 1) := rfl
  have h1 : (quarterTurn x).ofLp 1 = x.ofLp 0 := rfl
  change quarterTurn x ∈ square (1/2) ↔ x ∈ square (1/2)
  simp only [square, mem_ofPred_eq, Fin.forall_fin_two, h0, h1, abs_neg]
  exact and_comm

private noncomputable def radiusSq (x : Ambient 2) := x.ofLp 0^2+x.ofLp 1^2

private theorem continuous_radiusSq : Continuous radiusSq := by
  unfold radiusSq
  exact ((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)

private theorem radiusSq_eq (x : Ambient 2) : radiusSq x = ‖x‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  exact rfl

private theorem square_product_integral (m n : ℕ) :
    (∫ x in square (1/2), x.ofLp 0^m*x.ofLp 1^n) =
      (((1/2:ℝ)^(m+1)-(-1/2:ℝ)^(m+1))/(m+1)) *
      (((1/2:ℝ)^(n+1)-(-1/2:ℝ)^(n+1))/(n+1)) := by
  let I := Icc (-(1/2:ℝ)) (1/2)
  let f : ℝ × ℝ → ℝ := fun x => x.1^m*x.2^n
  have hf : Continuous f := (continuous_fst.pow m).mul (continuous_snd.pow n)
  have hMap := setIntegral_map (μ := (volume : Measure (Ambient 2)))
    (g := xy) (f := f) (s := I ×ˢ I) (measurableSet_Icc.prod measurableSet_Icc)
    hf.aestronglyMeasurable xy_volumePreserving.measurable.aemeasurable
  rw [xy_volumePreserving.map_eq, ← square_eq] at hMap
  change (∫ z in I ×ˢ I, f z) = (∫ x in square (1/2), x.ofLp 0^m*x.ofLp 1^n) at hMap
  rw [← hMap]
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
  have hProd := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun a : ℝ => a^m) (fun b : ℝ => b^n) I I
  change (∫ z in I ×ˢ I, f z ∂volume.prod volume) =
    (∫ a in I, a^m) * (∫ b in I, b^n) at hProd
  rw [hProd]
  have hOne (k : ℕ) :
      (∫ z in I, z^k) = ((1/2:ℝ)^(k+1)-(-1/2:ℝ)^(k+1))/(k+1) := by
    rw [show I = Icc (-(1/2:ℝ)) (1/2) from rfl, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num),
      integral_pow]
    norm_num [Nat.cast_add]
  rw [hOne, hOne]

private theorem squareHalf_integral_add {f g : Ambient 2 → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in square (1/2), f x+g x) =
      (∫ x in square (1/2), f x) + ∫ x in square (1/2), g x :=
  integral_add (hf.continuousOn.integrableOn_compact isCompact_square_half)
    (hg.continuousOn.integrableOn_compact isCompact_square_half)

private theorem continuous_square_product (m n : ℕ) :
    Continuous (fun x : Ambient 2 => x.ofLp 0^m*x.ofLp 1^n) :=
  ((PiLp.continuous_apply 2 _ 0).pow m).mul ((PiLp.continuous_apply 2 _ 1).pow n)

private theorem square_radial_first : (∫ x in square (1/2), radiusSq x) = 1/6 := by
  have h (x : Ambient 2) : radiusSq x = x.ofLp 0^2*x.ofLp 1^0+x.ofLp 0^0*x.ofLp 1^2 := by
    simp [radiusSq]
  rw [setIntegral_congr_fun (measurableSet_square _) (fun x _ => h x),
    squareHalf_integral_add (continuous_square_product 2 0) (continuous_square_product 0 2),
    square_product_integral, square_product_integral]
  norm_num

private theorem square_radial_second : (∫ x in square (1/2), radiusSq x^2) = 7/180 := by
  have h (x : Ambient 2) : radiusSq x^2 =
      (x.ofLp 0^4*x.ofLp 1^0+x.ofLp 0^0*x.ofLp 1^4)+2*(x.ofLp 0^2*x.ofLp 1^2) := by
    unfold radiusSq
    ring
  have H := squareHalf_integral_add ((continuous_square_product 4 0).add (continuous_square_product 0 4))
    ((continuous_const (y := (2:ℝ))).mul (continuous_square_product 2 2))
  simp only [Pi.add_apply, Pi.mul_apply] at H
  rw [setIntegral_congr_fun (measurableSet_square _) (fun x _ => h x), H,
    squareHalf_integral_add (continuous_square_product 4 0) (continuous_square_product 0 4),
    integral_const_mul, square_product_integral, square_product_integral, square_product_integral]
  norm_num

private theorem square_radial_third : (∫ x in square (1/2), radiusSq x^3) = 3/280 := by
  have h (x : Ambient 2) : radiusSq x^3 =
      (x.ofLp 0^6*x.ofLp 1^0+x.ofLp 0^0*x.ofLp 1^6)+
      3*(x.ofLp 0^4*x.ofLp 1^2+x.ofLp 0^2*x.ofLp 1^4) := by
    unfold radiusSq
    ring
  have H := squareHalf_integral_add ((continuous_square_product 6 0).add (continuous_square_product 0 6))
    ((continuous_const (y := (3:ℝ))).mul ((continuous_square_product 4 2).add (continuous_square_product 2 4)))
  simp only [Pi.add_apply, Pi.mul_apply] at H
  rw [setIntegral_congr_fun (measurableSet_square _) (fun x _ => h x), H,
    squareHalf_integral_add (continuous_square_product 6 0) (continuous_square_product 0 6),
    integral_const_mul,
    squareHalf_integral_add (continuous_square_product 4 2) (continuous_square_product 2 4),
    square_product_integral, square_product_integral, square_product_integral, square_product_integral]
  norm_num

private noncomputable def A : ℝ := (117/20)*(5/12)^2
private noncomputable def B : ℝ := (581/16)*(5/12)^4
private noncomputable def C : ℝ := (15405/32)*(5/12)^6

private theorem cubic_majorant (x : Ambient 2) :
    ringKernelPolynomial ((5/12:ℝ)^2*‖x‖^2) ≤
      ((1+A*radiusSq x)+B*radiusSq x^2)+C*radiusSq x^3 := by
  rw [← radiusSq_eq]
  unfold ringKernelPolynomial A B C
  have h := pow_nonneg (sq_nonneg (radiusSq x)) 2
  nlinarith only [h]

theorem groupDensity_padded_square_mass (ν : Measure (Ambient 3))
    [IsProbabilityMeasure ν] (hv : ∀ᵐ v ∂ν, ‖v‖ ≤ 1) :
    (∫ x in square (1/2+(Certificate.eta : ℝ)), groupDensity ν x) ≤ 5/4 := by
  let f : Ambient 2 → ℝ := fun x => ((1+A*radiusSq x)+B*radiusSq x^2)+C*radiusSq x^3
  have hA : Continuous (fun x => A*radiusSq x) := continuous_const.mul continuous_radiusSq
  have hB : Continuous (fun x => B*radiusSq x^2) := continuous_const.mul (continuous_radiusSq.pow 2)
  have hC : Continuous (fun x => C*radiusSq x^3) := continuous_const.mul (continuous_radiusSq.pow 3)
  have hF : Continuous f := ((continuous_const.add hA).add hB).add hC
  have hFinite : volume (square (1/2)) ≠ ⊤ := by
    rw [volume_square (by norm_num : 0 ≤ (1/2:ℝ))]
    exact ENNReal.ofReal_ne_top
  have hBound := groupDensity_integral_le_of_quarterTurn ν hv
    (measurableSet_square (1/2)) hFinite square_half_rotate
    (fun x hx => (square_norm_sq (by norm_num) hx).trans_eq (by norm_num))
    (hF.continuousOn.integrableOn_compact isCompact_square_half)
    (fun x hx => (groupDensity_fourfold_polynomial ν hv
      ((square_norm_sq (by norm_num) hx).trans_eq (by norm_num))).trans (cubic_majorant x))
  have hCubic : (∫ x in square (1/2), f x) = 1+A/6+B*(7/180)+C*(3/280) := by
    dsimp [f]
    have h1 := squareHalf_integral_add (continuous_const (y := (1:ℝ))) hA
    have h2 := squareHalf_integral_add ((continuous_const (y := (1:ℝ))).add hA) hB
    have h3 := squareHalf_integral_add (((continuous_const (y := (1:ℝ))).add hA).add hB) hC
    simp only [Pi.add_apply] at h2 h3
    rw [h3, h2, h1, integral_const_mul, integral_const_mul,
      integral_const_mul, square_radial_first, square_radial_second, square_radial_third,
      setIntegral_const, measureReal_def, volume_square (by norm_num : 0 ≤ (1/2:ℝ))]
    norm_num
    ring
  rw [hCubic] at hBound
  have hRadius : (1/2:ℝ) ≤ 1/2+(Certificate.eta:ℝ) := by norm_num [Certificate.eta]
  have hRim := collar_group_mass ν hv (by norm_num) hRadius le_rfl
  have hInt := groupDensity_integrableOn ν hv (measurableSet_square _)
    (by rw [volume_square (le_trans (by norm_num : (0:ℝ) ≤ 1/2) hRadius)]; exact ENNReal.ofReal_ne_top)
    (fun x hx => square_norm_sq (le_trans (by norm_num : (0:ℝ) ≤ 1/2) hRadius) hx)
  rw [setIntegral_sdiff (measurableSet_square _) hInt (square_mono hRadius)] at hRim
  have hNum : (1+A/6+B*(7/180)+C*(3/280))+
      24*((1/2+(Certificate.eta:ℝ))^2-(1/2)^2) < 5/4 := by
    norm_num [A,B,C,Certificate.eta]
  linarith only [hBound,hRim,hNum]

/-- The physical planar hit set described in the local site chart, with
the requirement that the stage hit lies on the old plane. -/
noncomputable def oldPlaneHit (Q : OctadicPlacement) (S : Set (Ambient 2)) :
    Set (Ambient 3) :=
  {z | (Q.chart.symm z).ofLp 2 = 0 ∧ dropLast (Q.chart.symm z) ∈ S}

private theorem measurableSet_oldPlaneHit (Q : OctadicPlacement) {S : Set (Ambient 2)}
    (hS : MeasurableSet S) : MeasurableSet (oldPlaneHit Q S) := by
  have hHeight := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp Q.chart.symm.continuous
  exact (hHeight.measurable (measurableSet_singleton 0)).inter
    (((continuous_dropLast 2).comp Q.chart.symm.continuous).measurable hS)

/-- The normalized measure of pre-group hits on the actual old plane. -/
noncomputable def oldPlaneLaw (pre : Set (Ambient 3)) (Q : OctadicPlacement) :
    Measure (Ambient 2) :=
  (rootExperiment.restrict (rootObservation pre ⁻¹' oldPlaneHit Q univ)).map (projectedHit pre Q)

private theorem oldPlaneLaw_apply {pre : Set (Ambient 3)} (hPre : IsOpen pre)
    (Q : OctadicPlacement) {S : Set (Ambient 2)} (hS : MeasurableSet S) :
    oldPlaneLaw pre Q S = rootExperiment (rootObservation pre ⁻¹' oldPlaneHit Q S) := by
  have h := measurable_projectedHit hPre Q
  rw [oldPlaneLaw, Measure.map_apply h hS, Measure.restrict_apply (h hS)]
  congr 1
  ext w
  change (projectedHit pre Q w ∈ S ∧
      ((Q.chart.symm (rootObservation pre w)).ofLp 2 = 0 ∧ projectedHit pre Q w ∈ univ)) ↔
      ((Q.chart.symm (rootObservation pre w)).ofLp 2 = 0 ∧ projectedHit pre Q w ∈ S)
  simp [and_comm]

private theorem rootExperiment_start :
    ∀ᵐ w ∂rootExperiment, w.2 0 = 0 := by
  have hMeas : Measurable (fun w : Ambient 2 × Path (Ambient 3) => w.2 0) :=
    ContinuousMap.measurable_eval _ |>.comp measurable_snd
  apply (Measure.ae_prod_iff_ae_ae (hMeas (measurableSet_singleton 0))).2
  exact Eventually.of_forall fun _ => euclideanWiener_ae_start (0 : Ambient 3)

/-- Flat-plane representation on the padded square by a scaled reflected
mixture. This is a local density identity for every projected test set, as
supplied by normal flux, before a path age or lag event is specified. -/
noncomputable def paddedGroupFlux (ν : Measure (Ambient 3)) (scale : ℝ) :
    Measure (Ambient 2) :=
  (volume.restrict (square (1/2+(Certificate.eta:ℝ)))).withDensity
    (fun x => ENNReal.ofReal (scale*groupDensity ν x))

theorem paddedGroupFlux_full (ν : Measure (Ambient 3)) [IsProbabilityMeasure ν]
    (hv : ∀ᵐ v ∂ν, ‖v‖ ≤ 1) {scale : ℝ} (hscale : 0 ≤ scale) :
    paddedGroupFlux ν scale univ ≤ ENNReal.ofReal (scale*(5/4)) := by
  let H := (1/2+(Certificate.eta:ℝ))
  have hH : 0 ≤ H := by dsimp [H]; norm_num [Certificate.eta]
  have hnorm (x : Ambient 2) (hx : x ∈ square H) :
      ‖x‖^2 ≤ 2*(1/2+(Certificate.eta:ℝ))^2 := square_norm_sq hH hx
  have hfin : volume (square H) ≠ ⊤ := by rw [volume_square hH]; exact ENNReal.ofReal_ne_top
  have hInt := (groupDensity_integrableOn ν hv (measurableSet_square _) hfin hnorm).const_mul scale
  have hNonneg : 0 ≤ᵐ[volume.restrict (square H)] fun x => scale*groupDensity ν x := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_square H)] with x hx
    exact mul_nonneg hscale (groupDensity_nonneg ν hv (hnorm x hx))
  rw [paddedGroupFlux, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hInt hNonneg, integral_const_mul]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (groupDensity_padded_square_mass ν hv) hscale)

private theorem bad_continuation_starts_inside {D pre : Set (Ambient 3)} (hD : IsOpen D)
    {r : ℝ} (hr : 0 ≤ r) {w : Ambient 2 × Path (Ambient 3)}
    (hBad : rootStageContinuation pre w ∈ coneExcursion D r) :
    rootObservation pre w ∈ D := by
  let resumed := translatePath (rootStageContinuation pre w).1 (rootStageContinuation pre w).2
  have hStart : resumed 0 = rootObservation pre w := by
    simp only [resumed, rootStageContinuation, rootObservation, translatePath_apply, futurePath_apply,
      add_zero, sub_self]
  by_contra hOut
  have hT : exitTime D resumed = 0 := by
    apply le_antisymm _ bot_le
    simpa using (exitTime_le_iff_exists hD resumed 0).2
      ⟨0, le_rfl, fun h => hOut (hStart ▸ h)⟩
  obtain ⟨q,hq⟩ := hBad
  change r < dist (resumed (min (Real.toNNReal (q:ℝ)) (exitTime D resumed).toNNReal))
    (rootObservation pre w) at hq
  rw [hT, ENNReal.toNNReal_zero,
    min_eq_right (show (0:Time) ≤ Real.toNNReal (q:ℝ) from bot_le), hStart, dist_self] at hq
  exact (not_lt_of_ge hr) hq

/-- The short-age bound for the union of actual site cylinders at a width.
Excursion failure is charged once over the entire eligible group. The
remaining inputs describe the pre-group half-ball and planar derivative
law of each site, before the path event is selected. -/
theorem short_width_age_charge {count : ℕ → ℕ} {R : Rules count} (L : Layout R)
    (p : ℝ) (profile : CapProfile)
    (inside : ∀ n, siteWindow (L.numbered.site n) ⊆ horizontalPyramid)
    (k : ℕ) (heights : ℕ → NodeIndex → ℝ) (j : ℕ) {E : Set (Ambient 3)}
    (hE : MeasurableSet E) (derivative : ℕ → ℝ) (hDerivative : ∀ n, 0 ≤ derivative n)
    (ν : ℕ → Measure (Ambient 3)) [hν : ∀ n, IsProbabilityMeasure (ν n)]
    (hv : ∀ n, ∀ᵐ v ∂ν n, ‖v‖ ≤ 1) :
    let D := horizontalRoot (graft p profile L.numbered.site)
    let pre := preWidth p profile L k
    let t := octadicScale k
    frontier pre ∩ D ⊆ E →
    (∀ x ∈ E, NearTranslatedCone D ((Certificate.eta:ℝ)*t) (20*(Certificate.eps:ℝ)*t) x) →
    (∀ n ∈ widthSites L k, let Q := (L.numbered.site n).placement
      Q.chart ⁻¹' pre ∩ ball (0 : Ambient 3) (12/5) =
        upperHalfSpace 2 ∩ ball (0 : Ambient 3) (12/5)) →
    (∀ n ∈ widthSites L k, let Q := (L.numbered.site n).placement
      (oldPlaneLaw pre Q).restrict (square (1/2+(Certificate.eta:ℝ))) =
        paddedGroupFlux (ν n) (derivative n*t^2)) →
    rootExperiment (⋃ n ∈ widthSites L k, rootObservation D ⁻¹'
        (siteWindow (L.numbered.site n) ∩ lateChildWindows (heights n) (L.numbered.site n).placement j)) ≤
      ENNReal.ofReal (Certificate.theta:ℝ)*rootExperiment (rootObservation pre ⁻¹' E) +
      ∑ n ∈ widthSites L k, ENNReal.ofReal ((derivative n*t^2)*(5/4)) := by
  dsimp only
  intro hEligible hNear hChart hDensity
  let D := horizontalRoot (graft p profile L.numbered.site)
  let pre := preWidth p profile L k
  let t := octadicScale k
  let pad := square (1/2+(Certificate.eta:ℝ))
  let incoming := rootObservation pre ⁻¹' E
  let failed := incoming ∩ (rootStageContinuation pre ⁻¹'
    coneExcursion D ((Certificate.eta:ℝ)*t))
  let W (n : ℕ) := rootObservation pre ⁻¹' oldPlaneHit (L.numbered.site n).placement pad
  have hDO : IsOpen D := by
    change IsOpen (horizontalRoot (graft p profile L.numbered.site))
    rw [← preWidth_union p profile L]
    exact isOpen_iUnion (preWidth_open p profile L)
  have hPreO : IsOpen pre := preWidth_open p profile L k
  have hSub : pre ⊆ D := preWidth_subset_terminal p profile L k
  have hF : rootExperiment failed ≤
      ENNReal.ofReal (Certificate.theta:ℝ)*rootExperiment incoming :=
    physical_pre_group_excursion_charge p profile _ inside (widthStart L k) k hE hNear
  have hCover :
      (⋃ n ∈ widthSites L k, rootObservation D ⁻¹'
        (siteWindow (L.numbered.site n) ∩ lateChildWindows (heights n) (L.numbered.site n).placement j))
        ≤ᵐ[rootExperiment] failed ∪ ⋃ n ∈ widthSites L k, W n := by
    filter_upwards [rootExperiment_start, rootExit_finite hDO
      (horizontalRoot_bounded_below (graft_subset_horizontalPyramid p profile _ inside))]
      with w hw0 hw wlag
    by_cases hBad : rootStageContinuation pre w ∈ coneExcursion D ((Certificate.eta:ℝ)*t)
    · left
      have hPreFin : exitTime pre (translatePath (planeEmbed w.1) w.2) ≠ ⊤ :=
        ne_top_of_le_ne_top hw (exitTime_mono_domain hSub _)
      have hFront := rootObservation_frontier hPreO (preWidth_upper p profile L k) hw0 hPreFin
      have hr : 0 ≤ (Certificate.eta:ℝ)*t :=
        mul_nonneg (by norm_num [Certificate.eta]) (octadicScale_pos _).le
      exact ⟨hEligible ⟨hFront,bad_continuation_starts_inside hDO hr hBad⟩,hBad⟩
    · right
      obtain ⟨n, hn⟩ := mem_iUnion.mp wlag
      obtain ⟨hnk, hTerminal⟩ := mem_iUnion.mp hn
      let Q := (L.numbered.site n).placement
      have hQ : Q.exponent = k := (mem_widthSites_iff L k n).mp hnk
      have hGood : rootStageContinuation pre w ∉
          coneExcursion D ((Certificate.eta:ℝ)*octadicScale Q.exponent) := by
        rw [hQ]
        exact hBad
      have hPlane := pre_observation_on_old_plane hDO hPreO hSub
        (preWidth_upper p profile L k) Q (hChart n hnk) hw0 hw hGood hTerminal.1
      have hPadded := projected_pre_mem_padded_square hDO hSub Q hw hGood hTerminal.1
      exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hnk, hPlane, hPadded⟩⟩
  have hMass (n : ℕ) (hn : n ∈ widthSites L k) :
      rootExperiment (W n) ≤ ENNReal.ofReal ((derivative n*t^2)*(5/4)) := by
    change rootExperiment (rootObservation pre ⁻¹' oldPlaneHit (L.numbered.site n).placement pad) ≤ _
    have hd := hDensity n hn
    change (oldPlaneLaw pre (L.numbered.site n).placement).restrict pad =
      paddedGroupFlux (ν n) (derivative n*t^2) at hd
    rw [← oldPlaneLaw_apply hPreO _ (measurableSet_square _), ← Measure.restrict_apply_univ, hd]
    exact paddedGroupFlux_full (ν n) (hv n) (mul_nonneg (hDerivative n) (sq_nonneg _))
  exact (measure_mono_ae hCover).trans ((measure_union_le _ _).trans
    (add_le_add hF ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum hMass))))

open PhysicalLongLag

/-- Terminal late hits from the concrete finite same-width group with its
actual marked child windows. The frontier condition is included so the
statement can be used directly with the terminal law. -/
noncomputable def terminalWidthLag {count : ℕ → ℕ} {R : Rules count} (L : Layout R)
    (p : ℝ) (profile : CapProfile) (heights : ℕ → NodeIndex → ℝ) (k j : ℕ) :
    Set (Ambient 3) :=
  ⋃ n ∈ widthSites L k, (frontier (horizontalRoot (graft p profile L.numbered.site)) ∩
    siteWindow (L.numbered.site n)) ∩ lateChildWindows (heights n) (L.numbered.site n).placement j

theorem measurableSet_terminalWidthLag {count : ℕ → ℕ} {R : Rules count} (L : Layout R)
    (p : ℝ) (profile : CapProfile) (heights : ℕ → NodeIndex → ℝ) (k j : ℕ) :
    MeasurableSet (terminalWidthLag L p profile heights k j) := by
  refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => ?_
  refine (isClosed_frontier.measurableSet.inter ?_).inter
    (isOpen_lateChildWindows (heights n) (L.numbered.site n).placement j).measurableSet
  exact ((L.numbered.site n).placement.chart.isOpenMap _ isOpen_horizontalPyramid).measurableSet

/-- The terminal law of late hits is exactly the final observation in the
same Brownian experiment used for the short and coarse charges. -/
theorem terminalWidthLag_rootExperiment {count : ℕ → ℕ} {R : Rules count} (L : Layout R)
    (p : ℝ) (profile : CapProfile) (heights : ℕ → NodeIndex → ℝ) (k j : ℕ)
    (inside : ∀ n, siteWindow (L.numbered.site n) ⊆ horizontalPyramid) :
    let G := graft p profile L.numbered.site
    horizontalRootMeasure G (terminalWidthLag L p profile heights k j) =
      rootExperiment (rootObservation (horizontalRoot G) ⁻¹' terminalWidthLag L p profile heights k j) := by
  dsimp only
  let G := graft p profile L.numbered.site
  let D := horizontalRoot G
  let S := terminalWidthLag L p profile heights k j
  change horizontalRootMeasure G S = rootExperiment (rootObservation D ⁻¹' S)
  have hD : IsOpen D := by
    change IsOpen (horizontalRoot (graft p profile L.numbered.site))
    rw [← fluidStage_union]
    exact isOpen_iUnion (fluidStage_open p profile L.numbered.site)
  have hS : MeasurableSet S := measurableSet_terminalWidthLag L p profile heights k j
  have hSub : S ⊆ horizontalRootPatch G := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    obtain ⟨_, ⟨⟨hFront, hWin⟩, _⟩⟩ := mem_iUnion.mp hn
    have hLocal := inside n hWin
    constructor
    · intro i
      linarith only [hLocal i, abs_nonneg (x.ofLp 2)]
    · have h := hFront.2
      rwa [hD.interior_eq] at h
  rw [horizontalRootMeasure, Measure.restrict_apply hS, inter_eq_left.mpr hSub,
    Measure.map_apply (measurable_rootObservation hD) hS]

/-- Width summation of the actual long-age conical estimate. The input
apertures need only be measurable subsets of the real physical site
windows. Their disjointness follows from the ordered address geometry. -/
theorem long_width_age_charge {count : ℕ → ℕ} {R : Rules count} {L : Layout R}
    {p : ℝ} {profile : CapProfile} (layout : L.Geometry p profile)
    (heights : ℕ → NodeIndex → ℝ) (k : ℕ) {j : ℕ} (hj : 4 ≤ j)
    (A : ℕ → Set (Ambient 3)) (hA : ∀ n, MeasurableSet (A n))
    (hSub : ∀ n ∈ widthSites L k, A n ⊆ siteWindow (L.numbered.site n))
    (B value : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) (hValue : ∀ n, 0 ≤ value n)
    (curves : ∀ n, GroupedMarkedCurves (heights n) (L.numbered.site n).placement) :
    let G := graft p profile L.numbered.site
    let D := horizontalRoot G
    (Continuous (planarFluxPotential D)) →
    (∀ n ∈ widthSites L k, ∀ x ∈ closedBall (L.numbered.site n).placement.center
      (12*octadicScale k), planarFluxPotential D x ≤ B n) →
    (∀ n ∈ widthSites L k, B n ≤ (2:ℝ)^(3840+14*128)*value n) →
    (∀ n ∈ widthSites L k, octadicScale k/640*value n ≤ (horizontalRootMeasure G).real (A n)) →
    (∀ n ∈ widthSites L k, ∀ z ∈ frontier D ∩ closedBall (L.numbered.site n).placement.center
      (4*octadicScale k), Nonempty (UpperFluxCutoff z (4*longScale j (octadicScale k)))) →
    (∀ n ∈ widthSites L k, ∀ z ∈ frontier D ∩ closedBall (L.numbered.site n).placement.center
      (4*octadicScale k), ∀ s < (j-4)/24, ShellCone D z (shellRadius j (octadicScale k) (s+1))) →
    horizontalRootMeasure G (terminalWidthLag L p profile heights k j) ≤
      horizontalRootMeasure G univ * ((2:ℝ≥0∞)^6000*
        (ENNReal.ofReal (Certificate.theta : ℝ))^((j-4)/24)) := by
  dsimp only
  intro hCont hOuter hCar hLower hCut hCone
  let G := graft p profile L.numbered.site
  let D := horizontalRoot G
  let ι := {n : ℕ // n ∈ widthSites L k}
  let hits (n : ι) := (frontier D ∩ siteWindow (L.numbered.site n.val)) ∩
    lateChildWindows (heights n.val) (L.numbered.site n.val).placement j
  have hG : G ⊆ horizontalPyramid :=
    graft_subset_horizontalPyramid p profile _ layout.facetIncidence.inside_root
  have hD : IsOpen D := by
    change IsOpen (horizontalRoot (graft p profile L.numbered.site))
    rw [← fluidStage_union]
    exact isOpen_iUnion (fluidStage_open p profile L.numbered.site)
  have hDc : Dᶜ.Nonempty := by
    let z : Ambient 3 := vec 0 0 (-1)
    refine ⟨z,fun hz => ?_⟩
    have h := horizontalRoot_bounded_below hG z hz
    change -(1/10:ℝ) ≤ (-1:ℝ) at h
    norm_num at h
  apply physical_long_width_charge_measure hits (fun n => A n.val) (fun n => hA n.val)
  · intro n m hne
    exact (widthSites_windows_disjoint L layout n.property m.property
      (fun h => hne (Subtype.ext h))).mono (hSub n.val n.property) (hSub m.val m.property)
  · intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    obtain ⟨hnk,hHit⟩ := mem_iUnion.mp hn
    exact mem_iUnion.mpr ⟨⟨n,hnk⟩,hHit⟩
  · intro n
    let Q := (L.numbered.site n.val).placement
    have hExp : (L.numbered.site n.val).placement.exponent = k :=
      (mem_widthSites_iff L k n.val).mp n.property
    have hLate : hits n ⊆ (frontier D ∩ closedBall Q.center (4*octadicScale Q.exponent)) ∩
        lateChildWindows (heights n.val) Q j := by
      rintro x ⟨⟨hFront,hWindow⟩,hHit⟩
      refine ⟨⟨hFront,mem_closedBall.mpr ?_⟩,hHit⟩
      have h := mem_ball.mp (siteWindow_subset_center_ball _ hWindow)
      linarith only [h,octadicScale_pos Q.exponent]
    apply physical_long_site_charge hG hD hDc hCont (curves n.val) hj hLate
      (hB n.val) (hValue n.val)
    · simpa only [hExp] using hOuter n.val n.property
    · exact hCar n.val n.property
    · simpa only [hExp] using hLower n.val n.property
    · simpa only [hExp] using hCut n.val n.property
    · simpa only [hExp] using hCone n.val n.property

end ABG4.WidthAgeFlux
