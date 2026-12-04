module

public import ABG4.BoxGeometry
public import ABG4.RootEntrance
public import Harmonic.MeasureClassDimension

@[expose] public section
namespace ABG4.SixFaces
open Set Harmonic MeasureTheory Filter
open scoped Topology

theorem faceChart_zero (f : Face) : faceChart f 0 = facetShift := by
  apply WithLp.ofLp_injective
  funext j
  change (facetShift.ofLp j + (if faceFlip f j then -(0:ℝ) else 0)) = facetShift.ofLp j
  split <;> simp

theorem faceChart_isometry (f : Face) : Isometry (faceChart f) := by
  apply Isometry.of_dist_eq
  intro x y
  have coord (j : Fin 3) : ‖(faceChart f x - faceChart f y).ofLp j‖ ^ 2 =
      ‖(x - y).ofLp (facePermutation f j)‖ ^ 2 := by
    let v := facetShift.ofLp j
    let a := x.ofLp (facePermutation f j)
    let b := y.ofLp (facePermutation f j)
    change ‖v + (if faceFlip f j then -a else a) - (v + (if faceFlip f j then -b else b))‖ ^ 2 = ‖a-b‖ ^ 2
    split
    · rw [show v + -a - (v + -b) = -(a-b) by ring, norm_neg]
    · rw [show v + a - (v + b) = a-b by ring]
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖faceChart f x - faceChart f y‖ ^ 2 = ‖x-y‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, coord]
    exact Equiv.sum_comp (facePermutation f) fun j => ‖(x-y).ofLp j‖ ^ 2
  nlinarith [norm_nonneg (faceChart f x - faceChart f y), norm_nonneg (x-y)]

theorem faceChart_surjective (f : Face) : Function.Surjective (faceChart f) := by
  intro z
  let e := facePermutation f
  let coord (j : Fin 3) := z.ofLp j - facetShift.ofLp j
  let x := WithLp.toLp 2 fun i => if faceFlip f (e.symm i) then -(coord (e.symm i)) else coord (e.symm i)
  refine ⟨x, ?_⟩
  apply WithLp.ofLp_injective
  funext j
  change facetShift.ofLp j + (if faceFlip f j then -x.ofLp (e j) else x.ofLp (e j)) = z.ofLp j
  change facetShift.ofLp j + (if faceFlip f j then
    -(if faceFlip f (e.symm (e j)) then -(coord (e.symm (e j))) else coord (e.symm (e j))) else
      if faceFlip f (e.symm (e j)) then -(coord (e.symm (e j))) else coord (e.symm (e j))) = z.ofLp j
  simp only [Equiv.symm_apply_apply]
  by_cases hj : faceFlip f j <;> simp [coord, hj]

/-- The signed coordinate chart is an isometric identification with the
horizontal unit-face model. -/
noncomputable def faceChartEquiv (f : Face) : Ambient 3 ≃ᵢ Ambient 3 where
  toEquiv := Equiv.ofBijective (faceChart f) ⟨(faceChart_isometry f).injective, faceChart_surjective f⟩
  isometry_toFun := faceChart_isometry f

theorem faceChart_preimage_upperHalfSpace (f : Face) : faceChart f ⁻¹' upperHalfSpace 2 = inward f := by
  ext x
  change 0 < (faceChart f x).ofLp 2 ↔ faceHeight f x < 1/2
  rw [faceChart_vertical]
  exact sub_pos

theorem faceChart_tangential_abs (f : Face) (x : Ambient 3) (j : Fin 2) :
    |(faceChart f x).ofLp j.castSucc| = |x.ofLp (facePermutation f j.castSucc)| := by
  have h : j.castSucc ≠ (2 : Fin 3) := by
    intro eq
    have hv := congrArg Fin.val eq
    change j.val = 2 at hv
    omega
  change |(if j.castSucc = 2 then (1/2:ℝ) else 0) +
    (if (if j.castSucc = 2 then f.2 else false) then
      -x.ofLp (facePermutation f j.castSucc) else x.ofLp (facePermutation f j.castSucc))| = _
  simp [h]

theorem tangential_indices (f : Face) (i : Fin 3) :
    i ≠ f.1 ↔ ∃ j : Fin 2, facePermutation f j.castSucc = i := by
  have main : facePermutation f 2 = f.1 := Equiv.swap_apply_left _ _
  constructor
  · intro hi
    let u := (facePermutation f).symm i
    have hu : u ≠ 2 := by
      intro hh
      apply hi
      rw [← main, ← hh]
      exact ((facePermutation f).apply_symm_apply i).symm
    have hv : u.val < 2 := by
      have H : u.val ≠ 2 := fun eq => hu (Fin.ext eq)
      omega
    exact ⟨u.castLT hv, (facePermutation f).apply_symm_apply i⟩
  · rintro ⟨j, rfl⟩ eq
    rw [← main] at eq
    have hh := congrArg Fin.val ((facePermutation f).injective eq)
    change j.val = 2 at hh
    omega

/-- The explicit unit pyramid in the coordinates of the isolated root. -/
def horizontalPyramid : Set (Ambient 3) := {x | ∀ j : Fin 2,
  |x.ofLp 2| < (1/5)*(1/2-|x.ofLp j.castSucc|)}

theorem faceChart_preimage_horizontalPyramid (f : Face) :
    faceChart f ⁻¹' horizontalPyramid = pyramid f := by
  ext x
  change (∀ j : Fin 2, |(faceChart f x).ofLp 2| < (1/5)*(1/2-|(faceChart f x).ofLp j.castSucc|)) ↔ _
  simp_rw [faceChart_vertical, faceChart_tangential_abs, abs_sub_comm (1/2:ℝ)]
  constructor
  · intro h j hj
    obtain ⟨i, rfl⟩ := (tangential_indices f j).mp hj
    exact h i
  · intro h j
    exact h _ ((tangential_indices f _).mpr ⟨j, rfl⟩)

def openFootprintWindow : Set (Ambient 3) := {x | ∀ j : Fin 2, |x.ofLp j.castSucc| < 1/2}

theorem isOpen_openFootprintWindow : IsOpen openFootprintWindow := by
  have h : openFootprintWindow = ⋂ j : Fin 2, {x : Ambient 3 | |x.ofLp j.castSucc| < 1/2} := by
    ext x
    simp only [openFootprintWindow, mem_ofPred_eq, mem_iInter]
  rw [h]
  exact isOpen_iInter_of_finite fun j => isOpen_Iio.preimage
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j.castSucc).abs

theorem faceChart_preimage_rootPatch (f : Face) {U : Set (Ambient 3)} (upper : upperHalfSpace 2 ⊆ U) :
    faceChart f ⁻¹' (openFootprintWindow ∩ Uᶜ) = otherInwards f ∩ (faceChart f ⁻¹' U)ᶜ := by
  ext x
  change ((∀ j : Fin 2, |(faceChart f x).ofLp j.castSucc| < 1/2) ∧ faceChart f x ∉ U) ↔
    x ∈ otherInwards f ∧ faceChart f x ∉ U
  simp_rw [faceChart_tangential_abs]
  constructor
  · rintro ⟨h, hx⟩
    have half : x ∉ inward f := by
      rw [← faceChart_preimage_upperHalfSpace]
      exact fun hi => hx (upper hi)
    have ht : 1/2 ≤ faceHeight f x := le_of_not_gt half
    refine ⟨mem_otherInwards_of_tangential (by linarith) fun j hj => ?_, hx⟩
    obtain ⟨i, rfl⟩ := (tangential_indices f j).mp hj
    exact h i
  · rintro ⟨ho, hx⟩
    refine ⟨fun j => abs_lt.mpr ?_, hx⟩
    let i := facePermutation f j.castSucc
    have hi := (tangential_indices f i).mpr ⟨j, rfl⟩
    have left : x ∈ inward (i, false) := mem_iInter.mp (mem_iInter.mp ho _)
      (fun eq => hi (congrArg Prod.fst eq))
    have right : x ∈ inward (i, true) := mem_iInter.mp (mem_iInter.mp ho _)
      (fun eq => hi (congrArg Prod.fst eq))
    change -x.ofLp i < 1/2 at left
    change x.ofLp i < 1/2 at right
    exact ⟨by linarith, right⟩

theorem measurePreserving_faceChart_restrict (f : Face) (p : Ambient 3)
    {U A : Set (Ambient 3)} (hU : IsOpen U) (hA : MeasurableSet A) :
    MeasurePreserving (faceChart f)
      ((harmonicMeasure (faceChart f ⁻¹' U) p).restrict (faceChart f ⁻¹' A))
      ((harmonicMeasure U (faceChart f p)).restrict A) := by
  have hm := (faceChart_isometry f).continuous.measurable
  refine ⟨hm, Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply hm hS, Measure.restrict_apply (hm hS), Measure.restrict_apply hS,
    ← preimage_inter]
  exact harmonicMeasure_affineCoordinate_apply _ _ _ _ hU (hS.inter hA)

/-- The restricted root law and its rotated copy have identical local
dimension functions at corresponding points. -/
theorem ae_localDimension_faceChart_preimage (f : Face) (p : Ambient 3)
    {U A : Set (Ambient 3)} (hU : IsOpen U) (hA : MeasurableSet A) (d : ℝ)
    (h : ∀ᵐ z ∂(harmonicMeasure U (faceChart f p)).restrict A,
      Tendsto (localDimensionQuotient ((harmonicMeasure U (faceChart f p)).restrict A) z) (𝓝[>] 0) (𝓝 d)) :
    ∀ᵐ x ∂(harmonicMeasure (faceChart f ⁻¹' U) p).restrict (faceChart f ⁻¹' A),
      Tendsto (localDimensionQuotient ((harmonicMeasure (faceChart f ⁻¹' U) p).restrict (faceChart f ⁻¹' A)) x)
        (𝓝[>] 0) (𝓝 d) := by
  let ν := (harmonicMeasure U (faceChart f p)).restrict A
  let μ := (harmonicMeasure (faceChart f ⁻¹' U) p).restrict (faceChart f ⁻¹' A)
  have mp : MeasurePreserving (faceChart f) μ ν := measurePreserving_faceChart_restrict f p hU hA
  filter_upwards [mp.quasiMeasurePreserving.ae h] with x hx
  convert hx using 1
  funext r
  have hball : faceChart f ⁻¹' Metric.ball (faceChart f x) r = Metric.ball x r := by
    ext y
    change dist (faceChart f y) (faceChart f x) < r ↔ dist y x < r
    rw [(faceChart_isometry f).dist_eq]
  change localDimensionQuotient μ x r = localDimensionQuotient ν (faceChart f x) r
  rw [localDimensionQuotient, localDimensionQuotient, ← mp.map_eq,
    Measure.map_apply mp.measurable Metric.isOpen_ball.measurableSet, hball]

def horizontalRoot (G : Set (Ambient 3)) : Set (Ambient 3) := upperHalfSpace 2 ∪ G

def horizontalRootPatch (G : Set (Ambient 3)) : Set (Ambient 3) :=
  openFootprintWindow ∩ (horizontalRoot G)ᶜ

noncomputable def horizontalRootMeasure (G : Set (Ambient 3)) : Measure (Ambient 3) :=
  (rootExperiment.map (rootObservation (horizontalRoot G))).restrict (horizontalRootPatch G)

instance (G : Set (Ambient 3)) : IsFiniteMeasure (horizontalRootMeasure G) := by
  unfold horizontalRootMeasure
  let _ := Measure.isFiniteMeasure_map rootExperiment (rootObservation (horizontalRoot G))
  infer_instance

theorem measurable_horizontalRootPatch {G : Set (Ambient 3)} (hU : IsOpen (horizontalRoot G)) :
    MeasurableSet (horizontalRootPatch G) :=
  isOpen_openFootprintWindow.measurableSet.inter hU.measurableSet.compl

theorem horizontalRoot_bounded_below {G : Set (Ambient 3)} (hG : G ⊆ horizontalPyramid) :
    ∀ x ∈ horizontalRoot G, -(1/10:ℝ) ≤ x.ofLp 2 := by
  rintro x (hx | hx)
  · change 0 < x.ofLp 2 at hx
    linarith
  · linarith only [(abs_lt.mp (hG hx 0)).1, abs_nonneg (x.ofLp (0 : Fin 2).castSucc)]

private theorem planeEmbed_outside_root {G : Set (Ambient 3)} (hG : G ⊆ horizontalPyramid)
    {x : Ambient 2} (hx : x ∉ rootFootprint) :
    planeEmbed x ∉ horizontalRoot G ∧ planeEmbed x ∉ horizontalRootPatch G := by
  have hcoord (j : Fin 2) : (planeEmbed x).ofLp j.castSucc = x.ofLp j := by
    change Fin.snoc (α := fun _ : Fin 3 => ℝ) x.ofLp 0 j.castSucc = x.ofLp j
    exact Fin.snoc_castSucc _ _ _
  have hz : (planeEmbed x).ofLp 2 = 0 := by
    change Fin.snoc (α := fun _ : Fin 3 => ℝ) x.ofLp 0 (Fin.last 2) = 0
    exact Fin.snoc_last _ _
  have hfoot (h : ∀ j : Fin 2, |x.ofLp j| < 1/2) : x ∈ rootFootprint := by
    change x.ofLp ∈ Set.univ.pi (fun _ : Fin 2 => Icc (-(1/2:ℝ)) (1/2))
    intro j _
    exact abs_le.mp (h j).le
  constructor
  · rintro (hu | hg)
    · change 0 < (planeEmbed x).ofLp 2 at hu
      simp only [hz, lt_self_iff_false] at hu
    · apply hx (hfoot fun j => ?_)
      have h := hG hg j
      rw [hz, abs_zero, hcoord] at h
      linarith
  · intro h
    exact hx (hfoot fun j => (hcoord j) ▸ h.1 j)

/-- The actual law of the normalized plane experiment, restricted to the
unit aperture, has the same null sets as a finite interior-pole exit law
on that aperture. -/
theorem horizontalRoot_restriction_null_iff {G : Set (Ambient 3)} (hG : G ⊆ horizontalPyramid)
    (hU : IsOpen (horizontalRoot G)) (p : Ambient 3) (hp : p ∈ upperHalfSpace 2)
    {S : Set (Ambient 3)} (hS : MeasurableSet S) :
    ((harmonicMeasure (horizontalRoot G) p).restrict (horizontalRootPatch G)) S = 0 ↔
      horizontalRootMeasure G S = 0 := by
  rw [horizontalRootMeasure, Measure.restrict_apply hS, Measure.restrict_apply hS,
    Measure.map_apply (measurable_rootObservation hU) (hS.inter (measurable_horizontalRootPatch hU))]
  exact rootExperiment_null_iff hU subset_union_left (horizontalRoot_bounded_below hG) p hp
    (hS.inter (measurable_horizontalRootPatch hU)) fun x hx =>
      ⟨(planeEmbed_outside_root hG hx).1, fun h => (planeEmbed_outside_root hG hx).2 h.2⟩

theorem horizontalRoot_absolutelyContinuous {G : Set (Ambient 3)} (hG : G ⊆ horizontalPyramid)
    (hU : IsOpen (horizontalRoot G)) (p : Ambient 3) (hp : p ∈ upperHalfSpace 2) :
    (harmonicMeasure (horizontalRoot G) p).restrict (horizontalRootPatch G) ≪ horizontalRootMeasure G :=
  Measure.AbsolutelyContinuous.mk fun _ hS h => (horizontalRoot_restriction_null_iff hG hU p hp hS).2 h

end ABG4.SixFaces
