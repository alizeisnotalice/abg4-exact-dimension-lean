module

public import ABG4.PhysicalStage
public import ABG4.Information
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The cylinder law of the all-flat physical root. -/

@[expose] public section

namespace ABG4.FlatRate
open Set MeasureTheory Filter Harmonic SixFaces PhysicalStage
open scoped ENNReal Pointwise Topology

@[simp] theorem planeEmbed_height (x : Ambient 2) : (planeEmbed x).ofLp 2 = 0 := by
  change Fin.snoc (α := fun _ : Fin 3 => ℝ) x.ofLp 0 (Fin.last 2) = 0
  exact Fin.snoc_last _ _

@[simp] theorem planeEmbed_coordinate (x : Ambient 2) (j : Fin 2) :
    (planeEmbed x).ofLp j.castSucc = x.ofLp j := by
  change Fin.snoc (α := fun _ : Fin 3 => ℝ) x.ofLp 0 j.castSucc = x.ofLp j
  exact Fin.snoc_castSucc _ _ _

@[simp] theorem dropLast_planeEmbed (x : Ambient 2) : dropLast (planeEmbed x) = x := by
  apply WithLp.ofLp_injective
  funext j
  exact planeEmbed_coordinate x j

theorem planeEmbed_notMem_upperHalfSpace (x : Ambient 2) :
    planeEmbed x ∉ upperHalfSpace 2 := by
  change ¬ 0 < (planeEmbed x).ofLp 2
  simp only [planeEmbed_height, lt_self_iff_false, not_false_eq_true]

/-- A flat chart has its center in the root plane and preserves inward height.
It can act by any horizontal isometry in that plane. -/
structure Horizontal (s : OctadicPlacement) : Prop where
  center_height : s.center.ofLp 2 = 0
  frame_height : ∀ x, (s.frame x).ofLp 2 = x.ofLp 2

theorem horizontal_unit : Horizontal OctadicPlacement.unit :=
  ⟨rfl, fun _ => rfl⟩

theorem Horizontal.place_height {s : OctadicPlacement} (hs : Horizontal s) (x : Ambient 3) :
    (s.place x).ofLp 2 = octadicScale s.exponent * x.ofLp 2 := by
  change s.center.ofLp 2 + octadicScale s.exponent * (s.frame x).ofLp 2 = _
  rw [hs.center_height, hs.frame_height, zero_add]

theorem Horizontal.child {s t : OctadicPlacement} (hs : Horizontal s) (ht : Horizontal t) :
    Horizontal (s.child t) := by
  constructor
  · change (s.place t.center).ofLp 2 = 0
    rw [hs.place_height, ht.center_height, mul_zero]
  · intro x
    change (s.frame (t.frame x)).ofLp 2 = _
    rw [hs.frame_height, ht.frame_height]

/-- On a flat facet the isometric chart's positive normal factor is one. -/
theorem horizontal_of_flat_geometry {s : OctadicPlacement}
    (g : LocalFacetGeometry CapProfile.flat s) : Horizontal s := by
  refine ⟨(by simpa [CapProfile.flat] using g.center.symm), ?_⟩
  have hNormal (x : Ambient 3) : (s.frame x).ofLp 2 = g.normalScale * x.ofLp 2 := by
    simpa [CapProfile.flat] using g.normal x
  let e : Ambient 3 := WithLp.toLp 2 (Fin.snoc (fun _ : Fin 2 => (0:ℝ)) 1)
  have he : e.ofLp 2 = 1 := by
    change Fin.snoc (α := fun _ : Fin 3 => ℝ) (fun _ : Fin 2 => (0:ℝ)) 1 (Fin.last 2) = 1
    exact Fin.snoc_last _ _
  have hNorm : ‖e‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc, (show e.ofLp (Fin.last 2) = 1 from he)]
    simp [e, Fin.snoc_castSucc]
  have hUpper : g.normalScale ≤ 1 := by
    have h := PiLp.norm_apply_le (s.frame e) 2
    simpa only [Real.norm_eq_abs, hNormal, he, mul_one,
      abs_of_pos g.normalScale_pos, s.frame.norm_map, hNorm] using h
  have hInverse : g.normalScale * (s.frame.symm e).ofLp 2 = 1 := by
    rw [← hNormal, s.frame.apply_symm_apply, he]
  have hLower : 1 ≤ g.normalScale := by
    have h := PiLp.norm_apply_le (s.frame.symm e) 2
    have h' : |(s.frame.symm e).ofLp 2| ≤ 1 := by
      simpa only [Real.norm_eq_abs, s.frame.symm.norm_map, hNorm] using h
    calc
      1 = g.normalScale * (s.frame.symm e).ofLp 2 := hInverse.symm
      _ ≤ g.normalScale * 1 :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans h') g.normalScale_pos.le
      _ = g.normalScale := mul_one _
  intro x
  rw [hNormal, le_antisymm hUpper hLower, one_mul]

theorem not_highLabel_zero (n : ℕ) : ¬ highLabel 0 n := by
  simpa [highLabel, switchAt, quota] using Nat.not_lt_of_ge (Nat.sqrt_le' n)

theorem horizontal_flat_tree (positive : CapProfile) (T : PlacedTree)
    (geom : ∀ n, 0 < n → LocalFacetGeometry
      (profileAt 0 positive (T.site (T.parent n)).generation) (T.localPlacement n))
    (n : ℕ) : Horizontal (T.site n).placement := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa only [T.site_zero] using horizontal_unit
    · have g := geom n hn
      have hProfile : profileAt 0 positive (T.site (T.parent n)).generation = CapProfile.flat := by
        simp only [profileAt, ite_eq_right (not_highLabel_zero _)]
      rw [hProfile] at g
      rw [T.site_step hn]
      exact (ih _ (T.earlier n hn)).child (horizontal_of_flat_geometry g)

/-- Every installed cap in a horizontal low schedule is already in the
upper half-space, so no finite stage changes the fluid. -/
theorem fluidStage_eq_upperHalfSpace {p : ℝ} (positive : CapProfile) (sites : ℕ → Site)
    (low : ∀ j, ¬ highLabel p (sites j).generation)
    (charts : ∀ j, Horizontal (sites j).placement) (n : ℕ) :
    fluidStage p positive sites n = upperHalfSpace 2 := by
  induction n with
  | zero => exact fluidStage_zero _ _ _
  | succ n ih =>
    rw [fluidStage_succ, ih, siteCap_eq_oldFluid_of_low _ _ _ (low n)]
    apply union_eq_left.mpr
    rintro _ ⟨x, ⟨_, hx⟩, rfl⟩
    change 0 < ((sites n).placement.place x).ofLp 2
    rw [(charts n).place_height]
    exact mul_pos (octadicScale_pos _) hx

theorem horizontalRoot_graft_eq_upperHalfSpace {p : ℝ} (positive : CapProfile) (sites : ℕ → Site)
    (low : ∀ j, ¬ highLabel p (sites j).generation)
    (charts : ∀ j, Horizontal (sites j).placement) :
    horizontalRoot (graft p positive sites) = upperHalfSpace 2 := by
  rw [← fluidStage_union]
  simp_rw [fluidStage_eq_upperHalfSpace positive sites low charts, iUnion_const]

/-- The physical entrance law in the flat half-space. Since every starting
point is on the boundary, the stopped Brownian law is the plane embedding
of the original uniform probability. -/
theorem flatRootObservation_map :
    rootExperiment.map (rootObservation (upperHalfSpace 2)) = rootStartingLaw.map planeEmbed := by
  ext S hS
  rw [Measure.map_apply (measurable_rootObservation (isOpen_upperHalfSpace 2)) hS,
    Measure.map_apply (continuous_planeEmbed 2).measurable hS]
  rw [rootObservation_marginal (isOpen_upperHalfSpace 2)
    (fun y hy => (show 0 < y.ofLp 2 from hy).le) hS]
  rw [← lintegral_indicator_one ((continuous_planeEmbed 2).measurable hS)]
  exact lintegral_congr fun x => by
    rw [harmonicMeasure_of_notMem (isOpen_upperHalfSpace 2) (planeEmbed_notMem_upperHalfSpace x),
      Measure.dirac_apply' _ hS]
    rfl

theorem volume_openFootprint : volume (planeEmbed ⁻¹' openFootprintWindow) = 1 := by
  have h : planeEmbed ⁻¹' openFootprintWindow =
      (WithLp.ofLp (p := 2)) ⁻¹' univ.pi (fun _ : Fin 2 => Ioo (-(1/2:ℝ)) (1/2)) := by
    ext x
    change (∀ j : Fin 2, |(planeEmbed x).ofLp j.castSucc| < 1/2) ↔
      x.ofLp ∈ univ.pi (fun _ : Fin 2 => Ioo (-(1/2:ℝ)) (1/2))
    simp only [planeEmbed_coordinate, mem_univ_pi, mem_Ioo, abs_lt]
  rw [h, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet, volume_pi_pi]
  norm_num [Real.volume_Ioo]

private theorem openFootprint_subset_root : planeEmbed ⁻¹' openFootprintWindow ⊆ rootFootprint := by
  intro x hx
  change ∀ j : Fin 2, |(planeEmbed x).ofLp j.castSucc| < 1/2 at hx
  change x.ofLp ∈ univ.pi (fun _ : Fin 2 => Icc (-(1/2:ℝ)) (1/2))
  exact mem_univ_pi.mpr fun j => abs_le.mp ((planeEmbed_coordinate x j) ▸ (hx j).le)

theorem ae_openFootprint : ∀ᵐ x ∂rootStartingLaw, planeEmbed x ∈ openFootprintWindow := by
  have hM : MeasurableSet (planeEmbed ⁻¹' openFootprintWindow) :=
    (continuous_planeEmbed 2).measurable isOpen_openFootprintWindow.measurableSet
  have hMass : rootStartingLaw (planeEmbed ⁻¹' openFootprintWindow) = 1 := by
    rw [rootStartingLaw, Measure.restrict_eq_self _ openFootprint_subset_root, volume_openFootprint]
  change ∀ᵐ x ∂rootStartingLaw, x ∈ planeEmbed ⁻¹' openFootprintWindow
  apply ae_iff.mpr
  change rootStartingLaw (planeEmbed ⁻¹' openFootprintWindow)ᶜ = 0
  rw [measure_compl hM (by rw [hMass]; norm_num), hMass, measure_univ, tsub_self]

/-- The actual open-aperture restriction loses no mass in the flat case. -/
theorem horizontalRootMeasure_flat {G : Set (Ambient 3)}
    (hG : horizontalRoot G = upperHalfSpace 2) :
    horizontalRootMeasure G = rootStartingLaw.map planeEmbed := by
  rw [horizontalRootMeasure, horizontalRootPatch, hG, flatRootObservation_map]
  apply Measure.restrict_eq_self_of_ae_mem
  change ∀ᵐ y ∂rootStartingLaw.map planeEmbed, y ∈ openFootprintWindow ∧ y ∉ upperHalfSpace 2
  apply (ae_map_iff (μ := rootStartingLaw) (continuous_planeEmbed 2).measurable.aemeasurable
    (isOpen_openFootprintWindow.measurableSet.inter (isOpen_upperHalfSpace 2).measurableSet.compl)).2
  filter_upwards [ae_openFootprint] with x hx
  exact ⟨hx, planeEmbed_notMem_upperHalfSpace x⟩

theorem horizontalRootMeasure_flat_probability {G : Set (Ambient 3)}
    (hG : horizontalRoot G = upperHalfSpace 2) : IsProbabilityMeasure (horizontalRootMeasure G) := by
  rw [horizontalRootMeasure_flat hG]
  refine ⟨?_⟩
  rw [Measure.map_apply (continuous_planeEmbed 2).measurable MeasurableSet.univ,
    preimage_univ, measure_univ]

/-- At any positive-height pole the flat aperture has the same null sets
as the uniform stopped plane experiment. -/
theorem pole_aperture_null_iff {G : Set (Ambient 3)}
    (hInside : G ⊆ horizontalPyramid)
    (hG : horizontalRoot G = upperHalfSpace 2) (p : Ambient 3) (hp : p ∈ upperHalfSpace 2)
    {S : Set (Ambient 3)} (hS : MeasurableSet S) :
    ((harmonicMeasure (horizontalRoot G) p).restrict (horizontalRootPatch G)) S = 0 ↔
      horizontalRootMeasure G S = 0 :=
  horizontalRoot_restriction_null_iff hInside (hG ▸ isOpen_upperHalfSpace 2) p hp hS

private theorem planeEmbed_add (x y : Ambient 2) :
    planeEmbed (x + y) = planeEmbed x + planeEmbed y := by
  apply WithLp.ofLp_injective
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · change (planeEmbed (x + y)).ofLp 2 = (planeEmbed x).ofLp 2 + (planeEmbed y).ofLp 2
    simp
  · change (planeEmbed (x + y)).ofLp k.castSucc =
      (planeEmbed x).ofLp k.castSucc + (planeEmbed y).ofLp k.castSucc
    simp

private theorem planeEmbed_smul (c : ℝ) (x : Ambient 2) :
    planeEmbed (c • x) = c • planeEmbed x := by
  apply WithLp.ofLp_injective
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · change (planeEmbed (c • x)).ofLp 2 = c * (planeEmbed x).ofLp 2
    simp
  · change (planeEmbed (c • x)).ofLp k.castSucc = c * (planeEmbed x).ofLp k.castSucc
    simp

private theorem norm_planeEmbed (x : Ambient 2) : ‖planeEmbed x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc]
  simp

theorem isometry_planeEmbed : Isometry (@planeEmbed 2) := by
  apply Isometry.of_dist_eq
  intro x y
  have h := planeEmbed_add (x - y) y
  rw [sub_add_cancel] at h
  rw [dist_eq_norm, dist_eq_norm, ← eq_sub_of_add_eq h.symm, norm_planeEmbed]

private theorem planeEmbed_injective : Function.Injective (@planeEmbed 2) :=
  (show Function.LeftInverse (@dropLast 2) (@planeEmbed 2) from dropLast_planeEmbed).injective

private noncomputable def planarFrame {s : OctadicPlacement} (hs : Horizontal s) :
    Ambient 2 ≃ₗᵢ[ℝ] Ambient 2 where
  toFun := fun x => dropLast (s.frame (planeEmbed x))
  invFun := fun x => dropLast (s.frame.symm (planeEmbed x))
  left_inv := fun x => by
    dsimp
    rw [planeEmbed_dropLast_of_last_zero (show (s.frame (planeEmbed x)).ofLp 2 = 0 by simp [hs.frame_height]),
      s.frame.symm_apply_apply, dropLast_planeEmbed]
  right_inv := fun x => by
    dsimp
    have hz := hs.frame_height (s.frame.symm (planeEmbed x))
    rw [s.frame.apply_symm_apply, planeEmbed_height] at hz
    rw [planeEmbed_dropLast_of_last_zero (show (s.frame.symm (planeEmbed x)).ofLp 2 = 0 from hz.symm),
      s.frame.apply_symm_apply, dropLast_planeEmbed]
  map_add' := fun x y => by rw [planeEmbed_add, map_add]; rfl
  map_smul' := fun c x => by rw [planeEmbed_smul, map_smul]; rfl
  norm_map' := fun x => by
    change ‖dropLast (s.frame (planeEmbed x))‖ = ‖x‖
    rw [← norm_planeEmbed (dropLast (s.frame (planeEmbed x))),
      planeEmbed_dropLast_of_last_zero (show (s.frame (planeEmbed x)).ofLp 2 = 0 by simp [hs.frame_height]),
      s.frame.norm_map, norm_planeEmbed]

/-- The literal 3-dimensional cylinder base in its site's chart. -/
noncomputable def cylinder (s : OctadicPlacement) : Set (Ambient 3) :=
  s.chart '' (planeEmbed '' rootFootprint)

private noncomputable def planarPlacement {s : OctadicPlacement} (hs : Horizontal s) :
    Ambient 2 → Ambient 2 :=
  fun x => octadicScale s.exponent • planarFrame hs x + dropLast s.center

private theorem embed_planarPlacement {s : OctadicPlacement} (hs : Horizontal s) (x : Ambient 2) :
    planeEmbed (planarPlacement hs x) = s.chart (planeEmbed x) := by
  change planeEmbed (octadicScale s.exponent • dropLast (s.frame (planeEmbed x)) + dropLast s.center) =
    s.center + octadicScale s.exponent • s.frame (planeEmbed x)
  rw [planeEmbed_add, planeEmbed_smul,
    planeEmbed_dropLast_of_last_zero (show (s.frame (planeEmbed x)).ofLp 2 = 0 by simp [hs.frame_height]),
    planeEmbed_dropLast_of_last_zero (show s.center.ofLp 2 = 0 from hs.center_height)]
  exact add_comm _ _

private theorem cylinder_eq_planeEmbed {s : OctadicPlacement} (hs : Horizontal s) :
    cylinder s = planeEmbed '' (planarPlacement hs '' rootFootprint) := by
  rw [cylinder, image_image, image_image]
  congr 1
  funext x
  exact (embed_planarPlacement hs x).symm

private theorem planarPlacement_image {s : OctadicPlacement} (hs : Horizontal s) :
    planarPlacement hs '' rootFootprint = (fun x => x + dropLast s.center) ''
      (octadicScale s.exponent • ((planarFrame hs) '' rootFootprint)) := by
  rw [← image_smul, image_image, image_image]
  rfl

private theorem measurable_planarFrame_image {s : OctadicPlacement} (hs : Horizontal s) :
    MeasurableSet ((planarFrame hs) '' rootFootprint) :=
  ((planarFrame hs).toHomeomorph.measurableEmbedding.measurableSet_image).mpr
    measurableSet_rootFootprint

private theorem measurable_planarPlacement_image {s : OctadicPlacement} (hs : Horizontal s) :
    MeasurableSet (planarPlacement hs '' rootFootprint) := by
  rw [planarPlacement_image hs]
  apply ((Homeomorph.addRight (dropLast s.center)).measurableEmbedding.measurableSet_image).mpr
  exact (measurable_planarFrame_image hs).const_smul_of_ne_zero (octadicScale_pos s.exponent).ne'

private theorem volume_planarPlacement_image {s : OctadicPlacement} (hs : Horizontal s) :
    volume (planarPlacement hs '' rootFootprint) = ENNReal.ofReal ((octadicScale s.exponent)^2) := by
  have hh : volume (planarFrame hs '' rootFootprint) = volume rootFootprint := by
    calc
      _ = (volume.map (planarFrame hs)) ((planarFrame hs) '' rootFootprint) :=
        congrArg (fun μ : Measure (Ambient 2) => μ ((planarFrame hs) '' rootFootprint))
          (planarFrame hs).measurePreserving.map_eq.symm
      _ = _ := by
        rw [Measure.map_apply (planarFrame hs).continuous.measurable (measurable_planarFrame_image hs),
          preimage_image_eq _ (planarFrame hs).injective]
  rw [planarPlacement_image hs, image_add_right, measure_preimage_add_right,
    Measure.addHaar_smul_of_nonneg volume
    (octadicScale_pos _).le, hh, volume_rootFootprint, mul_one]
  simp

theorem measurableSet_cylinder {s : OctadicPlacement} (hs : Horizontal s) :
    MeasurableSet (cylinder s) := by
  rw [cylinder_eq_planeEmbed hs]
  have h : planeEmbed '' (planarPlacement hs '' rootFootprint) =
      {z : Ambient 3 | z.ofLp 2 = 0} ∩ dropLast ⁻¹' (planarPlacement hs '' rootFootprint) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨planeEmbed_height x, by simpa only [mem_preimage, dropLast_planeEmbed] using hx⟩
    · rintro ⟨hz, hx⟩
      exact ⟨dropLast z, hx, planeEmbed_dropLast_of_last_zero hz⟩
  rw [h]
  exact (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)
    continuous_const).measurableSet.inter ((continuous_dropLast 2).measurable
    (measurable_planarPlacement_image hs))

/-- Literal aperture mass of an inscribed horizontal cylinder is its
physical squared width, even if the chart rotates the square. -/
theorem cylinder_mass {G : Set (Ambient 3)} (hG : horizontalRoot G = upperHalfSpace 2)
    {s : OctadicPlacement} (hs : Horizontal s) (inside : cylinder s ⊆ planeEmbed '' rootFootprint) :
    horizontalRootMeasure G (cylinder s) = ENNReal.ofReal ((octadicScale s.exponent)^2) := by
  have hSub : planeEmbed ⁻¹' cylinder s ⊆ rootFootprint := by
    exact (preimage_image_eq rootFootprint planeEmbed_injective) ▸ preimage_mono inside
  rw [horizontalRootMeasure_flat hG,
    Measure.map_apply (continuous_planeEmbed 2).measurable (measurableSet_cylinder hs),
    rootStartingLaw, Measure.restrict_eq_self _ hSub, cylinder_eq_planeEmbed hs,
    preimage_image_eq _ planeEmbed_injective, volume_planarPlacement_image hs]

/-- The same geometric nesting as for the active site windows places each
closed flat cylinder in the closed root footprint. -/
theorem cylinder_subset_root_of_window {s : OctadicPlacement} (hs : Horizontal s)
    (inside : s.chart '' horizontalPyramid ⊆ horizontalPyramid) :
    cylinder s ⊆ planeEmbed '' rootFootprint := by
  intro z hz
  obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hz
  have hxClosure : planeEmbed x ∈ closure horizontalPyramid := by
    have h : (fun t : ℝ => t • planeEmbed x) '' Ioo 0 1 ⊆ horizontalPyramid := by
      rintro _ ⟨t, ht, rfl⟩ j
      have hb : |x.ofLp j| ≤ 1/2 :=
        abs_le.mpr (mem_univ_pi.mp hx j)
      change |t * (planeEmbed x).ofLp 2| <
        (1/5:ℝ) * (1/2 - |t * (planeEmbed x).ofLp j.castSucc|)
      rw [planeEmbed_height, planeEmbed_coordinate, mul_zero, abs_zero, abs_mul, abs_of_pos ht.1]
      have ht_lt : t < 1 := ht.2
      linarith [mul_le_mul_of_nonneg_left hb ht.1.le]
    apply closure_mono h
    apply image_closure_subset_closure_image (continuous_id.smul continuous_const)
    exact ⟨1, by rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]; simp, one_smul ℝ _⟩
  have zClosure : s.chart (planeEmbed x) ∈ closure horizontalPyramid :=
    closure_mono inside
      (image_closure_subset_closure_image s.chart.continuous ⟨planeEmbed x, hxClosure, rfl⟩)
  have zHeight : (s.chart (planeEmbed x)).ofLp 2 = 0 := by
    change (s.place (planeEmbed x)).ofLp 2 = 0
    rw [hs.place_height, planeEmbed_height, mul_zero]
  refine ⟨dropLast (s.chart (planeEmbed x)), ?_, planeEmbed_dropLast_of_last_zero zHeight⟩
  apply mem_univ_pi.mpr
  intro j
  apply abs_le.mp
  have hSub : horizontalPyramid ⊆ {y : Ambient 3 | |y.ofLp j.castSucc| ≤ 1/2} := by
    intro y hy
    change |y.ofLp j.castSucc| ≤ 1/2
    have h := hy j
    change |y.ofLp 2| < (1/5:ℝ) * (1/2 - |y.ofLp j.castSucc|) at h
    linarith [abs_nonneg (y.ofLp 2)]
  have hClosed : IsClosed {y : Ambient 3 | |y.ofLp j.castSucc| ≤ 1/2} :=
    isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j.castSucc).abs continuous_const
  exact ((closure_minimal hSub hClosed) zClosure : |(s.chart (planeEmbed x)).ofLp j.castSucc| ≤ 1/2)

/-- Cumulative information is twice the physical logarithmic clock at
every flat cylinder. This uses the actual Brownian aperture law. -/
theorem cylinder_information {G : Set (Ambient 3)} (hG : horizontalRoot G = upperHalfSpace 2)
    {s : OctadicPlacement} (hs : Horizontal s) (inside : cylinder s ⊆ planeEmbed '' rootFootprint) :
    -Real.log ((horizontalRootMeasure G).real (cylinder s)) =
      2 * (-Real.log (octadicScale s.exponent)) := by
  rw [measureReal_def, cylinder_mass hG hs inside, ENNReal.toReal_ofReal (sq_nonneg _),
    Real.log_pow]
  push_cast
  ring

/-- The child/parent conditional information uses the actual mass ratio.
Its width ratio is the local octadic scale of the child chart. -/
theorem child_information {G : Set (Ambient 3)} (hG : horizontalRoot G = upperHalfSpace 2)
    {s t : OctadicPlacement} (hs : Horizontal s) (ht : Horizontal t)
    (parentInside : cylinder s ⊆ planeEmbed '' rootFootprint)
    (childInside : cylinder (s.child t) ⊆ planeEmbed '' rootFootprint) :
    -Real.log (conditionalWeight (horizontalRootMeasure G) (cylinder s) (cylinder (s.child t))) =
      2 * (-Real.log (octadicScale t.exponent)) := by
  simp only [conditionalWeight, measureReal_def,
    cylinder_mass hG hs parentInside, cylinder_mass hG (hs.child ht) childInside,
    ENNReal.toReal_ofReal (sq_nonneg _)]
  have hscale : octadicScale (s.child t).exponent =
      octadicScale s.exponent * octadicScale t.exponent :=
    octadicScale_add s.exponent t.exponent
  have hp : octadicScale s.exponent ≠ 0 := (octadicScale_pos _).ne'
  rw [hscale, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 hp), Real.log_pow]
  push_cast
  ring

/-- On any coded sequence of actual flat cylinders, whenever its
information and width rates exist they satisfy the flat identity. -/
theorem flat_rate_identity {G : Set (Ambient 3)} (hG : horizontalRoot G = upperHalfSpace 2)
    (s : ℕ → OctadicPlacement) (hs : ∀ n, Horizontal (s n))
    (inside : ∀ n, cylinder (s n) ⊆ planeEmbed '' rootFootprint)
    {h χ : ℝ}
    (hRate : Tendsto (fun n : ℕ =>
      -Real.log ((horizontalRootMeasure G).real (cylinder (s n))) / n) atTop (𝓝 h))
    (χRate : Tendsto (fun n : ℕ => -Real.log (octadicScale (s n).exponent) / n) atTop (𝓝 χ)) :
    h = 2 * χ := by
  apply tendsto_nhds_unique hRate
  convert χRate.const_mul 2 using 1
  funext n
  rw [cylinder_information hG (hs n) (inside n)]
  ring

/-- The literal flat graft has the squared-width cylinder law at every
installed site, using its physical chart and the same containment needed
by the graft itself. -/
theorem flat_graft_cylinder_mass (positive : CapProfile) (sites : ℕ → Site)
    (charts : ∀ n, Horizontal (sites n).placement)
    (inside : ∀ n, siteWindow (sites n) ⊆ horizontalPyramid) (n : ℕ) :
    horizontalRootMeasure (graft 0 positive sites) (cylinder (sites n).placement) =
      ENNReal.ofReal ((octadicScale (sites n).placement.exponent)^2) :=
  cylinder_mass (horizontalRoot_graft_eq_upperHalfSpace positive sites
    (fun j => not_highLabel_zero (sites j).generation) charts) (charts n)
      (cylinder_subset_root_of_window (charts n) (inside n))

/-- With the usual local geometry and physical incidence certificates,
the all-flat marked tree has the squared-width cylinder law. -/
theorem flat_tree_cylinder_mass (positive : CapProfile) (T : PlacedTree)
    (geom : ∀ n, 0 < n → LocalFacetGeometry
      (profileAt 0 positive (T.site (T.parent n)).generation) (T.localPlacement n))
    (incidence : FacetIncidence 0 positive T) (n : ℕ) :
    horizontalRootMeasure (graft 0 positive T.site) (cylinder (T.site n).placement) =
      ENNReal.ofReal ((octadicScale (T.site n).placement.exponent)^2) :=
  flat_graft_cylinder_mass positive T.site (horizontal_flat_tree positive T geom)
    incidence.inside_root n

private theorem aperture_ball_mass {G : Set (Ambient 3)} (hG : horizontalRoot G = upperHalfSpace 2)
    (x : Ambient 2) {r : ℝ} (inside : Metric.ball x r ⊆ rootFootprint) :
    horizontalRootMeasure G (Metric.ball (planeEmbed x) r) =
      ENNReal.ofReal r ^ 2 * ENNReal.ofReal Real.pi := by
  have hball : planeEmbed ⁻¹' Metric.ball (planeEmbed x) r = Metric.ball x r := by
    ext y
    change dist (planeEmbed y) (planeEmbed x) < r ↔ dist y x < r
    rw [isometry_planeEmbed.dist_eq]
  rw [horizontalRootMeasure_flat hG, Measure.map_apply (continuous_planeEmbed 2).measurable
    Metric.isOpen_ball.measurableSet, hball,
    rootStartingLaw, Measure.restrict_eq_self _ inside, EuclideanSpace.volume_ball_fin_two]

private theorem aperture_localDimension_at {G : Set (Ambient 3)}
    (hG : horizontalRoot G = upperHalfSpace 2) (x : Ambient 2)
    (hx : planeEmbed x ∈ openFootprintWindow) :
    Tendsto (localDimensionQuotient (horizontalRootMeasure G) (planeEmbed x)) (𝓝[>] 0) (𝓝 2) := by
  have hOpen : IsOpen (planeEmbed ⁻¹' openFootprintWindow) :=
    isOpen_openFootprintWindow.preimage (continuous_planeEmbed 2)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hOpen x hx
  have hLim : Tendsto (fun r : ℝ => Real.log Real.pi / Real.log r + 2) (𝓝[>] 0) (𝓝 2) := by
    simpa only [zero_add] using
      (Real.tendsto_log_nhdsGT_zero.const_div_atBot (Real.log Real.pi)).add
        (tendsto_const_nhds (x := (2 : ℝ)))
  refine hLim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one' ℝ))] with r hr hrδ hr1
  have hrp : 0 < r := hr
  have hr1' : r < 1 := hr1
  have hlog := (Real.log_neg hrp hr1').ne
  have hInside : Metric.ball x r ⊆ rootFootprint :=
    (Metric.ball_subset_ball (mem_Iio.mp hrδ).le).trans (hball.trans openFootprint_subset_root)
  simp only [localDimensionQuotient, aperture_ball_mass hG x hInside, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hrp.le, ENNReal.toReal_ofReal Real.pi_pos.le,
    Real.log_mul (pow_ne_zero 2 hrp.ne') Real.pi_ne_zero, Real.log_pow, Nat.cast_ofNat]
  field_simp
  ring

/-- The actual flat aperture is exact dimensional with exponent two. -/
theorem aperture_exactDimension {G : Set (Ambient 3)} (hG : horizontalRoot G = upperHalfSpace 2) :
    ∀ᵐ z ∂horizontalRootMeasure G,
      Tendsto (localDimensionQuotient (horizontalRootMeasure G) z) (𝓝[>] 0) (𝓝 2) := by
  have hAE : ∀ᵐ z ∂horizontalRootMeasure G, z ∈ openFootprintWindow ∧ z.ofLp 2 = 0 := by
    rw [horizontalRootMeasure_flat hG]
    apply (ae_map_iff (μ := rootStartingLaw) (continuous_planeEmbed 2).measurable.aemeasurable
      (isOpen_openFootprintWindow.measurableSet.inter
        (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)
          continuous_const).measurableSet)).2
    filter_upwards [ae_openFootprint] with x hx
    exact ⟨hx, planeEmbed_height x⟩
  filter_upwards [hAE] with z hz
  have h : planeEmbed (dropLast z) = z := planeEmbed_dropLast_of_last_zero hz.2
  exact h ▸ aperture_localDimension_at hG (dropLast z) (h.symm ▸ hz.1)

/-- The same conclusion holds for the aperture restriction of the exit
law from any pole of strictly positive height. -/
theorem pole_aperture_exactDimension {G : Set (Ambient 3)} (hInside : G ⊆ horizontalPyramid)
    (hG : horizontalRoot G = upperHalfSpace 2) (p : Ambient 3) (hp : p ∈ upperHalfSpace 2) :
    let μ := (harmonicMeasure (horizontalRoot G) p).restrict (horizontalRootPatch G)
    ∀ᵐ z ∂μ, Tendsto (localDimensionQuotient μ z) (𝓝[>] 0) (𝓝 2) := by
  dsimp only
  let : IsProbabilityMeasure (harmonicMeasure (horizontalRoot G) p) := by
    rw [hG]
    exact firstExitLaw_isProbabilityMeasure (isOpen_upperHalfSpace 2) _ (upperHalfSpace_ae_finiteExit p)
  have hAC := horizontalRoot_absolutelyContinuous hInside (hG ▸ isOpen_upperHalfSpace 2) p hp
  filter_upwards [ae_localDimensionQuotient_iff_of_absolutelyContinuous hAC,
    hAC.ae_le (aperture_exactDimension hG)] with z hEq hDim
  exact (hEq 2).2 hDim

end ABG4.FlatRate
