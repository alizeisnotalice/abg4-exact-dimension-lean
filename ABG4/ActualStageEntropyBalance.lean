module

public import ABG4.MixedHighStageEntropy
public import ABG4.PhysicalMixedPreGroup
import ABG4.PhysicalWordComparison
import Harmonic.AffineFaceFlux
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

namespace ABG4.ActualStageEntropyBalance

open Finset Harmonic MeasureTheory MixedHighGridCoupling MixedHighStageArea MixedHighStageEntropy
open MixedPhaseGeometry OrganizedSites PhysicalMixedLayout PhysicalMixedPreGroup PhysicalStage
open RoundedGenerator Set SixFaces WidthAgeGeometry
open scoped ENNReal

noncomputable section

local notation "area" => (μHE[2] : Measure (Ambient 3))

variable {t : Ambient 2 → ℝ}

/-- At physical level `m`, the grid samples the stage before that width group. -/
theorem preGridStage_eq_preGroup (B : GeneratorBounds t) (m : ℕ) :
    preGridStage B m = preGroupFluid B 1 m := by
  let L := layout (roundedNodeHeight t) 1
  cases m with
  | zero =>
    have hZero : widthStart L 0 = 0 := by
      by_contra! h
      exact Nat.not_lt_zero _ ((lt_widthStart_iff L 0 0).mp (Nat.zero_lt_of_ne_zero h))
    change stage B 1 0 = stage B 1 (widthStart L 0)
    rw [hZero]
  | succ m =>
    have hCut : cutoff t 1 m = widthStart L (m+1) := by
      by_contra! h
      rcases lt_or_gt_of_ne h with hlt | hgt
      · have hWidth := (lt_widthStart_iff L (m+1) (cutoff t 1 m)).mp hlt
        exact (Nat.lt_irrefl _) ((cutoff_spec t 1 m (cutoff t 1 m)).mpr (Nat.lt_succ_iff.mp hWidth))
      · have hWidth := (cutoff_spec t 1 m (widthStart L (m+1))).mp hgt
        exact (Nat.lt_irrefl _) ((lt_widthStart_iff L (m+1) (widthStart L (m+1))).mpr
          (Nat.lt_succ_iff.mpr hWidth))
    change stage B 1 (cutoff t 1 m) = stage B 1 (widthStart L (m+1))
    rw [hCut]

theorem site_open (B : GeneratorBounds t) (n : ℕ) : IsOpen (stage B 1 n) :=
  fluidStage_open 1 (positiveProfile B) (tree t 1).site n

private theorem site_graft_subset (B : GeneratorBounds t) (n : ℕ) :
    graftStage 1 (positiveProfile B) (tree t 1).site n ⊆ horizontalPyramid :=
  graftStage_subset_horizontalPyramid 1 (positiveProfile B) (tree t 1).site
    (facetIncidence B 1).inside_root n

/-- The exterior beyond the aperture is the same flat surface at every stage. -/
theorem frontier_outside_aperture (B : GeneratorBounds t) (n : ℕ) :
    frontier (stage B 1 n) ∩ openFootprintWindowᶜ =
      Set.range (@planeEmbed 2) ∩ openFootprintWindowᶜ := by
  let H := upperHalfSpace 2
  let G := graftStage 1 (positiveProfile B) (tree t 1).site n
  have hStage : stage B 1 n = H ∪ G := rfl
  have hPlane : Set.range (@planeEmbed 2) = {z | z.ofLp (2 : Fin 3) = 0} := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact FlatRate.planeEmbed_height x
    · exact fun hz => ⟨dropLast z, planeEmbed_dropLast_of_last_zero hz⟩
  have hH : closure H ⊆ {z | 0 ≤ z.ofLp (2 : Fin 3)} :=
    closure_minimal (fun z hz => show 0 ≤ z.ofLp (2 : Fin 3) from le_of_lt hz)
      (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2))
  have hLimit (j : Fin 2) : closure G ⊆
      {z | |z.ofLp (2 : Fin 3)| ≤ (1/5)*(1/2-|z.ofLp j.castSucc|)} :=
    closure_minimal (fun _ hz => (site_graft_subset B n hz j).le)
      (isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).abs
        (continuous_const.mul (continuous_const.sub
          (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j.castSucc).abs)))
  have hPlaneClosure (x : Ambient 2) : planeEmbed x ∈ closure H := by
    have hCont : Continuous (fun v : ℝ => horizontalLayer v x) :=
      continuous_horizontalLayer.comp (continuous_id.prodMk continuous_const)
    have hImage : (fun v : ℝ => horizontalLayer v x) '' Ioi 0 ⊆ H := by
      rintro _ ⟨v, hv, rfl⟩
      change 0 < (horizontalLayer v x).ofLp (Fin.last 2)
      simpa only [horizontalLayer_height] using (Set.mem_Ioi.mp hv)
    exact closure_mono hImage
      (image_closure_subset_closure_image hCont ⟨0, by simp [closure_Ioi], horizontalLayer_zero x⟩)
  ext z
  constructor
  · rintro ⟨hz, hOut⟩
    refine ⟨?_, hOut⟩
    rw [frontier, (site_open B n).interior_eq, hStage, closure_union] at hz
    have hTop : z.ofLp (2 : Fin 3) ≤ 0 := le_of_not_gt (fun h => hz.2 (Or.inl h))
    have hBottom : 0 ≤ z.ofLp (2 : Fin 3) := by
      rcases hz.1 with h | h
      · exact hH h
      · have hNot : ∃ j : Fin 2, 1/2 ≤ |z.ofLp j.castSucc| := by
          by_contra! hAll
          exact hOut hAll
        obtain ⟨j, hj⟩ := hNot
        have hBounds := hLimit j h
        change |z.ofLp (2 : Fin 3)| ≤ _ at hBounds
        have hAbs : |z.ofLp (2 : Fin 3)| ≤ 0 := by linarith
        rw [abs_le] at hAbs
        simpa only [neg_zero] using hAbs.1
    rw [hPlane]
    exact le_antisymm hTop hBottom
  · rintro ⟨⟨x, rfl⟩, hOut⟩
    refine ⟨?_, hOut⟩
    rw [frontier, (site_open B n).interior_eq, hStage, closure_union]
    exact ⟨Or.inl (hPlaneClosure x),
      fun h => h.elim (FlatRate.planeEmbed_notMem_upperHalfSpace x)
        (fun hx => hOut (horizontalPyramid_subset_openFootprintWindow (site_graft_subset B n hx)))⟩

private theorem initial_frontier (B : GeneratorBounds t) : frontier (stage B 1 0) =
    range (@planeEmbed 2) := by
  change frontier (fluidStage 1 (positiveProfile B) (tree t 1).site 0) = _
  rw [fluidStage_zero]
  change frontier {z : Ambient 3 | 0 < z.ofLp (2 : Fin 3)} = _
  ext z
  constructor
  · intro hz
    have hOpen : IsOpen {z : Ambient 3 | 0 < z.ofLp (2 : Fin 3)} :=
      isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)
    rw [frontier, hOpen.interior_eq] at hz
    have hClosed : IsClosed {z : Ambient 3 | 0 ≤ z.ofLp (2 : Fin 3)} :=
      isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)
    have h : 0 ≤ z.ofLp (2 : Fin 3) := closure_minimal (fun p hp => show (0:ℝ) ≤ p.ofLp (2 : Fin 3) from le_of_lt hp) hClosed hz.1
    exact ⟨dropLast z, planeEmbed_dropLast_of_last_zero (le_antisymm (le_of_not_gt hz.2) h)⟩
  · rintro ⟨x, rfl⟩
    have hCont : Continuous (fun v : ℝ => horizontalLayer v x) :=
      continuous_horizontalLayer.comp (continuous_id.prodMk continuous_const)
    have hImage : (fun v : ℝ => horizontalLayer v x) '' Ioi 0 ⊆ upperHalfSpace 2 := by
      rintro _ ⟨v, hv, rfl⟩
      change 0 < (horizontalLayer v x).ofLp (Fin.last 2)
      simpa only [horizontalLayer_height] using (Set.mem_Ioi.mp hv)
    exact ⟨closure_mono hImage (image_closure_subset_closure_image hCont
      ⟨0, by simp [closure_Ioi], horizontalLayer_zero x⟩),
      fun hx => FlatRate.planeEmbed_notMem_upperHalfSpace x (interior_subset hx)⟩

private theorem plane_area : (volume : Measure (Ambient 2)).map (@planeEmbed 2) =
    (area).restrict (range (@planeEmbed 2)) := by
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2]
  exact (Harmonic.isometry_planeEmbed (n := 2)).map_euclideanHausdorffMeasure

/-- Unnormalized, whole-plane entrance flux at a serial site stage. -/
def siteFlux (B : GeneratorBounds t) (n : ℕ) : Measure (Ambient 3) :=
  planarEntranceMeasure (site_open B n)

/-- Euclidean surface area of the frontier after the first `n` sites. -/
def siteArea (B : GeneratorBounds t) (n : ℕ) : Measure (Ambient 3) :=
  (area).restrict (frontier (stage B 1 n))

/-- Unnormalized aperture flux at the serial stage. -/
def apertureFlux (B : GeneratorBounds t) (n : ℕ) : Measure (Ambient 3) :=
  (siteFlux B n).restrict openFootprintWindow

/-- Euclidean surface area in the fixed open aperture after `n` sites. -/
def apertureArea (B : GeneratorBounds t) (n : ℕ) : Measure (Ambient 3) :=
  (siteArea B n).restrict openFootprintWindow

/-- A physical density of the literal whole-plane exit law. Only the aperture
entropy is required to be individually integrable. -/
structure SiteDensities (B : GeneratorBounds t) where
  density : ℕ → Ambient 3 → ℝ
  measurable_density : ∀ n, Measurable (density n)
  nonnegative : ∀ n, 0 ≤ᵐ[siteArea B n] density n
  measure_eq : ∀ n, siteFlux B n = (siteArea B n).withDensity (fun z => ENNReal.ofReal (density n z))
  aperture_entropy_integrable : ∀ n, Integrable (fun z => fluxEntropy (density n z)) (apertureArea B n)

private theorem planeFlux_sigmaFinite :
    SigmaFinite ((volume : Measure (Ambient 2)).map (@planeEmbed 2)) :=
  ((Harmonic.isometry_planeEmbed (n := 2)).isClosedEmbedding.measurableEmbedding).sigmaFinite_map

private theorem initial_flux (B : GeneratorBounds t) :
    siteFlux B 0 = (volume : Measure (Ambient 2)).map (@planeEmbed 2) := by
  ext S hS
  rw [siteFlux, planarEntranceMeasure_apply _ hS,
    Measure.map_apply (continuous_planeEmbed 2).measurable hS]
  have hNone (x : Ambient 2) : planeEmbed x ∉ stage B 1 0 := by
    change planeEmbed x ∉ fluidStage 1 (positiveProfile B) (tree t 1).site 0
    rw [fluidStage_zero]
    exact FlatRate.planeEmbed_notMem_upperHalfSpace x
  rw [← lintegral_indicator_one ((continuous_planeEmbed 2).measurable hS)]
  apply lintegral_congr
  intro x
  rw [harmonicMeasure_of_notMem (site_open B 0) (hNone x), Measure.dirac_apply' _ hS]
  rfl

/-- Aperture entropy, using the same physical normalization at every stage. -/
def apertureEntropy (B : GeneratorBounds t) (F : SiteDensities B) (n : ℕ) : ℝ :=
  ∫ z, fluxEntropy (F.density n z) ∂apertureArea B n

/-- Initial whole-plane entrance has unit density in physical surface units. -/
theorem initial_siteDensity_ae_eq_one (B : GeneratorBounds t) {q : Ambient 3 → ℝ}
    (hq : Measurable q) (hq₀ : 0 ≤ᵐ[siteArea B 0] q)
    (hDensity : siteFlux B 0 = (siteArea B 0).withDensity (fun z => ENNReal.ofReal (q z))) :
    q =ᵐ[siteArea B 0] 1 := by
  have hArea : siteArea B 0 = (volume : Measure (Ambient 2)).map (@planeEmbed 2) := by
    rw [siteArea, initial_frontier, ← plane_area]
  have : SigmaFinite (siteArea B 0) := hArea.symm ▸ planeFlux_sigmaFinite
  have hEq : (siteArea B 0).withDensity (fun z => ENNReal.ofReal (q z)) =
      (siteArea B 0).withDensity 1 := by
    rw [← hDensity, withDensity_one, initial_flux, hArea]
  have hAE := (withDensity_eq_iff_of_sigmaFinite hq.ennreal_ofReal.aemeasurable
    aemeasurable_const).mp hEq
  filter_upwards [hAE, hq₀] with x hx hx₀
  change ENNReal.ofReal (q x) = 1 at hx
  have hh := congrArg ENNReal.toReal hx
  change q x = 1
  rwa [ENNReal.toReal_ofReal hx₀, ENNReal.toReal_one] at hh

/-- The physical flat aperture starts with constant unit flux. -/
theorem apertureEntropy_zero (B : GeneratorBounds t) (F : SiteDensities B) :
    apertureEntropy B F 0 = 0 := by
  have hAE := initial_siteDensity_ae_eq_one B (F.measurable_density 0)
    (F.nonnegative 0) (F.measure_eq 0)
  unfold apertureEntropy
  rw [← integral_zero (μ := apertureArea B 0) (G := ℝ)]
  refine integral_congr_ae (ae_restrict_of_ae (μ := siteArea B 0) ?_)
  filter_upwards [hAE] with x hx
  simp only [fluxEntropy, hx, Pi.one_apply, Real.log_one, mul_zero]


def exterior : Set (Ambient 3) :=
  range (@planeEmbed 2) ∩ openFootprintWindowᶜ

private theorem measurable_exterior : MeasurableSet exterior := by
  have hr := (Harmonic.isometry_planeEmbed (n := 2)).isClosedEmbedding.isClosed_range
  exact hr.measurableSet.inter isOpen_openFootprintWindow.measurableSet.compl

private theorem exterior_subset_frontier (B : GeneratorBounds t) (n : ℕ) :
    exterior ⊆ frontier (stage B 1 n) := by
  rw [exterior, ← frontier_outside_aperture B n]
  exact inter_subset_left

private theorem restrict_siteArea_of_subset (B : GeneratorBounds t) (n : ℕ)
    {S : Set (Ambient 3)} (hS : MeasurableSet S) (hSub : S ⊆ frontier (stage B 1 n)) :
    (siteArea B n).restrict S = (area).restrict S := by
  rw [siteArea, Measure.restrict_restrict hS, inter_eq_left.mpr hSub]

private theorem restrict_siteFlux_le (B : GeneratorBounds t) {n m : ℕ} (hNM : n ≤ m)
    {S : Set (Ambient 3)} (hS : MeasurableSet S) (hOut : S ⊆ (stage B 1 m)ᶜ) :
    (siteFlux B n).restrict S ≤ (siteFlux B m).restrict S := by
  apply Measure.le_iff.mpr
  intro E hE
  rw [siteFlux, siteFlux, Measure.restrict_apply hE, Measure.restrict_apply hE,
    planarEntranceMeasure_apply _ (hE.inter hS), planarEntranceMeasure_apply _ (hE.inter hS)]
  have hLow := horizontalRoot_bounded_below (site_graft_subset B m)
  exact lintegral_mono fun x => harmonicMeasure_le_of_target_subset_compl (planeEmbed x)
    (site_open B n) (site_open B m) (fluidStage_monotone 1 (positiveProfile B) (tree t 1).site hNM)
    (fun z => euclideanWiener_ae_finiteExit_of_lower_coordinate_bound z (2 : Fin 3) hLow)
    (hE.inter hS) (inter_subset_right.trans hOut)

private theorem density_le_of_measure_le {σ : Measure (Ambient 3)} [SigmaFinite σ]
    {f g : Ambient 3 → ℝ} (hf : Measurable f) (hf₀ : 0 ≤ᵐ[σ] f) (hg₀ : 0 ≤ᵐ[σ] g)
    (h : σ.withDensity (fun z => ENNReal.ofReal (f z)) ≤
      σ.withDensity (fun z => ENNReal.ofReal (g z))) : f ≤ᵐ[σ] g := by
  have hAE : (fun z => ENNReal.ofReal (f z)) ≤ᵐ[σ] fun z => ENNReal.ofReal (g z) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hf.ennreal_ofReal
    intro S hS _
    rw [← withDensity_apply _ hS, ← withDensity_apply _ hS]
    exact h S
  filter_upwards [hAE, hf₀, hg₀] with z hzg hz hz'
  change ENNReal.ofReal (f z) ≤ ENNReal.ofReal (g z) at hzg
  simpa only [ENNReal.toReal_ofReal hz, ENNReal.toReal_ofReal hz'] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hzg

private theorem density_on_exterior (B : GeneratorBounds t) (F : SiteDensities B) (n : ℕ) :
    (siteFlux B n).restrict exterior =
      ((area).restrict exterior).withDensity (fun z => ENNReal.ofReal (F.density n z)) := by
  rw [F.measure_eq, restrict_withDensity measurable_exterior,
    restrict_siteArea_of_subset B n measurable_exterior (exterior_subset_frontier B n)]

/-- Outside the open aperture, the time-zero planar background gives `q_old ≥ 1`
and nested continuation gives `q_new ≥ q_old`. The signed entropy change is
therefore nonnegative on this exterior, even though its area is infinite. -/
theorem shared_exterior_entropy_nonneg (B : GeneratorBounds t)
    (F : SiteDensities B) {n m : ℕ} (hNM : n ≤ m) :
    0 ≤ᵐ[(area).restrict exterior]
      (fun z => fluxEntropy (F.density m z) - fluxEntropy (F.density n z)) := by
  let σ := (area).restrict exterior
  have hσ : σ = ((volume : Measure (Ambient 2)).map (@planeEmbed 2)).restrict exterior := by
    rw [plane_area, Measure.restrict_restrict measurable_exterior]
    rw [Set.inter_eq_left.mpr (show exterior ⊆ _ from Set.inter_subset_left)]
  have hSFinite := planeFlux_sigmaFinite
  have : SigmaFinite σ := hσ.symm ▸ inferInstanceAs (SigmaFinite
    (((volume : Measure (Ambient 2)).map (@planeEmbed 2)).restrict exterior))
  have hOut (j : ℕ) : exterior ⊆ (stage B 1 j)ᶜ :=
    (exterior_subset_frontier B j).trans (fun _ hz =>
      fun hin => hz.2 ((site_open B j).interior_eq.symm ▸ hin))
  have hOne := restrict_siteFlux_le B (Nat.zero_le n) measurable_exterior (hOut n)
  rw [initial_flux, ← hσ, density_on_exterior B F n] at hOne
  have hOneDens :
      σ.withDensity (fun _ => ENNReal.ofReal (1:ℝ)) ≤
        σ.withDensity (fun z => ENNReal.ofReal (F.density n z)) := by
    simpa only [ENNReal.ofReal_one, show (fun _ : Ambient 3 => (1:ℝ≥0∞)) = 1 from rfl,
      withDensity_one] using hOne
  have hLe := restrict_siteFlux_le B hNM measurable_exterior (hOut m)
  rw [density_on_exterior B F n, density_on_exterior B F m] at hLe
  have hNonneg (j : ℕ) : 0 ≤ᵐ[σ] F.density j := by
    change 0 ≤ᵐ[(area).restrict exterior] F.density j
    rw [← restrict_siteArea_of_subset B j measurable_exterior (exterior_subset_frontier B j)]
    exact ae_restrict_of_ae (F.nonnegative j)
  have hOneAE := density_le_of_measure_le (f := fun _ => 1) measurable_const
    (ae_of_all _ (fun _ => zero_le_one)) (hNonneg n) hOneDens
  have hLeAE := density_le_of_measure_le (F.measurable_density n) (hNonneg n) (hNonneg m) hLe
  filter_upwards [hOneAE, hLeAE] with z hOne hLe
  change 0 ≤ fluxEntropy (F.density m z) - fluxEntropy (F.density n z)
  change 1 ≤ F.density n z at hOne
  change F.density n z ≤ F.density m z at hLe
  apply sub_nonneg.mpr
  exact mul_le_mul hLe (Real.log_le_log (zero_lt_one.trans_le hOne) hLe)
    (Real.log_nonneg hOne) (zero_le_one.trans (hOne.trans hLe))


/-- Common, removed and replacement frontiers for a single serial installation. -/
def sharedSurface (B : GeneratorBounds t) (n : ℕ) : Set (Ambient 3) :=
  frontier (stage B 1 n) ∩ frontier (stage B 1 (n+1))

def removedSurface (B : GeneratorBounds t) (n : ℕ) : Set (Ambient 3) :=
  frontier (stage B 1 n) \ frontier (stage B 1 (n+1))

def replacementSurface (B : GeneratorBounds t) (n : ℕ) : Set (Ambient 3) :=
  frontier (stage B 1 (n+1)) \ frontier (stage B 1 n)

private theorem measurable_shared (B : GeneratorBounds t) (n : ℕ) :
    MeasurableSet (sharedSurface B n) :=
  isClosed_frontier.measurableSet.inter isClosed_frontier.measurableSet

private theorem removed_in_aperture (B : GeneratorBounds t) (n : ℕ) :
    removedSurface B n ⊆ openFootprintWindow := by
  intro x hx
  by_contra hn
  have he : x ∈ exterior := by
    rw [exterior, ← frontier_outside_aperture B n]
    exact ⟨hx.1, hn⟩
  exact hx.2 (exterior_subset_frontier B (n+1) he)

private theorem replacement_in_aperture (B : GeneratorBounds t) (n : ℕ) :
    replacementSurface B n ⊆ openFootprintWindow := by
  intro x hx
  by_contra hn
  have he : x ∈ exterior := by
    rw [exterior, ← frontier_outside_aperture B (n+1)]
    exact ⟨hx.1, hn⟩
  exact hx.2 (exterior_subset_frontier B n he)

/-- Old and new entropy contributions are subtracted pointwise on the
possibly unbounded shared surface. -/
def sharedChange (B : GeneratorBounds t) (F : SiteDensities B) (n : ℕ) (z : Ambient 3) : ℝ :=
  fluxEntropy (F.density (n+1) z) - fluxEntropy (F.density n z)

/-- The signed whole-plane flux entropy increment at one literal site. -/
def actualSiteIncrement (B : GeneratorBounds t) (F : SiteDensities B) (n : ℕ) : ℝ :=
  (∫ z in sharedSurface B n, sharedChange B F n z ∂(area)) +
  (∫ z in replacementSurface B n, fluxEntropy (F.density (n+1) z) ∂(area)) -
  (∫ z in removedSurface B n, fluxEntropy (F.density n z) ∂(area))

private theorem apertureArea_eq (B : GeneratorBounds t) (n : ℕ) :
    apertureArea B n = (area).restrict (frontier (stage B 1 n) ∩ openFootprintWindow) := by
  rw [apertureArea, siteArea, Measure.restrict_restrict isOpen_openFootprintWindow.measurableSet,
    Set.inter_comm]

private theorem partition_aperture_integral {f : Ambient 3 → ℝ} {A C : Set (Ambient 3)}
    (hA : MeasurableSet A) (hC : MeasurableSet C) (hInt : IntegrableOn f (A ∩ openFootprintWindow) (area))
    (hInside : A \ C ⊆ openFootprintWindow) :
    (∫ z in A ∩ openFootprintWindow, f z ∂(area)) =
      (∫ z in (A ∩ C) ∩ openFootprintWindow, f z ∂(area)) +
      (∫ z in A \ C, f z ∂(area)) := by
  have hPart : ((A ∩ C) ∩ openFootprintWindow) ∪ (A \ C) = A ∩ openFootprintWindow := by
    ext z
    constructor
    · rintro (⟨⟨hA, _⟩, hW⟩ | hz)
      · exact ⟨hA, hW⟩
      · exact ⟨hz.1, hInside hz⟩
    · rintro ⟨hA, hW⟩
      by_cases hc : z ∈ C
      · exact Or.inl ⟨⟨hA, hc⟩, hW⟩
      · exact Or.inr ⟨hA, hc⟩
  have hDisj : Disjoint ((A ∩ C) ∩ openFootprintWindow) (A \ C) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.2 h₁.1.2
  rw [← hPart]
  exact setIntegral_union hDisj (hA.diff hC)
    (hInt.mono_set (fun _ h => ⟨h.1.1, h.2⟩))
    (hInt.mono_set (fun _ h => ⟨h.1, hInside h⟩))


private theorem shared_partition (B : GeneratorBounds t) (n : ℕ) :
    (sharedSurface B n ∩ openFootprintWindow) ∪ exterior = sharedSurface B n := by
  apply Set.Subset.antisymm
  · rintro z (hz | hz)
    · exact hz.1
    · exact ⟨exterior_subset_frontier B n hz, exterior_subset_frontier B (n+1) hz⟩
  · intro z hz
    by_cases hw : z ∈ openFootprintWindow
    · exact Or.inl ⟨hz, hw⟩
    · right
      rw [exterior, ← frontier_outside_aperture B n]
      exact ⟨hz.1, hw⟩

/-- Integral balance on the literal aperture. The full-plane signed change
includes a further, nonnegative exterior contribution. -/
theorem aperture_entropy_step_eq (B : GeneratorBounds t) (F : SiteDensities B) (n : ℕ)
    (hShared : IntegrableOn (sharedChange B F n) (sharedSurface B n) (area)) :
    apertureEntropy B F (n+1) - apertureEntropy B F n = actualSiteIncrement B F n -
      (∫ z in exterior, sharedChange B F n z ∂(area)) := by
  let W := openFootprintWindow
  let O := frontier (stage B 1 n)
  let N := frontier (stage B 1 (n+1))
  let Eo := fun z => fluxEntropy (F.density n z)
  let En := fun z => fluxEntropy (F.density (n+1) z)
  have hO : MeasurableSet O := isClosed_frontier.measurableSet
  have hN : MeasurableSet N := isClosed_frontier.measurableSet
  have hOld : IntegrableOn Eo (O ∩ W) (area) := by
    change Integrable Eo ((area).restrict (frontier (stage B 1 n) ∩ openFootprintWindow))
    rw [← apertureArea_eq]
    exact F.aperture_entropy_integrable n
  have hNew : IntegrableOn En (N ∩ W) (area) := by
    change Integrable En ((area).restrict (frontier (stage B 1 (n+1)) ∩ openFootprintWindow))
    rw [← apertureArea_eq]
    exact F.aperture_entropy_integrable (n+1)
  have hOldSplit := partition_aperture_integral hO hN hOld (removed_in_aperture B n)
  have hNewSplit := partition_aperture_integral hN hO hNew (replacement_in_aperture B n)
  have hSharedDisj : Disjoint (sharedSurface B n ∩ W) exterior :=
    Set.disjoint_left.mpr fun _ hz he => he.2 hz.2
  have hOutside : exterior ⊆ sharedSurface B n := fun _ hz =>
    ⟨exterior_subset_frontier B n hz, exterior_subset_frontier B (n+1) hz⟩
  have hSharedSplit := setIntegral_union hSharedDisj measurable_exterior
    (hShared.mono_set Set.inter_subset_left) (hShared.mono_set hOutside)
  rw [shared_partition] at hSharedSplit
  have hOldShared : IntegrableOn Eo (sharedSurface B n ∩ W) (area) :=
    hOld.mono_set (fun _ hz => ⟨hz.1.1, hz.2⟩)
  have hNewShared : IntegrableOn En (sharedSurface B n ∩ W) (area) :=
    hNew.mono_set (fun _ hz => ⟨hz.1.2, hz.2⟩)
  have hInside :
      (∫ z in sharedSurface B n ∩ W, sharedChange B F n z ∂(area)) =
        (∫ z in (N ∩ O) ∩ W, En z ∂(area)) - (∫ z in (O ∩ N) ∩ W, Eo z ∂(area)) := by
    change (∫ z in (O ∩ N) ∩ W, En z - Eo z ∂(area)) = _
    rw [Set.inter_comm N O]
    exact integral_sub hNewShared hOldShared
  unfold apertureEntropy actualSiteIncrement
  rw [apertureArea_eq, apertureArea_eq]
  change (∫ z in N ∩ W, En z ∂(area)) - (∫ z in O ∩ W, Eo z ∂(area)) =
    (∫ z in sharedSurface B n, sharedChange B F n z ∂(area)) +
      (∫ z in N \ O, En z ∂(area)) - (∫ z in O \ N, Eo z ∂(area)) -
        (∫ z in exterior, sharedChange B F n z ∂(area))
  rw [hOldSplit, hNewSplit, hSharedSplit, hInside]
  ring

/-- A whole-plane site's signed entropy upper bound applies to the aperture. -/
theorem aperture_entropy_step_le (B : GeneratorBounds t) (F : SiteDensities B) (n : ℕ)
    (hShared : IntegrableOn (sharedChange B F n) (sharedSurface B n) (area)) :
    apertureEntropy B F (n+1) - apertureEntropy B F n ≤ actualSiteIncrement B F n := by
  rw [aperture_entropy_step_eq B F n hShared]
  exact sub_le_self _ (integral_nonneg_of_ae (shared_exterior_entropy_nonneg B F (Nat.le_succ n)))

/-- Sum the decrements in the exact serial interval for physical width `8⁻ᵏ`. -/
def widthDecrease (t : Ambient 2 → ℝ) (d : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ n ∈ widthSites (layout (roundedNodeHeight t) 1) k, d n

/-- Empty widths contribute zero, and equal-width sites occupy consecutive indices. -/
theorem sum_widthDecrease_eq (t : Ambient 2 → ℝ) (d : ℕ → ℝ) (m : ℕ) :
    (∑ k ∈ range m, widthDecrease t d k) =
      ∑ n ∈ range (widthStart (layout (roundedNodeHeight t) 1) m), d n := by
  let L := layout (roundedNodeHeight t) 1
  induction m with
  | zero =>
    have hz : widthStart L 0 = 0 := by
      by_contra! h
      exact Nat.not_lt_zero _ ((lt_widthStart_iff L 0 0).mp (Nat.zero_lt_of_ne_zero h))
    simp [show widthStart (layout (roundedNodeHeight t) 1) 0 = 0 from hz]
  | succ m ih =>
    rw [sum_range_succ, ih]
    exact sum_range_add_sum_Ico d (widthStart_monotone L (Nat.le_succ m))

private theorem sum_site_entropy_step (B : GeneratorBounds t) (F : SiteDensities B)
    (d : ℕ → ℝ)
    (hShared : ∀ n, IntegrableOn (sharedChange B F n) (sharedSurface B n) (area))
    (hSite : ∀ n, actualSiteIncrement B F n ≤ -d n) (N : ℕ) :
    apertureEntropy B F N ≤ -(∑ n ∈ range N, d n) := by
  induction N with
  | zero => simp [apertureEntropy_zero]
  | succ n ih =>
    rw [sum_range_succ]
    have h := (aperture_entropy_step_le B F n (hShared n)).trans (hSite n)
    linarith only [h, ih]

private theorem apertureFlux_eq_horizontalRootMeasure (B : GeneratorBounds t) (n : ℕ) :
    apertureFlux B n = horizontalRootMeasure (graftStage 1 (positiveProfile B) (tree t 1).site n) :=
  (horizontalRootMeasure_eq_planarEntranceRestriction (site_graft_subset B n) (site_open B n)).symm

private theorem stageGridExitLaw_eq (B : GeneratorBounds t) (m : ℕ) :
    stageGridExitLaw B m = apertureFlux B (widthStart (layout (roundedNodeHeight t) 1) m) := by
  rw [apertureFlux_eq_horizontalRootMeasure]
  unfold stageGridExitLaw horizontalRootMeasure horizontalRootPatch
  rw [preGridStage_eq_preGroup]
  rfl

private theorem stageSurfaceMeasure_eq (B : GeneratorBounds t) (m : ℕ) :
    stageSurfaceMeasure B m = apertureArea B (widthStart (layout (roundedNodeHeight t) 1) m) := by
  rw [stageSurfaceMeasure, stageSurface, apertureArea_eq, preGridStage_eq_preGroup]
  rfl

private theorem apertureFlux_withDensity (B : GeneratorBounds t) (F : SiteDensities B) (n : ℕ) :
    apertureFlux B n = (apertureArea B n).withDensity (fun z => ENNReal.ofReal (F.density n z)) := by
  unfold apertureFlux apertureArea
  rw [F.measure_eq, restrict_withDensity isOpen_openFootprintWindow.measurableSet]

private theorem apertureDensity_integrable (B : GeneratorBounds t) (F : SiteDensities B) (n : ℕ) :
    Integrable (F.density n) (apertureArea B n) := by
  have h₀ : 0 ≤ᵐ[apertureArea B n] F.density n := ae_restrict_of_ae (F.nonnegative n)
  have hFin : (apertureFlux B n) univ ≠ ⊤ := by
    rw [apertureFlux_eq_horizontalRootMeasure]
    exact measure_ne_top _ _
  rw [apertureFlux_withDensity B F n, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hFin
  apply (integrable_toReal_of_lintegral_ne_top (F.measurable_density n).ennreal_ofReal.aemeasurable
    hFin).congr
  exact h₀.mono (fun z hz => ENNReal.toReal_ofReal hz)

/-- Whole-plane signed site inequalities imply the stage entropy clause on the
actual RN density of the unnormalized exit law in the fixed open aperture. -/
theorem actual_stage_entropy_of_signed_sites (B : GeneratorBounds t) (F : SiteDensities B)
    (d : ℕ → ℝ)
    (hShared : ∀ n, IntegrableOn (sharedChange B F n) (sharedSurface B n) (area))
    (hSite : ∀ n, actualSiteIncrement B F n ≤ -d n) (m : ℕ) :
    ∃ f : Ambient 3 → ℝ,
      stageGridExitLaw B m = (stageSurfaceMeasure B m).withDensity (fun z => ENNReal.ofReal (f z)) ∧
      Integrable f (stageSurfaceMeasure B m) ∧
      Integrable (fun z => f z * Real.log (f z)) (stageSurfaceMeasure B m) ∧
      (0 ≤ᵐ[stageSurfaceMeasure B m] f) ∧
      (∫ z, f z * Real.log (f z) ∂stageSurfaceMeasure B m) ≤
        -(∑ k ∈ range m, widthDecrease t d k) := by
  rw [stageGridExitLaw_eq, stageSurfaceMeasure_eq, sum_widthDecrease_eq]
  let n := widthStart (layout (roundedNodeHeight t) 1) m
  exact ⟨F.density n, apertureFlux_withDensity B F n, apertureDensity_integrable B F n,
    F.aperture_entropy_integrable n, ae_restrict_of_ae (F.nonnegative n),
    sum_site_entropy_step B F d hShared hSite n⟩


/-- Join the core, rim, near and far estimates using the literal common and
changed surfaces. Each supplied core lies in its corresponding changed
surface, and the near cut leaves its measurable complement as the far region. -/
theorem actual_site_increment_components (B : GeneratorBounds t) (F : SiteDensities B) (n : ℕ)
    {oldCore newCore near : Set (Ambient 3)}
    (hOld : MeasurableSet oldCore) (hNew : MeasurableSet newCore) (hNear : MeasurableSet near)
    (hOldSub : oldCore ⊆ removedSurface B n) (hNewSub : newCore ⊆ replacementSurface B n)
    (hNearSub : near ⊆ sharedSurface B n)
    (hNearInt : IntegrableOn (sharedChange B F n) near (area))
    (hFarInt : IntegrableOn (sharedChange B F n) (sharedSurface B n \ near) (area)) :
    IntegrableOn (sharedChange B F n) (sharedSurface B n) (area) ∧
      actualSiteIncrement B F n =
        ((∫ z in newCore, fluxEntropy (F.density (n+1) z) ∂(area)) -
          (∫ z in oldCore, fluxEntropy (F.density n z) ∂(area))) +
        (∫ z in replacementSurface B n \ newCore, fluxEntropy (F.density (n+1) z) ∂(area)) -
        (∫ z in removedSurface B n \ oldCore, fluxEntropy (F.density n z) ∂(area)) +
        (∫ z in near, sharedChange B F n z ∂(area)) +
        (∫ z in sharedSurface B n \ near, sharedChange B F n z ∂(area)) := by
  have hShared := integrableOn_union.mpr ⟨hFarInt, hNearInt⟩
  rw [sdiff_union_of_subset hNearSub] at hShared
  refine ⟨hShared, ?_⟩
  have hOldAperture := F.aperture_entropy_integrable n
  rw [apertureArea_eq] at hOldAperture
  have hNewAperture := F.aperture_entropy_integrable (n+1)
  rw [apertureArea_eq] at hNewAperture
  have hOldInt : IntegrableOn (fun z => fluxEntropy (F.density n z)) (removedSurface B n) (area) :=
    (show IntegrableOn _ _ _ from hOldAperture).mono_set
      (fun _ hz => ⟨hz.1, removed_in_aperture B n hz⟩)
  have hNewInt : IntegrableOn (fun z => fluxEntropy (F.density (n+1) z))
      (replacementSurface B n) (area) :=
    (show IntegrableOn _ _ _ from hNewAperture).mono_set
      (fun _ hz => ⟨hz.1, replacement_in_aperture B n hz⟩)
  unfold actualSiteIncrement
  rw [setIntegral_sdiff hOld hOldInt hOldSub, setIntegral_sdiff hNew hNewInt hNewSub,
    setIntegral_sdiff hNear hShared hNearSub]
  ring

/-- A site core-mass lower bound for the signed decrement passes to each
width group with the same decrement used in the aperture entropy theorem. -/
theorem widthDecrease_of_site_core (t : Ambient 2 → ℝ) (d : ℕ → ℝ)
    (mass : ℕ → ℝ≥0∞) (hFinite : ∀ n, mass n ≠ ⊤) {rate : ℝ}
    (hSite : ∀ n, rate * (mass n).toReal ≤ d n) (k : ℕ) :
    rate * (∑ n ∈ widthSites (layout (roundedNodeHeight t) 1) k, mass n).toReal ≤
      widthDecrease t d k := by
  rw [ENNReal.toReal_sum (fun n _ => hFinite n), mul_sum, widthDecrease]
  exact sum_le_sum (fun n _ => hSite n)

/-- Without the unit exterior background, increasing a shared flux can
decrease its entropy. This precludes using order alone on a rescaled exterior. -/
theorem exterior_flux_order_without_floor_counterexample :
    (1/8:ℝ) < 1/4 ∧ fluxEntropy (1/4) < fluxEntropy (1/8) := by
  have h8 : Real.log (8:ℝ) = 3 * Real.log 2 := by
    rw [show (8:ℝ) = 2^3 from by norm_num, Real.log_pow]
    norm_num
  have h4 : Real.log (4:ℝ) = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2^2 from by norm_num, Real.log_pow]
    norm_num
  refine ⟨by norm_num, ?_⟩
  unfold fluxEntropy
  rw [show (1/4:ℝ) = 4⁻¹ from one_div _, show (1/8:ℝ) = 8⁻¹ from one_div _,
    Real.log_inv, Real.log_inv, h4, h8]
  have hLog : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  linarith only [hLog]

/-- A negative changed-patch entropy alone cannot force a full signed
decrement. Two unit-area atoms retain total flux while their entropy rises. -/
theorem removed_patch_only_counterexample :
    fluxEntropy (1/2) < fluxEntropy 1 ∧
      2 * fluxEntropy 1 < fluxEntropy (1/2) + fluxEntropy (3/2) := by
  have hHalf : Real.log (1/2:ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hConv := Real.strictConvexOn_mul_log.2
    (show (1/2:ℝ) ∈ Set.Ici 0 by norm_num) (show (3/2:ℝ) ∈ Set.Ici 0 by norm_num)
    (show (1/2:ℝ) ≠ 3/2 by norm_num)
    (show 0 < (1/2:ℝ) by norm_num) (show 0 < (1/2:ℝ) by norm_num)
    (show (1/2:ℝ) + 1/2 = 1 by norm_num)
  have hMid : (1/2:ℝ) • (1/2:ℝ) + (1/2:ℝ) • (3/2:ℝ) = 1 := by
    rw [smul_eq_mul, smul_eq_mul]
    norm_num
  rw [hMid, smul_eq_mul, smul_eq_mul] at hConv
  change (1:ℝ)*Real.log 1 < (1/2)*((1/2)*Real.log (1/2)) + (1/2)*((3/2)*Real.log (3/2)) at hConv
  rw [Real.log_one, mul_zero] at hConv
  unfold fluxEntropy
  rw [Real.log_one, mul_zero, mul_zero]
  constructor
  · linarith only [hHalf]
  · simpa only [Real.log_one, mul_zero] using (by nlinarith only [hConv] :
      0 < (1/2:ℝ)*Real.log (1/2) + (3/2:ℝ)*Real.log (3/2))

end
end ABG4.ActualStageEntropyBalance
