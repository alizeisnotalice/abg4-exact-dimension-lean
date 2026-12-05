module

public import ABG4.PhysicalWordMoments
public import Harmonic.WallPowerComparison
public import Harmonic.NormalizedWallDecay
public import Harmonic.LocalBallMassFraction

@[expose] public section

namespace ABG4

open Classical Filter Finset Harmonic MeasureTheory Metric OrganizedSites PhysicalStage Set SixFaces
open scoped ENNReal Topology

local instance {count : ℕ → ℕ} {R : Rules count} : MeasurableSpace R.Address := ⊤
local instance {count : ℕ → ℕ} {R : Rules count} : MeasurableSingletonClass R.Address :=
  ⟨fun _ => trivial⟩
local instance {count : ℕ → ℕ} : MeasurableSpace (Word count) := ⊤
local instance {count : ℕ → ℕ} : MeasurableSingletonClass (Word count) := ⟨fun _ => trivial⟩

/-- The enclosing unit root law is precisely the planar entrance measure
restricted to the fixed horizontal footprint window. -/
theorem horizontalRootMeasure_eq_planarEntranceRestriction {G : Set (Ambient 3)}
    (hG : G ⊆ horizontalPyramid) (hU : IsOpen (horizontalRoot G)) :
    horizontalRootMeasure G = (planarEntranceMeasure hU).restrict openFootprintWindow := by
  apply Measure.ext
  intro E hE
  have hWin := isOpen_openFootprintWindow.measurableSet
  rw [Measure.restrict_apply hE, ← horizontalRootMeasure_apply_eq_planarEntranceMeasure
    hG hU (hE.inter hWin) inter_subset_right]
  simp only [horizontalRootMeasure, Measure.restrict_apply hE,
    Measure.restrict_apply (hE.inter hWin)]
  congr 1
  ext z
  simp [horizontalRootPatch, and_assoc, and_left_comm]

theorem physicalRootProbability_eq_normalizeOn_planar {G : Set (Ambient 3)}
    (hG : G ⊆ horizontalPyramid) (hU : IsOpen (horizontalRoot G)) :
    physicalRootProbability G = normalizeOn (planarEntranceMeasure hU) openFootprintWindow := by
  change (horizontalRootMeasure G univ)⁻¹ • horizontalRootMeasure G = _
  rw [horizontalRootMeasure_eq_planarEntranceRestriction hG hU, Measure.restrict_apply_univ]
  rfl

/-- The parent aperture in the original enclosing coordinates. A code fiber
can differ from this geometric window only on a set of zero exit mass. -/
noncomputable def physicalPrefixAperture {count : ℕ → ℕ} {R : Rules count} (L : Layout R)
    (a : R.Address) : Set (Ambient 3) :=
  L.window a ∩ openFootprintWindow

theorem measurableSet_physicalPrefixAperture {count : ℕ → ℕ} {R : Rules count}
    (L : Layout R) (a : R.Address) : MeasurableSet (physicalPrefixAperture L a) :=
  ((L.numbered.site (R.index a)).placement.chart.isOpenMap _ isOpen_horizontalPyramid).measurableSet.inter
    isOpen_openFootprintWindow.measurableSet

/-- The actual prefix-conditioned law in enclosing coordinates is the
normalized planar flux on its geometric aperture. -/
theorem normalized_physicalPrefix_eq_planar {count : ℕ → ℕ} {R : Rules count}
    {L : Layout R} {p : ℝ} {positive : CapProfile} (G : L.Geometry p positive)
    (A : PhysicalAddressCode L)
    {V : Set (Ambient 3)} (hV : V ⊆ horizontalPyramid) (hU : IsOpen (horizontalRoot V))
    (hcovered : ∀ᵐ z ∂physicalRootProbability V, ∀ n, z ∈ L.window (A.atDepth n z))
    {n : ℕ} {a : R.Address}
    (ha : physicalRootProbability V (A.atDepth n ⁻¹' {a}) ≠ 0) :
    normalizedPrefixMeasure (physicalRootProbability V) (A.atDepth n) a =
      normalizeOn (planarEntranceMeasure hU) (physicalPrefixAperture L a) := by
  have hMeas : MeasurableSet (L.window a) :=
    ((L.numbered.site (R.index a)).placement.chart.isOpenMap _ isOpen_horizontalPyramid).measurableSet
  have hne : (A.atDepth n ⁻¹' {a}).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hz
    exact ha (hz ▸ measure_empty)
  obtain ⟨z, hz⟩ := hne
  change A.atDepth n z = a at hz
  have heq := A.ae_cylinder_eq_window (physicalRootProbability V) G hcovered n z
  rw [PhysicalAddressCode.cylinder, hz] at heq
  have hRoot := horizontalRootMeasure_univ_eq_planarEntranceMeasure hV hU
  have hpos : planarEntranceMeasure hU openFootprintWindow ≠ 0 :=
    hRoot ▸ (horizontalRootMeasure_univ_pos hV hU).ne'
  have hfin : planarEntranceMeasure hU openFootprintWindow ≠ ∞ := hRoot ▸ measure_ne_top _ _
  change normalizeOn (physicalRootProbability V) (A.atDepth n ⁻¹' {a}) = _
  calc
    _ = normalizeOn (physicalRootProbability V) (L.window a) :=
      normalizeOn_congr_restrict (Measure.restrict_congr_set heq)
    _ = _ := by
      rw [physicalRootProbability_eq_normalizeOn_planar hV hU, normalizeOn_nested hMeas hpos hfin]
      rfl

/-- The physical similarity taking coordinates of one parent site to the
original enclosing root. -/
noncomputable def physicalPrefixChart {count : ℕ → ℕ} {R : Rules count}
    (L : Layout R) (a : R.Address) : Ambient 3 ≃ᵐ Ambient 3 :=
  (L.numbered.site (R.index a)).placement.chart.toMeasurableEquiv

theorem physicalPrefixChart_dist {count : ℕ → ℕ} {R : Rules count} (L : Layout R)
    (a : R.Address) (x y : Ambient 3) :
    dist (physicalPrefixChart L a x) (physicalPrefixChart L a y) =
      octadicScale (L.numbered.site (R.index a)).placement.exponent * dist x y :=
  (L.numbered.site (R.index a)).placement.dist_place x y

/-- Once planar aperture comparisons are expressed in the common address
coordinates, the power bounds persist on the actual finite-length words. -/
theorem actual_wordLaw_power_of_prefix_chart {count : ℕ → ℕ} {R : Rules count}
    {L : Layout R} (A : PhysicalAddressCode L)
    {profiles : ℕ → CapProfile} (E : PhysicalRootWordExperiment count profiles)
    (μ : Measure (Ambient 3)) (n k : ℕ) (a : R.Address) {C θ : ℝ}
    (h : MeasurePowerBound
      ((normalizedPrefixMeasure μ (A.atDepth n) a).map (physicalPrefixChart L a).symm)
      E.law C θ)
    (hword : ∀ᵐ z ∂(normalizedPrefixMeasure μ (A.atDepth n) a),
      A.word n k z = E.code.word 0 k ((physicalPrefixChart L a).symm z)) :
    MeasurePowerBound (A.wordLaw μ n k a) (E.wordLaw k) C θ := by
  let P := normalizedPrefixMeasure μ (A.atDepth n) a
  let e := (physicalPrefixChart L a).symm
  have hm := E.code.measurable_word 0 k
  have hmap : A.wordLaw μ n k a = (P.map e).map (E.code.word 0 k) := by
    change P.map (A.word n k) = _
    rw [Measure.map_map hm e.measurable]
    exact Measure.map_congr hword
  rw [hmap]
  exact h.map hm

/-- Direct specialization to the original planar exit experiment on the
enclosing root and to the genuinely normalized isolated physical suffix. -/
theorem actual_wordLaw_power_of_planar_apertures {count : ℕ → ℕ} {R : Rules count}
    {L : Layout R} {p : ℝ} {positive : CapProfile} (G : L.Geometry p positive)
    (A : PhysicalAddressCode L)
    {V : Set (Ambient 3)} (hV : V ⊆ horizontalPyramid) (hU : IsOpen (horizontalRoot V))
    {profiles : ℕ → CapProfile} (E : PhysicalRootWordExperiment count profiles)
    (hcovered : ∀ᵐ z ∂physicalRootProbability V, ∀ n, z ∈ L.window (A.atDepth n z))
    {n k : ℕ} {a : R.Address}
    (ha : physicalRootProbability V (A.atDepth n ⁻¹' {a}) ≠ 0) {C θ : ℝ}
    (h : MeasurePowerBound
      ((normalizeOn (planarEntranceMeasure hU) (physicalPrefixAperture L a)).map
        (physicalPrefixChart L a).symm)
      (normalizeOn (planarEntranceMeasure E.isOpenRoot) openFootprintWindow) C θ)
    (hword : ∀ᵐ z ∂(normalizeOn (planarEntranceMeasure hU) (physicalPrefixAperture L a)),
      A.word n k z = E.code.word 0 k ((physicalPrefixChart L a).symm z)) :
    MeasurePowerBound (A.wordLaw (physicalRootProbability V) n k a) (E.wordLaw k) C θ := by
  apply actual_wordLaw_power_of_prefix_chart
  · rw [normalized_physicalPrefix_eq_planar G A hV hU hcovered ha]
    rw [PhysicalRootWordExperiment.law, physicalRootProbability_eq_normalizeOn_planar
      (G := E.graft) E.contained E.isOpenRoot]
    exact h
  · rwa [normalized_physicalPrefix_eq_planar G A hV hU hcovered ha]

/-- A physical template whose aperture is supported inside a uniformly
thinner pyramid has a retained-ball cover of polynomial size in reciprocal
wall clearance. The local comparison is tested on the actual normalized
laws in each ball of the common coordinates. -/
theorem unitPyramid_power_of_retained_returns
    {D : Set (Ambient 3)} {μ ν : Measure (Ambient 3)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {Λ C₀ C₁ c b θ β : ℝ}
    (hΛ : 0 ≤ Λ) (hC₀ : 0 ≤ C₀) (hc : 0 < c) (hb : 0 ≤ b)
    (hθ : 0 < θ) (hβ : 0 < β)
    (thin : doublePyramidRoot D (0 : Ambient 3) 1 (1/5) ⊆ closedThinPyramid 0 1 (1/10))
    (hTail : ∀ s, 0 < s → s < 1 → μ.real (doublePyramidBadWall D 0 1 (1/5) s) ≤ C₁ * s ^ β)
    (hMass : ∀ s, 0 < s → s < 1 → ∀ x ∈ retainedWallPatch D 0 1 (1/10) s,
      let r := rootWallWindowRadius (1/5) (1/10) Λ s
      0 < μ.real (ball x (r/2)) ∧ c * s ^ b ≤ ν.real (ball x (r/2)))
    (hReturn : ∀ s, 0 < s → s < 1 → ∀ x ∈ retainedWallPatch D 0 1 (1/10) s,
      let r := rootWallWindowRadius (1/5) (1/10) Λ s
      MeasurePowerBound (normalizeOn μ (ball x (r/2))) (normalizeOn ν (ball x (r/2))) C₀ θ) :
    let κ := rootWallWindowRadius (1/5) (1/10) Λ 1
    let N := (16*(22/5:ℝ)/κ+2)^3
    let A := 3 + b*θ
    let C := max (N*C₀*c^(-θ)) C₁
    MeasurePowerBound μ ν (C * ((1/2)^(-A) + (1/2)^β)) (θ*(β/(A+β))) := by
  intro κ N A C
  let r (s : ℝ) := rootWallWindowRadius (1/5) (1/10) Λ s
  have hκ : 0 < κ := by dsimp [κ, rootWallWindowRadius]; positivity
  have hr (s : ℝ) : r s = κ*s := by dsimp [r, κ, rootWallWindowRadius]; ring
  have H (s : ℝ) (hs : 0 < s) :=
    exists_counted_retained_wall_cover (n := 2) (by decide) D (0 : Ambient 3)
      (ell := 1) (b := 1/5) (b' := 1/10) (Λ := Λ) (δ := s)
      (by norm_num) (by norm_num) (by norm_num) hΛ hs
  let centers (s : ℝ) := if hs : 0 < s then (H s hs).choose else ∅
  have hCenters {s} (hs : 0 < s) :
      (∀ x ∈ centers s, x ∈ retainedWallPatch D 0 1 (1/10) s) ∧
      retainedWallPatch D 0 1 (1/10) s ⊆ ⋃ x ∈ centers s, ball x (r s / 2) ∧
      ((centers s).card : ℝ) ≤ (16 * (22/5:ℝ)/(r s)+2)^3 := by
    have h := (H s hs).choose_spec
    simp only [centers, dite_eq_left hs]
    refine ⟨h.1, h.2.1, ?_⟩
    refine h.2.2.2.trans_eq ?_
    dsimp [r]
    norm_num
    ring
  have hCount (s : ℝ) (hs : 0 < s) (hs₁ : s < 1) : ((centers s).card : ℝ) ≤ N*s^(-(3:ℝ)) := by
    calc
      _ ≤ (16 * (22/5:ℝ)/(r s)+2)^3 := (hCenters hs).2.2
      _ ≤ ((16*(22/5:ℝ)/κ+2)/s)^3 := by
        apply pow_le_pow_left₀ (by rw [hr]; positivity)
        rw [hr, div_mul_eq_div_div, add_div]
        have htwo : (2:ℝ) ≤ 2/s := (le_div_iff₀ hs).mpr (by linarith)
        linarith
      _ = _ := by
        rw [div_pow, Real.rpow_neg hs.le, div_eq_mul_inv]
        have he : s ^ (3 : ℝ) = s ^ (3 : ℕ) := by exact Real.rpow_ofNat s 3
        rw [he]
  change MeasurePowerBound μ ν (C * ((1/2)^(-A) + (1/2)^β)) (θ*(β/(A+β)))
  exact measurePowerBound_of_finite_wall_cover
    (fun s => doublePyramidBadWall D 0 1 (1/5) s) (fun s x => ball x (r s/2)) centers
    hC₀ hc (by norm_num : (0:ℝ)<3) hb hθ hβ zero_lt_one
    (measurableSet_doublePyramidBadWall D 0 1 (1/5))
    (fun s hs _ => by
      rw [compl_badWall_eq_retainedWallPatch (by norm_num) (by norm_num) hs thin]
      exact (hCenters hs).2.1)
    hCount (fun _ _ => isOpen_ball.measurableSet)
    (fun s hs hs₁ x hx => hMass s hs hs₁ x ((hCenters hs).1 x hx))
    (fun s hs hs₁ x hx => hReturn s hs hs₁ x ((hCenters hs).1 x hx))
    hTail

/-- A localized ball test transferred from two original outward frames
to one normalized address chart. The returned measures remain normalized
restrictions of the original entrance fluxes. -/
theorem local_return_pushforward_of_aperture_restrictions
    {flux₁ flux₂ : Measure (Ambient 3)} {F₁ F₂ U : Set (Ambient 3)}
    (e : Ambient 3 ≃ᵐ Ambient 3) (hU : MeasurableSet U)
    (hF₁₀ : flux₁ F₁ ≠ 0) (hF₁₁ : flux₁ F₁ ≠ ∞)
    (hF₂₀ : flux₂ F₂ ≠ 0) (hF₂₁ : flux₂ F₂ ≠ ∞)
    {C θ : ℝ}
    (hLocal : MeasurePowerBound ((normalizeOn flux₁ (e ⁻¹' U ∩ F₁)).map e)
      (normalizeOn flux₂ (U ∩ F₂)) C θ) :
    MeasurePowerBound (normalizeOn ((normalizeOn flux₁ F₁).map e) U)
      (normalizeOn (normalizeOn flux₂ F₂) U) C θ := by
  have h₁ := normalizeOn_map_equiv e (normalizeOn flux₁ F₁) (e.measurable hU)
  rw [image_preimage_eq U e.surjective] at h₁
  rw [← h₁, normalizeOn_nested (e.measurable hU) hF₁₀ hF₁₁,
    normalizeOn_nested hU hF₂₀ hF₂₁]
  exact hLocal


theorem horizontalPyramid_eq_unitDoublePyramid :
    horizontalPyramid = rootDoublePyramid (0 : Ambient 3) 1 (1/5) := by
  ext x
  change (∀ j : Fin 2, |x.ofLp 2| < (1/5)*(1/2-|x.ofLp j.castSucc|)) ↔
    (∀ j : Fin 2, pyramidHeight 0 x < (1/5) * pyramidWallGap 0 1 j x)
  simp only [pyramidHeight, pyramidWallGap, PiLp.zero_apply, sub_zero]
  rfl

theorem horizontalPyramid_subset_openFootprintWindow : horizontalPyramid ⊆ openFootprintWindow := by
  intro z hz i
  have hi := lt_of_le_of_lt (abs_nonneg (z.ofLp 2)) (hz i)
  dsimp [openFootprintWindow]
  linarith

/-- A descendant window lies in the open root footprint. The physical
prefix aperture can therefore be taken to be exactly the site window. -/
theorem physicalPrefixAperture_eq_window {count : ℕ → ℕ} {R : Rules count}
    {L : Layout R} {p : ℝ} {positive : CapProfile} (G : L.Geometry p positive)
    (a : R.Address) :
    physicalPrefixAperture L a = L.window a := by
  have hroot : L.window R.root = horizontalPyramid := by
    have h0 : R.index R.root = 0 := by rw [← R.enumeration_zero, R.index_enumeration]
    rw [Layout.window, h0, PlacedTree.site_zero, siteWindow]
    exact Set.image_congr (fun x _ => OctadicPlacement.unit_chart_apply x) |>.trans (Set.image_id horizontalPyramid)
  have hp : L.window a ⊆ horizontalPyramid := by
    rw [← hroot]
    exact G.windows.nested_of_prefix List.nil_prefix
  exact inter_eq_left.mpr (hp.trans horizontalPyramid_subset_openFootprintWindow)

theorem physicalPrefixChart_symm_preimage_ball {count : ℕ → ℕ} {R : Rules count}
    (L : Layout R) (a : R.Address) (x : Ambient 3) (r : ℝ) :
    (physicalPrefixChart L a).symm ⁻¹' ball x r =
      ball (physicalPrefixChart L a x)
        (octadicScale (L.numbered.site (R.index a)).placement.exponent*r) := by
  ext z
  let e := physicalPrefixChart L a
  change dist (e.symm z) x < r ↔
    dist z (e x) < octadicScale (L.numbered.site (R.index a)).placement.exponent*r
  rw [← e.apply_symm_apply z, physicalPrefixChart_dist]
  rw [e.symm_apply_apply]
  exact (mul_lt_mul_iff_right₀ (octadicScale_pos _)).symm

/-- A local centered ball in the normalized parent coordinates has a
power-sized mass in the actual enclosing planar prefix law. The doubling
hypothesis is used in the original physical coordinates. -/
theorem mapped_prefix_ball_mass_lower {count : ℕ → ℕ} {R : Rules count}
    (L : Layout R) (a : R.Address) {flux : Measure (Ambient 3)} {F : Set (Ambient 3)}
    {x : Ambient 3} {J D s r₀ : ℝ}
    (hJ : 1 ≤ J) (hD : 1 ≤ D) (hs : 0 < s) (hs₁ : s ≤ 1) (hr₀ : 0 < r₀)
    (hF₀ : 0 < flux F) (hF₁ : flux F ≠ ∞)
    (hLarge :
      F ⊆ ball (physicalPrefixChart L a x)
        (J*(octadicScale (L.numbered.site (R.index a)).placement.exponent*r₀)))
    (hSmall : flux (ball (physicalPrefixChart L a x)
        (s*(octadicScale (L.numbered.site (R.index a)).placement.exponent*r₀)) ∩ F) =
      flux (ball (physicalPrefixChart L a x)
        (s*(octadicScale (L.numbered.site (R.index a)).placement.exponent*r₀))))
    (hDouble : ∀ t > 0, flux (ball (physicalPrefixChart L a x) (2*t)) ≤
      ENNReal.ofReal D * flux (ball (physicalPrefixChart L a x) t)) :
    let α := Real.log D / Real.log 2
    (D*J^α)⁻¹*s^α ≤ ((normalizeOn flux F).map (physicalPrefixChart L a).symm).real
      (ball x (s*r₀)) := by
  intro α
  rw [map_measureReal_apply (physicalPrefixChart L a).symm.measurable isOpen_ball.measurableSet,
    physicalPrefixChart_symm_preimage_ball, show
      octadicScale (L.numbered.site (R.index a)).placement.exponent * (s*r₀) =
      s*(octadicScale (L.numbered.site (R.index a)).placement.exponent*r₀) by ring]
  simpa only [normalizeOn] using
    normalized_localBallMass_lower_bound hLarge hF₀ hF₁ hSmall hDouble hJ hD hs hs₁
      (mul_pos (octadicScale_pos _) hr₀)

/-- Return-window estimates on the two actual entrance laws. The maps in
local comparisons transport the enclosing Brownian law to the suffix
coordinates, while its doubling and return estimates use the original
domain. -/
structure PairedPlanarReturnData (D : Set (Ambient 3))
    (flux₁ flux₂ : Measure (Ambient 3)) (F₁ F₂ : Set (Ambient 3))
    (coordinates : Ambient 3 ≃ᵐ Ambient 3) (Λ C₀ C₁ c b θ β : ℝ) : Prop where
  radius_nonneg : 0 ≤ Λ
  localConstant_nonneg : 0 ≤ C₀
  massConstant_pos : 0 < c
  massExponent_nonneg : 0 ≤ b
  localExponent_pos : 0 < θ
  wallExponent_pos : 0 < β
  sourceMass_pos : flux₁ F₁ ≠ 0
  sourceMass_finite : flux₁ F₁ ≠ ∞
  referenceMass_pos : flux₂ F₂ ≠ 0
  referenceMass_finite : flux₂ F₂ ≠ ∞
  thin : doublePyramidRoot D 0 1 (1/5) ⊆ closedThinPyramid 0 1 (1/10)
  wall : ∀ s, 0 < s → s < 1 →
    ((normalizeOn flux₁ F₁).map coordinates).real (doublePyramidBadWall D 0 1 (1/5) s) ≤
      C₁*s^β
  retainedMass : ∀ s, 0 < s → s < 1 → ∀ x ∈ retainedWallPatch D 0 1 (1/10) s,
    let r := rootWallWindowRadius (1/5) (1/10) Λ s
    0 < ((normalizeOn flux₁ F₁).map coordinates).real (ball x (r/2)) ∧
      c*s^b ≤ (normalizeOn flux₂ F₂).real (ball x (r/2))
  localReturns : ∀ s, 0 < s → s < 1 → ∀ x ∈ retainedWallPatch D 0 1 (1/10) s,
    let U := ball x (rootWallWindowRadius (1/5) (1/10) Λ s/2)
    MeasurePowerBound ((normalizeOn flux₁ (coordinates ⁻¹' U ∩ F₁)).map coordinates)
      (normalizeOn flux₂ (U ∩ F₂)) C₀ θ

/-- The common constants turn the local return comparisons into one
comparison on the normalized root apertures. -/
theorem PairedPlanarReturnData.aperture_power
    {D : Set (Ambient 3)} {flux₁ flux₂ : Measure (Ambient 3)} {F₁ F₂ : Set (Ambient 3)}
    {coordinates : Ambient 3 ≃ᵐ Ambient 3} {Λ C₀ C₁ c b θ β : ℝ}
    (P : PairedPlanarReturnData D flux₁ flux₂ F₁ F₂ coordinates Λ C₀ C₁ c b θ β) :
    let κ := rootWallWindowRadius (1/5) (1/10) Λ 1
    let N := (16*(22/5:ℝ)/κ+2)^3
    let A := 3 + b*θ
    let C := max (N*C₀*c^(-θ)) C₁
    MeasurePowerBound ((normalizeOn flux₁ F₁).map coordinates) (normalizeOn flux₂ F₂)
      (C * ((1/2)^(-A) + (1/2)^β)) (θ*(β/(A+β))) := by
  let _ := normalizeOn_isProbabilityMeasure flux₁ F₁ P.sourceMass_pos P.sourceMass_finite
  let _ := normalizeOn_isProbabilityMeasure flux₂ F₂ P.referenceMass_pos P.referenceMass_finite
  let _ : IsProbabilityMeasure ((normalizeOn flux₁ F₁).map coordinates) :=
    (Measure.isProbabilityMeasure_map_iff coordinates.measurable.aemeasurable).mpr inferInstance
  refine unitPyramid_power_of_retained_returns P.radius_nonneg P.localConstant_nonneg
    P.massConstant_pos P.massExponent_nonneg P.localExponent_pos P.wallExponent_pos
    P.thin P.wall P.retainedMass ?_
  intro s hs hs₁ x hx
  exact local_return_pushforward_of_aperture_restrictions coordinates
    isOpen_ball.measurableSet P.sourceMass_pos P.sourceMass_finite
    P.referenceMass_pos P.referenceMass_finite (P.localReturns s hs hs₁ x hx)

/-- Retained local return estimates for the actual original planar fluxes
yield the power comparison of the true conditional and isolated word
laws, with constants independent of the word length. -/
theorem actual_wordLaw_power_of_paired_returns {count : ℕ → ℕ} {R : Rules count}
    {L : Layout R} {p : ℝ} {positive : CapProfile} (G : L.Geometry p positive)
    (A : PhysicalAddressCode L)
    {V : Set (Ambient 3)} (hV : V ⊆ horizontalPyramid) (hU : IsOpen (horizontalRoot V))
    {profiles : ℕ → CapProfile} (E : PhysicalRootWordExperiment count profiles)
    (hcovered : ∀ᵐ z ∂physicalRootProbability V, ∀ n, z ∈ L.window (A.atDepth n z))
    {n k : ℕ} {a : R.Address}
    (ha : physicalRootProbability V (A.atDepth n ⁻¹' {a}) ≠ 0)
    {Λ C₀ C₁ c b θ β : ℝ}
    (P : PairedPlanarReturnData (horizontalRoot E.graft)
      (planarEntranceMeasure hU) (planarEntranceMeasure E.isOpenRoot) (physicalPrefixAperture L a)
      openFootprintWindow (physicalPrefixChart L a).symm Λ C₀ C₁ c b θ β)
    (hword : ∀ᵐ z ∂(normalizeOn (planarEntranceMeasure hU) (physicalPrefixAperture L a)),
      A.word n k z = E.code.word 0 k ((physicalPrefixChart L a).symm z)) :
    let κ := rootWallWindowRadius (1/5) (1/10) Λ 1
    let N := (16*(22/5:ℝ)/κ+2)^3
    let Aexp := 3 + b*θ
    let C := max (N*C₀*c^(-θ)) C₁
    MeasurePowerBound (A.wordLaw (physicalRootProbability V) n k a) (E.wordLaw k)
      (C * ((1/2)^(-Aexp) + (1/2)^β)) (θ*(β/(Aexp+β))) :=
  actual_wordLaw_power_of_planar_apertures G A hV hU E hcovered ha P.aperture_power hword


/-- The planar exit flux is carried by the exterior of the open domain. -/
theorem planarEntranceMeasure_domain_zero {n : ℕ} {D : Set (Ambient (n+1))}
    (hD : IsOpen D) : planarEntranceMeasure hD D = 0 := by
  have hzero (p : Ambient (n + 1)) : harmonicMeasure D p D = 0 := by
    by_cases hp : p ∈ D
    · apply measure_mono_null _ (harmonicMeasure_frontier_compl hD hp)
      intro x hx hfront
      exact hfront.2 (hD.interior_eq.symm ▸ hx)
    · rw [harmonicMeasure_of_notMem hD hp, Measure.dirac_apply' _ hD.measurableSet,
        indicator_of_notMem hp]
  rw [planarEntranceMeasure_apply hD hD.measurableSet]
  simp only [hzero, lintegral_zero]

theorem normalizeOn_planar_innerTarget {n : ℕ} {D B : Set (Ambient (n+1))}
    (hD : IsOpen D) :
    normalizeOn (planarEntranceMeasure hD) (Dᶜ ∩ B) =
      normalizeOn (planarEntranceMeasure hD) B := by
  apply normalizeOn_congr_restrict
  apply Measure.restrict_congr_set
  have hae : ∀ᵐ z ∂planarEntranceMeasure hD, z ∈ Dᶜ := by
    apply ae_iff.mpr
    change planarEntranceMeasure hD (Dᶜ)ᶜ = 0
    rw [compl_compl]
    exact planarEntranceMeasure_domain_zero hD
  filter_upwards [hae] with z hz
  exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩

/-- On a retained portion of a unit parent the return comparison ball,
with its full enlargement, stays inside the physical prefix pyramid. -/
theorem retained_return_ball_subset_unitPyramid {D : Set (Ambient 3)} {Λ s : ℝ}
    (hΛ : 1 ≤ Λ) (hs : 0 < s) {x : Ambient 3}
    (hx : x ∈ retainedWallPatch D 0 1 (1/10) s) :
    let r := rootWallWindowRadius (1/5) (1/10) Λ s
    0 < r ∧ ball x (Λ*r) ⊆ horizontalPyramid := by
  intro r
  have hr : 0 < r := by
    dsimp [r, rootWallWindowRadius]
    norm_num
    positivity
  refine ⟨hr, ?_⟩
  rw [horizontalPyramid_eq_unitDoublePyramid]
  apply Subset.trans (ball_subset_ball ?_)
    (ball_subset_rootDoublePyramid_of_clearance (by norm_num : (0:ℝ) ≤ 1/10)
      (by norm_num : (1/10:ℝ)<1/5) hx.1.2 hx.2)
  dsimp [r, rootWallWindowRadius]
  rw [mul_comm, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < Λ+1)]
  have h : 0 ≤ ((1/5-1/10)/(1+1/5))*s := by positivity
  nlinarith only [h]

/-- Agreement on the whole prefix window transports a local return domain
and gives corresponding genuine frontier centers in both original frames. -/
theorem physical_prefix_return_windows_agree {count : ℕ → ℕ} {R : Rules count}
    (L : Layout R) (a : R.Address) {D₁ D₂ : Set (Ambient 3)}
    (hShared : (physicalPrefixChart L a) ⁻¹' D₁ ∩ horizontalPyramid =
      D₂ ∩ horizontalPyramid)
    {x : Ambient 3} (hx : x ∈ frontier D₂) {t : ℝ} (ht : 0 < t)
    (hBall : ball x t ⊆ horizontalPyramid) :
    physicalPrefixChart L a x ∈ frontier D₁ ∧
    (physicalPrefixChart L a) ⁻¹' (D₁ ∩ ball (physicalPrefixChart L a x)
      (octadicScale (L.numbered.site (R.index a)).placement.exponent*t)) =
      D₂ ∩ ball x t := by
  let chart := (L.numbered.site (R.index a)).placement.chart
  have hxWindow := hBall (mem_ball_self ht)
  constructor

  · have hfront : frontier (chart ⁻¹' D₁) ∩ horizontalPyramid =
        frontier D₂ ∩ horizontalPyramid := by
      rw [← frontier_inter_open_inter (s := chart ⁻¹' D₁) isOpen_horizontalPyramid,
        show chart ⁻¹' D₁ ∩ horizontalPyramid = D₂ ∩ horizontalPyramid from hShared,
        frontier_inter_open_inter isOpen_horizontalPyramid]
    have hx' : x ∈ frontier (chart ⁻¹' D₁) := ((hfront.symm ▸ ⟨hx, hxWindow⟩) :
      x ∈ frontier (chart ⁻¹' D₁) ∩ horizontalPyramid).1
    rwa [← chart.preimage_frontier] at hx'
  · rw [Set.preimage_inter, ← physicalPrefixChart_symm_preimage_ball, preimage_preimage]
    have hid : (fun z => (physicalPrefixChart L a).symm (physicalPrefixChart L a z)) ⁻¹'
        ball x t = ball x t := by
      ext z
      simp
    rw [hid, ← inter_eq_right.mpr hBall, ← inter_assoc, hShared, inter_assoc,
      inter_eq_right.mpr hBall]

/-- Apply a local similarity-return estimate to the retained balls. The
normal frame for each outward domain is left intact. Prefix chart agreement
is needed only inside the prescribed pyramid. -/
theorem pairedPlanar_localReturns_of_prefix_agreement {count : ℕ → ℕ} {R : Rules count}
    {L : Layout R} {p : ℝ} {positive : CapProfile} (G : L.Geometry p positive)
    (a : R.Address) {D₁ D₂ : Set (Ambient 3)} (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂)
    {Λ C θ : ℝ} (hΛ : 1 < Λ)
    (hShared : (physicalPrefixChart L a) ⁻¹' D₁ ∩ horizontalPyramid =
      D₂ ∩ horizontalPyramid)
    (hCompare : ∀ x ∈ frontier D₂, physicalPrefixChart L a x ∈ frontier D₁ → ∀ r > 0,
      (physicalPrefixChart L a) ⁻¹' (D₁ ∩ ball (physicalPrefixChart L a x)
        (octadicScale (L.numbered.site (R.index a)).placement.exponent*(Λ*r))) =
        D₂ ∩ ball x (Λ*r) →
      MeasurePowerBound
        ((normalizeOn (planarEntranceMeasure hD₁)
          (D₁ᶜ ∩ ball (physicalPrefixChart L a x)
            (octadicScale (L.numbered.site (R.index a)).placement.exponent*(r/2)))).map
          (physicalPrefixChart L a).symm)
        (normalizeOn (planarEntranceMeasure hD₂) (D₂ᶜ ∩ ball x (r/2))) C θ) :
    ∀ s, 0 < s → ∀ x ∈ retainedWallPatch D₂ 0 1 (1/10) s,
      let U := ball x (rootWallWindowRadius (1/5) (1/10) Λ s/2)
      MeasurePowerBound
        ((normalizeOn (planarEntranceMeasure hD₁)
          ((physicalPrefixChart L a).symm ⁻¹' U ∩ physicalPrefixAperture L a)).map
          (physicalPrefixChart L a).symm)
        (normalizeOn (planarEntranceMeasure hD₂) (U ∩ openFootprintWindow)) C θ := by
  intro s hs x hx U
  let r := rootWallWindowRadius (1/5) (1/10) Λ s
  obtain ⟨hr, hBall⟩ := retained_return_ball_subset_unitPyramid hΛ.le hs hx
  obtain ⟨hfront, hlocal⟩ := physical_prefix_return_windows_agree L a hShared hx.1.1
    (mul_pos (zero_lt_one.trans hΛ) hr) hBall
  have h₁ := hCompare x hx.1.1 hfront r hr hlocal
  have hLarge : r/2 ≤ Λ*r := by nlinarith [mul_lt_mul_of_pos_right hΛ hr]
  have hU : U ⊆ horizontalPyramid := (ball_subset_ball hLarge).trans hBall
  have h₂ : ((physicalPrefixChart L a).symm ⁻¹' U) ⊆ physicalPrefixAperture L a := by
    rw [physicalPrefixAperture_eq_window G a, Layout.window, siteWindow]
    intro y hy
    exact ⟨(physicalPrefixChart L a).symm y, hU hy, (physicalPrefixChart L a).apply_symm_apply y⟩
  rw [inter_eq_left.mpr h₂, inter_eq_left.mpr (hU.trans horizontalPyramid_subset_openFootprintWindow)]
  change MeasurePowerBound
    ((normalizeOn (planarEntranceMeasure hD₁) ((physicalPrefixChart L a).symm ⁻¹' ball x (r/2))).map
      (physicalPrefixChart L a).symm)
    (normalizeOn (planarEntranceMeasure hD₂) (ball x (r/2))) C θ
  rw [physicalPrefixChart_symm_preimage_ball]
  simpa only [normalizeOn_planar_innerTarget] using h₁


/-- Assemble the physical word-transfer hypotheses from paired return
comparisons and one-generation moments. The latter can be supplied by
`StepMoments.of_childWord_exponentialTail`. No separate block moment
bounds are needed. -/
noncomputable def PhysicalWordTransfer.of_pairedReturns
    {count : ℕ → ℕ} {R : Rules count} {L : Layout R} {p : ℝ} {positive : CapProfile}
    (G : L.Geometry p positive) (A : PhysicalAddressCode L)
    {V : Set (Ambient 3)} (hV : V ⊆ horizontalPyramid) (hU : IsOpen (horizontalRoot V))
    {hRate χRate : Bool → ℝ}
    (M₁ : PhysicalWordTransfer.StepMoments (A := A) (μ := physicalRootProbability V))
    (seeds : ∀ label, PhysicalRootWordExperiment count (fun _ => seedProfile positive label))
    (suffixes : ∀ start, PhysicalRootWordExperiment count (fun n => profileAt p positive (start+n)))
    (homogeneous : ∀ label, ∀ᵐ z ∂(seeds label).law,
      Tendsto (fun k => blockInformation ((seeds label).wordLaw k) k
        ((seeds label).code.word 0 k z)) atTop (𝓝 (hRate label)) ∧
      Tendsto (fun k => PhysicalAddressCode.wordWidth k ((seeds label).code.word 0 k z))
        atTop (𝓝 (χRate label)))
    (geometry : PhysicalLongRunGeometry seeds suffixes)
    (hcovered : ∀ᵐ z ∂physicalRootProbability V, ∀ n, z ∈ L.window (A.atDepth n z))
    {Λ C₀ C₁ c b θ β : ℝ} (hΛ : 0 ≤ Λ) (hC₀ : 0 ≤ C₀) (hc : 0 < c)
    (hb : 0 ≤ b) (hθ : 0 < θ) (hθ₁ : θ < 1) (hβ : 0 < β)
    (comparison : ∀ n a, physicalRootProbability V (A.atDepth n ⁻¹' {a}) ≠ 0 →
      PairedPlanarReturnData (horizontalRoot (suffixes n).graft)
        (planarEntranceMeasure hU) (planarEntranceMeasure (suffixes n).isOpenRoot)
        (physicalPrefixAperture L a) openFootprintWindow (physicalPrefixChart L a).symm
        Λ C₀ C₁ c b θ β)
    (hword : ∀ n k a, physicalRootProbability V (A.atDepth n ⁻¹' {a}) ≠ 0 →
      ∀ᵐ z ∂(normalizeOn (planarEntranceMeasure hU) (physicalPrefixAperture L a)),
        A.word n k z = (suffixes n).code.word 0 k ((physicalPrefixChart L a).symm z)) :
    PhysicalWordTransfer A (physicalRootProbability V) p positive hRate χRate := by
  let _ : IsProbabilityMeasure (physicalRootProbability V) :=
    physicalRootProbability_isProbabilityMeasure (horizontalRootMeasure_univ_pos hV hU).ne'
  let κ := rootWallWindowRadius (1/5) (1/10) Λ 1
  let N := (16*(22/5:ℝ)/κ+2)^3
  let Aexp := 3 + b*θ
  let C := max (N*C₀*c^(-θ)) C₁ * ((1/2)^(-Aexp) + (1/2)^β)
  let α := θ*(β/(Aexp+β))
  have hκ : 0 < κ := by dsimp [κ, rootWallWindowRadius]; positivity
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg ((show 0 ≤ N*C₀*c^(-θ) by dsimp [N]; positivity).trans (le_max_left _ _))
      (by positivity)
  have hA : 0 < Aexp := add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg hb hθ.le)
  have hα : 0 < α := mul_pos hθ (div_pos hβ (add_pos hA hβ))
  have hFrac : β/(Aexp+β) < 1 := (div_lt_one (add_pos hA hβ)).mpr (by linarith)
  have hα₁ : α < 1 :=
    (show α < θ * 1 from mul_lt_mul_of_pos_left hFrac hθ).trans_le (by simpa using hθ₁.le)
  refine PhysicalWordTransfer.of_stepMoments M₁ seeds suffixes homogeneous geometry hC hα hα₁ ?_
  intro k start a ha
  exact actual_wordLaw_power_of_paired_returns G A hV hU (suffixes start) hcovered ha
    (comparison start a ha) (hword start k a ha)


/-- Both original outward fluxes can use the same reference lower bound
for retained ball masses after their aperture and doubling are expressed
in unit coordinates. -/
theorem unitPyramid_retained_ball_fraction
    {D : Set (Ambient 3)} {flux : Measure (Ambient 3)} {Λ B s : ℝ}
    (hΛ : 1 < Λ) (hB : 1 ≤ B) (hs : 0 < s) (hs₁ : s ≤ 1)
    (support : flux (frontier D)ᶜ = 0)
    (thin : doublePyramidRoot D 0 1 (1/5) ⊆ closedThinPyramid 0 1 (1/10))
    (hpos : 0 < flux (doublePyramidRoot D 0 1 (1/5)))
    (hfin : flux (doublePyramidRoot D 0 1 (1/5)) ≠ ∞)
    (doubling : ∀ x ∈ frontier D, ∀ r > 0, flux (ball x (2*r)) ≤ ENNReal.ofReal B * flux (ball x r))
    {x : Ambient 3} (hx : x ∈ retainedWallPatch D 0 1 (1/10) s) :
    let r₀ := rootWallWindowRadius (1/5) (1/10) Λ 1 / 2
    let A := max 1 ((44/5:ℝ)/r₀)
    let α := Real.log B / Real.log 2
    (B*A^α)⁻¹ * s^α ≤
      (normalizeOn flux (doublePyramidRoot D 0 1 (1/5))).real
        (ball x (rootWallWindowRadius (1/5) (1/10) Λ s / 2)) := by
  intro r₀ A α
  let F := doublePyramidRoot D 0 1 (1/5)
  have hr₀ : 0 < r₀ := by
    dsimp [r₀, rootWallWindowRadius]
    norm_num
    positivity
  have hr : rootWallWindowRadius (1/5) (1/10) Λ s / 2 = s*r₀ := by
    dsimp [r₀, rootWallWindowRadius]
    ring
  have hThinR : closedThinPyramid (0 : Ambient 3) 1 (1/10) ⊆ ball 0 (22/5) := by
    have h := closedThinPyramid_subset_ball (n := 2) (by decide) (o := 0)
      (ell := 1) (b' := 1/10) (by norm_num) (by norm_num)
    convert h using 1; norm_num
  have hR : F ⊆ ball (0 : Ambient 3) (22/5) := thin.trans hThinR
  have hxR : x ∈ ball (0 : Ambient 3) (22/5) := hThinR hx.1.2
  have hLarge : F ⊆ ball x (A*r₀) := by
    intro y hy
    have hyR := mem_ball.mp (hR hy)
    have hxR' := mem_ball.mp hxR
    have hdist := dist_triangle_right y x (0 : Ambient 3)
    have hRadius : (44/5:ℝ) ≤ A*r₀ :=
      (div_le_iff₀ hr₀).mp (le_max_right _ _)
    exact mem_ball.mpr (by linarith)
  obtain ⟨hposR, hInside⟩ := retained_return_ball_subset_unitPyramid hΛ.le hs hx
  have hball : ball x (s*r₀) ⊆ rootDoublePyramid (0 : Ambient 3) 1 (1/5) := by
    rw [← horizontalPyramid_eq_unitDoublePyramid, ← hr]
    have hLarge : rootWallWindowRadius (1/5) (1/10) Λ s / 2 ≤
        Λ * rootWallWindowRadius (1/5) (1/10) Λ s := by
      nlinarith [mul_lt_mul_of_pos_right hΛ hposR]
    exact (ball_subset_ball hLarge).trans hInside
  have hSmall : flux (ball x (s*r₀) ∩ F) = flux (ball x (s*r₀)) := by
    have hSupp : ∀ᵐ z ∂flux, z ∈ frontier D := ae_iff.mpr support
    apply measure_congr
    filter_upwards [hSupp] with y hy
    exact ⟨fun h => h.1, fun h => ⟨h, hy, hball h⟩⟩
  rw [hr]
  simpa only [normalizeOn] using normalized_localBallMass_lower_bound hLarge hpos hfin hSmall
    (doubling x hx.1.1) (le_max_left _ _) hB hs hs₁ hr₀

/-- A unit wall-strip bound with the enclosing/aperture normalization
ratio bounded uniformly. This is the power-small term used by the
retained-cover optimization. -/
theorem exists_unitPyramid_normalized_wall_tail
    {D : Set (Ambient 3)} {flux : Measure (Ambient 3)}
    (hfin : ∀ x r, flux (ball x r) ≠ ∞) (support : flux (frontier D)ᶜ = 0)
    {a B M : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1/4) (hB : 0 < B)
    (cork : ∀ z ∈ frontier D, ∀ r > 0, ∃ x y,
      ball x (a*r) ⊆ D ∩ ball z (r/4) ∧ ball y (a*r) ⊆ Dᶜ ∩ ball z (r/4))
    (doubling : ∀ x ∈ frontier D, ∀ r > 0, flux (ball x (2*r)) ≤ ENNReal.ofReal B * flux (ball x r))
    (thin : doublePyramidRoot D 0 1 (1/5) ⊆ closedThinPyramid 0 1 (1/10))
    (hpos : 0 < flux (doublePyramidRoot D 0 1 (1/5)))
    (hRatio : flux.real (ball (0 : Ambient 3) (44/5)) /
      flux.real (doublePyramidRoot D 0 1 (1/5)) ≤ M) :
    ∃ C β : ℝ, 0 ≤ C ∧ 0 < β ∧ ∀ s, 0 < s → s < 1 →
      (normalizeOn flux (doublePyramidRoot D 0 1 (1/5))).real
        (doublePyramidBadWall D 0 1 (1/5) s) ≤ C * s ^ β := by
  obtain ⟨C, β, hC, hβ, hTail⟩ := normalized_doublePyramid_wall_strip_decay
    (n := 2) (by decide) hfin support ha ha₁ hB cork doubling
  have hM : 0 ≤ M := (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans hRatio
  refine ⟨4*C*(1/4:ℝ)^β*M, β, by positivity, hβ, ?_⟩
  intro s hs hs₁
  have hraw := hTail (0 : Ambient 3) (ell := 1) (b := 1/5) (b' := 1/10)
    (by norm_num) (by norm_num) thin hpos hs (by norm_num; linarith)
  norm_num at hraw ⊢
  exact hraw.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hRatio (by positivity)) (Real.rpow_nonneg hs.le _))


/-- On an outward domain, the genuine planar flux is carried by the
frontier. This is independent of the eventual orientation of the
coordinates in which we apply geometric tube estimates. -/
theorem outward_planarEntranceMeasure_frontier_compl
    {D : Set (Ambient 3)} (hD : IsOpen D) (hOut : upperHalfSpace 2 ⊆ D)
    {floor : ℝ} (hFloor : ∀ z ∈ D, floor ≤ z.ofLp 2) :
    planarEntranceMeasure hD (frontier D)ᶜ = 0 := by
  have hp : facetShift ∈ upperHalfSpace 2 := by
    change (0:ℝ) < if (2:Fin 3) = 2 then 1/2 else 0
    norm_num
  rw [planarEntranceMeasure_apply hD isClosed_frontier.measurableSet.compl,
    ← harmonicMeasure_null_iff_planar_entrance hD hOut hFloor facetShift hp
      isClosed_frontier.measurableSet.compl]
  exact harmonicMeasure_frontier_compl hD (hOut hp)

/-- Transport the actual enclosing flux on a parent aperture to the
shared unit frontier. In these coordinates a wall-strip estimate can
use the mapped enclosing flux and its own mapped domain. -/
theorem mapped_physicalPrefix_eq_normalized_unit_frontier {count : ℕ → ℕ} {R : Rules count}
    {L : Layout R} {p : ℝ} {positive : CapProfile} (G : L.Geometry p positive)
    (a : R.Address) {D₁ D₂ : Set (Ambient 3)} {flux : Measure (Ambient 3)}
    (hSupport : flux (frontier D₁)ᶜ = 0)
    (hShared : (physicalPrefixChart L a) ⁻¹' D₁ ∩ horizontalPyramid =
      D₂ ∩ horizontalPyramid) :
    ((normalizeOn flux (physicalPrefixAperture L a)).map (physicalPrefixChart L a).symm) =
      normalizeOn (flux.map (physicalPrefixChart L a).symm)
        (doublePyramidRoot D₂ 0 1 (1/5)) := by
  let chart := (L.numbered.site (R.index a)).placement.chart
  let e := (physicalPrefixChart L a).symm
  let V := chart ⁻¹' D₁
  have hImage : e '' physicalPrefixAperture L a = horizontalPyramid := by
    rw [physicalPrefixAperture_eq_window G a, Layout.window, siteWindow]
    change (physicalPrefixChart L a).symm ''
      ((physicalPrefixChart L a) '' horizontalPyramid) = _
    rw [Set.image_image]
    simp only [MeasurableEquiv.symm_apply_apply, Set.image_id']
  have hpatch : doublePyramidRoot V 0 1 (1/5) = doublePyramidRoot D₂ 0 1 (1/5) := by
    apply doublePyramidRoot_eq_of_agree
    simpa only [← horizontalPyramid_eq_unitDoublePyramid, V, chart, physicalPrefixChart,
      Homeomorph.toMeasurableEquiv_coe] using hShared
  have hMapped : ∀ᵐ z ∂(flux.map e), z ∈ frontier V := by
    apply (ae_map_iff e.measurable.aemeasurable isClosed_frontier.measurableSet).mpr
    have hSup : ∀ᵐ y ∂flux, y ∈ frontier D₁ := ae_iff.mpr hSupport
    filter_upwards [hSup] with y hy
    change chart.symm y ∈ frontier (chart ⁻¹' D₁)
    rw [← chart.preimage_frontier]
    change chart (chart.symm y) ∈ frontier D₁
    rwa [chart.apply_symm_apply]
  rw [normalizeOn_map_equiv e flux (measurableSet_physicalPrefixAperture L a),
    hImage, ← hpatch]
  apply normalizeOn_congr_restrict
  apply Measure.restrict_congr_set
  filter_upwards [hMapped] with z hz
  simp only [doublePyramidRoot, mem_inter_iff, ← horizontalPyramid_eq_unitDoublePyramid, hz, true_and]

/-- The fixed planar footprint and the unit-pyramid frontier support the
same normalized reference law once the boundary in the footprint lies
in a thinner pyramid. -/
theorem normalized_planar_footprint_eq_unit_frontier
    {D : Set (Ambient 3)} {flux : Measure (Ambient 3)}
    (hSupport : flux (frontier D)ᶜ = 0)
    (thin : frontier D ∩ openFootprintWindow ⊆ closedThinPyramid 0 1 (1/10)) :
    normalizeOn flux openFootprintWindow = normalizeOn flux (doublePyramidRoot D 0 1 (1/5)) := by
  apply normalizeOn_congr_restrict
  apply Measure.restrict_congr_set
  have hSup : ∀ᵐ z ∂flux, z ∈ frontier D := ae_iff.mpr hSupport
  filter_upwards [hSup] with z hz
  constructor
  · intro hw
    refine ⟨hz, ?_⟩
    have ht := thin ⟨hz, hw⟩
    rw [← horizontalPyramid_eq_unitDoublePyramid]
    intro j
    have hgap : 0 < 1/2 - |z.ofLp j.castSucc| := sub_pos.mpr (hw j)
    have h := (ht j).2
    simp only [pyramidHeight, pyramidWallGap, PiLp.zero_apply, sub_zero] at h
    change |z.ofLp (Fin.last 2)| < (1/5)*(1/2-|z.ofLp j.castSucc|)
    linarith
  · exact fun h => horizontalPyramid_subset_openFootprintWindow
      (horizontalPyramid_eq_unitDoublePyramid.symm ▸ h.2)


/-- Matched descendant windows identify the two actual word observations.
Power comparison on the root apertures transfers the suffix coverage to
the pulled-back enclosing law before taking the finite-word pushforward. -/
theorem word_chart_agreement_of_descendant_windows {count : ℕ → ℕ} {R : Rules count}
    {L : Layout R} (A : PhysicalAddressCode L) {profiles : ℕ → CapProfile}
    (E : PhysicalRootWordExperiment count profiles)
    (W : Windows E.rules (Ambient 3)) (hWindows : ∀ u, W.window u = E.layout.window u)
    (μ : Measure (Ambient 3)) [IsFiniteMeasure μ] (n k : ℕ) (a : R.Address)
    (hSource : ∀ᵐ z ∂μ, z ∈ L.window (A.atDepth (n+k) z))
    (hSuffix : ∀ᵐ z ∂E.law, z ∈ E.layout.window (E.code.atDepth k z))
    (hMatch : ∀ v : R.Address, v.val.length = n+k → a.val <+: v.val →
      ∃ u : E.rules.Address, u.val = v.val.drop n ∧
        (physicalPrefixChart L a).symm '' L.window v ⊆ E.layout.window u)
    {C θ : ℝ} (hθ : 0 < θ)
    (hPower : MeasurePowerBound
      ((normalizedPrefixMeasure μ (A.atDepth n) a).map (physicalPrefixChart L a).symm)
      E.law C θ) :
    ∀ᵐ z ∂(normalizedPrefixMeasure μ (A.atDepth n) a),
      A.word n k z = E.code.word 0 k ((physicalPrefixChart L a).symm z) := by
  let P := normalizedPrefixMeasure μ (A.atDepth n) a
  let e := (physicalPrefixChart L a).symm
  let _ : IsFiniteMeasure P := by
    by_cases hzero : μ (A.atDepth n ⁻¹' {a}) = 0
    · have hp : P = 0 := by
        simp [P, normalizedPrefixMeasure, hzero, Measure.restrict_eq_zero.mpr hzero]
      rw [hp]
      infer_instance
    · let _ : IsProbabilityMeasure P := normalizedPrefixMeasure_isProbabilityMeasure hzero
      infer_instance
  have hp : ∀ᵐ z ∂P, A.atDepth n z = a :=
    Measure.ae_smul_measure
      (ae_restrict_mem ((A.measurable n) (measurableSet_singleton a))) _
  have hs : ∀ᵐ z ∂P, z ∈ L.window (A.atDepth (n+k) z) :=
    Measure.ae_smul_measure (ae_restrict_of_ae hSource) _
  have htarget : ∀ᵐ z ∂P, e z ∈ E.layout.window (E.code.atDepth k (e z)) := by
    exact ae_of_ae_map (μ := P) (p := fun y => y ∈ E.layout.window (E.code.atDepth k y))
      e.measurable.aemeasurable ((hPower.absolutelyContinuous hθ).ae_le hSuffix)
  filter_upwards [hp, hs, htarget] with z hz hwin hRef
  have hPrefix := A.nested (Nat.le_add_right n k) z
  rw [hz] at hPrefix
  obtain ⟨u, hu, huWin⟩ := hMatch _ (A.depth (n+k) z) hPrefix
  have hmem : e z ∈ E.layout.window u := huWin (mem_image_of_mem e hwin)
  have hulen : u.val.length = k := by rw [hu, List.length_drop, A.depth]; omega
  have huEq : u = E.code.atDepth k (e z) := by
    by_contra hne
    have nopre {v w : E.rules.Address} (hlen : v.val.length = w.val.length)
        (hne : v ≠ w) : ¬ v.val <+: w.val := by
      intro hp
      apply hne
      apply Subtype.ext
      rw [List.prefix_iff_eq_take.mp hp, hlen, List.take_length]
    have he := E.code.depth k (e z)
    have hd := W.incomparable_disjoint (nopre (hulen.trans he.symm) hne)
      (nopre (he.trans hulen.symm) (fun hh => hne hh.symm))
    exact Set.disjoint_left.mp hd (hWindows u ▸ hmem) (hWindows _ ▸ hRef)
  simp only [PhysicalAddressCode.word, Nat.zero_add, List.drop_zero]
  change _ = (E.code.atDepth k (e z)).val
  rw [← huEq, hu]

end ABG4
