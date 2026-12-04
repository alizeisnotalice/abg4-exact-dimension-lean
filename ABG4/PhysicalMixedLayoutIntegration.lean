module

public import ABG4.PhysicalMixedLayout
public import ABG4.FacetSlopes
public import ABG4.FlatRate
public import ABG4.PhysicalPrefixLaws

@[expose] public section
namespace ABG4.PhysicalMixedLayout
open Set Filter MeasureTheory Harmonic OrganizedSites RoundedGenerator PhysicalStage SixFaces
open scoped Topology

/-- The published phase root, vertical derivative and slope-ratio conditions
give the complete geometric input from the actual tapered Fourier zero. -/
theorem generatorBounds_of_phaseJet {T : Periodic.Phase → ℝ}
    (hT : Continuous T) (hTper : PeriodicPropagation.PhasePeriodic T)
    (hRange : ∀ p, T p ∈ Icc (0:ℝ) 2)
    (hRoot : ∀ p, Periodic.G p (T p) = 0)
    (hVertical : ∀ p, (1/8:ℝ) ≤ Periodic.vertical p (T p))
    (hRatio : ∀ p, (Periodic.phaseU p (T p)-Periodic.phaseV p (T p)/2)^2+
      (3/4:ℝ)*Periodic.phaseV p (T p)^2 ≤ ((79/100:ℝ)*Periodic.vertical p (T p))^2) :
    GeneratorBounds (TaperedGenerator.taperRoot
      (PeriodicPropagation.taper_data_of_boundary hT hTper hRange hRoot hVertical)) := by
  let h := PeriodicPropagation.taper_data_of_boundary hT hTper hRange hRoot hVertical
  refine ⟨fun x => (TaperedGenerator.taperRoot_depth h x).2, ?_,
    TaperedGenerator.taperRoot_off_core h, ?_⟩
  · intro x
    linarith only [(TaperedGenerator.taperRoot_depth h x).1]
  · intro i x y
    change |triangleHeight (roundedNodeHeight (TaperedGenerator.taperRoot h)) i x -
      triangleHeight (roundedNodeHeight (TaperedGenerator.taperRoot h)) i y| ≤ _
    simpa only [Certificate.slope, Rat.cast_div, Rat.cast_ofNat] using
      FacetSlopes.r42_rounded_triangle_slope_from_phase_jet hT hTper hRange hRoot hVertical hRatio i x y

theorem physicalPrefixGraft_eq_mixedGraft {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered) (p : ℝ) :
    layoutGraft (layout (roundedNodeHeight tapered) p) (profileAt p (positiveProfile B)) = mixedGraft B p :=
  layoutGraft_profileAt _ _ _

/-- The clock used in the physical word law is exactly logarithmic
contraction of the composed Euclidean similarity. -/
theorem prefix_clock_eq_logWidth {tapered : Ambient 2 → ℝ} {p : ℝ}
    (A : PhysicalAddressCode (layout (roundedNodeHeight tapered) p)) (n : ℕ) (z : Ambient 3) :
    A.clock n z =
    -Real.log (octadicScale ((tree tapered p).site
      ((rules (roundedNodeHeight tapered) p).index (A.atDepth n z))).placement.exponent) := by
  rw [site_log_width,PhysicalAddressCode.clock,((layout (roundedNodeHeight tapered) p).site_metrics _).1]

theorem prefix_word_logContraction {tapered : Ambient 2 → ℝ} {p : ℝ}
    (A : PhysicalAddressCode (layout (roundedNodeHeight tapered) p)) (start k : ℕ) (z : Ambient 3) :
    Real.log (octadicScale ((tree tapered p).site
      ((rules (roundedNodeHeight tapered) p).index (A.atDepth start z))).placement.exponent) -
    Real.log (octadicScale ((tree tapered p).site
      ((rules (roundedNodeHeight tapered) p).index (A.atDepth (start+k) z))).placement.exponent) =
    (OrganizedSites.level (A.word start k z) : ℝ)*Real.log 8 := by
  linarith only [prefix_clock_eq_logWidth A start z, prefix_clock_eq_logWidth A (start+k) z,
    A.clock_difference start k z]

theorem flat_actual_graft_root {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered) :
    horizontalRoot (mixedGraft B 0) = upperHalfSpace 2 :=
  FlatRate.horizontalRoot_graft_eq_upperHalfSpace (positiveProfile B) (tree tapered 0).site
    (fun n => FlatRate.not_highLabel_zero ((tree tapered 0).site n).generation)
    (FlatRate.horizontal_flat_tree _ _ (actual_localFacetGeometry B 0))

/-- The concrete low-symbol tree has squared-width mass for every
cylinder under the ordinary flat root experiment. -/
theorem flat_actual_cylinder_mass {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered) (n : ℕ) :
    horizontalRootMeasure (mixedGraft B 0) (FlatRate.cylinder ((tree tapered 0).site n).placement) =
      ENNReal.ofReal ((octadicScale ((tree tapered 0).site n).placement.exponent)^2) :=
  FlatRate.flat_tree_cylinder_mass _ _ (actual_localFacetGeometry B 0) (facetIncidence B 0) n

/-- The word-law endpoint applies to the concrete mixed box with its actual
exit laws. Its probabilistic transfer, moment, coverage and trapping
conditions are retained. -/
theorem mixedBox_endpoint_of_actual_wordLaws {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered)
    {χ₀ χ₁ h₁ : ℝ} (c₀ : 0 < χ₀) (c₁ : 0 < χ₁) (surplus : endpoint*χ₁ < h₁)
    (T : PhysicalWordTransfer (PhysicalAddressCode.ofGeometry (geometry B (pstar χ₀ χ₁ h₁)))
      (physicalRootProbability (mixedGraft B (pstar χ₀ χ₁ h₁))) (pstar χ₀ χ₁ h₁) (positiveProfile B)
      (fun b => if b then h₁ else 2*χ₀) (fun b => if b then χ₁ else χ₀))
    (M : PhysicalWordTransfer.StepMoments
      (A := PhysicalAddressCode.ofGeometry (geometry B (pstar χ₀ χ₁ h₁)))
      (μ := physicalRootProbability (mixedGraft B (pstar χ₀ χ₁ h₁))))
    (hcover : ∀ n, ∀ᵐ z ∂horizontalRootMeasure (mixedGraft B (pstar χ₀ χ₁ h₁)),
      ∃ w : (rules (roundedNodeHeight tapered) (pstar χ₀ χ₁ h₁)).Address,
        w.val.length = n ∧ z ∈ (layout (roundedNodeHeight tapered) (pstar χ₀ χ₁ h₁)).window w)
    (inner outer : ℕ → Ambient 3 → ℝ)
    (trapping : PhysicalWindowTrapping (PhysicalAddressCode.ofGeometry (geometry B (pstar χ₀ χ₁ h₁)))
      (horizontalRootMeasure (mixedGraft B (pstar χ₀ χ₁ h₁))) inner outer) :
    let D := mixedBox B (pstar χ₀ χ₁ h₁)
    let μ := harmonicMeasure D 0
    IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧ (0 : Ambient 3) ∈ D ∧
    μ (frontier D)ᶜ = 0 ∧
    (∀ᵐ x ∂μ, Tendsto (localDimensionQuotient μ x) (𝓝[>] 0) (𝓝 endpoint)) ∧
    upperHausdorffDimension μ = ENNReal.ofReal endpoint :=
  center_box_endpoint_of_physical_wordLaws (geometry B (pstar χ₀ χ₁ h₁)) c₀ c₁ surplus rfl
    T M hcover inner outer trapping

#print axioms generatorBounds_of_phaseJet
#print axioms physicalPrefixGraft_eq_mixedGraft
#print axioms prefix_clock_eq_logWidth
#print axioms prefix_word_logContraction
#print axioms flat_actual_graft_root
#print axioms flat_actual_cylinder_mass
#print axioms mixedBox_endpoint_of_actual_wordLaws

end ABG4.PhysicalMixedLayout
