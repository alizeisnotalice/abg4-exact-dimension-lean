module

public import ABG4.MixedChildCoverage
public import ABG4.MixedFluxData
public import ABG4.MixedOutwardPhaseModels
public import ABG4.PhysicalChildTail
public import ABG4.PhysicalWordMoments

@[expose] public section

namespace ABG4.PhysicalMixedLayout

open Harmonic MeasureTheory Metric MixedPhaseGeometry OrganizedSites PhysicalStage RoundedGenerator Set SixFaces
open scoped ENNReal Topology

noncomputable def mixedFluxData {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) :
    MixedPlanarFluxData (horizontalRoot (mixedGraft B p)) (mixedGraft_topology B p).2.2.2.1 :=
  Classical.choice (mixed_planar_flux_data_of_outward_models B p (actual_mixed_outwardPhaseModels B p))

theorem mixed_flux_doubling {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) :
    let hD := (mixedGraft_topology B p).2.2.2.1
    ∃ K : ℝ, 1 ≤ K ∧ ∀ z ∈ frontier (horizontalRoot (mixedGraft B p)), ∀ r > 0,
      planarEntranceMeasure hD (ball z (2*r)) ≤ ENNReal.ofReal K *
        planarEntranceMeasure hD (ball z r) := by
  let F := mixedFluxData B p
  exact ⟨max 1 F.doublingConstant,le_max_left _ _,fun z hz r hr =>
    (F.doubling z hz r hr).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) _)⟩

theorem mixed_quarter_cork {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) :
    let D := horizontalRoot (mixedGraft B p)
    ∀ z ∈ frontier D, ∀ r > 0, ∃ x y : Ambient 3,
      ball x ((1/32:ℝ)*r) ⊆ D ∩ ball z (r/4) ∧ ball y ((1/32:ℝ)*r) ⊆ Dᶜ ∩ ball z (r/4) := by
  intro D z hz r hr
  obtain ⟨M⟩ := limiting_bilateral_graph B p (profileSlope_of_generatorBounds B p) hz
    (show 0 < r/4 by positivity)
  obtain ⟨x,y,hx,hy⟩ := M.corkscrews (mixedGraft_topology B p).2.2.2.1 hz
    (show 0 < r/4 by positivity)
  rw [show r/4/8 = (1/32:ℝ)*r by ring] at hx hy
  exact ⟨x,y,hx,hy.trans (inter_subset_inter_left _ (compl_subset_compl.mpr subset_closure))⟩

/-- Concrete conditional word probabilities are the genuine Brownian
planar-flux ratios of the two installed apertures at every prefix. -/
theorem mixed_word_atom_eq_planar_aperture_ratio {t : Ambient 2 → ℝ}
    (B : GeneratorBounds t) (p : ℝ) (n k : ℕ) (z : Ambient 3) :
    let L := layout (roundedNodeHeight t) p
    let A := PhysicalAddressCode.ofGeometry (geometry B p)
    let μ := physicalRootProbability (mixedGraft B p)
    let ν := planarEntranceMeasure (mixedGraft_topology B p).2.2.2.1
    (A.wordLaw μ n k (A.atDepth n z)).real {A.word n k z} =
      ν.real (L.window (A.atDepth (n+k) z)) / ν.real (L.window (A.atDepth n z)) :=
  physical_word_atom_eq_planar_aperture_ratio (geometry B p) _
    (mixedGraft_topology B p).1 (mixedGraft_topology B p).2.2.2.1
    (mixed_ae_coded_window B p) n k z

/-- The actual one-letter laws have a uniform linear information envelope. -/
theorem mixed_child_information_envelope {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) :
    let A := PhysicalAddressCode.ofGeometry (geometry B p)
    let μ := physicalRootProbability (mixedGraft B p)
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n a w, 0 < (A.wordLaw μ n 1 a).real {w} →
      -Real.log ((A.wordLaw μ n 1 a).real {w}) ≤
        M * (1 + PhysicalAddressCode.wordWidth 1 w) := by
  obtain ⟨K,hK,hdoub⟩ := mixed_flux_doubling B p
  exact physical_child_information_envelope (geometry B p) _
    (mixedGraft_topology B p).1 (mixedGraft_topology B p).2.2.2.1
    (mixed_ae_coded_window B p) hK (by norm_num : 0 < (1/80:ℝ)) (by norm_num)
    hdoub (mixed_address_frontier_core B p)

set_option maxHeartbeats 1600000 in
theorem mixed_children_near_finite_lines {t : Ambient 2 → ℝ} (p : ℝ) :
    let h := roundedNodeHeight t
    let R := rules h p
    let L := layout h p
    let I := (Unit ⊕ FacetIndex) × Fin 5
    ∃ o v : R.Address → I → Ambient 3, ∀ (a b : R.Address) (l : Label (count h)),
      b.val = a.val ++ [l] → 1 ≤ l.1 → ∀ z ∈ L.window b, ∃ i,
        infDist z {y | y-o a i ∈ (ℝ ∙ v a i : Submodule ℝ (Ambient 3))} <
          161 * octadicScale (level b.val) := by
  classical
  intro h R L I
  choose o q hseam using fun a : R.Address =>
    all_mark_facetEdges_five_lines h (L.numbered.site (R.index a)).placement
  refine ⟨o,fun a i => q a i - o a i,?_⟩
  intro a b l hb hl z hz
  have ha : R.allowed a.val l := (Valid.append_singleton_iff.mp (hb ▸ b.property)).2
  have he : R.extend a ha = b := Subtype.ext hb.symm
  obtain ⟨y,hy,hd⟩ := child_window_near_parent_facetEdge t p a ha hl
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hseam a (mark h l) hy)
  have hei : y ∈ {z | z-o a i ∈ (ℝ ∙ (q a i-o a i) : Submodule ℝ (Ambient 3))} :=
    mem_seamLine_iff.mp hi
  refine ⟨i,(infDist_le_dist_of_mem (x := z) hei).trans_lt ?_⟩
  have hdz := hd z (show z ∈ L.window (R.extend a ha) from he.symm ▸ hz)
  rw [he] at hdz
  change dist z y < 161 * octadicScale (L.numbered.site (R.index b)).placement.exponent at hdz
  rwa [(L.site_metrics b).1] at hdz

/-- Uniform exponential width tails for all positive-mass physical prefixes. -/
theorem mixed_child_width_exponential_tail {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) :
    let A := PhysicalAddressCode.ofGeometry (geometry B p)
    let μ := physicalRootProbability (mixedGraft B p)
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ n a, μ (A.atDepth n ⁻¹' {a}) ≠ 0 →
      ∀ u > 0, (A.wordLaw μ n 1 a) {w | u < PhysicalAddressCode.wordWidth 1 w} ≤
        ENNReal.ofReal (C * Real.exp (-γ*u)) := by
  let F := mixedFluxData B p
  obtain ⟨K,hK,hdoub⟩ := mixed_flux_doubling B p
  obtain ⟨o,v,hedge⟩ := mixed_children_near_finite_lines (t := t) p
  refine physical_child_width_exponential_tail (geometry B p) _
    (mixedGraft_topology B p).1 (mixedGraft_topology B p).2.2.2.1
    (mixed_ae_coded_window B p) (by norm_num : 0 < (1/32:ℝ)) (by norm_num)
    hK F.finite_ball F.positive_ball (mixed_quarter_cork B p) hdoub ?_ o v hedge
  intro a
  simpa only [div_eq_mul_inv,mul_comm,one_div,one_mul] using mixed_address_frontier_core B p a

/-- Both actual one-step moments follow from the geometric aperture laws. -/
theorem mixed_step_moments {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) :
    Nonempty (PhysicalWordTransfer.StepMoments
      (A := PhysicalAddressCode.ofGeometry (geometry B p))
      (μ := physicalRootProbability (mixedGraft B p))) := by
  have htop := mixedGraft_topology B p
  let _ := physicalRootProbability_isProbabilityMeasure
    (horizontalRootMeasure_univ_pos htop.1 htop.2.2.2.1).ne'
  obtain ⟨C,β,hC,hβ,hTail⟩ := mixed_child_width_exponential_tail B p
  obtain ⟨L,_,hInfo⟩ := mixed_child_information_envelope B p
  exact ⟨PhysicalWordTransfer.StepMoments.of_childWord_exponentialTail
    (a₀ := 1) (L := L) hC hβ hTail (fun n a _ w => hInfo n a w)⟩

end ABG4.PhysicalMixedLayout
