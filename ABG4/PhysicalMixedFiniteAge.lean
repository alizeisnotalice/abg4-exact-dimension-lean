module

public import ABG4.PhysicalMixedFiniteRouting
public import ABG4.PhysicalFiniteGroupCharge

@[expose] public section
namespace ABG4.PhysicalMixedFiniteAge
open Set Filter MeasureTheory Metric Harmonic PhysicalStage PhysicalAge WidthAgeGeometry WidthAgeFlux
  PhysicalMixedLayout PhysicalMixedLongWidth PhysicalMixedPreGroup PhysicalMixedFiniteRouting
  PhysicalFiniteGroupCharge PhysicalFiniteAgeCosts PhysicalGroupFluxLaw RoundedGenerator SixFaces
open scoped ENNReal

/-- Only a marked child supplies the deep post-site branch. This tests the
actual post-site projection and the actual terminal observation. -/
noncomputable def deepPostAgeEvent {tapered : Ambient 2 → ℝ} (B : GeneratorBounds tapered)
    (p : ℝ) (n j : ℕ) : Set (Ambient 2 × Path (Ambient 3)) :=
  if 56 ≤ j then
    let Q := ((tree tapered p).site n).placement
    let post := fluidStage p (positiveProfile B) (tree tapered p).site (n+1)
    (rootObservation (horizontalRoot (mixedGraft B p)) ⁻¹'
      (mixedTerminalLagAt B p n j ∩ lateChildWindows (roundedNodeHeight tapered) Q j)) ∩
    (projectedHit post Q ⁻¹' square ((Certificate.a : ℝ)-2*(Certificate.eta : ℝ))) ∩
    (rootStageContinuation (preGroupFluid B p Q.exponent) ⁻¹'
      coneExcursion (horizontalRoot (mixedGraft B p)) ((Certificate.eta : ℝ)*octadicScale Q.exponent))ᶜ
  else ∅

private theorem rootExperiment_start : ∀ᵐ w ∂rootExperiment, w.2 0 = 0 := by
  have hM := (ContinuousMap.measurable_eval (0 : Time)).comp
    (measurable_snd : Measurable (fun w : Ambient 2 × Path (Ambient 3) => w.2))
  apply (Measure.ae_prod_iff_ae_ae (hM (measurableSet_singleton 0))).2
  exact Eventually.of_forall fun _ => euclideanWiener_ae_start (0 : Ambient 3)

private theorem excursion_starts_inside {D U : Set (Ambient 3)} (hD : IsOpen D)
    {r : ℝ} (hr : 0 ≤ r) {w : Ambient 2 × Path (Ambient 3)}
    (hBad : rootStageContinuation U w ∈ coneExcursion D r) : rootObservation U w ∈ D := by
  let γ := translatePath (rootStageContinuation U w).1 (rootStageContinuation U w).2
  have hStart : γ 0 = rootObservation U w := by
    simp only [γ,rootStageContinuation,rootObservation,translatePath_apply,futurePath_apply,
      add_zero,sub_self]
  by_contra hOut
  have hT : exitTime D γ = 0 := by
    apply le_antisymm _ bot_le
    simpa using (exitTime_le_iff_exists hD γ 0).2 ⟨0,le_rfl,fun h => hOut (hStart ▸ h)⟩
  obtain ⟨q,hq⟩ := hBad
  change r < dist (γ (min (Real.toNNReal (q:ℝ)) (exitTime D γ).toNNReal))
    (rootObservation U w) at hq
  rw [hT,ENNReal.toNNReal_zero,min_eq_right (show (0:Time) ≤ Real.toNNReal (q:ℝ) from bot_le),
    hStart,dist_self] at hq
  exact (not_lt_of_ge hr) hq

private theorem preGroup_piece_measurable (j : ℕ) : MeasurableSet (finiteAgePreGroupSet j) := by
  unfold finiteAgePreGroupSet
  split_ifs
  · exact measurableSet_square _
  · exact ((measurableSet_ringInnerBand _).union (measurableSet_ringOuterBand _)).union
      (measurableSet_square _)
  · exact ((measurableSet_ringInnerBand _).union (measurableSet_ringOuterBand _)).union
      ((measurableSet_square _).diff (measurableSet_square _))

/-- Route a single actual finite-age event into one group failure, the
verified projected pieces, and the deep post-site branch. The local input
on each real site consists of its larger affine ball and its reflected
group-start measure domination. -/
theorem actual_mixed_finite_age_charge {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (k j : ℕ)
    (ν : ℕ → Measure (Ambient 3)) [hν : ∀ n, IsProbabilityMeasure (ν n)]
    (hv : ∀ n, ∀ᵐ v ∂ν n, ‖v‖ ≤ 1) (s m : ℕ → ℝ)
    (hs : ∀ n, 0 ≤ s n) (hm : ∀ n, 0 ≤ m n) :
    let L := layout (roundedNodeHeight tapered) p
    let pre := preGroupFluid B p k
    (∀ n ∈ widthSites L k, let Q := (L.numbered.site n).placement
      Q.chart ⁻¹' pre ∩ ball (0 : Ambient 3) (12/5) =
        upperHalfSpace 2 ∩ ball (0 : Ambient 3) (12/5)) →
    (∀ n ∈ widthSites L k, let Q := (L.numbered.site n).placement
      (oldPlaneLaw pre Q).restrict groupPadding ≤ paddedGroupFlux (ν n) (s n)) →
    (∀ n ∈ widthSites L k, let Q := (L.numbered.site n).placement
      oldPlaneLaw pre Q (square (Certificate.d : ℝ)) ≤ ENNReal.ofReal (m n)) →
    horizontalRootMeasure (mixedGraft B p) (actualMixedWidthLag B p k j) ≤
      ENNReal.ofReal (Certificate.theta : ℝ)*preGroupMass B p k+
        ∑ n ∈ widthSites L k, (ENNReal.ofReal (groupAgeCost (s n) (m n) j)+
          rootExperiment (deepPostAgeEvent B p n j)) := by
  dsimp only
  intro hChart hGroup hCore
  let L := layout (roundedNodeHeight tapered) p
  let D := horizontalRoot (mixedGraft B p)
  let pre := preGroupFluid B p k
  let W := widthSites L k
  let r := (Certificate.eta : ℝ)*octadicScale k
  let A := finiteAgePreGroupSet j ∩ groupPadding
  let E (n : ℕ) := rootObservation pre ⁻¹' oldPlaneHit (L.numbered.site n).placement A
  let F (n : ℕ) := deepPostAgeEvent B p n j
  have hD : IsOpen D := (mixedGraft_topology B p).2.2.2.1
  have hPre : IsOpen pre := preGroup_isOpen B p k
  have hSub : pre ⊆ D := preWidth_subset_terminal p (positiveProfile B) L k
  have hBound := horizontalRoot_bounded_below (mixedGraft_topology B p).1
  have hPos : 0 ≤ r := mul_nonneg (by norm_num [Certificate.eta]) (octadicScale_pos _).le
  have hCover : (rootObservation D ⁻¹' actualMixedWidthLag B p k j) ≤ᵐ[rootExperiment]
      preGroupFailure B p k ∪ ⋃ n ∈ W, E n ∪ F n := by
    filter_upwards [rootExperiment_start,rootExit_finite hD hBound] with w hw hFin hLag
    by_cases hBad : rootStageContinuation pre w ∈ coneExcursion D r
    · left
      have hFinPre : exitTime pre (translatePath (planeEmbed w.1) w.2) ≠ ⊤ :=
        ne_top_of_le_ne_top hFin (exitTime_mono_domain hSub _)
      exact ⟨⟨rootObservation_frontier hPre subset_union_left hw hFinPre,
        excursion_starts_inside hD hPos hBad⟩,hBad⟩
    · right
      obtain ⟨n,hn⟩ := mem_iUnion.mp hLag
      obtain ⟨hnk,hSite⟩ := mem_iUnion.mp hn
      let Q := (L.numbered.site n).placement
      have hQ : Q.exponent = k := (mem_widthSites_iff L k n).mp hnk
      have hGood : rootStageContinuation pre w ∉ coneExcursion D ((Certificate.eta : ℝ)*octadicScale Q.exponent) := by
        rw [hQ]
        exact hBad
      have hOld := pre_observation_on_old_plane hD hPre hSub subset_union_left Q
        (hChart n hnk) hw hFin hGood hSite.1.2
      have hPad := projected_pre_mem_padded_square hD hSub Q hFin hGood hSite.1.2
      have hOn (h : projectedHit pre Q w ∈ finiteAgePreGroupSet j) : w ∈ E n :=
        ⟨hOld,h,hPad⟩
      refine mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨hnk,?_⟩⟩
      by_cases hj : j < 3
      · left
        apply hOn
        rwa [finiteAgePreGroupSet,ite_eq_left hj]
      have hR := actual_mixed_finite_lag_position_split B p k n hnk (by omega : 3 ≤ j)
        hFin hBad hSite
      have hCentral : square (Certificate.d : ℝ) ⊆ square ((Certificate.c : ℝ)+(Certificate.eta : ℝ)) :=
        fun x hx i => (hx i).trans (by
          norm_num [Certificate.d,Certificate.c,Certificate.a,Certificate.w,Certificate.eta])
      rcases hR with hI | hO | hC | hCol | hFar | hDeep
      · left
        apply hOn
        rw [finiteAgePreGroupSet,ite_eq_right hj]
        exact Or.inl (Or.inl hI)
      · left
        apply hOn
        rw [finiteAgePreGroupSet,ite_eq_right hj]
        exact Or.inl (Or.inr hO)
      · left
        apply hOn
        rw [finiteAgePreGroupSet,ite_eq_right hj,ite_eq_left hC.1]
        exact Or.inr (hCentral hC.2)
      · left
        apply hOn
        rw [finiteAgePreGroupSet,ite_eq_right hj,ite_eq_left hCol.1]
        exact Or.inr hCol.2.1
      · left
        apply hOn
        rw [finiteAgePreGroupSet,ite_eq_right hj,ite_eq_right (not_lt_of_ge hFar.1)]
        exact Or.inr hFar.2
      · right
        change w ∈ deepPostAgeEvent B p n j
        rw [deepPostAgeEvent,ite_eq_left hDeep.1]
        refine ⟨⟨⟨hSite,hDeep.2.2⟩,hDeep.2.1⟩,?_⟩
        change rootStageContinuation (preGroupFluid B p Q.exponent) w ∉
          coneExcursion D ((Certificate.eta : ℝ)*octadicScale Q.exponent)
        rw [hQ]
        exact hBad
  rw [actualMixedWidthLag_rootExperiment]
  refine (measure_mono_ae hCover).trans ((measure_union_le _ _).trans
    (add_le_add (actual_preGroup_failure_charge B p k) ?_))
  refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
  change rootExperiment (rootObservation pre ⁻¹' oldPlaneHit (L.numbered.site n).placement A) ≤ _
  rw [← oldPlaneLaw_apply hPre _ ((preGroup_piece_measurable _).inter (measurableSet_square _))]
  exact finite_preGroup_projected_charge (ν n) (hv n) (hs n) (hm n) _ (hGroup n hn) (hCore n hn) j

private theorem groupAgeCost_nonneg {s m : ℝ} (hs : 0 ≤ s) (hm : 0 ≤ m) (j : ℕ) :
    0 ≤ groupAgeCost s m j := by
  have hη : 0 ≤ (Certificate.eta : ℝ) := by norm_num [Certificate.eta]
  have hR : 0 ≤ ringAgeCost j := by
    unfold ringAgeCost
    exact add_nonneg (mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg (by norm_num) (octadicScale_pos j).le) hη))
      (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (by norm_num) hη) (by positivity)))
  have hEarly : 0 ≤ (Certificate.earlyRim : ℝ) := by
    norm_num [Certificate.earlyRim,Certificate.c,Certificate.d,Certificate.a,Certificate.w,Certificate.eta]
  have hDeep : 0 ≤ (Certificate.deepRim : ℝ) := by
    norm_num [Certificate.deepRim,Certificate.c,Certificate.a,Certificate.w,Certificate.eta]
  unfold groupAgeCost
  split_ifs <;> positivity

/-- Sum all finite ages in a fixed actual width group. The two
unresolved local inputs are exactly the old half-ball/density data and
the bound for the measured post-site deep events. -/
theorem actual_mixed_finite_age_sum {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (k : ℕ)
    (ν : ℕ → Measure (Ambient 3)) [hν : ∀ n, IsProbabilityMeasure (ν n)]
    (hv : ∀ n, ∀ᵐ v ∂ν n, ‖v‖ ≤ 1) (s m : ℕ → ℝ)
    (hs : ∀ n, 0 ≤ s n) (hm : ∀ n, 0 ≤ m n) (a : ℕ → ℝ≥0∞) :
    let L := layout (roundedNodeHeight tapered) p
    let pre := preGroupFluid B p k
    (∀ n ∈ widthSites L k, let Q := (L.numbered.site n).placement
      Q.chart ⁻¹' pre ∩ ball (0 : Ambient 3) (12/5) =
        upperHalfSpace 2 ∩ ball (0 : Ambient 3) (12/5)) →
    (∀ n ∈ widthSites L k, let Q := (L.numbered.site n).placement
      (oldPlaneLaw pre Q).restrict groupPadding ≤ paddedGroupFlux (ν n) (s n)) →
    (∀ n ∈ widthSites L k, let Q := (L.numbered.site n).placement
      oldPlaneLaw pre Q (square (Certificate.d : ℝ)) ≤ ENNReal.ofReal (m n)) →
    (∀ n ∈ widthSites L k, (Certificate.coreLower (12/5) : ℝ)*s n ≤ m n) →
    (∀ n ∈ widthSites L k,
      (∑ j ∈ Finset.range 8192, rootExperiment (deepPostAgeEvent B p n j)) ≤
        ENNReal.ofReal (Certificate.actualAge : ℝ)*a n) →
    (∑ j ∈ Finset.range 8192, horizontalRootMeasure (mixedGraft B p)
        (actualMixedWidthLag B p k j)) ≤
      ENNReal.ofReal (Certificate.groupAge : ℝ)*(∑ n ∈ widthSites L k, ENNReal.ofReal (m n)) +
      ENNReal.ofReal (Certificate.actualAge : ℝ)*(∑ n ∈ widthSites L k, a n) +
        8192*ENNReal.ofReal (Certificate.theta : ℝ)*preGroupMass B p k := by
  dsimp only
  intro hChart hGroup hCore hLower hFine
  let L := layout (roundedNodeHeight tapered) p
  let W := widthSites L k
  let J := Finset.range 8192
  let c := ENNReal.ofReal (Certificate.theta : ℝ)*preGroupMass B p k
  let A (n j : ℕ) := ENNReal.ofReal (groupAgeCost (s n) (m n) j)
  let F (n j : ℕ) := rootExperiment (deepPostAgeEvent B p n j)
  have hCG : 0 ≤ (Certificate.groupAge : ℝ) := by
    norm_num [Certificate.groupAge,Certificate.earlyRim,Certificate.deepRim,Certificate.ring,
      Certificate.coreLower,Certificate.c,Certificate.d,Certificate.a,Certificate.w,Certificate.eta]
  have H (n : ℕ) (hn : n ∈ W) : (∑ j ∈ J, A n j) ≤
      ENNReal.ofReal (Certificate.groupAge : ℝ)*ENNReal.ofReal (m n) := by
    simp only [A]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => groupAgeCost_nonneg (hs n) (hm n) j),
      ← ENNReal.ofReal_mul hCG]
    exact ENNReal.ofReal_le_ofReal (groupAgeCost_sum (s n) (m n) (hs n) (hLower n hn))
  have hTerm (n : ℕ) (hn : n ∈ W) :
      (∑ j ∈ J, (A n j+F n j)) ≤ ENNReal.ofReal (Certificate.groupAge : ℝ)*ENNReal.ofReal (m n)+
        ENNReal.ofReal (Certificate.actualAge : ℝ)*a n := by
    rw [Finset.sum_add_distrib]
    exact add_le_add (H n hn) (hFine n hn)
  calc
    _ ≤ ∑ j ∈ J, (c + ∑ n ∈ W, (A n j+F n j)) := Finset.sum_le_sum fun j _ =>
      actual_mixed_finite_age_charge B p k j ν hv s m hs hm hChart hGroup hCore
    _ = 8192*c + ∑ n ∈ W, ∑ j ∈ J, (A n j+F n j) := by
      rw [Finset.sum_add_distrib,Finset.sum_comm (s := J) (t := W),Finset.sum_const,
        Finset.card_range,nsmul_eq_mul]
      norm_num
    _ ≤ 8192*c + ∑ n ∈ W, (ENNReal.ofReal (Certificate.groupAge : ℝ)*ENNReal.ofReal (m n)+
        ENNReal.ofReal (Certificate.actualAge : ℝ)*a n) :=
      add_le_add le_rfl (Finset.sum_le_sum hTerm)
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      unfold c
      ac_rfl

end ABG4.PhysicalMixedFiniteAge
