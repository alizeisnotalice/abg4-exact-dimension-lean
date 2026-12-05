module

public import ABG4.PhysicalGroupExclusion

@[expose] public section
namespace ABG4.PhysicalGroupFlatBall
open Set Metric Harmonic PhysicalStage WidthAgeGeometry PhysicalMixedLayout PhysicalMixedPreGroup
  RoundedGenerator SixFaces OrganizedSites PhysicalGroupParentBall PhysicalGroupExclusion

private theorem recent_flat_test {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) {n m : ℕ} (hn : 0 < n)
    (hm : (tree tapered p).parent n+1 ≤ m) (hmn : m ≤ n)
    {W : Set (Ambient 3)} (hW : W ⊆ ball (0 : Ambient 3) (12/5))
    (hSteps : ∀ j, (tree tapered p).parent n < j → j < m →
      W ⊆ closedBall (0 : Ambient 3) (previousWidthRadius ((tree tapered p).site j).placement.exponent
        ((tree tapered p).site n).placement.exponent)) :
    let T := tree tapered p
    let Q := (T.site n).placement
    Q.chart ⁻¹' fluidStage p (positiveProfile B) T.site m ∩ W = upperHalfSpace 2 ∩ W := by
  dsimp only
  let T := tree tapered p
  let Q := (T.site n).placement
  have hBase := (actual_parent_stage_comparison_ball B p hn).2
  ext y
  constructor
  · rintro ⟨hy,hyB⟩
    refine ⟨?_,hyB⟩
    by_contra hyUp
    have hy0 : y.ofLp 2 ≤ 0 := le_of_not_gt hyUp
    have hg (l : ℕ) (hla : T.parent n+1 ≤ l) (hlb : l ≤ m) :
        Q.chart y ∈ fluidStage p (positiveProfile B) T.site l →
        Q.chart y ∈ fluidStage p (positiveProfile B) T.site (T.parent n+1) := by
      induction l, hla using Nat.le_induction with
      | base => exact id
      | succ j hj ih =>
        have hPJ : T.parent n < j := hj
        have hJm : j < m := hlb
        have hJn : j < n := hJm.trans_le hmn
        rw [fluidStage_succ]
        exact fun hw => hw.elim (ih (Nat.le_of_succ_le hlb)) (fun hw' =>
          (actual_intervening_install_exclusion_of_le B p hPJ hJn
            (hW hyB) (mem_closedBall.mp (hSteps j hPJ hJm hyB)) hy0 hw').elim)
    have hp := hg m hm le_rfl hy
    have hSrc : y ∈ Q.chart ⁻¹' fluidStage p (positiveProfile B) T.site (T.parent n+1) ∩
        ball (0 : Ambient 3) (12/5) := ⟨hp,hW hyB⟩
    rw [hBase] at hSrc
    exact hyUp hSrc.1
  · rintro ⟨hy,hyB⟩
    have hSrc : y ∈ upperHalfSpace 2 ∩ ball (0 : Ambient 3) (12/5) :=
      ⟨hy,hW hyB⟩
    rw [← hBase] at hSrc
    exact ⟨fluidStage_monotone p (positiveProfile B) T.site hm hSrc.1,hyB⟩

/-- The unit-scale site ball is affine on the actual pre-group stage at
every width and at each actual site of that width. -/
theorem actual_preGroup_comparison_ball {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) {k n : ℕ}
    (hn : n ∈ widthSites (layout (roundedNodeHeight tapered) p) k) :
    let Q := ((tree tapered p).site n).placement
    Q.chart ⁻¹' preGroupFluid B p k ∩ ball (0 : Ambient 3) (12/5) =
      upperHalfSpace 2 ∩ ball (0 : Ambient 3) (12/5) := by
  dsimp only
  let h := roundedNodeHeight tapered
  let R := rules h p
  let L := layout h p
  let T := tree tapered p
  let m := widthStart L k
  have hWidth : (T.site n).placement.exponent = k :=
    (mem_widthSites_iff L k n).mp hn
  have hmn : m ≤ n := Nat.le_of_not_gt (fun hm =>
    Nat.lt_irrefl k (hWidth ▸ (lt_widthStart_iff L k n).mp hm))
  by_cases hRoot : n = 0
  · subst n
    rw [T.site_zero] at hWidth
    have hk : k = 0 := hWidth.symm
    subst k
    change ((T.site 0).placement.chart ⁻¹' fluidStage p (positiveProfile B) T.site (widthStart L 0)) ∩ _ = _
    rw [show widthStart L 0 = 0 from rfl,fluidStage_zero,T.site_zero]
    ext x
    change OctadicPlacement.unit.chart x ∈ upperHalfSpace 2 ∧ _ ↔ _
    rw [OctadicPlacement.unit_chart_apply]
    rfl
  · have hPos : 0 < n := Nat.pos_of_ne_zero hRoot
    have hWidthLt : (T.site (T.parent n)).placement.exponent < k :=
      (T.exponent_increases hPos).trans_eq hWidth
    have hm : T.parent n+1 ≤ m := (lt_widthStart_iff L k (T.parent n)).mpr hWidthLt
    apply recent_flat_test B p hPos hm hmn subset_rfl
    intro j hj hjm
    have hi : (T.site j).placement.exponent < k := (lt_widthStart_iff L k j).mp hjm
    rw [previousWidthRadius,hWidth,ite_eq_left hi]
    exact ball_subset_closedBall

/-- The closed comparison half-ball at the actual serial old stage. -/
theorem actual_serial_old_comparison_closedBall {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (n : ℕ) :
    let T := tree tapered p
    let Q := (T.site n).placement
    Q.chart ⁻¹' fluidStage p (positiveProfile B) T.site n ∩ closedBall (0 : Ambient 3) (37/50) =
      upperHalfSpace 2 ∩ closedBall (0 : Ambient 3) (37/50) := by
  dsimp only
  let h := roundedNodeHeight tapered
  let R := rules h p
  let T := tree tapered p
  by_cases hn : n = 0
  · subst n
    rw [fluidStage_zero,T.site_zero]
    ext x
    change OctadicPlacement.unit.chart x ∈ upperHalfSpace 2 ∧ _ ↔ _
    rw [OctadicPlacement.unit_chart_apply]
    rfl
  · have hPos : 0 < n := Nat.pos_of_ne_zero hn
    have hp : T.parent n+1 ≤ n := by
      have hI := R.parent_before (R.enumeration_ne_root hPos)
      rw [R.index_enumeration] at hI
      exact hI
    apply recent_flat_test B p hPos hp le_rfl (closedBall_subset_ball (by norm_num))
    intro j _ _
    apply closedBall_subset_closedBall
    unfold previousWidthRadius
    split <;> norm_num

/-- The actual serial old domain has the full 37/50 comparison half
ball for every physical site, including sites preceded by equal widths. -/
theorem actual_serial_old_comparison_ball {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) (n : ℕ) :
    let T := tree tapered p
    let Q := (T.site n).placement
    Q.chart ⁻¹' fluidStage p (positiveProfile B) T.site n ∩ ball (0 : Ambient 3) (37/50) =
      upperHalfSpace 2 ∩ ball (0 : Ambient 3) (37/50) := by
  dsimp only
  have h := actual_serial_old_comparison_closedBall B p n
  have hb : ball (0 : Ambient 3) (37/50) ⊆ closedBall 0 (37/50) := ball_subset_closedBall
  rw [← inter_eq_right.mpr hb,← inter_assoc,h,inter_assoc,inter_eq_right.mpr hb]

end ABG4.PhysicalGroupFlatBall
