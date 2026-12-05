module

public import ABG4.EdgeTrapping
public import ABG4.BlockMoments
public import ABG4.MixedChildLaws

@[expose] public section

namespace ABG4.PhysicalMixedLayout

open Filter Harmonic MeasureTheory Metric MixedPrefixGeometry OrganizedSites PhysicalStage RoundedGenerator Set SixFaces
open scoped ENNReal Topology

/-- All physically observed frontiers lie in the thinner pyramid when
pulled back by their own prefix charts. -/
theorem mixed_prefix_thin_frontier {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ)
    (a : (rules (roundedNodeHeight t) p).Address) :
    doublePyramidRoot ((prefixChart p a) ⁻¹' horizontalRoot (mixedGraft B p)) 0 1 (1/5) ⊆
      closedThinPyramid 0 1 (1/10) := by
  have hag := doublePyramidRoot_eq_of_agree (o := (0 : Ambient 3)) (ell := 1) (b := 1/5)
    (D := (prefixChart p a) ⁻¹' horizontalRoot (mixedGraft B p)) (U := suffixRoot B p a.val.length)
    (by simpa only [← horizontalPyramid_eq_unitDoublePyramid] using genuine_suffix_agreement B p a)
  rw [hag]
  intro z hz j
  have hzP := horizontalPyramid_eq_unitDoublePyramid.symm ▸ hz.2
  have hfoot := horizontalPyramid_subset_openFootprintWindow hzP
  have h := suffix_frontier_thin_projection B p a.val.length hz.1 hfoot j
  exact ⟨by simpa [pyramidWallGap] using (sub_nonneg.mpr (hfoot j).le),by
    simpa [pyramidHeight,pyramidWallGap] using h⟩

private def freeWallCoord (j : Fin 2) : Fin 3 := if j = 0 then 1 else 0

private theorem wall_edge_mem_seamLine (j : Fin 2) (upper : Bool) {y : Ambient 3}
    (hy : y ∈ pyramidWallEdge 0 1 j upper) :
    y ∈ seamLine (pyramidWallOrigin 0 1 j upper)
      (pyramidWallOrigin 0 1 j upper + PiLp.single 2 (freeWallCoord j) 1) := by
  let q := pyramidWallOrigin (0 : Ambient 3) 1 j upper
  have hc := (mem_pyramidWallEdge_iff 0 1 j upper y).mp hy
  have hq : q ∈ pyramidWallEdge 0 1 j upper := by
    change q-q ∈ pyramidWallDirection j
    simp
  have hqc := (mem_pyramidWallEdge_iff 0 1 j upper q).mp hq
  have hbase : y.ofLp j.castSucc = q.ofLp j.castSucc := hc.1.trans hqc.1.symm
  have htop : y.ofLp 2 = q.ofLp 2 := hc.2.trans hqc.2.symm
  apply mem_seamLine_iff.mpr
  rw [show q + PiLp.single 2 (freeWallCoord j) (1:ℝ) - q = PiLp.single 2 (freeWallCoord j) 1 by abel,
    Submodule.mem_span_singleton]
  refine ⟨(y-q).ofLp (freeWallCoord j),?_⟩
  apply WithLp.ofLp_injective 2
  funext k
  change ((y-q).ofLp (freeWallCoord j) • (PiLp.single 2 (freeWallCoord j) (1:ℝ) : Ambient 3)).ofLp k = (y-q).ofLp k
  fin_cases j <;> fin_cases k <;>
    simp_all [freeWallCoord,PiLp.smul_apply,PiLp.sub_apply]

private theorem wall_edge_nonempty (j : Fin 2) (upper : Bool) :
    (pyramidWallEdge (0 : Ambient 3) 1 j upper).Nonempty := by
  refine ⟨pyramidWallOrigin 0 1 j upper,?_⟩
  change _ - _ ∈ pyramidWallDirection j
  rw [sub_self]
  exact Submodule.zero_mem _

/-- A bad wall event in any genuine prefix chart costs a power of the
specified relative wall clearance under the corresponding planar flux. -/
theorem mixed_prefix_wall_power {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) :
    let R := rules (roundedNodeHeight t) p
    let L := layout (roundedNodeHeight t) p
    let D := horizontalRoot (mixedGraft B p)
    let hD := (mixedGraft_topology B p).2.2.2.1
    ∃ C β : ℝ, 0 ≤ C ∧ 0 < β ∧ ∀ a : R.Address, ∀ δ : ℝ, 0 < δ → δ < 1 →
      (normalizeOn (planarEntranceMeasure hD) (L.window a)).real
        ((prefixChart p a).symm ⁻¹' doublePyramidBadWall
          ((prefixChart p a) ⁻¹' D) 0 1 (1/5) δ) ≤ C * δ^β := by
  intro R L D hD
  let F := mixedFluxData B p
  let μ := planarEntranceMeasure hD
  have hSupport : μ (frontier D)ᶜ = 0 := outward_planarEntranceMeasure_frontier_compl hD
    subset_union_left (horizontalRoot_bounded_below (mixedGraft_topology B p).1)
  obtain ⟨K,hK,hdoub⟩ := mixed_flux_doubling B p
  obtain ⟨C,β,hC,hβ,hTube⟩ := normalized_finite_edge_tube_decay (I := Fin 2 × Bool)
    F.finite_ball hSupport (by norm_num : (0:ℝ) < 1/32) (by norm_num) hK
    (mixed_quarter_cork B p) hdoub
  refine ⟨C,β,hC,hβ,?_⟩
  intro a δ hδ hδ₁
  let e := prefixChart p a
  let P := wordPlacement (roundedNodeHeight t) a.val
  let V := e ⁻¹' D
  let w := octadicScale (level a.val)
  let W := L.window a
  let S := normalizeOn μ W
  let A := e.symm ⁻¹' doublePyramidBadWall V 0 1 (1/5) δ
  let q (i : Fin 2 × Bool) := pyramidWallOrigin (0 : Ambient 3) 1 i.1 i.2
  let r (i : Fin 2 × Bool) := q i + PiLp.single 2 (freeWallCoord i.1) (1:ℝ)
  let o i := e (q i)
  let v i := e (r i) - e (q i)
  let E := ⋃ i, entryTube {y | y - o i ∈ (ℝ ∙ v i : Submodule ℝ (Ambient 3))} (δ*(3*w))
  have hw : 0 < w := octadicScale_pos _
  have hW : W = e '' horizontalPyramid := originalWindow_eq_wordWindow _ p a
  have hFront : ∀ᵐ y ∂S, y ∈ frontier D :=
    Measure.ae_smul_measure (ae_restrict_of_ae (ae_iff.mpr hSupport)) _
  have hWin : ∀ᵐ y ∂S, y ∈ W :=
    Measure.ae_smul_measure (ae_restrict_mem (L.isOpen_window a).measurableSet) _
  have hd (u v : Ambient 3) : dist (e u) (e v) = w * dist u v := by
    have he : P.exponent = level a.val := by
      dsimp [P]
      rw [← sitePlacement_eq_wordPlacement (roundedNodeHeight t) p a]
      exact (L.site_metrics a).1
    have h := prefixChart_dist p a u v
    change dist (e u) (e v) = octadicScale P.exponent * dist u v at h
    rw [he] at h
    exact h
  have hAE : ∀ᵐ y ∂S, y ∈ A → y ∈ E := by
    filter_upwards [hFront,hWin] with y hy hyW hyA
    let z := e.symm y
    have he : e z = y := e.apply_symm_apply y
    have hzD : z ∈ frontier V := by
      rw [← e.preimage_frontier]
      change e z ∈ frontier D
      rwa [he]
    have hzW : z ∈ horizontalPyramid := by
      rw [hW] at hyW
      obtain ⟨u,hu,huy⟩ := hyW
      exact e.injective (huy.trans he.symm) ▸ hu
    have hzF : z ∈ doublePyramidRoot V 0 1 (1/5) := ⟨hzD,
      horizontalPyramid_eq_unitDoublePyramid ▸ hzW⟩
    have hthin := mixed_prefix_thin_frontier B p a hzF
    have hstrip : z ∈ pyramidWallStrip (0:Ambient 3) 1 δ := hyA.resolve_left (fun hn => hn hzF)
    obtain ⟨j,hj⟩ := hstrip
    obtain ⟨up,hup⟩ := thin_pyramid_wall_tube (by norm_num : (0:ℝ) ≤ 1/10) hthin j hj
    obtain ⟨u,hu,hdist⟩ := (infDist_lt_iff (wall_edge_nonempty j up)).mp hup
    let i : Fin 2 × Bool := (j,up)
    have hUline : e u ∈ seamLine (e (q i)) (e (r i)) := by
      obtain ⟨s,hs⟩ := wall_edge_mem_seamLine j up hu
      refine ⟨s,?_⟩
      change (AffineMap.lineMap (chartAffine P (q i)) (chartAffine P (r i)) : ℝ →ᵃ[ℝ] Ambient 3) s =
        chartAffine P u
      exact ((chartAffine P).apply_lineMap (q i) (r i) s).symm.trans (congrArg (chartAffine P) hs)
    have hU : e u ∈ {y | y - o i ∈ (ℝ ∙ v i : Submodule ℝ (Ambient 3))} :=
      mem_seamLine_iff.mp hUline
    apply mem_iUnion.mpr
    refine ⟨i,(infDist_le_dist_of_mem hU).trans_lt ?_⟩
    rw [← he,hd]
    have hh : dist z u < 3*δ := hdist.trans (by linarith)
    convert mul_lt_mul_of_pos_left hh hw using 1
    ring
  obtain ⟨x,hx,hinner'⟩ := mixed_address_frontier_core B p a
  have hinner : ball x (w/80) ⊆ W := by simpa [w, W, div_eq_mul_inv, mul_comm] using hinner'
  have hxW : x ∈ W := hinner (mem_ball_self (by positivity))
  have houter : W ⊆ ball x (3*w) := by
    intro y hy
    have hh := physical_dist_le_of_mem_siteWindow _ hy hxW
    rw [(L.site_metrics a).1] at hh
    exact mem_ball.mpr (hh.trans_lt (by change 2*w < 3*w; linarith))
  have hpos : 0 < μ W := (F.positive_ball x hx _ (by positivity : 0 < w/80)).trans_le (measure_mono hinner)
  have hfin : S E ≠ ∞ := by
    have hWfin := measure_ne_top_of_subset houter (F.finite_ball _ _)
    have : IsProbabilityMeasure S := normalizeOn_isProbabilityMeasure μ W hpos.ne' hWfin
    exact measure_ne_top _ _
  exact (ENNReal.toReal_mono hfin (measure_mono_ae hAE)).trans
    (hTube W x w hx hw hinner houter hpos o v δ hδ hδ₁)

local instance {count : ℕ → ℕ} {R : Rules count} : MeasurableSpace R.Address := ⊤
local instance {count : ℕ → ℕ} {R : Rules count} : MeasurableSingletonClass R.Address :=
  ⟨fun _ => trivial⟩

/-- The scaled balls trap the actual physical prefix cells at almost every
endpoint with only a square-root logarithmic loss. -/
theorem mixed_ae_physical_window_trapping {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) :
    let A := PhysicalAddressCode.ofGeometry (geometry B p)
    PhysicalWindowTrapping A (physicalRootProbability (mixedGraft B p))
      (fun n z => A.clock n z + √(n:ℝ) + Real.log 12)
      (fun n z => A.clock n z - Real.log 3) := by
  let R := rules (roundedNodeHeight t) p
  let L := layout (roundedNodeHeight t) p
  let A := PhysicalAddressCode.ofGeometry (geometry B p)
  let V := mixedGraft B p
  let D := horizontalRoot V
  let hD := (mixedGraft_topology B p).2.2.2.1
  let hV := (mixedGraft_topology B p).1
  let μ := physicalRootProbability V
  let _ : IsProbabilityMeasure μ :=
    physicalRootProbability_isProbabilityMeasure (horizontalRootMeasure_univ_pos hV hD).ne'
  let δ (n : ℕ) := Real.exp (-√(n:ℝ))
  let E (n : ℕ) (a : R.Address) := (prefixChart p a).symm ⁻¹'
    doublePyramidBadWall ((prefixChart p a) ⁻¹' D) 0 1 (1/5) (δ n)
  let cell (n : ℕ) (a : R.Address) := A.atDepth n ⁻¹' {a}
  let bad (n : ℕ) := if n = 0 then ∅ else ⋃ a : R.Address, E n a ∩ cell n a
  have hE (n : ℕ) (a : R.Address) : MeasurableSet (E n a) :=
    (measurableSet_doublePyramidBadWall _ _ _ _ _).preimage (prefixChart p a).symm.continuous.measurable
  have hCell (n : ℕ) (a : R.Address) : MeasurableSet (cell n a) :=
    (A.measurable n) (measurableSet_singleton a)
  have hCover := mixed_ae_coded_window B p
  obtain ⟨C,β,hC,hβ,hWall⟩ := mixed_prefix_wall_power B p
  have charge (n : ℕ) : μ (bad n) ≤ ENNReal.ofReal (C*Real.exp (-(β*√(n:ℝ)))) := by
    by_cases hn : n = 0
    · simp [bad,hn]
    have hδ : 0 < δ n := Real.exp_pos _
    have hδ₁ : δ n < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos
      (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)))
    have hpow : δ n ^ β = Real.exp (-(β*√(n:ℝ))) := by
      dsimp [δ]
      rw [← Real.exp_mul]
      congr 1
      ring
    have hbad : MeasurableSet (bad n) := by
      simp only [bad,ite_eq_right hn]
      exact MeasurableSet.iUnion fun a => (hE n a).inter (hCell n a)
    refine measure_le_of_prefix_tail (cell n) (hCell n) ?_
      (Eventually.of_forall fun z => mem_iUnion.mpr ⟨A.atDepth n z,rfl⟩) hbad ?_
    · intro a b hab
      exact disjoint_left.mpr fun z hz hz' => hab
        ((mem_singleton_iff.mp hz).symm.trans (mem_singleton_iff.mp hz'))
    · intro a
      by_cases ha : μ (cell n a) = 0
      · simp [Measure.restrict_eq_zero.mpr ha,ha]
      let S := normalizedPrefixMeasure μ (A.atDepth n) a
      have hS : S = normalizeOn (planarEntranceMeasure hD) (L.window a) := by
        change normalizedPrefixMeasure (physicalRootProbability V) (A.atDepth n) a = _
        rw [normalized_physicalPrefix_eq_planar (geometry B p) A hV hD hCover ha,
          physicalPrefixAperture_eq_window (geometry B p)]
      let _ : IsProbabilityMeasure S := normalizedPrefixMeasure_isProbabilityMeasure ha
      have hTail : S (E n a) ≤ ENNReal.ofReal (C*Real.exp (-(β*√(n:ℝ)))) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top S _)]
        apply ENNReal.ofReal_le_ofReal
        change S.real (E n a) ≤ _
        rw [hS,← hpow]
        exact hWall a _ hδ hδ₁
      have hEq : (μ.restrict (cell n a)) (bad n) = (μ.restrict (cell n a)) (E n a) := by
        rw [Measure.restrict_apply hbad,Measure.restrict_apply (hE n a)]
        congr 1
        ext z
        simp only [bad,ite_eq_right hn,mem_inter_iff,mem_iUnion]
        constructor
        · rintro ⟨⟨b,hzb,hzC⟩,hzA⟩
          have hab : b = a := (mem_singleton_iff.mp hzC).symm.trans (mem_singleton_iff.mp hzA)
          exact ⟨hab ▸ hzb,hzA⟩
        · rintro ⟨hz,hzC⟩
          exact ⟨⟨a,hz,hzC⟩,hzC⟩
      have hScale : (μ.restrict (cell n a)) (E n a) = μ (cell n a) * S (E n a) := by
        change _ = μ (cell n a) * ((μ (cell n a))⁻¹ • (μ.restrict (cell n a))) (E n a)
        rw [smul_apply, smul_eq_mul, ← mul_assoc,
          ENNReal.mul_inv_cancel ha (measure_ne_top _ _),one_mul]
      rw [hEq,hScale]
      exact mul_le_mul_right hTail _
  have hGood := ae_trap_of_edge_profile μ bad hC hβ charge
    (fun n z => z ∉ bad n) (fun _ _ h => h)
  change PhysicalWindowTrapping A μ _ _
  filter_upwards [hGood,hCover] with z hz hzWin
  have hWidth (n : ℕ) : Real.exp (-(A.clock n z)) = octadicScale (level (A.atDepth n z).val) := by
    unfold PhysicalAddressCode.clock
    rw [(L.site_metrics (A.atDepth n z)).1, Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0:ℝ) < 8)]
    rfl
  refine ⟨?_,?_,?_,?_⟩
  · filter_upwards [hz,eventually_gt_atTop (0:ℕ)] with n hn hnPos
    let a := A.atDepth n z
    let e := prefixChart p a
    let w := octadicScale (level a.val)
    have hbad' : e.symm z ∉ doublePyramidBadWall (e ⁻¹' D) 0 1 (1/5) (δ n) := by
      intro h
      apply hn
      simp only [bad,ite_eq_right hnPos.ne']
      exact mem_iUnion.mpr ⟨a,h,rfl⟩
    have hRet : e.symm z ∈ retainedWallPatch (e ⁻¹' D) 0 1 (1/10) (δ n) := by
      rw [← compl_badWall_eq_retainedWallPatch (by norm_num) (by norm_num) (Real.exp_pos _)
        (mixed_prefix_thin_frontier B p a)]
      exact hbad'
    have hScale : ∀ x y, dist (e x) (e y) = w * dist x y := by
      intro x y
      have he : (wordPlacement (roundedNodeHeight t) a.val).exponent = level a.val := by
        rw [← sitePlacement_eq_wordPlacement (roundedNodeHeight t) p a]
        exact (L.site_metrics a).1
      simpa only [he] using prefixChart_dist p a x y
    apply Eventually.of_forall
    intro y hy
    by_contra hnot
    have hnot' : y ∉ e '' rootDoublePyramid 0 1 (1/5) := by
      rw [← horizontalPyramid_eq_unitDoublePyramid]
      change y ∉ wordWindow (roundedNodeHeight t) a.val
      rwa [← originalWindow_eq_wordWindow _ p a]
    have hd := scaled_distance_le_of_outside_chart_rootDoublePyramid e (octadicScale_pos _).le
      hScale (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num : (1/10:ℝ) < 1/5) hRet.1.2 hRet.2 hnot'
    rw [e.apply_symm_apply] at hd
    have hh := mem_ball.mp hy
    have hr : Real.exp (-(A.clock n z + √(n:ℝ) + Real.log 12)) =
        w * (((1/5:ℝ)-1/10)/(1+1/5)*δ n) := by
      rw [neg_add,Real.exp_add,neg_add,Real.exp_add,hWidth,
        show Real.exp (-(Real.log 12)) = (12:ℝ)⁻¹ by
          rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 12)]]
      change w * δ n * _ = _
      ring
    rw [hr] at hh
    exact (not_lt_of_ge hd) hh
  · apply Eventually.of_forall
    intro n
    apply Eventually.of_forall
    intro y hy
    have hd := physical_dist_le_of_mem_siteWindow _ hy (hzWin n)
    rw [(L.site_metrics (A.atDepth n z)).1] at hd
    have hr : Real.exp (-(A.clock n z - Real.log 3)) = 3 * octadicScale (level (A.atDepth n z).val) := by
      rw [neg_sub,sub_eq_add_neg,Real.exp_add,hWidth,Real.exp_log (by norm_num : (0:ℝ) < 3)]
    exact mem_ball.mpr (hd.trans_lt (by rw [hr]; linarith [octadicScale_pos (level (A.atDepth n z).val)]))
  · have hc : Tendsto (fun n : ℕ => Real.log 12 / (n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hSum : Tendsto (fun n : ℕ => √(n:ℝ)/n + Real.log 12/n) atTop (𝓝 0) := by
      simpa only [add_zero,Pi.add_apply] using sqrt_clock_loss.add hc
    apply hSum.congr (fun n => ?_)
    ring
  · have hc : Tendsto (fun n : ℕ => -(Real.log 3) / (n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    apply hc.congr (fun n => ?_)
    ring

/-- The unnormalized physical output law has the same generation coverage
used by the six-face endpoint. -/
theorem mixed_root_generation_coverage {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) :
    ∀ n, ∀ᵐ x ∂horizontalRootMeasure (mixedGraft B p),
      ∃ a : (rules (roundedNodeHeight t) p).Address,
        a.val.length = n ∧ x ∈ (layout (roundedNodeHeight t) p).window a := by
  intro n
  have h := mixed_ae_addressCoverage B p
  rw [physicalRootProbability_ae] at h
  exact h.mono fun _ hx => hx n

/-- The ball trap also holds for the unnormalized physical root measure
used in the cylinder estimates. -/
theorem mixed_root_window_trapping {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) :
    let A := PhysicalAddressCode.ofGeometry (geometry B p)
    PhysicalWindowTrapping A (horizontalRootMeasure (mixedGraft B p))
      (fun n z => A.clock n z + √(n:ℝ) + Real.log 12)
      (fun n z => A.clock n z - Real.log 3) := by
  have h := mixed_ae_physical_window_trapping B p
  unfold PhysicalWindowTrapping at h ⊢
  simpa only [physicalRootProbability_ae] using h

end ABG4.PhysicalMixedLayout
