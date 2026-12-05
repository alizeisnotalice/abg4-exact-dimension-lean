module

public import ABG4.MixedLongRunTransfer

@[expose] public section

namespace ABG4.MixedShiftedOutward

open Filter Harmonic Metric MixedLongRunTransfer MixedPhaseGeometry
open MixedPrefixGeometry OrganizedSites PhysicalMixedLayout PhysicalStage RoundedGenerator Set SixFaces
open scoped Topology

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {t : Ambient 2 → ℝ}

private def wordSite (t : Ambient 2 → ℝ) (i : ℕ) (w : Word (Alphabet t)) : Site :=
  ⟨wordPlacement (roundedNodeHeight t) w, i+w.length⟩

private theorem site_child_oldFluid_subset_parent (B : GeneratorBounds t) (p : ℝ) (i : ℕ)
    (w : ShiftedAddress t p i) {b : Label (Alphabet t)}
    (hb : (suffixRules (roundedNodeHeight t) p i).allowed w.val b) :
    siteOldFluid (wordSite t i (w.val ++ [b])) ⊆ siteCap p (positiveProfile B) (wordSite t i w.val) := by
  let h := roundedNodeHeight t
  let R := rules h p
  let a := R.defaultAddress i
  have ha : a.val.length = i := R.defaultAddress_length i
  let v : R.Address :=
    ⟨a.val ++ w.val, (append_valid_iff_suffix h p a _).mpr (ha.symm ▸ w.property)⟩
  have hb' : R.allowed v.val b := by
    change (mark h b).high ↔ highLabel p (a.val ++ w.val).length
    rw [List.length_append, ha]
    exact hb
  have hprofile : v.val.length = i+w.val.length := by simp [v, ha]
  let H : LocalFacetGeometry (profileAt p (positiveProfile B) (i+w.val.length))
      ((mark h b).placement h) := hprofile ▸ (geometry B p).facets v b hb'
  have he := siteCap_inter_child_of_affineFacet p (positiveProfile B) (wordSite t i w.val)
    ((mark h b).placement h) (i+(w.val ++ [b]).length) H.cell H.nested H.projected H.center
    H.normalScale_pos H.normal
  have hplacement : (wordSite t i (w.val ++ [b])).placement =
      (wordSite t i w.val).placement.child ((mark h b).placement h) := wordPlacement_extend h w.val b
  have hold : siteOldFluid (wordSite t i (w.val ++ [b])) =
      siteOldFluid ⟨(wordSite t i w.val).placement.child ((mark h b).placement h),
        i+(w.val ++ [b]).length⟩ := by
    unfold siteOldFluid
    rw [hplacement]
  intro x hx
  rw [hold, ← he] at hx
  exact hx.1

private theorem word_width_child_le (i : ℕ) (w : Word (Alphabet t)) (b : Label (Alphabet t)) :
    8 * octadicScale (wordSite t i (w ++ [b])).placement.exponent ≤
      octadicScale (wordSite t i w).placement.exponent := by
  change 8 * octadicScale (wordPlacement (roundedNodeHeight t) (w ++ [b])).exponent ≤ _
  rw [wordPlacement_extend]
  change 8 * octadicScale ((wordPlacement _ w).exponent + ((mark _ b).placement _).exponent) ≤ _
  rw [octadicScale_add, (mark _ b).placement_level, mark_level]
  have hc : octadicScale (b.1+1) ≤ 1/8 := by
    rw [show (1/8:ℝ) = octadicScale 1 by norm_num [octadicScale]]
    unfold octadicScale
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))
  have hp := octadicScale_pos (wordSite t i w).placement.exponent
  change 8 * (octadicScale (wordSite t i w).placement.exponent * octadicScale (b.1+1)) ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left hc hp.le]

private theorem altered_word_ball (B : GeneratorBounds t) (p : ℝ) (i : ℕ)
    (u : ShiftedAddress t p i) {z : Ambient 3}
    (hZ : z ∈ addressCap B p i u.val \ siteOldFluid (wordSite t i u.val)) :
    ball z (octadicScale (wordSite t i u.val).placement.exponent/25) ⊆ horizontalPyramid := by
  let s := wordSite t i u.val
  obtain ⟨x, hx, rfl⟩ := hZ.1
  have hx' : x ∉ oldFluid := fun hx' => hZ.2 ⟨x, hx', rfl⟩
  intro v hv
  apply suffix_window_subset_pyramid B p i u
  let y := s.placement.chart.symm v
  have hY : s.placement.chart y = v := s.placement.chart.apply_symm_apply v
  refine ⟨y, altered_strip_wall B p (i+u.val.length) ⟨hx,hx'⟩ ?_, hY⟩
  have hD : dist (s.placement.chart y) (s.placement.chart x) <
      octadicScale s.placement.exponent/25 := by
    rw [hY]
    exact mem_ball.mp hv
  change dist (s.placement.place y) (s.placement.place x) < _ at hD
  rw [s.placement.dist_place, div_eq_mul_one_div] at hD
  exact mem_ball.mpr ((mul_lt_mul_iff_of_pos_left (octadicScale_pos _)).mp hD)

private theorem move_inward (B : GeneratorBounds t) (p : ℝ) (i : ℕ)
    (u : ShiftedAddress t p i) {x : Ambient 3} (hx : x ∈ addressCap B p i u.val) :
    ∃ y ∈ siteOldFluid (wordSite t i u.val),
      dist x y ≤ H₀ * octadicScale (wordSite t i u.val).placement.exponent := by
  let s := wordSite t i u.val
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨y, hy, hdy⟩ := inward_companion B p (i+u.val.length) hz
  refine ⟨s.placement.chart y, ⟨y, hy, rfl⟩, ?_⟩
  change dist (s.placement.place z) (s.placement.place y) ≤ _
  rw [s.placement.dist_place, mul_comm H₀]
  exact mul_le_mul_of_nonneg_left hdy (octadicScale_pos _).le

/-- An actual suffix cap point reaches the upper half-space through its
ancestral caps. The first altered cap controls the full displacement. -/
private theorem cap_inward_chain (B : GeneratorBounds t) (p : ℝ) (i : ℕ)
    (w : ShiftedAddress t p i) {x : Ambient 3} (hx : x ∈ addressCap B p i w.val) :
    x ∈ upperHalfSpace 2 ∨
      ∃ (u : ShiftedAddress t p i) (z y : Ambient 3),
        z ∈ addressCap B p i u.val \ siteOldFluid (wordSite t i u.val) ∧ y ∈ upperHalfSpace 2 ∧
        let s := octadicScale (wordSite t i u.val).placement.exponent
        let v := octadicScale (wordSite t i w.val).placement.exponent
        dist x z ≤ H₀/7*(s-v) ∧ dist x y ≤ H₀*s + H₀/7*(s-v) := by
  rcases w with ⟨w, hw⟩
  induction hw generalizing x with
  | root =>
    by_cases hu : x ∈ upperHalfSpace 2
    · exact Or.inl hu
    · let u := (suffixRules (roundedNodeHeight t) p i).root
      have hold : siteOldFluid (wordSite t i u.val) = oldFluid := by
        change OctadicPlacement.unit.chart '' oldFluid = _
        exact (image_congr (fun z _ => OctadicPlacement.unit_chart_apply z)).trans (image_id _)
      obtain ⟨y, hy, hdist⟩ := move_inward B p i u hx
      refine Or.inr ⟨u,x,y,⟨hx,?_⟩,?_ ,?_⟩
      · rw [hold]
        exact fun h => hu h.2
      · rw [hold] at hy
        exact hy.2
      · let s := octadicScale (wordSite t i u.val).placement.exponent
        change dist x x ≤ H₀ / 7 * (s-s) ∧ dist x y ≤ H₀*s + H₀/7*(s-s)
        simpa only [dist_self, sub_self, mul_zero, add_zero, le_refl, true_and] using hdist
  | @child w b hw hb ih =>
    let R := suffixRules (roundedNodeHeight t) p i
    let u : R.Address := ⟨w, hw⟩
    let v := R.extend u hb
    let s₀ := octadicScale (wordSite t i u.val).placement.exponent
    let s₁ := octadicScale (wordSite t i v.val).placement.exponent
    have hwidth : 8*s₁ ≤ s₀ := word_width_child_le i w b
    have hOld := site_child_oldFluid_subset_parent B p i u hb
    have hMove : ∃ q ∈ siteOldFluid (wordSite t i v.val),
        dist x q ≤ H₀*s₁ ∧ (q = x ∨ x ∉ siteOldFluid (wordSite t i v.val)) := by
      by_cases ho : x ∈ siteOldFluid (wordSite t i v.val)
      · exact ⟨x, ho, by rw [dist_self]; exact mul_nonneg H₀_pos.le (octadicScale_pos _).le, Or.inl rfl⟩
      · obtain ⟨y, hy, hd⟩ := move_inward B p i v hx
        exact ⟨y, hy, hd, Or.inr ho⟩
    obtain ⟨q, hq, hxq, hActive⟩ := hMove
    rcases ih (hOld hq) with hqU | ⟨a,z,y,hz,hy,hxz,hxy⟩
    · rcases hActive with hEq | hNo
      · exact Or.inl (hEq ▸ hqU)
      · refine Or.inr ⟨v,x,q,⟨hx,hNo⟩,hqU,?_⟩
        change dist x x ≤ H₀ / 7 * (s₁-s₁) ∧ dist x q ≤ H₀*s₁ + H₀/7*(s₁-s₁)
        simpa only [dist_self, sub_self, mul_zero, add_zero, le_refl, true_and] using hxq
    · let s := octadicScale (wordSite t i a.val).placement.exponent
      change dist q z ≤ H₀/7*(s-s₀) at hxz
      change dist q y ≤ H₀*s + H₀/7*(s-s₀) at hxy
      have hcost := mul_le_mul_of_nonneg_left hwidth (div_nonneg H₀_pos.le (by norm_num : (0:ℝ) ≤ 7))
      refine Or.inr ⟨a,z,y,hz,hy,?_⟩
      change dist x z ≤ H₀/7*(s-s₁) ∧ dist x y ≤ H₀*s + H₀/7*(s-s₁)
      constructor
      · nlinarith only [dist_triangle x q z, hxq, hxz, hcost]
      · nlinarith only [dist_triangle x q y, hxq, hxy, hcost]

/-- The nonnegative projected distance to one of the opposite vertical walls. -/
def wallGap (x : Ambient 3) (j : Fin 2) : ℝ := max 0 (1/2-|x.ofLp j.castSucc|)

private theorem coord_dist_le (x y : Ambient 3) (j : Fin 3) :
    |x.ofLp j-y.ofLp j| ≤ dist x y := by
  simpa only [Real.dist_eq] using PiLp.dist_apply_le x y j

private theorem wallGap_le_add_dist (x y : Ambient 3) (j : Fin 2) :
    wallGap x j ≤ wallGap y j + dist x y := by
  apply max_le (add_nonneg (le_max_left _ _) dist_nonneg)
  have h := abs_sub_abs_le_abs_sub (y.ofLp j.castSucc) (x.ofLp j.castSucc)
  have hd := coord_dist_le y x j.castSucc
  rw [dist_comm y x] at hd
  linarith only [h, hd, le_max_right 0 (1/2-|y.ofLp j.castSucc|)]

private def atCoord (x : Ambient 3) (j : Fin 3) (z : ℝ) : Ambient 3 :=
  x + (z-x.ofLp j) • PiLp.single 2 j 1

@[simp] private theorem atCoord_self (x : Ambient 3) (j : Fin 3) (z : ℝ) :
    (atCoord x j z).ofLp j = z := by simp [atCoord]

@[simp] private theorem atCoord_ne (x : Ambient 3) {j k : Fin 3} (h : k ≠ j) (z : ℝ) :
    (atCoord x j z).ofLp k = x.ofLp k := by simp [atCoord, h]

private theorem dist_atCoord (x : Ambient 3) (j : Fin 3) (z : ℝ) :
    dist (atCoord x j z) x = |z-x.ofLp j| := by
  rw [dist_eq_norm, atCoord, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one]

private theorem le_wallGap_of_ball {z : Ambient 3} {r : ℝ}
    (hB : ball z r ⊆ horizontalPyramid) (hr : 0 < r) (j : Fin 2) :
    r ≤ wallGap z j := by
  let k := j.castSucc
  have hf : z ∈ openFootprintWindow :=
    horizontalPyramid_subset_openFootprintWindow (hB (mem_ball_self hr))
  have hz : |z.ofLp k| < 1/2 := hf j
  by_contra! hn
  by_cases hs : 0 ≤ z.ofLp k
  · let u := atCoord z k (1/2)
    have hd : dist u z = 1/2-|z.ofLp k| := by
      rw [dist_atCoord, abs_of_nonneg hs, abs_of_pos (by linarith [le_abs_self (z.ofLp k)])]
    have hu := horizontalPyramid_subset_openFootprintWindow
      (hB (mem_ball.mpr (hd.trans_lt ((le_max_right _ _).trans_lt hn)))) j
    change |u.ofLp k| < 1/2 at hu
    have hU : u.ofLp k = 1/2 := atCoord_self _ _ _
    rw [hU] at hu
    norm_num at hu
  · let u := atCoord z k (-(1/2))
    have hd : dist u z = 1/2-|z.ofLp k| := by
      have hh := (abs_lt.mp hz).1
      rw [dist_atCoord, abs_of_nonpos (le_of_not_ge hs), abs_of_neg (by linarith only [hh])]
      ring
    have hu := horizontalPyramid_subset_openFootprintWindow
      (hB (mem_ball.mpr (hd.trans_lt ((le_max_right _ _).trans_lt hn)))) j
    change |u.ofLp k| < 1/2 at hu
    have hU : u.ofLp k = -(1/2) := atCoord_self _ _ _
    rw [hU] at hu
    norm_num at hu

private theorem H₀_le_small : H₀ ≤ 1/1000 := by norm_num [H₀_exact]

/-- A point of the actual isolated suffix cannot lie deep below the plane
near any of the four projected walls. This is a width-chain estimate. -/
theorem shifted_wall_depth (B : GeneratorBounds t) (p : ℝ) (i : ℕ)
    {x : Ambient 3} (hx : x ∈ suffixRoot B p i) (j : Fin 2) :
    -30*H₀*wallGap x j ≤ x.ofLp 2 := by
  have hGap : 0 ≤ wallGap x j := le_max_left _ _
  have hProd : 0 ≤ 30*H₀*wallGap x j :=
    mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 30) H₀_pos.le) hGap
  rcases hx with hu | hg
  · have hp : 0 < x.ofLp 2 := hu
    linarith only [hp,hProd]
  obtain ⟨w, hw⟩ := mem_iUnion.mp hg
  rcases cap_inward_chain B p i w hw with hu | ⟨u,z,y,hZ,hy,hxz,hxy⟩
  · have hp : 0 < x.ofLp 2 := hu
    linarith only [hp,hProd]
  let s := octadicScale (wordSite t i u.val).placement.exponent
  let v := octadicScale (wordSite t i w.val).placement.exponent
  have hs : 0 < s := octadicScale_pos _
  have hv : 0 < v := octadicScale_pos _
  change dist x z ≤ H₀/7*(s-v) at hxz
  change dist x y ≤ H₀*s + H₀/7*(s-v) at hxy
  have hzGap : s/25 ≤ wallGap z j :=
    le_wallGap_of_ball (altered_word_ball B p i u hZ) (div_pos hs (by norm_num)) j
  have hgDist := wallGap_le_add_dist z x j
  rw [dist_comm z x] at hgDist
  have hsFactor : s ≤ 26*wallGap x j := by
    have hLoss := mul_le_mul_of_nonneg_right H₀_le_small hs.le
    have hPos := mul_nonneg H₀_pos.le hv.le
    nlinarith only [hzGap, hgDist, hxz, hLoss, hPos, hs]
  have hDepth := (neg_le_abs (x.ofLp 2-y.ofLp 2)).trans (coord_dist_le x y 2)
  have hY : 0 < y.ofLp 2 := hy
  have hSG := mul_le_mul_of_nonneg_left hsFactor H₀_pos.le
  have hPos := mul_nonneg H₀_pos.le hv.le
  nlinarith only [hDepth, hY, hxy, hSG, hPos, hProd]

theorem shifted_wall_depth_closure (B : GeneratorBounds t) (p : ℝ) (i : ℕ)
    {x : Ambient 3} (hx : x ∈ closure (suffixRoot B p i)) (j : Fin 2) :
    -30*H₀*wallGap x j ≤ x.ofLp 2 := by
  have hgap : Continuous (fun z : Ambient 3 => wallGap z j) :=
    continuous_const.max (continuous_const.sub (PiLp.continuous_apply 2 _ j.castSucc).abs)
  have hc : IsClosed {z : Ambient 3 | -30*H₀*wallGap z j ≤ z.ofLp 2} :=
    isClosed_le (continuous_const.mul hgap) (PiLp.continuous_apply 2 _ 2)
  exact (hc.closure_subset_iff.mpr fun _ hz => shifted_wall_depth B p i hz j) hx

set_option maxHeartbeats 2000000 in
/-- Connectedness of the shifted root follows from genuine old-fluid
overlap between each cap and its parent. -/
theorem shiftedRoot_connected (B : GeneratorBounds t) (p : ℝ) (i : ℕ) :
    IsConnected (suffixRoot B p i) := by
  let U := suffixRoot B p i
  let C := connectedComponentIn U facetShift
  have hUp : facetShift ∈ upperHalfSpace 2 := by
    change (0:ℝ) < if (2:Fin 3) = 2 then 1/2 else 0
    norm_num
  have hUC : upperHalfSpace 2 ⊆ C :=
    (convex_halfSpace_gt (PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) (𝕜 := ℝ) 2).isLinear 0).isPreconnected
      |>.subset_connectedComponentIn hUp subset_union_left
  have hcap (w : ShiftedAddress t p i) : addressCap B p i w.val ⊆ C := by
    have hCapS (v : ShiftedAddress t p i) : addressCap B p i v.val ⊆ U := fun x hx =>
      Or.inr (mem_iUnion.mpr ⟨v, hx⟩)
    have hCapC (v : ShiftedAddress t p i) {x : Ambient 3} (hx : x ∈ C)
        (hv : x ∈ addressCap B p i v.val) : addressCap B p i v.val ⊆ C := by
      have h := (siteCap_preconnected p (positiveProfile B) (wordSite t i v.val))
        |>.subset_connectedComponentIn (show x ∈ siteCap p (positiveProfile B) (wordSite t i v.val) from hv)
          (show siteCap p (positiveProfile B) (wordSite t i v.val) ⊆ U from hCapS v)
      rwa [← connectedComponentIn_eq hx] at h
    rcases w with ⟨w, hw⟩
    induction hw with
    | root =>
      let v := (suffixRules (roundedNodeHeight t) p i).root
      obtain ⟨x, hx⟩ := oldFluid_nonempty
      have hxOld : x ∈ siteOldFluid (wordSite t i v.val) :=
        ⟨x, hx, OctadicPlacement.unit_chart_apply x⟩
      change addressCap B p i v.val ⊆ C
      have hxc : x ∈ addressCap B p i v.val :=
        siteOldFluid_subset_cap p (positiveProfile B) (wordSite t i v.val) hxOld
      exact hCapC v (hUC hx.2) hxc
    | @child w b hw hb ih =>
      let R := suffixRules (roundedNodeHeight t) p i
      let u : R.Address := ⟨w, hw⟩
      let v := R.extend u hb
      obtain ⟨x, hx⟩ := siteOldFluid_nonempty (wordSite t i v.val)
      change addressCap B p i v.val ⊆ C
      have hpC : x ∈ addressCap B p i u.val := site_child_oldFluid_subset_parent B p i u hb hx
      have hxc : x ∈ addressCap B p i v.val :=
        siteOldFluid_subset_cap p (positiveProfile B) (wordSite t i v.val) hx
      exact hCapC v (ih hpC) hxc
  have hEq : C = U := by
    apply (connectedComponentIn_subset U facetShift).antisymm
    rintro x (hx | hx)
    · exact hUC hx
    · obtain ⟨w, hw⟩ := mem_iUnion.mp hx
      exact hcap w hw
  change IsConnected U
  rw [← hEq]
  exact isConnected_connectedComponentIn_iff.mpr (Or.inl hUp)

private theorem preimage_ball_sim (e : Ambient 3 ≃ₜ Ambient 3) {m : ℝ} (hm : 0 < m)
    (hd : ∀ x y, dist (e x) (e y) = m*dist x y) (x : Ambient 3) (r : ℝ) :
    e ⁻¹' ball (e x) (m*r) = ball x r := by
  ext y
  change dist (e y) (e x) < m*r ↔ dist y x < r
  rw [hd]
  exact mul_lt_mul_iff_of_pos_left hm

private theorem uniformPhaseCurves_preimage (e : Ambient 3 ≃ₜ Ambient 3) {m K : ℝ}
    (hm : 0 < m) (hd : ∀ x y, dist (e x) (e y) = m*dist x y) {V : Set (Ambient 3)}
    (hV : ABG5.UniformPhaseCurves V K) : ABG5.UniformPhaseCurves (e ⁻¹' V) K := by
  intro x hx y hy
  obtain ⟨γ, h₀, h₁, hSpeed, hClear⟩ := hV (e x) hx (e y) hy
  refine ⟨fun t => e.symm (γ t), by simp only [h₀, e.symm_apply_apply], by simp only [h₁, e.symm_apply_apply], ?_, ?_⟩
  · intro s hs t ht
    apply (mul_le_mul_iff_of_pos_left hm).mp
    rw [← hd, e.apply_symm_apply, e.apply_symm_apply]
    refine (hSpeed s hs t ht).trans_eq ?_
    rw [hd]
    ring
  · intro t ht z hz
    have he : e z ∈ ball (γ t) (min t (1-t) * dist (e x) (e y) / K) := by
      have hz' := mem_ball.mp hz
      apply mem_ball.mpr
      rw [← e.apply_symm_apply (γ t), hd, hd]
      exact (mul_lt_mul_of_pos_left hz' hm).trans_eq (by ring)
    exact hClear t ht he

private theorem uniformPhaseModel_preimage (e : Ambient 3 ≃ₜ Ambient 3) {m K : ℝ}
    (hm : 0 < m) (hd : ∀ x y, dist (e x) (e y) = m*dist x y) {V : Set (Ambient 3)}
    (hV : ABG5.UniformPhaseModel V K) : ABG5.UniformPhaseModel (e ⁻¹' V) K := by
  refine ⟨hV.isOpen.preimage e.continuous, uniformPhaseCurves_preimage e hm hd hV.fluid, ?_, ?_⟩
  · rw [← e.preimage_closure, ← preimage_compl]
    exact uniformPhaseCurves_preimage e hm hd hV.exterior
  · intro x hx r hr
    have he : e x ∈ frontier V := by
      rw [← e.preimage_frontier] at hx
      exact hx
    obtain ⟨v,w,hv,hw⟩ := hV.corkscrews (e x) he (m*r) (mul_pos hm hr)
    refine ⟨e.symm v,e.symm w,?_,?_⟩
    · have hv' := preimage_mono (f := e) hv
      have hrw : e ⁻¹' ball v (1/K*(m*r)) = ball (e.symm v) (1/K*r) := by
        rw [show 1/K*(m*r) = m*(1/K*r) by ring,
          ← e.apply_symm_apply v, preimage_ball_sim e hm hd, e.symm_apply_apply]
      rw [hrw, preimage_inter, preimage_ball_sim e hm hd] at hv'
      exact hv'
    · have hw' := preimage_mono (f := e) hw
      have hrw : e ⁻¹' ball w (1/K*(m*r)) = ball (e.symm w) (1/K*r) := by
        rw [show 1/K*(m*r) = m*(1/K*r) by ring,
          ← e.apply_symm_apply w, preimage_ball_sim e hm hd, e.symm_apply_apply]
      rw [hrw, preimage_inter, preimage_ball_sim e hm hd, preimage_compl, e.preimage_closure] at hw'
      exact hw'

private theorem flat_phase_model : ABG5.UniformPhaseModel (upperHalfSpace 2) 8 := by
  let C : LocalGraphChart (upperHalfSpace 2) (0 : Ambient 3) 1 :=
    ⟨OctadicPlacement.unit, fun _ => 0, fun x y => by norm_num [Certificate.slope], by
      intro x hx
      have he : OctadicPlacement.unit.chart.symm x = x := by
        apply OctadicPlacement.unit.chart.injective
        rw [Homeomorph.apply_symm_apply, OctadicPlacement.unit_chart_apply]
      rw [he]
      rfl⟩
  have hE : signedModel C 1 = upperHalfSpace 2 := by
    ext x
    have he : OctadicPlacement.unit.chart.symm x = x := by
      apply OctadicPlacement.unit.chart.injective
      rw [Homeomorph.apply_symm_apply, OctadicPlacement.unit_chart_apply]
    change 0 < 1*(octadicScale 0*((OctadicPlacement.unit.chart.symm x).ofLp 2 - 0)) ↔ 0 < x.ofLp 2
    rw [he]
    norm_num [octadicScale]
  rw [← hE]
  exact C.uniformEpigraph

private theorem mem_closure_upper_of_height {z : Ambient 3} (hz : 0 ≤ z.ofLp 2) :
    z ∈ closure (upperHalfSpace 2) := by
  let f (s : ℝ) := atCoord z 2 s
  have hc : Continuous f := continuous_const.add
    ((continuous_id.sub continuous_const).smul continuous_const)
  have he : f (z.ofLp 2) = z := by simp [f, atCoord]
  have hi : f '' Ioi (0:ℝ) ⊆ upperHalfSpace 2 := by
    rintro _ ⟨s, hs, rfl⟩
    change 0 < (atCoord z 2 s).ofLp 2
    simpa only [atCoord_self] using (mem_Ioi.mp hs)
  apply closure_mono hi
  apply image_closure_subset_closure_image hc
  refine ⟨z.ofLp 2, ?_, he⟩
  simpa only [closure_Ioi, mem_Ici] using hz

private theorem flat_comparison_at_shifted_wall (B : GeneratorBounds t) (p : ℝ) (i : ℕ)
    {x : Ambient 3} {r : ℝ} (hr : 0 < r) (j : Fin 2)
    (hj : wallGap x j ≤ 7*(4096+1)*r) :
    ABG5.BilateralPhaseComparison (suffixRoot B p i) (upperHalfSpace 2)
      (ball x (4096*r)) ((64*smallError)*r) := by
  let d := (64*smallError)*r
  have hd : 0 < d := mul_pos (by norm_num [smallError]) hr
  have hGain : 30*H₀*(7*(4096+1)+4096) < 64*smallError := by
    norm_num [H₀_exact, smallError]
  have hDepth (y : Ambient 3) (hy : y ∈ ball x (4096*r))
      (hc : y ∈ closure (suffixRoot B p i)) : -d < y.ofLp 2 := by
    have hgap := wallGap_le_add_dist y x j
    have hy' := mem_ball.mp hy
    have hUpper : wallGap y j ≤ (7*(4096+1)+4096)*r := by linarith only [hgap, hy', hj]
    have hCompare := mul_le_mul_of_nonneg_left hUpper (mul_nonneg (by norm_num : (0:ℝ) ≤ 30) H₀_pos.le)
    have hl := shifted_wall_depth_closure B p i hc j
    have hBudget := mul_lt_mul_of_pos_right hGain hr
    change -(64*smallError*r) < _
    nlinarith only [hCompare, hl, hBudget]
  refine ⟨?_,?_,?_,?_⟩
  · intro y hy hcl
    by_cases hp : 0 ≤ y.ofLp 2
    · exact ⟨y, mem_closure_upper_of_height hp, by simpa only [dist_self] using hd.le⟩
    · let z := atCoord y 2 0
      refine ⟨z, mem_closure_upper_of_height (by simp [z]), ?_⟩
      rw [dist_comm]
      change dist (atCoord y 2 0) y ≤ d
      rw [dist_atCoord, zero_sub, abs_neg, abs_of_neg (lt_of_not_ge hp)]
      linarith only [hDepth y hy hcl]
  · intro y _ hy
    exact ⟨y, closure_mono subset_union_left hy, by simpa only [dist_self] using hd.le⟩
  · intro y _ hy
    exact ⟨y, fun h => hy (Or.inl h), by simpa only [dist_self] using hd.le⟩
  · intro y hy hSolid
    let z := atCoord y 2 (y.ofLp 2-d)
    have hy0 : y.ofLp 2 ≤ 0 := le_of_not_gt hSolid
    have hzGap : wallGap z j = wallGap y j := by
      unfold wallGap z
      have hjNe : j.castSucc ≠ (2 : Fin 3) := Fin.castSucc_ne_last j
      rw [atCoord_ne y hjNe]
    have hGap : wallGap y j ≤ (7*(4096+1)+4096)*r := by
      linarith only [wallGap_le_add_dist y x j, mem_ball.mp hy, hj]
    have hWall := mul_le_mul_of_nonneg_left hGap (mul_nonneg (by norm_num : (0:ℝ) ≤ 30) H₀_pos.le)
    have hBudget := mul_lt_mul_of_pos_right hGain hr
    refine ⟨z, ?_, ?_⟩
    · intro hz
      have h := shifted_wall_depth B p i hz j
      rw [hzGap, show z.ofLp 2 = y.ofLp 2-d from atCoord_self _ _ _] at h
      dsimp only [d] at h
      nlinarith only [h, hy0, hWall, hBudget]
    · rw [dist_comm]
      change dist (atCoord y 2 (y.ofLp 2-d)) y ≤ d
      rw [dist_atCoord, sub_sub_cancel_left, abs_neg, abs_of_pos hd]

private theorem enlarged_ball_inside_shifted_pyramid (B : GeneratorBounds t) (p : ℝ) (i : ℕ)
    {x : Ambient 3} {r : ℝ} (hr : 0 < r) (hx : x ∈ frontier (suffixRoot B p i))
    (hfar : ∀ j : Fin 2, 7*(4096+1)*r < wallGap x j) :
    ball x ((4096+1)*r) ⊆ horizontalPyramid := by
  have hxUp : x.ofLp 2 ≤ 0 := le_of_not_gt fun h =>
    hx.2 ((suffixRoot_open B p i).interior_eq.symm ▸ Or.inl h)
  have hcoef : (6/5:ℝ) < (1/5-30*H₀)*7 := by norm_num [H₀_exact]
  have hcoefPos : 0 < (1/5:ℝ)-30*H₀ := by linarith only [hcoef]
  intro y hy j
  have hgPos : 0 < wallGap x j := (by positivity : 0 < 7*(4096+1)*r).trans (hfar j)
  have hg : wallGap x j = 1/2-|x.ofLp j.castSucc| := by
    have h : ¬ (1/2-|x.ofLp j.castSucc|) ≤ 0 := by
      intro h
      have ht : wallGap x j = 0 := max_eq_left h
      exact hgPos.ne' ht
    exact max_eq_right (le_of_lt (lt_of_not_ge h))
  have hAbs : |x.ofLp 2| ≤ 30*H₀*wallGap x j := by
    rw [abs_of_nonpos hxUp]
    linarith only [shifted_wall_depth_closure B p i (frontier_subset_closure hx) j]
  have hCoord (k : Fin 3) : |y.ofLp k| ≤ |x.ofLp k| + dist y x := by
    linarith only [abs_sub_abs_le_abs_sub (y.ofLp k) (x.ofLp k), coord_dist_le y x k]
  have hMargin : (6/5:ℝ)*((4096+1)*r) < ((1/5:ℝ)-30*H₀)*wallGap x j := by
    have hh := mul_lt_mul_of_pos_right hcoef (show 0 < (4096+1)*r by positivity)
    have hg' := mul_lt_mul_of_pos_left (hfar j) hcoefPos
    nlinarith only [hh, hg']
  have hy' := mem_ball.mp hy
  change |y.ofLp 2| < (1/5:ℝ)*(1/2-|y.ofLp j.castSucc|)
  have hBasic : (6/5:ℝ)*dist y x + 30*H₀*wallGap x j < (1/5:ℝ)*wallGap x j := by
    nlinarith only [hMargin, hy']
  rw [hg] at hBasic
  rw [hg] at hAbs
  linarith only [hCoord 2, hCoord j.castSucc, hAbs, hBasic]

private theorem phaseNearOn_preimage (e : Ambient 3 ≃ₜ Ambient 3) {m R d : ℝ} {x : Ambient 3}
    (hm : 0 < m) (hd : ∀ x y, dist (e x) (e y) = m*dist x y) {D V : Set (Ambient 3)}
    (hP : ABG5.phaseNearOn D V (ball (e x) (m*R)) (m*d)) :
    ABG5.phaseNearOn (e ⁻¹' D) (e ⁻¹' V) (ball x R) d := by
  intro y hy hyD
  have hy' : e y ∈ ball (e x) (m*R) := by
    have h := congrArg (y ∈ ·) (preimage_ball_sim e hm hd x R)
    exact h.mpr hy
  obtain ⟨z, hz, hdist⟩ := hP (e y) hy' hyD
  refine ⟨e.symm z, by simpa only [mem_preimage, e.apply_symm_apply] using hz, ?_⟩
  have h := hd y (e.symm z)
  rw [e.apply_symm_apply] at h
  rw [h] at hdist
  exact (mul_le_mul_iff_of_pos_left hm).mp hdist

private theorem bilateralPhase_preimage (e : Ambient 3 ≃ₜ Ambient 3) {m R d : ℝ} {x : Ambient 3}
    (hm : 0 < m) (hd : ∀ x y, dist (e x) (e y) = m*dist x y) {D V : Set (Ambient 3)}
    (hP : ABG5.BilateralPhaseComparison D V (ball (e x) (m*R)) (m*d)) :
    ABG5.BilateralPhaseComparison (e ⁻¹' D) (e ⁻¹' V) (ball x R) d := by
  have hdc := e.preimage_closure D
  have hvc := e.preimage_closure V
  exact ⟨hdc ▸ hvc ▸ phaseNearOn_preimage e hm hd hP.fluid,
    hdc ▸ hvc ▸ phaseNearOn_preimage e hm hd hP.fluid_rev,
    phaseNearOn_preimage e hm hd hP.solid, phaseNearOn_preimage e hm hd hP.solid_rev⟩

private theorem local_closure_iff {D V O : Set (Ambient 3)}
    (hO : IsOpen O) (hEq : D ∩ O = V ∩ O) {x : Ambient 3} (hx : x ∈ O) :
    x ∈ closure D ↔ x ∈ closure V := by
  have hForward {A B : Set (Ambient 3)} (hAB : A∩O = B∩O) :
      x ∈ closure A → x ∈ closure B := by
    rw [_root_.mem_closure_iff, _root_.mem_closure_iff]
    intro h W hW hWx
    obtain ⟨y,⟨hyW,hyO⟩,hyA⟩ := h (W ∩ O) (hW.inter hO) ⟨hWx,hx⟩
    exact ⟨y,hyW,((hAB ▸ ⟨hyA,hyO⟩) : y ∈ B∩O).1⟩
  exact ⟨hForward hEq, hForward hEq.symm⟩

private theorem shifted_model_inside_pyramid (B : GeneratorBounds t) (p : ℝ) (i : ℕ)
    {x : Ambient 3} {r : ℝ} (hr : 0 < r) (hx : x ∈ frontier (suffixRoot B p i))
    (hInside : ball x ((4096+1)*r) ⊆ horizontalPyramid) :
    ∃ V : Set (Ambient 3), ABG5.UniformPhaseModel V 8 ∧
      ABG5.BilateralPhaseComparison (suffixRoot B p i) V (ball x (4096*r)) ((64*smallError)*r) := by
  let a := (rules (roundedNodeHeight t) p).defaultAddress i
  have ha := (rules (roundedNodeHeight t) p).defaultAddress_length i
  let e := prefixChart p a
  let m := prefixScale p a
  let D := horizontalRoot (mixedGraft B p)
  let U := suffixRoot B p i
  let O := ball x ((4096+1)*r)
  let d := (64*smallError)*r
  have hm : 0 < m := prefixScale_pos p a
  have h₀ : e x ∈ frontier D := (genuine_return_window B p a (ha.symm ▸ hx)
    (by positivity) hInside).1
  obtain ⟨V,hV,hPhase⟩ := (actual_mixed_outwardPhaseModels B p).localModels
    (e x) h₀ (m*r) (mul_pos hm hr)
  have hScale : ABG5.BilateralPhaseComparison D V (ball (e x) (m*(4096*r))) (m*d) := by
    rw [show m*(4096*r) = 4096*(m*r) by ring,
      show m*d = 64*smallError*(m*r) by dsimp [d]; ring]
    exact hPhase
  have hpull := bilateralPhase_preimage e hm (prefixChart_dist p a) hScale
  have hShared : (e ⁻¹' D) ∩ O = U ∩ O := by
    have hA : (e ⁻¹' D) ∩ horizontalPyramid = U ∩ horizontalPyramid := by
      have hh := genuine_suffix_agreement B p a
      rw [ha] at hh
      exact hh
    have hO : O ⊆ horizontalPyramid := hInside
    calc
      (e ⁻¹' D) ∩ O = ((e ⁻¹' D) ∩ horizontalPyramid) ∩ O := by
        rw [inter_assoc, inter_eq_right.mpr hO]
      _ = (U ∩ horizontalPyramid) ∩ O := by rw [hA]
      _ = U ∩ O := by rw [inter_assoc, inter_eq_right.mpr hO]
  have hEq (z : Ambient 3) (hz : z ∈ O) : z ∈ e ⁻¹' D ↔ z ∈ U :=
    ⟨fun h => ((hShared ▸ ⟨h,hz⟩) : z ∈ U ∩ O).1,
      fun h => ((hShared.symm ▸ ⟨h,hz⟩) : z ∈ (e ⁻¹' D) ∩ O).1⟩
  have hCl (z : Ambient 3) (hz : z ∈ O) : z ∈ closure (e ⁻¹' D) ↔ z ∈ closure U :=
    local_closure_iff isOpen_ball hShared hz
  have hB : ball x (4096*r) ⊆ O := by
    apply ball_subset_ball
    linarith only [hr]
  have hSmall : d < r := by
    have hc : 64*smallError < 1 := by norm_num [smallError]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hc hr
  have hNear {z y : Ambient 3} (hz : z ∈ ball x (4096*r)) (hy : dist z y ≤ d) : y ∈ O := by
    change dist y x < (4096+1)*r
    have ht := dist_triangle y z x
    rw [dist_comm y z] at ht
    linarith only [ht, hy, hSmall, mem_ball.mp hz]
  refine ⟨e ⁻¹' V, uniformPhaseModel_preimage e hm (prefixChart_dist p a) hV, ?_⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz hu
    exact hpull.fluid z hz ((hCl z (hB hz)).mpr hu)
  · intro z hz hv
    obtain ⟨y, hy, hdist⟩ := hpull.fluid_rev z hz hv
    exact ⟨y, (hCl y (hNear hz hdist)).mp hy, hdist⟩
  · intro z hz hu
    exact hpull.solid z hz (fun h => hu ((hEq z (hB hz)).mp h))
  · intro z hz hv
    obtain ⟨y, hy, hdist⟩ := hpull.solid_rev z hz hv
    exact ⟨y, fun h => hy ((hEq y (hNear hz hdist)).mpr h), hdist⟩

/-- The literal isolated shifted root has the same uniform outward geometry
as the enclosing root, including the four walls of its own aperture. -/
theorem shiftedRoot_outwardPhaseModels (B : GeneratorBounds t) (p : ℝ) (i : ℕ) :
    ABG5.OutwardPhaseModels 2 8 4096 (64*smallError) (suffixRoot B p i) := by
  refine ⟨shiftedRoot_connected B p i, subset_union_left, ?_, ?_⟩
  · exact ⟨-(1/10:ℝ), horizontalRoot_bounded_below (suffixGraft_subset_pyramid B p i)⟩
  · intro x hx r hr
    by_cases hfar : ∀ j : Fin 2, 7*(4096+1)*r < wallGap x j
    · exact shifted_model_inside_pyramid B p i hr hx
        (enlarged_ball_inside_shifted_pyramid B p i hr hx hfar)
    · push Not at hfar
      obtain ⟨j, hj⟩ := hfar
      exact ⟨upperHalfSpace 2, flat_phase_model, flat_comparison_at_shifted_wall B p i hr j hj⟩

end
end ABG4.MixedShiftedOutward
