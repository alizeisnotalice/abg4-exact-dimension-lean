module

public import ABG4.MixedPhaseGeometryIntegration
public import ABG5.LocalReturnGeometry

@[expose] public section

namespace ABG4.MixedPhaseGeometry
open Set Metric Harmonic ABG4.PhysicalMixedLayout ABG4.PhysicalStage ABG4.SixFaces
open scoped Topology Matrix

theorem BilateralGraphModel.toABG5 {D : Set (Ambient 3)} {z : Ambient 3} {r : ℝ}
    (M : BilateralGraphModel D z r) :
    ABG5.BilateralPhaseComparison D M.coarse (Metric.ball z (90*r)) M.error :=
  ⟨fun x _ => M.phases.fluid x, fun x _ => M.phases.fluid_rev x,
    fun x _ => M.phases.solid x, fun x _ => M.phases.solid_rev x⟩

theorem limiting_twoSidedPhaseBalls {t : Ambient 2 → ℝ} (B : GeneratorBounds t)
    (p : ℝ) (hLip : ProfileSlope B p) :
    ABG5.TwoSidedPhaseBalls (horizontalRoot (mixedGraft B p)) (1/8) := by
  intro z hz r hr
  obtain ⟨M⟩ := limiting_bilateral_graph B p hLip hz hr
  simpa only [div_eq_mul_inv,mul_comm r,one_mul] using M.corkscrews (mixedGraft_topology B p).2.2.2.1 hz hr

private def ez : Ambient 3 := WithLp.toLp 2 ![0,0,1]

@[simp] private theorem ez_height : ez.ofLp 2 = 1 := rfl

@[simp] private theorem ez_horizontal : dropLast ez = 0 := by
  apply WithLp.ofLp_injective
  funext j
  fin_cases j <;> rfl

@[simp] private theorem norm_ez : ‖ez‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_three]
  change ‖(0:ℝ)‖^2+‖(0:ℝ)‖^2+‖(1:ℝ)‖^2 = _
  norm_num

private theorem dropLast_add_smul_axis (x : Ambient 3) (a : ℝ) :
    dropLast (x+a • ez) = dropLast x := by
  apply WithLp.ofLp_injective
  funext j
  change (x+a • ez).ofLp j.castSucc = x.ofLp j.castSucc
  have he : ez.ofLp j.castSucc = 0 := by fin_cases j <;> rfl
  simp only [WithLp.ofLp_add,WithLp.ofLp_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,he,mul_zero,add_zero]

private theorem horizontal_dist_le (x y : Ambient 3) : dist (dropLast x) (dropLast y) ≤ dist x y := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [PiLp.dist_sq_eq_of_L2,PiLp.dist_sq_eq_of_L2 x y,Fin.sum_univ_two,Fin.sum_univ_three]
  change dist (x.ofLp 0) (y.ofLp 0)^2+dist (x.ofLp 1) (y.ofLp 1)^2 ≤
    _+dist (x.ofLp 2) (y.ofLp 2)^2
  exact le_add_of_nonneg_right (sq_nonneg _)

private def gap (f : Ambient 2 → ℝ) (x : Ambient 3) : ℝ := x.ofLp 2-f (dropLast x)

private theorem gap_add_axis (f : Ambient 2 → ℝ) (x : Ambient 3) (a : ℝ) :
    gap f (x+a • ez) = gap f x+a := by
  rw [gap,gap,dropLast_add_smul_axis]
  simp only [WithLp.ofLp_add,WithLp.ofLp_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ez_height,mul_one]
  ring

private theorem gap_difference (f : Ambient 2 → ℝ)
    (hL : ∀ x y, |f x-f y| ≤ dist x y) (x y : Ambient 3) :
    |gap f x-gap f y| ≤ 2*dist x y := by
  have hcoord : |x.ofLp 2-y.ofLp 2| ≤ dist x y := by
    simpa only [dist_eq_norm,WithLp.ofLp_sub,Pi.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (x-y) 2
  have hf := (hL (dropLast x) (dropLast y)).trans (horizontal_dist_le x y)
  rw [gap,gap,show (x.ofLp 2-f (dropLast x))-(y.ofLp 2-f (dropLast y)) =
    (x.ofLp 2-y.ofLp 2)+(-(f (dropLast x)-f (dropLast y))) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  linarith only [hcoord,hf]

private theorem gap_line_error (f : Ambient 2 → ℝ) (hL : ∀ x y, |f x-f y| ≤ dist x y)
    (x y : Ambient 3) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |gap f (AffineMap.lineMap x y t)-((1-t)*gap f x+t*gap f y)| ≤
      2*(min t (1-t)*dist x y) := by
  let q := AffineMap.lineMap x y t
  have hq : q.ofLp 2 = (1-t)*x.ofLp 2+t*y.ofLp 2 := by
    simp only [q,AffineMap.lineMap_apply_module,WithLp.ofLp_add,WithLp.ofLp_smul,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have h0 : dist x q = t*dist x y := by
    simpa only [q,AffineMap.lineMap_apply_zero,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg ht.1] using
      dist_lineMap_lineMap x y (0:ℝ) t
  have h1 : dist y q = (1-t)*dist x y := by
    simpa only [q,AffineMap.lineMap_apply_one,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.2)] using
      dist_lineMap_lineMap x y (1:ℝ) t
  have hfx := (hL (dropLast x) (dropLast q)).trans (horizontal_dist_le x q)
  have hfy := (hL (dropLast y) (dropLast q)).trans (horizontal_dist_le y q)
  rw [h0] at hfx
  rw [h1] at hfy
  change |gap f q-((1-t)*gap f x+t*gap f y)| ≤ _
  have heq : gap f q-((1-t)*gap f x+t*gap f y) = (1-t)*(f (dropLast x)-f (dropLast q))+
    t*(f (dropLast y)-f (dropLast q)) := by
    simp only [gap,hq]
    ring
  rw [heq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  have he := add_le_add (mul_le_mul_of_nonneg_left hfx (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hfy ht.1)
  refine he.trans ?_
  rcases le_total t (1-t) with h | h
  · rw [min_eq_left h]
    nlinarith only [mul_nonneg (sq_nonneg t) (dist_nonneg (x:=x) (y:=y))]
  · rw [min_eq_right h]
    have he' := mul_nonneg (sq_nonneg (1-t)) (dist_nonneg (x:=x) (y:=y))
    nlinarith only [he']

private theorem axis_dist (x y : Ambient 3) (a b : ℝ) :
    dist (x+a • ez) (y+b • ez) ≤ dist x y+|a-b| := by
  simp only [dist_eq_norm,add_sub_add_comm,← sub_smul]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul,Real.norm_eq_abs,norm_ez,mul_one]

private theorem tent_change (s t : ℝ) :
    |min s (1-s)-min t (1-t)| ≤ |s-t| := by
  have h := abs_min_sub_min_le_max s (1-s) t (1-t)
  rwa [show 1-s-(1-t) = -(s-t) by ring,abs_neg,max_self] at h

private def signedEpi (f : Ambient 2 → ℝ) (σ : ℝ) : Set (Ambient 3) :=
  {x | 0 < σ*gap f x}

private theorem signedEpi_uniform (f : Ambient 2 → ℝ) (hL : ∀ x y, |f x-f y| ≤ dist x y)
    {σ : ℝ} (hσ : |σ| = 1) : ABG5.UniformPhaseCurves (signedEpi f σ) 8 := by
  intro x hx y hy
  let D := dist x y
  let bump (s : ℝ) := min s (1-s)*D
  let γ (s : ℝ) := AffineMap.lineMap x y s + (σ*(4*bump s)) • ez
  have hnD : 0 ≤ D := dist_nonneg
  have hσsq : σ^2 = 1 := by rw [← sq_abs,hσ,one_pow]
  refine ⟨γ,by simp [γ,bump],by simp [γ,bump],?_,?_⟩
  · intro s hs t ht
    refine (axis_dist _ _ _ _).trans ?_
    rw [dist_lineMap_lineMap,Real.dist_eq]
    have hb : |bump s-bump t| ≤ |s-t| * D := by
      change |min s (1-s)*D-min t (1-t)*D| ≤ _
      rw [← sub_mul,abs_mul,abs_of_nonneg hnD]
      exact mul_le_mul_of_nonneg_right (tent_change s t) hnD
    have he : |σ*(4*bump s)-σ*(4*bump t)| = 4 * |bump s-bump t| := by
      rw [← mul_sub,← mul_sub,abs_mul,hσ,one_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    rw [he]
    change |s-t| * D+4 * |bump s-bump t| ≤ 8*D*|s-t|
    nlinarith only [hb,mul_nonneg (abs_nonneg (s-t)) hnD]
  · intro s hs u hu
    have hdu := Metric.mem_ball.mp hu
    change dist u (γ s) < bump s/8 at hdu
    have hbm : 0 ≤ bump s := by
      exact mul_nonneg (le_min hs.1 (sub_nonneg.mpr hs.2)) hnD
    have hG := gap_line_error f hL x y hs
    change |_| ≤ 2*bump s at hG
    have he := (abs_le.mp (show |σ*(gap f (AffineMap.lineMap x y s)-((1-s)*gap f x+s*gap f y))| ≤
        2*bump s by rw [abs_mul,hσ,one_mul]; exact hG)).1
    have hphase : 0 ≤ (1-s)*(σ*gap f x)+s*(σ*gap f y) :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) hx.le) (mul_nonneg hs.1 hy.le)
    have hγ : gap f (γ s) = gap f (AffineMap.lineMap x y s)+σ*(4*bump s) := gap_add_axis _ _ _
    have h4 : σ*(σ*(4*bump s)) = 4*bump s := by
      rw [← mul_assoc,← pow_two,hσsq,one_mul]
    have hlift : 2*bump s ≤ σ*gap f (γ s) := by
      rw [hγ,mul_add,h4]
      nlinarith only [he,hphase]
    have hv := gap_difference f hL u (γ s)
    have hv' := (abs_le.mp (show |σ*(gap f u-gap f (γ s))| ≤ 2*dist u (γ s) by
      rw [abs_mul,hσ,one_mul]; exact hv)).1
    change 0 < σ*gap f u
    linarith only [hv',hdu,hbm,hlift]

def signedModel {U : Set (Ambient 3)} {z : Ambient 3} {r : ℝ}
    (C : LocalGraphChart U z r) (σ : ℝ) : Set (Ambient 3) :=
  {x | 0 < σ*C.physicalGap x}

private theorem signedModel_mem {U : Set (Ambient 3)} {z : Ambient 3} {r : ℝ}
    (C : LocalGraphChart U z r) (σ : ℝ) (x : Ambient 3) :
    x ∈ signedModel C σ ↔ C.chart.chart.symm x ∈ signedEpi C.height σ := by
  change 0 < σ*(octadicScale C.chart.exponent*gap C.height (C.chart.chart.symm x)) ↔
    0 < σ*gap C.height (C.chart.chart.symm x)
  rw [mul_left_comm,mul_pos_iff_of_pos_left (octadicScale_pos _)]

private theorem signedModel_uniform {U : Set (Ambient 3)} {z : Ambient 3} {r : ℝ}
    (C : LocalGraphChart U z r) {σ : ℝ} (hσ : |σ| = 1) :
    ABG5.UniformPhaseCurves (signedModel C σ) 8 := by
  intro x hx y hy
  let s := C.chart
  let w := octadicScale s.exponent
  have hw : 0 < w := octadicScale_pos _
  let u := s.chart.symm x
  let v := s.chart.symm y
  have hLip (a b : Ambient 2) : |C.height a-C.height b| ≤ dist a b :=
    (C.slope a b).trans (by
      have hL : (Certificate.slope:ℝ) ≤ 1 := by norm_num [Certificate.slope]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hL (dist_nonneg (x:=a) (y:=b)))
  obtain ⟨γ,hγ0,hγ1,hspd,hclear⟩ :=
    signedEpi_uniform C.height hLip hσ u ((signedModel_mem C σ x).mp hx) v ((signedModel_mem C σ y).mp hy)
  have hdist (a b : Ambient 3) : dist (s.chart a) (s.chart b) = w*dist a b := s.dist_place a b
  have hd : dist x y = w*dist u v := by
    rw [← hdist,s.chart.apply_symm_apply,s.chart.apply_symm_apply]
  refine ⟨fun t => s.chart (γ t), ?_, ?_, ?_, ?_⟩
  · change s.chart (γ 0) = x
    rw [hγ0,s.chart.apply_symm_apply]
  · change s.chart (γ 1) = y
    rw [hγ1,s.chart.apply_symm_apply]
  · intro a ha b hb
    change dist (s.chart (γ a)) (s.chart (γ b)) ≤ _
    rw [hdist,hd]
    exact (mul_le_mul_of_nonneg_left (hspd a ha b hb) hw.le).trans_eq (by ring)
  · intro a ha q hq
    have hq' := Metric.mem_ball.mp hq
    have hqeq : dist q (s.chart (γ a)) = w*dist (s.chart.symm q) (γ a) := by
      rw [← hdist,s.chart.apply_symm_apply]
    rw [hqeq,hd] at hq'
    have hb : dist (s.chart.symm q) (γ a) < min a (1-a)*dist u v/8 := by
      have he : w*dist (s.chart.symm q) (γ a) < w*(min a (1-a)*dist u v/8) := by
        convert hq' using 1; ring
      exact lt_of_mul_lt_mul_left he hw.le
    exact (signedModel_mem C σ q).mpr (hclear a ha hb)

private theorem model_closure {U : Set (Ambient 3)} {z : Ambient 3} {r : ℝ}
    (C : LocalGraphChart U z r) :
    closure (signedModel C 1) = {x | 0 ≤ C.physicalGap x} := by
  apply le_antisymm
  · apply closure_minimal _ (isClosed_le continuous_const C.continuous_physicalGap)
    intro x hx
    change 0 < 1*C.physicalGap x at hx
    change 0 ≤ C.physicalGap x
    linarith only [hx]
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hn
    let y := C.verticalShift x (ε/2)
    have hy : C.physicalGap y = C.physicalGap x + ε/2 := C.verticalShift_gap _ _
    change 0 ≤ C.physicalGap x at hx
    refine ⟨y,?_,?_⟩
    · change 0 < 1*C.physicalGap y
      linarith only [hy,hx,hn]
    · have hh := C.verticalShift_dist x (ε/2)
      rw [show C.verticalShift x (ε/2) = y from rfl,abs_of_pos (by positivity)] at hh
      linarith only [hh,hn]

private theorem signModel_open {U : Set (Ambient 3)} {z : Ambient 3} {r : ℝ}
    (C : LocalGraphChart U z r) : IsOpen (signedModel C 1) :=
  isOpen_lt continuous_const (continuous_const.mul C.continuous_physicalGap)

private theorem signedModel_exterior {U : Set (Ambient 3)} {z : Ambient 3} {r : ℝ}
    (C : LocalGraphChart U z r) : (closure (signedModel C 1))ᶜ = signedModel C (-1) := by
  rw [model_closure]
  ext x
  change ¬ (0 ≤ C.physicalGap x) ↔ 0 < (-1)*C.physicalGap x
  rw [not_le,neg_one_mul,neg_pos]

private theorem model_corkscrews {U : Set (Ambient 3)} {z : Ambient 3} {r : ℝ}
    (C : LocalGraphChart U z r) : ABG5.TwoSidedPhaseBalls (signedModel C 1) (1/8) := by
  intro x hx ρ hρ
  have hxp : C.physicalGap x = 0 := by
    have hc := frontier_subset_closure hx
    rw [model_closure] at hc
    have hn : x ∉ signedModel C 1 := by
      have hh : x ∉ interior (signedModel C 1) := hx.2
      rwa [(signModel_open C).interior_eq] at hh
    change 0 ≤ C.physicalGap x at hc
    change ¬ (0 < 1*C.physicalGap x) at hn
    linarith only [hc,le_of_not_gt hn]
  let a := C.verticalShift x (ρ/2)
  let b := C.verticalShift x (-(ρ/2))
  have ha : C.physicalGap a = ρ/2 := (C.verticalShift_gap x (ρ/2)).trans (by rw [hxp,zero_add])
  have hb : C.physicalGap b = -(ρ/2) := (C.verticalShift_gap x (-(ρ/2))).trans (by rw [hxp,zero_add])
  have hda : dist a x = ρ/2 := by
    rw [dist_comm]
    exact (C.verticalShift_dist x (ρ/2)).trans (abs_of_pos (by positivity))
  have hdb : dist b x = ρ/2 := by
    rw [dist_comm]
    exact (C.verticalShift_dist x (-(ρ/2))).trans (by rw [abs_neg,abs_of_pos (by positivity)])
  have hh (u v : Ambient 3) : |C.physicalGap u-C.physicalGap v| ≤ 2*dist u v :=
    (C.physicalGap_change u v).trans
      (mul_le_mul_of_nonneg_right (by norm_num [Certificate.slope]) dist_nonneg)
  refine ⟨a,b,?_,?_⟩
  · intro u hu
    have hdu := Metric.mem_ball.mp hu
    refine ⟨?_, Metric.mem_ball.mpr ((dist_triangle u a x).trans_lt (by linarith only [hdu,hda,hρ]))⟩
    change 0 < 1*C.physicalGap u
    linarith only [(abs_le.mp (hh u a)).1,hdu,ha,hρ]
  · rw [signedModel_exterior C]
    intro u hu
    have hdu := Metric.mem_ball.mp hu
    refine ⟨?_, Metric.mem_ball.mpr ((dist_triangle u b x).trans_lt (by linarith only [hdu,hdb,hρ]))⟩
    change 0 < (-1)*C.physicalGap u
    linarith only [(abs_le.mp (hh u b)).2,hdu,hb,hρ]

theorem LocalGraphChart.uniformEpigraph {U : Set (Ambient 3)} {z : Ambient 3} {r : ℝ}
    (C : LocalGraphChart U z r) :
    ABG5.UniformPhaseModel (signedModel C 1) 8 :=
  ⟨signModel_open C,signedModel_uniform C (by norm_num),by
    rw [signedModel_exterior C]
    exact signedModel_uniform C (by norm_num),model_corkscrews C⟩

private theorem near_closure_subset {U V O : Set (Ambient 3)} (hO : IsOpen O)
    (he : ∀ x ∈ O, x ∈ U → x ∈ V) {x : Ambient 3} (hx : x ∈ O) (hc : x ∈ closure U) :
    x ∈ closure V := by
  rw [_root_.mem_closure_iff] at hc ⊢
  intro W hW hWx
  obtain ⟨y,⟨hyW,hyO⟩,hyU⟩ := hc (W ∩ O) (hW.inter hO) ⟨hWx,hx⟩
  exact ⟨y,hyW,he y hyO hyU⟩

set_option maxRecDepth 2048 in
theorem BilateralGraphModel.uniformEpigraph_compare {D : Set (Ambient 3)} {z : Ambient 3} {r : ℝ}
    (M : BilateralGraphModel D z r) (hr : 0 < r) :
    ABG5.BilateralPhaseComparison D (signedModel M.graph 1) (Metric.ball z (80*r)) (smallError*r) := by
  let O := Metric.ball z (90*r)
  let U := M.coarse
  let V := signedModel M.graph 1
  have he (x : Ambient 3) (hx : x ∈ O) : x ∈ U ↔ x ∈ V := by
    change x ∈ U ↔ 0 < 1*M.graph.physicalGap x
    rw [one_mul]
    exact M.graph.physicalGap_test (M.ball_inside hx)
  have hcl (x : Ambient 3) (hx : x ∈ O) : x ∈ closure U ↔ x ∈ closure V :=
    ⟨near_closure_subset Metric.isOpen_ball (fun y hy => (he y hy).mp) hx,
      near_closure_subset Metric.isOpen_ball (fun y hy => (he y hy).mpr) hx⟩
  have hs : smallError < (1:ℝ) := by norm_num [smallError]
  have he' : M.error < r := calc
    M.error < smallError*r := M.error_small
    _ < 1*r := mul_lt_mul_of_pos_right hs hr
    _ = r := one_mul _
  have hoff {a b : Ambient 3} (ha : a ∈ Metric.ball z (80*r)) (hab : dist a b ≤ M.error) :
      b ∈ O := by
    have hh := Metric.mem_ball.mp ha
    apply Metric.mem_ball.mpr
    have h := dist_triangle b a z
    rw [dist_comm b a] at h
    linarith only [h,hh,hab,he',hr]
  have hsub : Metric.ball z (80*r) ⊆ O := Metric.ball_subset_ball (by linarith only [hr])
  refine ⟨?_,?_ ,?_ ,?_⟩
  · intro x hx hxc
    obtain ⟨y,hy,hdy⟩ := M.phases.fluid x hxc
    exact ⟨y,(hcl y (hoff hx hdy)).mp hy,hdy.trans M.error_small.le⟩
  · intro x hx hxc
    obtain ⟨y,hy,hdy⟩ := M.phases.fluid_rev x ((hcl x (hsub hx)).mpr hxc)
    exact ⟨y,hy,hdy.trans M.error_small.le⟩
  · intro x hx hxc
    obtain ⟨y,hy,hdy⟩ := M.phases.solid x hxc
    exact ⟨y,fun h => hy ((he y (hoff hx hdy)).mpr h),hdy.trans M.error_small.le⟩
  · intro x hx hxc
    obtain ⟨y,hy,hdy⟩ := M.phases.solid_rev x (fun h => hxc ((he x (hsub hx)).mp h))
    exact ⟨y,hy,hdy.trans M.error_small.le⟩

theorem limiting_outwardPhaseModels {t : Ambient 2 → ℝ} (B : GeneratorBounds t)
    (p : ℝ) (hLip : ProfileSlope B p) :
    ABG5.OutwardPhaseModels 2 8 4096 (64*smallError) (horizontalRoot (mixedGraft B p)) := by
  have htop := mixedGraft_topology B p
  have hupper : upperHalfSpace 2 ⊆ horizontalRoot (mixedGraft B p) := subset_union_left
  refine ⟨⟨⟨ez, hupper (show (0:ℝ) < ez.ofLp 2 by rw [ez_height]; exact zero_lt_one)⟩,
    htop.2.2.2.2⟩,hupper,?_,?_⟩
  · exact ⟨-(1/10:ℝ),horizontalRoot_bounded_below htop.1⟩
  · intro z hz r hr
    have hr' : 0 < 64*r := by positivity
    obtain ⟨M⟩ := limiting_bilateral_graph B p hLip hz hr'
    have hc := M.uniformEpigraph_compare hr'
    have hb : Metric.ball z (4096*r) ⊆ Metric.ball z (80*(64*r)) := Metric.ball_subset_ball (by linarith only [hr])
    have herror : smallError*(64*r) = (64*smallError)*r := by ring
    rw [herror] at hc
    exact ⟨signedModel M.graph 1,M.graph.uniformEpigraph,
      ⟨fun x hx => hc.fluid x (hb hx),fun x hx => hc.fluid_rev x (hb hx),
        fun x hx => hc.solid x (hb hx),fun x hx => hc.solid_rev x (hb hx)⟩⟩

theorem phase_constants : (8:ℝ) ≥ 1 ∧ (8+3)*(32*8) ≤ (4096:ℝ) ∧
    0 ≤ 64*smallError ∧ 64*smallError ≤ 1/(16*(8:ℝ)^2) := by
  norm_num [smallError]

theorem actual_mixed_outwardPhaseModels {t : Ambient 2 → ℝ} (B : GeneratorBounds t) (p : ℝ) :
    ABG5.OutwardPhaseModels 2 8 4096 (64*smallError) (horizontalRoot (mixedGraft B p)) :=
  limiting_outwardPhaseModels B p (profileSlope_of_generatorBounds B p)

theorem actual_high_outwardPhaseModels {t : Ambient 2 → ℝ} (B : GeneratorBounds t) :
    ABG5.OutwardPhaseModels 2 8 4096 (64*smallError) (horizontalRoot (mixedGraft B 1)) :=
  actual_mixed_outwardPhaseModels B 1



theorem actual_low_outwardPhaseModels {t : Ambient 2 → ℝ} (B : GeneratorBounds t) :
    ABG5.OutwardPhaseModels 2 8 4096 (64*smallError) (horizontalRoot (mixedGraft B 0)) :=
  actual_mixed_outwardPhaseModels B 0

end ABG4.MixedPhaseGeometry
