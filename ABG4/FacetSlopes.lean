module

public import ABG4.PeriodicPropagation
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

namespace ABG4.FacetSlopes
open Harmonic Set Filter RoundedGenerator
open scoped ContDiff Topology

abbrev tau : ℝ := (Certificate.tau : ℝ)
noncomputable abbrev quantum : ℝ := 1/(2:ℝ)^218

theorem tau_positive : 0 < tau := by norm_num [Certificate.tau, Certificate.eps, Certificate.delta]

theorem quantum_nonneg : 0 ≤ quantum := by positivity

/-- The directional form of a Hessian bound used by the edge Taylor estimates. -/
def DiagonalHessianBound (f : Ambient 2 → ℝ) (H : ℝ) : Prop :=
  ∀ x v, |iteratedFDeriv ℝ 2 f x ![v,v]| ≤ H*‖v‖^2

private theorem affine_line_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x v : E) : ContDiff ℝ 2 (fun t : ℝ => x+t • v) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

private theorem affine_line_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x v : E) (t : ℝ) : HasDerivAt (fun s : ℝ => x+s • v) v t := by
  simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add x

private theorem line_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v : E) (t : ℝ) :
    deriv (fun s : ℝ => f (x+s • v)) t = fderiv ℝ f (x+t • v) v :=
  ((hf.differentiable (by norm_num) (x+t • v)).hasFDerivAt.comp_hasDerivAt t
    (affine_line_deriv x v t)).deriv

theorem line_second {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v : E) (t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ => f (x+s • v)) t =
      iteratedFDeriv ℝ 2 f (x+t • v) ![v,v] := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hd : ContDiff ℝ 2 (fun y => f (x+y)) := hf.comp (contDiff_const.add contDiff_id)
  change iteratedDeriv 2 ((fun y => f (x+y)) ∘ L) t = _
  rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hd t le_rfl]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,iteratedFDeriv_comp_add_left]
  congr 1
  ext i
  fin_cases i <;> simp [L]

/-- Exact Lagrange remainder bound for a unit direction over a mesh step. -/
theorem line_taylor_of_hessian {f : Ambient 2 → ℝ} (hf : ContDiff ℝ 2 f) {H : ℝ}
    (hH : DiagonalHessianBound f H) (x v : Ambient 2) (hv : ‖v‖ = 1) :
    |f (x+tau • v)-f x-tau*fderiv ℝ f x v| ≤ H*tau^2/2 := by
  let g (t : ℝ) := f (x+t • v)
  have hg : ContDiff ℝ 2 g := hf.comp (affine_line_contDiff x v)
  have hp := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1)
    tau_positive.ne hg.contDiffOn
  obtain ⟨t,_,ht⟩ := hp
  have hu : uIcc (0:ℝ) tau = Icc 0 tau := uIcc_of_le tau_positive.le
  have h0 : (0:ℝ) ∈ uIcc 0 tau := by rw [hu]; exact ⟨le_rfl,tau_positive.le⟩
  have hU : UniqueDiffOn ℝ (uIcc (0:ℝ) tau) := uniqueDiffOn_uIcc tau_positive.ne
  have hD : iteratedDerivWithin 1 g (uIcc 0 tau) 0 = fderiv ℝ f x v := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hU (hg.contDiffAt.of_le (by norm_num)) h0,iteratedDeriv_one]
    simpa only [g,zero_smul,add_zero] using line_first hf x v 0
  have he : g tau - (g 0+tau*fderiv ℝ f x v) = iteratedDeriv 2 g t*tau^2/2 := by
    rw [show (1:ℕ) = 0+1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval, hD] at ht
    norm_num [smul_eq_mul] at ht
    exact ht
  have ht' : |iteratedDeriv 2 g t| ≤ H := by
    change |iteratedDeriv 2 (fun s : ℝ => f (x+s • v)) t| ≤ H
    rw [line_second hf]
    simpa only [hv,one_pow,mul_one] using hH (x+t • v) v
  have hrewrite : f (x+tau • v)-f x-tau*fderiv ℝ f x v =
      g tau - (g 0+tau*fderiv ℝ f x v) := by simp [g]; ring
  rw [hrewrite,he,abs_div,abs_mul,abs_of_nonneg (sq_nonneg tau),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht' (sq_nonneg _)) (by norm_num)

private theorem rounded_error_diff (f : Ambient 2 → ℝ) (hn : ∀ x, f x ≤ 0) (p q : NodeIndex) :
    |(roundedNodeHeight f q-f (node q))-(roundedNodeHeight f p-f (node p))| ≤ quantum := by
  obtain ⟨ha,hb,_⟩ := roundedNodeHeight_bounds f p (hn _)
  obtain ⟨hc,hd,_⟩ := roundedNodeHeight_bounds f q (hn _)
  unfold quantum
  exact abs_le.mpr ⟨by linarith only [ha,hb,hc,hd],by linarith only [ha,hb,hc,hd]⟩

noncomputable def edgeError (H : ℝ) : ℝ := H*tau/2+quantum/tau

/-- The normalized rounded rise and its tangent-plane approximation differ
by the sum of the Taylor and rounding errors. -/
theorem rounded_edge_forward {f : Ambient 2 → ℝ} (hf : ContDiff ℝ 2 f)
    (hn : ∀ x, f x ≤ 0) {H : ℝ} (hH : DiagonalHessianBound f H) (p q : NodeIndex)
    (v : Ambient 2) (hv : ‖v‖ = 1) (hstep : node q = node p+tau • v) :
    |(roundedNodeHeight f q-roundedNodeHeight f p)/tau-fderiv ℝ f (node p) v| ≤ edgeError H := by
  let d := fderiv ℝ f (node p) v
  let E := f (node q)-f (node p)-tau*d
  let R := (roundedNodeHeight f q-f (node q))-(roundedNodeHeight f p-f (node p))
  have hE : |E| ≤ H*tau^2/2 := by
    simpa only [← hstep,E,d] using line_taylor_of_hessian hf hH (node p) v hv
  have hR : |R| ≤ quantum := rounded_error_diff f hn p q
  have he : (roundedNodeHeight f q-roundedNodeHeight f p)/tau-d = (E+R)/tau := by
    dsimp only [E,R]
    field_simp [tau_positive.ne']
    ring
  change |(roundedNodeHeight f q-roundedNodeHeight f p)/tau-d| ≤ edgeError H
  rw [he,abs_div,abs_of_pos tau_positive,div_le_iff₀ tau_positive]
  exact (abs_add_le E R).trans ((add_le_add hE hR).trans_eq (by
    unfold edgeError
    field_simp [tau_positive.ne']))

private theorem rounded_edge_backward {f : Ambient 2 → ℝ} (hf : ContDiff ℝ 2 f)
    (hn : ∀ x, f x ≤ 0) {H : ℝ} (hH : DiagonalHessianBound f H) (p q : NodeIndex)
    (v : Ambient 2) (hv : ‖v‖ = 1) (hstep : node q = node p+tau • v) :
    |(roundedNodeHeight f q-roundedNodeHeight f p)/tau-fderiv ℝ f (node q) v| ≤ edgeError H := by
  have hs : node p = node q+tau • (-v) := by rw [hstep,smul_neg,add_neg_cancel_right]
  have h := rounded_edge_forward hf hn hH q p (-v) (by simpa only [norm_neg] using hv) hs
  have he :
      (roundedNodeHeight f p-roundedNodeHeight f q)/tau-fderiv ℝ f (node q) (-v) =
        -((roundedNodeHeight f q-roundedNodeHeight f p)/tau-fderiv ℝ f (node q) v) := by
    rw [map_neg]
    ring
  simpa only [he,abs_neg] using h

private noncomputable def pair (a b : ℝ) : Ambient 2 := WithLp.toLp 2 ![a,b]

private theorem pair_norm_sq (a b : ℝ) : ‖pair a b‖^2 = a^2+b^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  rfl

private theorem pair_add (a b c d : ℝ) :
    pair (a+c) (b+d) = pair a b+pair c d := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> rfl

private noncomputable def e₀ : Ambient 2 := pair 1 0
private noncomputable def e₁ : Ambient 2 := pair 0 1

private theorem e₀_unit : ‖e₀‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  norm_num [e₀,pair_norm_sq]

private theorem e₁_unit : ‖e₁‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  norm_num [e₁,pair_norm_sq]

private theorem pair_eq_smul (a b : ℝ) : pair a b = a • e₀+b • e₁ := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i
  · change a = a*1+b*0
    ring
  · change b = a*0+b*1
    ring

private theorem norm_pair_bound (a b : ℝ) : ‖pair a b‖ ≤ |a|+|b| := by
  rw [pair_eq_smul]
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul,norm_smul,e₀_unit,e₁_unit,
    mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs])

private theorem tangent_norm_bound (D : Ambient 2 →L[ℝ] ℝ) {L : ℝ} (hL : ‖D‖ ≤ L) :
    ‖pair (D e₀) (D e₁)‖ ≤ L := by
  let w := pair (D e₀) (D e₁)
  have hw : D w = ‖w‖^2 := by
    dsimp only [w]
    rw [pair_norm_sq,pair_eq_smul,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  have h := (D.le_opNorm w).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  rw [hw,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at h
  by_contra! hh
  have hp : 0 < ‖w‖ := ((norm_nonneg D).trans hL).trans_lt hh
  nlinarith only [mul_pos (sub_pos.mpr hh) hp,h]

private theorem pair_rises_bound (D : Ambient 2 →L[ℝ] ℝ) {L B a b : ℝ}
    (hL : ‖D‖ ≤ L) (hB : 0 ≤ B) (ha : |a-D e₀| ≤ B) (hb : |b-D e₁| ≤ B) :
    a^2+b^2 ≤ (L+2*B)^2 := by
  have he : pair a b = pair (D e₀) (D e₁)+pair (a-D e₀) (b-D e₁) := by
    rw [← pair_add, add_sub_cancel, add_sub_cancel]
  have hnorm : ‖pair a b‖ ≤ L+2*B := calc
    _ ≤ ‖pair (D e₀) (D e₁)‖ + ‖pair (a-D e₀) (b-D e₁)‖ := by
      rw [he]
      exact norm_add_le _ _
    _ ≤ L+(|a-D e₀|+|b-D e₁|) :=
      add_le_add (tangent_norm_bound D hL) (norm_pair_bound _ _)
    _ ≤ L+2*B := by linarith only [ha,hb]
  rw [← pair_norm_sq]
  exact (sq_le_sq₀ (norm_nonneg _) (add_nonneg ((norm_nonneg _).trans hL)
    (mul_nonneg (by norm_num) hB))).mpr hnorm

private theorem axis_step (i : ℕ) :
    (PhysicalStage.r42MeshAxis (i+1) : ℝ) = (PhysicalStage.r42MeshAxis i : ℝ)+tau := by
  have h := congrArg (fun r : ℚ => (r:ℝ)) (PhysicalStage.r42_meshAxis_step i)
  rw [Rat.cast_sub] at h
  change (PhysicalStage.r42MeshAxis (i+1) : ℝ)-(PhysicalStage.r42MeshAxis i : ℝ) = tau at h
  linarith only [h]

private theorem node_step_x (i : Fin meshSize) (j : Fin (meshSize+1)) :
    node (i.succ,j) = node (i.castSucc,j)+tau • e₀ := by
  apply WithLp.ofLp_injective
  funext k
  fin_cases k
  · change (node (i.succ,j)).ofLp 0 = (node (i.castSucc,j)).ofLp 0+tau*1
    rw [node_first,node_first,Fin.val_succ,Fin.val_castSucc,mul_one,axis_step]
  · change (node (i.succ,j)).ofLp 1 = (node (i.castSucc,j)).ofLp 1+tau*0
    rw [node_second,node_second,mul_zero,add_zero]

private theorem node_step_y (i : Fin (meshSize+1)) (j : Fin meshSize) :
    node (i,j.succ) = node (i,j.castSucc)+tau • e₁ := by
  apply WithLp.ofLp_injective
  funext k
  fin_cases k
  · change (node (i,j.succ)).ofLp 0 = (node (i,j.castSucc)).ofLp 0+tau*0
    rw [node_first,node_first,mul_zero,add_zero]
  · change (node (i,j.succ)).ofLp 1 = (node (i,j.castSucc)).ofLp 1+tau*1
    rw [node_second,node_second,Fin.val_succ,Fin.val_castSucc,mul_one,axis_step]

private theorem rise_scale {a b L : ℝ} (h : (a/tau)^2+(b/tau)^2 ≤ L^2) :
    a^2+b^2 ≤ (L*tau)^2 := by
  calc
    a^2+b^2 = ((a/tau)^2+(b/tau)^2)*tau^2 := by field_simp [tau_positive.ne']
    _ ≤ L^2*tau^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = _ := by ring

/-- Every rounded right triangle has slope at most the smooth slope plus
twice the one-coordinate error, including the exact R42 rounding quantum. -/
theorem rounded_triangle_slope_of_hessian {f : Ambient 2 → ℝ}
    (hf : ContDiff ℝ 2 f) (hn : ∀ x, f x ≤ 0)
    {L H : ℝ} (hL : ∀ x, ‖fderiv ℝ f x‖ ≤ L) (hH₀ : 0 ≤ H)
    (hH : DiagonalHessianBound f H) (i : TriangleIndex) (x y : Ambient 2) :
    |triangleHeight (roundedNodeHeight f) i x-triangleHeight (roundedNodeHeight f) i y| ≤
      (L+2*(H*tau/2+quantum/tau))*dist x y := by
  have hB : 0 ≤ edgeError H :=
    add_nonneg (div_nonneg (mul_nonneg hH₀ tau_positive.le) (by norm_num))
      (div_nonneg quantum_nonneg tau_positive.le)
  have hSlope : 0 ≤ L+2*edgeError H :=
    add_nonneg ((norm_nonneg _).trans (hL x)) (mul_nonneg (by norm_num) hB)
  obtain ⟨i,j,b⟩ := i
  cases b
  · let p := node (i.castSucc,j.succ)
    have ha := rounded_edge_forward hf hn hH (i.castSucc,j.succ) (i.succ,j.succ)
      e₀ e₀_unit (node_step_x i j.succ)
    have hb := rounded_edge_backward hf hn hH (i.castSucc,j.castSucc) (i.castSucc,j.succ)
      e₁ e₁_unit (node_step_y i.castSucc j)
    exact triangleHeight_upper_slope _ _ _ hSlope
      (rise_scale (pair_rises_bound (fderiv ℝ f p) (hL p) hB ha hb)) _ _
  · let p := node (i.succ,j.castSucc)
    have ha := rounded_edge_backward hf hn hH (i.castSucc,j.castSucc) (i.succ,j.castSucc)
      e₀ e₀_unit (node_step_x i j.castSucc)
    have hb := rounded_edge_forward hf hn hH (i.succ,j.castSucc) (i.succ,j.succ)
      e₁ e₁_unit (node_step_y i.succ j)
    exact triangleHeight_lower_slope _ _ _ hSlope
      (rise_scale (pair_rises_bound (fderiv ℝ f p) (hL p) hB ha hb)) _ _

theorem r42_slope_constants :
    (4/5:ℝ)+2*((2^20/TaperedGenerator.epsilon)*tau/2+quantum/tau) ≤ (Certificate.slope:ℝ) := by
  norm_num [tau, quantum, TaperedGenerator.epsilon, Certificate.slope,
    Certificate.eps, Certificate.delta, Certificate.tau]

/-- The exact paper facet bound follows from a tapered slope of 4/5 and the
stated coarse Hessian bound. -/
theorem r42_triangle_slope {f : Ambient 2 → ℝ}
    (hf : ContDiff ℝ 2 f) (hn : ∀ x, f x ≤ 0)
    (hL : ∀ x, ‖fderiv ℝ f x‖ ≤ (4/5:ℝ))
    (hH : DiagonalHessianBound f (2^20/TaperedGenerator.epsilon))
    (i : TriangleIndex) (x y : Ambient 2) :
    |triangleHeight (roundedNodeHeight f) i x-triangleHeight (roundedNodeHeight f) i y| ≤
      (Certificate.slope:ℝ)*dist x y :=
  (rounded_triangle_slope_of_hessian hf hn hL
    (div_nonneg (by positivity) TaperedGenerator.epsilon_pos.le) hH i x y).trans
      (mul_le_mul_of_nonneg_right r42_slope_constants dist_nonneg)

private theorem iteratedDeriv_two_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (t : ℝ) : iteratedDeriv 2 f t = deriv (deriv f) t := by
  rw [show (2:ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]

/-- The second scalar derivative of a composite along a curved real path. -/
theorem second_chain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {w : ℝ → E} (hF : ContDiff ℝ 2 F) (hw : ContDiff ℝ 2 w) (t : ℝ) :
    iteratedDeriv 2 (F ∘ w) t =
      iteratedFDeriv ℝ 2 F (w t) ![deriv w t,deriv w t] +
        fderiv ℝ F (w t) (iteratedDeriv 2 w t) := by
  let D := fderiv ℝ F
  have hF' : ContDiff ℝ 1 D := hF.fderiv_right (by norm_num)
  have hw' := hw.differentiable (by norm_num)
  have he : deriv (F ∘ w) = fun s => D (w s) (deriv w s) :=
    funext fun s => fderiv_comp_deriv s (hF.differentiable (by norm_num) _) (hw' s)
  have hc : DifferentiableAt ℝ (D ∘ w) t :=
    (hF'.differentiable (by norm_num) (w t)).comp t (hw' t)
  have hD : deriv (D ∘ w) t = fderiv ℝ D (w t) (deriv w t) :=
    fderiv_comp_deriv t (hF'.differentiable (by norm_num) _) (hw' t)
  rw [iteratedDeriv_two_eq,he]
  change deriv (fun s => (D ∘ w) s (deriv w s)) t = _
  rw [deriv_clm_apply hc (hw.differentiable_deriv_two t),hD,
    iteratedFDeriv_two_apply,iteratedDeriv_two_eq]
  rfl

private theorem field_vertical_deriv_apply (x : Ambient 2) (z a : ℝ) :
    fderiv ℝ (fun q : Ambient 2 × ℝ => TaperedGenerator.field q.1 q.2) (x,z) (0,a) =
      TaperedGenerator.fieldVertical x z*a := by
  let D := fderiv ℝ (fun q : Ambient 2 × ℝ => TaperedGenerator.field q.1 q.2) (x,z)
  have hk : HasDerivAt (fun s : ℝ => (x,s)) (0,1) z :=
    (hasDerivAt_const z x).prodMk (hasDerivAt_id z)
  have ha := ((TaperedGenerator.field_contDiff.differentiable (by norm_num) (x,z)).hasFDerivAt.comp_hasDerivAt z hk)
  have he : D (0,1) = TaperedGenerator.fieldVertical x z := ha.unique
    (TaperedGenerator.field_vertical x z)
  change D (0,a) = _
  have hs : ((0,a) : Ambient 2 × ℝ) = a • ((0,1) : Ambient 2 × ℝ) := by ext <;> simp
  rw [hs,map_smul,he,smul_eq_mul,mul_comm]

/-- The implicit Hessian along a horizontal direction comes from the actual
tapered field Hessian on the lifted tangent direction. -/
theorem taperRoot_second_identity {T : Periodic.Phase → ℝ}
    (h : TaperedGenerator.PeriodicGraphData T) (hT : Continuous T) (x v : Ambient 2) :
    let r := TaperedGenerator.taperRoot h
    let z := r x
    let W := (v,fderiv ℝ r x v)
    TaperedGenerator.fieldVertical x z*iteratedFDeriv ℝ 2 r x ![v,v] =
      -iteratedFDeriv ℝ 2 (fun q : Ambient 2 × ℝ => TaperedGenerator.field q.1 q.2) (x,z) ![W,W] := by
  let r := TaperedGenerator.taperRoot h
  let g (t : ℝ) := r (x+t • v)
  let w (t : ℝ) := (x+t • v,g t)
  let F (q : Ambient 2 × ℝ) := TaperedGenerator.field q.1 q.2
  have hr : ContDiff ℝ 2 r := TaperedGenerator.taperRoot_contDiff h hT
  have hg : ContDiff ℝ 2 g := hr.comp (affine_line_contDiff x v)
  have hw : ContDiff ℝ 2 w := (affine_line_contDiff x v).prodMk hg
  have he : F ∘ w = fun _ => 0 := funext fun t => (TaperedGenerator.taperRoot_spec h (x+t • v)).2
  have hF : ContDiff ℝ 2 F := TaperedGenerator.field_contDiff
  have hfirst (t : ℝ) : deriv w t = (v,deriv g t) := by
    have HD : HasDerivAt w (v,deriv g t) t :=
      (affine_line_deriv x v t).prodMk ((hg.differentiable (by norm_num) t).hasDerivAt)
    exact HD.deriv
  have hsnd : iteratedDeriv 2 w 0 = (0,iteratedDeriv 2 g 0) := by
    rw [iteratedDeriv_two_eq,funext hfirst,iteratedDeriv_two_eq]
    have HD : HasDerivAt (fun t => (v,deriv g t)) (0,deriv (deriv g) 0) 0 :=
      (hasDerivAt_const (0:ℝ) v).prodMk (hg.differentiable_deriv_two 0).hasDerivAt
    exact HD.deriv
  have h0 : w 0 = (x,r x) := by simp [w,g]
  have h1 : deriv w 0 = (v,fderiv ℝ r x v) := by
    rw [hfirst]
    congr 1
    simpa only [g,zero_smul,add_zero] using line_first hr x v 0
  have h2 : iteratedDeriv 2 w 0 = (0,iteratedFDeriv ℝ 2 r x ![v,v]) := by
    rw [hsnd]
    congr 1
    simpa only [g,zero_smul,add_zero] using line_second hr x v 0
  have hb := second_chain hF hw 0
  rw [he,h0,h1,h2] at hb
  have hb₀ : iteratedDeriv 2 (fun _ : ℝ => (0:ℝ)) 0 = 0 := by simp
  rw [hb₀] at hb
  change 0 = _ + fderiv ℝ (fun q : Ambient 2 × ℝ => TaperedGenerator.field q.1 q.2)
    (x,r x) (0,iteratedFDeriv ℝ 2 r x ![v,v]) at hb
  rw [field_vertical_deriv_apply] at hb
  linarith only [hb]

/-- A field Hessian bound at the zero graph transfers with the reciprocal
vertical derivative. The graph slope controls the norm of the lifted direction. -/
theorem taperRoot_hessian_from_field {T : Periodic.Phase → ℝ}
    (h : TaperedGenerator.PeriodicGraphData T) (hT : Continuous T)
    (hL : ∀ x, ‖fderiv ℝ (TaperedGenerator.taperRoot h) x‖ ≤ (4/5:ℝ))
    (hV : ∀ x, (1/8:ℝ) ≤ TaperedGenerator.fieldVertical x (TaperedGenerator.taperRoot h x))
    {M : ℝ} (hM : 0 ≤ M)
    (hF : ∀ (x : Ambient 2) (w : Ambient 2 × ℝ),
      |iteratedFDeriv ℝ 2 (fun q : Ambient 2 × ℝ => TaperedGenerator.field q.1 q.2)
        (x,TaperedGenerator.taperRoot h x) ![w,w]| ≤ M*‖w‖^2) :
    DiagonalHessianBound (TaperedGenerator.taperRoot h) (8*M) := by
  intro x v
  let r := TaperedGenerator.taperRoot h
  let W : Ambient 2 × ℝ := (v,fderiv ℝ r x v)
  have hn : ‖W‖ ≤ ‖v‖ := by
    apply norm_prod_le_iff.mpr
    refine ⟨le_rfl,?_⟩
    calc
      _ ≤ ‖fderiv ℝ r x‖*‖v‖ := (fderiv ℝ r x).le_opNorm v
      _ ≤ (4/5:ℝ)*‖v‖ := mul_le_mul_of_nonneg_right (hL x) (norm_nonneg v)
      _ ≤ ‖v‖ := by linarith only [norm_nonneg v]
  have hP : 0 < TaperedGenerator.fieldVertical x (r x) :=
    (by norm_num : 0 < (1/8:ℝ)).trans_le (hV x)
  have he := congrArg abs (taperRoot_second_identity h hT x v)
  have hf := (hF x W).trans (mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hn) hM)
  rw [abs_mul,abs_of_pos hP,abs_neg] at he
  have hh := mul_le_mul_of_nonneg_right (hV x) (abs_nonneg (iteratedFDeriv ℝ 2 r x ![v,v]))
  change |iteratedFDeriv ℝ 2 r x ![v,v]| ≤ 8*M*‖v‖^2
  nlinarith only [he,hf,hh]


private theorem iteratedDeriv_mul_two {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (x : ℝ) :
    iteratedDeriv 2 (fun t => f t*g t) x =
      iteratedDeriv 2 f x*g x+2*deriv f x*deriv g x+f x*iteratedDeriv 2 g x := by
  rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt]
  norm_num [Finset.sum_range_succ, Nat.choose, iteratedDeriv_zero, iteratedDeriv_one]
  ring

private theorem iteratedDeriv_affine {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ n f)
    (a b x : ℝ) :
    iteratedDeriv n (fun t => f (a+t*b)) x = b^n*iteratedDeriv n f (a+x*b) := by
  let g (t : ℝ) := f (a+t)
  have hg : ContDiff ℝ n g := hf.comp (contDiff_const.add contDiff_id)
  have he : (fun t => f (a+t*b)) = fun t => g (b*t) := by funext t; dsimp only [g]; ring_nf
  rw [he,iteratedDeriv_comp_const_mul hg]
  change b^n*iteratedDeriv n (fun t => f (a+t)) (b*x) = _
  rw [iteratedDeriv_comp_const_add,mul_comm x b]

private theorem iteratedDeriv_eq_on {f g : ℝ → ℝ} {s : Set ℝ} {x : ℝ} {n : ℕ}
    (h : EqOn f g s) (hx : x ∈ s) (hs : UniqueDiffOn ℝ s)
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    iteratedDeriv n f x = iteratedDeriv n g x := by
  rw [← iteratedDerivWithin_eq_iteratedDeriv hs hf.contDiffAt hx,
    ← iteratedDerivWithin_eq_iteratedDeriv hs hg.contDiffAt hx]
  exact iteratedDerivWithin_congr h hx

private theorem quintic_contDiff : ContDiff ℝ 2 TaperedGenerator.quintic := by
  unfold TaperedGenerator.quintic
  fun_prop

private theorem quintic_second_formula (x : ℝ) :
    iteratedDeriv 2 TaperedGenerator.quintic x = -60*x*(1-x)*(1-2*x) := by
  unfold TaperedGenerator.quintic
  rw [iteratedDeriv_fun_sub (by fun_prop) (by fun_prop),
    iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_fun_sub (by fun_prop) (by fun_prop)]
  norm_num [iteratedDeriv_const, Nat.descFactorial]
  ring

theorem smoothstep_second_bound (x : ℝ) :
    |iteratedDeriv 2 TaperedGenerator.smoothstep x| ≤ 60 := by
  open TaperedGenerator in
  rcases le_total x 0 with hx | h₀
  · have he : EqOn smoothstep (fun _ => (1:ℝ)) (Iic 0) :=
      fun _ hy => smoothstep_of_nonpos hy
    rw [iteratedDeriv_eq_on he hx (uniqueDiffOn_Iic _) smoothstep_contDiff contDiff_const]
    simp [iteratedDeriv_const]
  · rcases le_total x 1 with h₁ | hx
    · have he : EqOn smoothstep quintic (Icc 0 1) :=
        fun _ hy => smoothstep_of_mem_Icc hy
      rw [iteratedDeriv_eq_on he ⟨h₀,h₁⟩ (uniqueDiffOn_Icc zero_lt_one)
        smoothstep_contDiff quintic_contDiff,quintic_second_formula]
      have hA : |1-2*x| ≤ 1 := abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₀]⟩
      have hB : x*(1-x) ≤ 1 :=
        (mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr h₁)).trans (by linarith only [h₀])
      simp only [abs_mul, abs_of_nonneg h₀, abs_of_nonneg (sub_nonneg.mpr h₁)]
      norm_num
      have hProd := mul_le_of_le_one_right (mul_nonneg h₀ (sub_nonneg.mpr h₁)) hA
      nlinarith only [hB,hProd]
    · have he : EqOn smoothstep (fun _ => (0:ℝ)) (Ici 1) :=
        fun _ hy => smoothstep_of_one_le hy
      rw [iteratedDeriv_eq_on he hx (uniqueDiffOn_Ici _) smoothstep_contDiff contDiff_const]
      simp

theorem axisCutoff_second_bound (x : ℝ) :
    |iteratedDeriv 2 TaperedGenerator.axisCutoff x| ≤ 60/TaperedGenerator.width^2 := by
  open TaperedGenerator in
  have hBound (b : ℝ) (hb : b^2 = width⁻¹^2) :
      |iteratedDeriv 2 (fun t => smoothstep (-core/width+t*b)) x| ≤ 60/width^2 := by
    rw [iteratedDeriv_affine smoothstep_contDiff,abs_mul,abs_of_nonneg (sq_nonneg b),hb]
    calc
      _ ≤ width⁻¹^2*60 := mul_le_mul_of_nonneg_left (smoothstep_second_bound _) (sq_nonneg _)
      _ = _ := by rw [inv_pow, div_eq_mul_inv, mul_comm]
  open TaperedGenerator in
  rcases le_total x 0 with h | h
  · have he : EqOn axisCutoff (fun t => smoothstep (-core/width+t*(-width⁻¹))) (Iic 0) := by
      intro t ht
      change t ≤ 0 at ht
      unfold axisCutoff
      congr 1
      rw [abs_of_nonpos ht,div_eq_mul_inv,div_eq_mul_inv]
      ring
    have hd : ContDiff ℝ 2 (fun t => smoothstep (-core/width+t*(-width⁻¹))) :=
      smoothstep_contDiff.comp (by fun_prop)
    rw [iteratedDeriv_eq_on he h (uniqueDiffOn_Iic _) axisCutoff_contDiff hd]
    exact hBound (-width⁻¹) (by ring)
  · have he : EqOn axisCutoff (fun t => smoothstep (-core/width+t*width⁻¹)) (Ici 0) := by
      intro t ht
      change 0 ≤ t at ht
      unfold axisCutoff
      congr 1
      rw [abs_of_nonneg ht,div_eq_mul_inv,div_eq_mul_inv]
      ring
    have hd : ContDiff ℝ 2 (fun t => smoothstep (-core/width+t*width⁻¹)) :=
      smoothstep_contDiff.comp (by fun_prop)
    rw [iteratedDeriv_eq_on he h (uniqueDiffOn_Ici _) axisCutoff_contDiff hd]
    exact hBound width⁻¹ rfl


private theorem abs_first_mul_le {f g : ℝ → ℝ} {x A A₁ B B₁ : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (ha : |f x| ≤ A) (ha₁ : |deriv f x| ≤ A₁)
    (hb : |g x| ≤ B) (hb₁ : |deriv g x| ≤ B₁) :
    |deriv (fun t => f t*g t) x| ≤ A₁*B+A*B₁ := by
  rw [deriv_fun_mul hf hg]
  calc
    _ ≤ |deriv f x*g x|+|f x*deriv g x| := abs_add_le _ _
    _ ≤ _ := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul ha₁ hb (abs_nonneg _) ((abs_nonneg _).trans ha₁))
        (mul_le_mul ha hb₁ (abs_nonneg _) ((abs_nonneg _).trans ha))

private theorem abs_second_mul_le {f g : ℝ → ℝ} {x A A₁ A₂ B B₁ B₂ : ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (ha : |f x| ≤ A) (ha₁ : |deriv f x| ≤ A₁) (ha₂ : |iteratedDeriv 2 f x| ≤ A₂)
    (hb : |g x| ≤ B) (hb₁ : |deriv g x| ≤ B₁) (hb₂ : |iteratedDeriv 2 g x| ≤ B₂) :
    |iteratedDeriv 2 (fun t => f t*g t) x| ≤ A₂*B+2*A₁*B₁+A*B₂ := by
  rw [iteratedDeriv_mul_two hf hg]
  have hmiddle := mul_le_mul_of_nonneg_left ha₁ (by norm_num : 0 ≤ (2:ℝ))
  calc
    _ ≤ |iteratedDeriv 2 f x*g x|+|2*deriv f x*deriv g x|+|f x*iteratedDeriv 2 g x| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by
      simp only [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
      exact add_le_add (add_le_add
        (mul_le_mul ha₂ hb (abs_nonneg _) ((abs_nonneg _).trans ha₂))
        (mul_le_mul hmiddle hb₁ (abs_nonneg _) (mul_nonneg (by norm_num) ((abs_nonneg _).trans ha₁))))
        (mul_le_mul ha hb₂ (abs_nonneg _) ((abs_nonneg _).trans ha))

theorem cutoff_second_line (x v : Ambient 2) :
    |iteratedDeriv 2 (fun t : ℝ => TaperedGenerator.cutoff (x+t • v)) 0| ≤
      (128/TaperedGenerator.width^2)*‖v‖^2 := by
  let w := TaperedGenerator.width
  have hw : 0 < w := TaperedGenerator.width_pos
  let A (k : Fin 2) (t : ℝ) := TaperedGenerator.axisCutoff (x.ofLp k+t*v.ofLp k)
  have hc (k : Fin 2) : ContDiff ℝ 2 (A k) :=
    TaperedGenerator.axisCutoff_contDiff.comp (by fun_prop)
  have hnorm (k : Fin 2) : |v.ofLp k| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v k
  have hA (k : Fin 2) : |A k 0| ≤ 1 := by
    have hh := TaperedGenerator.smoothstep_bounds ((|x.ofLp k|-TaperedGenerator.core)/w)
    have he : A k 0 = TaperedGenerator.axisCutoff (x.ofLp k) := by simp [A]
    rw [he,TaperedGenerator.axisCutoff,abs_of_nonneg hh.1]
    exact hh.2
  have hA₁ (k : Fin 2) : |deriv (A k) 0| ≤ (2/w)*‖v‖ := by
    have he := iteratedDeriv_affine (n := 1)
      (TaperedGenerator.axisCutoff_contDiff.of_le (by norm_num)) (x.ofLp k) (v.ofLp k) 0
    change iteratedDeriv 1 (A k) 0 = _ at he
    rw [iteratedDeriv_one,iteratedDeriv_one,zero_mul,add_zero,pow_one] at he
    rw [he,abs_mul,mul_comm]
    have hh := TaperedGenerator.axisCutoff_deriv_bound (x.ofLp k)
    have h₂ : |deriv TaperedGenerator.axisCutoff (x.ofLp k)| ≤ 2/w :=
      hh.trans (div_le_div_of_nonneg_right (by norm_num) hw.le)
    exact mul_le_mul h₂ (hnorm k) (abs_nonneg _) (div_nonneg (by norm_num) hw.le)
  have hA₂ (k : Fin 2) : |iteratedDeriv 2 (A k) 0| ≤ (60/w^2)*‖v‖^2 := by
    have he := iteratedDeriv_affine TaperedGenerator.axisCutoff_contDiff (x.ofLp k) (v.ofLp k) 0
    change iteratedDeriv 2 (A k) 0 = _ at he
    rw [he,zero_mul,add_zero,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm]
    have hh := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (hnorm k)
    rw [sq_abs] at hh
    exact mul_le_mul (axisCutoff_second_bound _) hh
      (sq_nonneg _) (div_nonneg (by norm_num) (sq_nonneg _))
  change |iteratedDeriv 2 (fun t => A 0 t*A 1 t) 0| ≤ (128/w^2)*‖v‖^2
  have hb := abs_second_mul_le (hc 0) (hc 1) (hA 0) (hA₁ 0) (hA₂ 0)
    (hA 1) (hA₁ 1) (hA₂ 1)
  refine hb.trans_eq ?_
  field_simp [hw.ne']
  ring


private theorem exp_cos_affine_bounds (a b c d : ℝ) (ha : a ≤ 0) :
    |deriv (fun t : ℝ => Real.exp (a+t*b)*Real.cos (c+t*d)) 0| ≤ |b|+|d| ∧
    |iteratedDeriv 2 (fun t : ℝ => Real.exp (a+t*b)*Real.cos (c+t*d)) 0| ≤
      |b|^2+2*|b| * |d|+|d|^2 := by
  let E (t : ℝ) := Real.exp (a+t*b)
  let C (t : ℝ) := Real.cos (c+t*d)
  have hE : ContDiff ℝ 2 E := by dsimp only [E]; fun_prop
  have hC : ContDiff ℝ 2 C := by dsimp only [C]; fun_prop
  have hEa : Real.exp a ≤ 1 := Real.exp_le_one_iff.mpr ha
  have h₀ : |E 0| ≤ 1 := by simpa only [E,zero_mul,add_zero,abs_of_pos (Real.exp_pos a)] using hEa
  have h₁ : |deriv E 0| ≤ |b| := by
    have h := iteratedDeriv_affine (n := 1) Real.contDiff_exp a b 0
    change iteratedDeriv 1 E 0 = _ at h
    rw [iteratedDeriv_one,iteratedDeriv_one,Real.deriv_exp,zero_mul,add_zero,pow_one] at h
    rw [h,abs_mul,abs_of_pos (Real.exp_pos a)]
    exact mul_le_of_le_one_right (abs_nonneg _) hEa
  have h₂ : |iteratedDeriv 2 E 0| ≤ |b|^2 := by
    have h := iteratedDeriv_affine (n := 2) Real.contDiff_exp a b 0
    change iteratedDeriv 2 E 0 = _ at h
    have he : iteratedDeriv 2 Real.exp a = Real.exp a := by
      rw [iteratedDeriv_two_eq,Real.deriv_exp,Real.deriv_exp]
    rw [zero_mul,add_zero,he] at h
    rw [h,abs_mul,abs_pow,abs_of_pos (Real.exp_pos a)]
    exact mul_le_of_le_one_right (sq_nonneg _) hEa
  have k₀ : |C 0| ≤ 1 := by simpa only [C,zero_mul,add_zero] using Real.abs_cos_le_one c
  have k₁ : |deriv C 0| ≤ |d| := by
    have h := iteratedDeriv_affine (n := 1) Real.contDiff_cos c d 0
    change iteratedDeriv 1 C 0 = _ at h
    rw [iteratedDeriv_one,zero_mul,add_zero,pow_one] at h
    rw [h,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_iteratedDeriv_cos_le_one 1 c)
  have k₂ : |iteratedDeriv 2 C 0| ≤ |d|^2 := by
    have h := iteratedDeriv_affine (n := 2) Real.contDiff_cos c d 0
    change iteratedDeriv 2 C 0 = _ at h
    rw [h,zero_mul,add_zero,abs_mul,abs_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_iteratedDeriv_cos_le_one 2 c)
  exact ⟨(abs_first_mul_le (hE.differentiable (by norm_num) 0) (hC.differentiable (by norm_num) 0)
    h₀ h₁ k₀ k₁).trans_eq (by ring),
    (abs_second_mul_le hE hC h₀ h₁ h₂ k₀ k₁ k₂).trans_eq (by ring)⟩

private theorem mode_bounds {m : ℕ} (hm : m ∈ Periodic.shells) {k : ℤ × ℤ} (hk : k ∈ Periodic.modes m)
    (X W : Periodic.Space) (hX : 0 ≤ X 2) :
    |deriv (fun t : ℝ => Periodic.physicalMode k m (X+t • W)) 0| ≤ 15*‖W‖ ∧
      |iteratedDeriv 2 (fun t : ℝ => Periodic.physicalMode k m (X+t • W)) 0| ≤ 225*‖W‖^2 := by
  let a := -Real.sqrt (m:ℝ)*X 2
  let b := -Real.sqrt (m:ℝ)*W 2
  let c := Periodic.waveX k*X 0+Periodic.waveY k*X 1
  let d := Periodic.waveX k*W 0+Periodic.waveY k*W 1
  have hm' : (m:ℝ) ≤ 25 := by
    have hm₁ : m ≤ 25 := by
      simp only [Periodic.shells, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact_mod_cast hm₁
  have hw := Periodic.wave_norm_sq k
  rw [(Finset.mem_filter.mp hk).2.2,Int.cast_natCast] at hw
  have h₁ : |Periodic.waveX k| ≤ 5 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 5)).mp
    rw [sq_abs]
    nlinarith only [hw,hm',sq_nonneg (Periodic.waveY k)]
  have h₂ : |Periodic.waveY k| ≤ 5 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 5)).mp
    rw [sq_abs]
    nlinarith only [hw,hm',sq_nonneg (Periodic.waveX k)]
  have hs : Real.sqrt (m:ℝ) ≤ 5 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 5)).mp
    rw [Real.sq_sqrt (by positivity)]
    simpa only [show (5:ℝ)^2 = 25 by norm_num] using hm'
  have hcoord (i : Fin 3) : |W i| ≤ ‖W‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le W i
  have hb : |b| ≤ 5*‖W‖ := by
    dsimp only [b]
    rw [abs_mul,abs_neg,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul hs (hcoord 2) (abs_nonneg _) (by norm_num)
  have hd : |d| ≤ 10*‖W‖ := by
    calc
      _ ≤ |Periodic.waveX k*W 0|+|Periodic.waveY k*W 1| := abs_add_le _ _
      _ ≤ 5*‖W‖+5*‖W‖ := by
        simp only [abs_mul]
        exact add_le_add (mul_le_mul h₁ (hcoord 0) (abs_nonneg _) (by norm_num))
          (mul_le_mul h₂ (hcoord 1) (abs_nonneg _) (by norm_num))
      _ = _ := by ring
  have he : (fun t : ℝ => Periodic.physicalMode k m (X+t • W)) =
      (fun t => Real.exp (a+t*b)*Real.cos (c+t*d)) := by
    funext t
    simp only [Periodic.physicalMode, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,a,b,c,d]
    congr 2 <;> ring
  have hB := exp_cos_affine_bounds a b c d
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _)) hX)
  rw [he]
  refine ⟨hB.1.trans (by linarith only [hb,hd]),hB.2.trans ?_⟩
  have hsq₁ := (sq_le_sq₀ (abs_nonneg b) (mul_nonneg (by norm_num) (norm_nonneg _))).mpr hb
  have hsq₂ := (sq_le_sq₀ (abs_nonneg d) (mul_nonneg (by norm_num) (norm_nonneg _))).mpr hd
  have hprod := mul_le_mul hb hd (abs_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))
  nlinarith only [hsq₁,hsq₂,hprod]

private theorem fourier_abs_mass :
    ∑ m ∈ Periodic.shells, ∑ _k ∈ Periodic.modes m, |Periodic.weight m| ≤ (5:ℝ) := by
  have he (m : ℕ) (hm : m ∈ Periodic.shells) :
      ∑ _k ∈ Periodic.modes m, |Periodic.weight m| = |(Periodic.numerator m : ℝ)|/10000000 := by
    have hc : (0:ℝ) < (Periodic.modes m).card := by
      have hc' : 0 < (Periodic.modes m).card := by
        simp only [Periodic.shells, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact_mod_cast hc'
    rw [Finset.sum_const,nsmul_eq_mul,Periodic.weight,abs_div,abs_div,
      abs_of_pos hc,abs_of_pos (by norm_num : (0:ℝ)<10000000),mul_comm,div_mul_cancel₀ _ hc.ne']
  rw [Finset.sum_congr rfl he]
  norm_num [Periodic.shells, Periodic.numerator, Finset.sum_insert]

/-- The non-affine part of the concrete physical Fourier field. -/
noncomputable def oscillation (X : Periodic.Space) : ℝ :=
  ∑ m ∈ Periodic.shells, ∑ k ∈ Periodic.modes m, Periodic.weight m*Periodic.physicalMode k m X

private theorem mode_line_contDiff (X W : Periodic.Space) (m : ℕ) (k : ℤ × ℤ) :
    ContDiff ℝ 2 (fun t : ℝ => Periodic.physicalMode k m (X+t • W)) := by
  have h (i : Fin 3) : ContDiff ℝ 2 (fun t : ℝ => (X+t • W) i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).contDiff.comp (affine_line_contDiff X W)
  unfold Periodic.physicalMode
  fun_prop

theorem oscillation_line_contDiff (X W : Periodic.Space) :
    ContDiff ℝ 2 (fun t : ℝ => oscillation (X+t • W)) := by
  unfold oscillation
  apply ContDiff.sum
  intro m _
  apply ContDiff.sum
  intro k _
  exact contDiff_const.mul (mode_line_contDiff X W m k)

private theorem oscillation_iteratedDeriv_eq (X W : Periodic.Space) (n : ℕ) (hn : n ≤ 2) (t : ℝ) :
    iteratedDeriv n (fun s : ℝ => oscillation (X+s • W)) t =
      ∑ m ∈ Periodic.shells, ∑ k ∈ Periodic.modes m,
        Periodic.weight m*iteratedDeriv n (fun s : ℝ => Periodic.physicalMode k m (X+s • W)) t := by
  unfold oscillation
  rw [iteratedDeriv_fun_sum]
  · apply Finset.sum_congr rfl
    intro m _
    rw [iteratedDeriv_fun_sum]
    · apply Finset.sum_congr rfl
      intro k _
      exact iteratedDeriv_const_mul_field _ _
    · intro k _
      exact (contDiff_const.mul ((mode_line_contDiff X W m k).of_le (by exact_mod_cast hn))).contDiffAt
  · intro m _
    apply ContDiff.contDiffAt
    apply ContDiff.sum
    intro k _
    exact contDiff_const.mul ((mode_line_contDiff X W m k).of_le (by exact_mod_cast hn))

theorem oscillation_line_bounds (X W : Periodic.Space) (hX : 0 ≤ X 2) :
    |deriv (fun t : ℝ => oscillation (X+t • W)) 0| ≤ 75*‖W‖ ∧
      |iteratedDeriv 2 (fun t : ℝ => oscillation (X+t • W)) 0| ≤ 1125*‖W‖^2 := by
  have hsum (n : ℕ) (hn : n ≤ 2) {C : ℝ} (hC : 0 ≤ C)
      (hmode : ∀ m ∈ Periodic.shells, ∀ k ∈ Periodic.modes m,
        |iteratedDeriv n (fun t : ℝ => Periodic.physicalMode k m (X+t • W)) 0| ≤ C) :
      |iteratedDeriv n (fun t : ℝ => oscillation (X+t • W)) 0| ≤ 5*C := by
    rw [oscillation_iteratedDeriv_eq X W n hn]
    calc
      _ ≤ ∑ m ∈ Periodic.shells, |∑ k ∈ Periodic.modes m, Periodic.weight m *
          iteratedDeriv n (fun t : ℝ => Periodic.physicalMode k m (X+t • W)) 0| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Periodic.shells, ∑ _k ∈ Periodic.modes m, |Periodic.weight m| * C := by
        apply Finset.sum_le_sum
        intro m hm
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hmode m hm k hk) (abs_nonneg _)
      _ ≤ _ := by
        simp only [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right fourier_abs_mass hC
  have ha := hsum 1 (by decide) (show 0 ≤ 15*‖W‖ by positivity)
    (fun m hm k hk => by rw [iteratedDeriv_one]; exact (mode_bounds hm hk X W hX).1)
  have hb := hsum 2 (by decide) (show 0 ≤ 225*‖W‖^2 by positivity)
    (fun m hm k hk => (mode_bounds hm hk X W hX).2)
  rw [iteratedDeriv_one] at ha
  exact ⟨ha.trans_eq (by ring),hb.trans_eq (by ring)⟩


private noncomputable def liftDirection (v : Ambient 2 × ℝ) : Periodic.Space :=
  WithLp.toLp 2 ![v.1.ofLp 0,v.1.ofLp 1,v.2]

private theorem lift_norm_sq (v : Ambient 2 × ℝ) : ‖liftDirection v‖^2 = ‖v.1‖^2+v.2^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three,
    EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  rfl

private theorem lift_norm_bound (v : Ambient 2 × ℝ) : ‖liftDirection v‖ ≤ 2*‖v‖ := by
  have hv : ‖v.1‖ ≤ ‖v‖ ∧ ‖v.2‖ ≤ ‖v‖ := norm_prod_le_iff.mp le_rfl
  have h₁ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hv.1
  have h₂ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hv.2
  rw [Real.norm_eq_abs,sq_abs] at h₂
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp
  rw [lift_norm_sq]
  nlinarith only [h₁,h₂,sq_nonneg ‖v‖]

private theorem scaled_point_line (q v : Ambient 2 × ℝ) (t : ℝ) :
    TaperedGenerator.scaledPoint (q+t • v).1 (q+t • v).2 =
      TaperedGenerator.scaledPoint q.1 q.2+(t/TaperedGenerator.epsilon) • liftDirection v := by
  apply WithLp.ofLp_injective
  funext k
  fin_cases k
  · change (q.1.ofLp 0+t*v.1.ofLp 0)/TaperedGenerator.epsilon =
      q.1.ofLp 0/TaperedGenerator.epsilon+(t/TaperedGenerator.epsilon)*v.1.ofLp 0
    field_simp [TaperedGenerator.epsilon_pos.ne']
  · change (q.1.ofLp 1+t*v.1.ofLp 1)/TaperedGenerator.epsilon =
      q.1.ofLp 1/TaperedGenerator.epsilon+(t/TaperedGenerator.epsilon)*v.1.ofLp 1
    field_simp [TaperedGenerator.epsilon_pos.ne']
  · change (q.2+t*v.2)/TaperedGenerator.epsilon+2 =
      q.2/TaperedGenerator.epsilon+2+(t/TaperedGenerator.epsilon)*v.2
    field_simp [TaperedGenerator.epsilon_pos.ne']
    ring

/-- The discrepancy that is multiplied by the horizontal cutoff. -/
noncomputable def scaledRemainder (q : Ambient 2 × ℝ) : ℝ :=
  TaperedGenerator.scaledG q.1 q.2-q.2

theorem scaledRemainder_contDiff : ContDiff ℝ 2 scaledRemainder :=
  TaperedGenerator.scaledG_contDiff.sub contDiff_snd

private theorem scaledRemainder_line_eq (q v : Ambient 2 × ℝ) :
    (fun t : ℝ => scaledRemainder (q+t • v)) = fun t =>
      TaperedGenerator.epsilon*(2-523/500+
        oscillation (TaperedGenerator.scaledPoint q.1 q.2+(t/TaperedGenerator.epsilon) • liftDirection v)) := by
  funext t
  unfold scaledRemainder TaperedGenerator.scaledG
  rw [scaled_point_line]
  let X := TaperedGenerator.scaledPoint q.1 q.2+
    (t/TaperedGenerator.epsilon) • liftDirection v
  have hz : X 2 = (q.2+t*v.2)/TaperedGenerator.epsilon+2 := by
    have h := congrArg (fun Y : Periodic.Space => Y 2) (scaled_point_line q v t)
    exact h.symm
  change TaperedGenerator.epsilon*Periodic.physicalG X-(q.2+t*v.2) =
    TaperedGenerator.epsilon*(2-523/500+oscillation X)
  change TaperedGenerator.epsilon*(X 2-523/500+oscillation X)-(q.2+t*v.2) = _
  rw [hz]
  field_simp [TaperedGenerator.epsilon_pos.ne']
  ring

private theorem scaledRemainder_line_iteratedDeriv (q v : Ambient 2 × ℝ) (n : ℕ)
    (hn : n ≤ 2) (hn₀ : 0 < n) :
    iteratedDeriv n (fun t : ℝ => scaledRemainder (q+t • v)) 0 =
      TaperedGenerator.epsilon*TaperedGenerator.epsilon⁻¹^n *
        iteratedDeriv n (fun t : ℝ => oscillation
          (TaperedGenerator.scaledPoint q.1 q.2+t • liftDirection v)) 0 := by
  let ε := TaperedGenerator.epsilon
  let f (t : ℝ) := oscillation (TaperedGenerator.scaledPoint q.1 q.2+t • liftDirection v)
  have hf : ContDiff ℝ n f :=
    (oscillation_line_contDiff _ _).of_le (by exact_mod_cast hn)
  rw [scaledRemainder_line_eq q v]
  change iteratedDeriv n (fun t : ℝ => ε*(2-523/500+f (t/ε))) 0 = _
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_const_add hn₀]
  have hArg : (fun t : ℝ => f (t/ε)) = fun t => f (ε⁻¹*t) := by
    funext t
    rw [div_eq_inv_mul]
  rw [hArg,iteratedDeriv_comp_const_mul hf]
  simp only [mul_zero]
  ring

theorem scaledRemainder_line_bounds (q v : Ambient 2 × ℝ)
    (hq : -2*TaperedGenerator.epsilon ≤ q.2) :
    |deriv (fun t : ℝ => scaledRemainder (q+t • v)) 0| ≤ 150*‖v‖ ∧
      |iteratedDeriv 2 (fun t : ℝ => scaledRemainder (q+t • v)) 0| ≤
        (4500/TaperedGenerator.epsilon)*‖v‖^2 := by
  let ε := TaperedGenerator.epsilon
  have hε : 0 < ε := TaperedGenerator.epsilon_pos
  let X := TaperedGenerator.scaledPoint q.1 q.2
  let W := liftDirection v
  have hX : 0 ≤ X 2 := by
    change 0 ≤ q.2/ε+2
    have h := div_le_div_of_nonneg_right hq hε.le
    have he : (-2*ε)/ε = -2 := mul_div_cancel_right₀ _ hε.ne'
    change (-2*ε)/ε ≤ q.2/ε at h
    linarith only [h,he]
  have hb := oscillation_line_bounds X W hX
  have inv_one : ε*ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
  have inv_two : ε*ε⁻¹^2 = ε⁻¹ := by
    rw [pow_two,← mul_assoc,inv_one,one_mul]
  constructor
  · rw [← iteratedDeriv_one,scaledRemainder_line_iteratedDeriv q v 1 (by decide) (by decide),
      iteratedDeriv_one,pow_one]
    change |(ε*ε⁻¹)*deriv (fun t : ℝ => oscillation (X+t • W)) 0| ≤ _
    rw [inv_one,one_mul]
    exact hb.1.trans ((mul_le_mul_of_nonneg_left (lift_norm_bound v) (by norm_num)).trans_eq (by ring))
  · rw [scaledRemainder_line_iteratedDeriv q v 2 (by decide) (by decide)]
    change |(ε*ε⁻¹^2)*iteratedDeriv 2 (fun t : ℝ => oscillation (X+t • W)) 0| ≤
      (4500/ε)*‖v‖^2
    rw [inv_two,abs_mul,abs_of_nonneg (inv_nonneg.mpr hε.le)]
    have hn := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mpr (lift_norm_bound v)
    calc
      _ ≤ ε⁻¹*(1125*‖W‖^2) := mul_le_mul_of_nonneg_left hb.2 (inv_nonneg.mpr hε.le)
      _ ≤ ε⁻¹*(1125*(2*‖v‖)^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (by norm_num)) (inv_nonneg.mpr hε.le)
      _ = _ := by rw [div_eq_mul_inv]; ring


private theorem field_hessian_le_of_scaled_remainder (q v : Ambient 2 × ℝ)
    (hq : -2*TaperedGenerator.epsilon ≤ q.2) {B : ℝ}
    (hR₂ : |iteratedDeriv 2 (fun t : ℝ ↦ scaledRemainder (q+t • v)) 0| ≤ B*‖v‖^2) :
    |iteratedFDeriv ℝ 2 (fun p : Ambient 2 × ℝ => TaperedGenerator.field p.1 p.2) q ![v,v]| ≤
      ((128/TaperedGenerator.width^2)*(6*TaperedGenerator.epsilon) +
        2*(4/TaperedGenerator.width)*150 + B)*‖v‖^2 := by
  let w := TaperedGenerator.width
  let ε := TaperedGenerator.epsilon
  let C (t : ℝ) := TaperedGenerator.cutoff (q.1+t • v.1)
  let R (t : ℝ) := scaledRemainder (q+t • v)
  have hw : 0 < w := TaperedGenerator.width_pos
  have hC : ContDiff ℝ 2 C := TaperedGenerator.cutoff_contDiff.comp (affine_line_contDiff _ _)
  have hR : ContDiff ℝ 2 R := scaledRemainder_contDiff.comp (affine_line_contDiff _ _)
  have hn : ‖v.1‖ ≤ ‖v‖ := (norm_prod_le_iff.mp le_rfl).1
  have hC0 : |C 0| ≤ 1 := by
    have hh := TaperedGenerator.cutoff_bounds q.1
    simpa only [C,zero_smul,add_zero,abs_of_nonneg hh.1] using hh.2
  have hC1 : |deriv C 0| ≤ (4/w)*‖v‖ := by
    have he : deriv C 0 = fderiv ℝ TaperedGenerator.cutoff q.1 v.1 := by
      simpa only [C,zero_smul,add_zero] using line_first TaperedGenerator.cutoff_contDiff q.1 v.1 0
    rw [he,← Real.norm_eq_abs]
    calc
      _ ≤ ‖fderiv ℝ TaperedGenerator.cutoff q.1‖*‖v.1‖ := (fderiv ℝ _ _).le_opNorm _
      _ ≤ ((15/4)/w)*‖v.1‖ := mul_le_mul_of_nonneg_right
        (TaperedGenerator.cutoff_fderiv_bound _) (norm_nonneg _)
      _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right (by norm_num) hw.le) hn
        (norm_nonneg _) (div_nonneg (by norm_num) hw.le)
  have hC2 : |iteratedDeriv 2 C 0| ≤ (128/w^2)*‖v‖^2 :=
    (cutoff_second_line q.1 v.1).trans (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hn)
      (div_nonneg (by norm_num) (sq_nonneg _)))
  have hR0 : |R 0| ≤ 6*ε := by
    simpa only [R,scaledRemainder,zero_smul,add_zero] using TaperedGenerator.scaledG_sub_height_bound q.1 hq
  have hRs := scaledRemainder_line_bounds q v hq
  have hCR := abs_second_mul_le hC hR hC0 hC1 hC2 hR0 hRs.1 hR₂
  have hField : (fun t : ℝ => TaperedGenerator.field (q+t • v).1 (q+t • v).2) =
      (fun t => (q.2+t*v.2)+C t*R t) := rfl
  have hAff : ContDiff ℝ 2 (fun t : ℝ => q.2+t*v.2) := by fun_prop
  have hA0 : iteratedDeriv 2 (fun t : ℝ => q.2+t*v.2) 0 = 0 := by
    have he : (fun t : ℝ => q.2+t*v.2) = fun t => q.2+v.2*t := by funext t; ring
    rw [he,iteratedDeriv_const_add (by decide),iteratedDeriv_const_mul_field]
    simp [iteratedDeriv_fun_id_zero]
  have hEq : iteratedFDeriv ℝ 2 (fun p : Ambient 2 × ℝ => TaperedGenerator.field p.1 p.2) q ![v,v] =
      iteratedDeriv 2 (fun t => C t*R t) 0 := by
    have he := line_second TaperedGenerator.field_contDiff q v 0
    rw [zero_smul,add_zero,hField,iteratedDeriv_fun_add hAff.contDiffAt
      (hC.mul hR).contDiffAt,hA0,zero_add] at he
    exact he.symm
  rw [hEq]
  convert hCR using 1
  ring

/-- Coarse global Hessian bound on the portion of the actual tapered field
above the bottom of the published cap. -/
theorem field_hessian_bound (q v : Ambient 2 × ℝ)
    (hq : -2*TaperedGenerator.epsilon ≤ q.2) :
    |iteratedFDeriv ℝ 2 (fun p : Ambient 2 × ℝ => TaperedGenerator.field p.1 p.2) q ![v,v]| ≤
      (2^17/TaperedGenerator.epsilon)*‖v‖^2 := by
  refine (field_hessian_le_of_scaled_remainder q v hq (scaledRemainder_line_bounds q v hq).2).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  norm_num [TaperedGenerator.width,TaperedGenerator.epsilon,Certificate.w,Certificate.eps]

theorem taperRoot_hessian_bound {T : Periodic.Phase → ℝ}
    (h : TaperedGenerator.PeriodicGraphData T) (hT : Continuous T)
    (hL : ∀ x, ‖fderiv ℝ (TaperedGenerator.taperRoot h) x‖ ≤ (4/5:ℝ))
    (hV : ∀ x, (1/8:ℝ) ≤ TaperedGenerator.fieldVertical x (TaperedGenerator.taperRoot h x)) :
    DiagonalHessianBound (TaperedGenerator.taperRoot h) (2^20/TaperedGenerator.epsilon) := by
  have hh := taperRoot_hessian_from_field h hT hL hV
    (M := (2^17/TaperedGenerator.epsilon))
    (div_nonneg (by positivity) TaperedGenerator.epsilon_pos.le)
    (fun x w => field_hessian_bound (x,TaperedGenerator.taperRoot h x) w
      (TaperedGenerator.taperRoot_depth h x).1)
  have hc : 8*(2^17/TaperedGenerator.epsilon) = 2^20/TaperedGenerator.epsilon := by
    norm_num [div_eq_mul_inv]
    ring
  simpa only [hc] using hh

/-- The actual tapered profile has the coarse Hessian bound using the
periodic height and boundary jet estimates already used for its slope. -/
theorem taper_hessian_from_phase_jet {T : Periodic.Phase → ℝ}
    (hT : Continuous T) (hTper : PeriodicPropagation.PhasePeriodic T)
    (hRange : ∀ p, T p ∈ Icc (0:ℝ) 2)
    (hRoot : ∀ p, Periodic.G p (T p) = 0)
    (hVertical : ∀ p, (1/8:ℝ) ≤ Periodic.vertical p (T p))
    (hRatio : ∀ p, (Periodic.phaseU p (T p)-Periodic.phaseV p (T p)/2)^2+
      (3/4:ℝ)*Periodic.phaseV p (T p)^2 ≤ ((79/100:ℝ)*Periodic.vertical p (T p))^2) :
    DiagonalHessianBound
      (TaperedGenerator.taperRoot (PeriodicPropagation.taper_data_of_boundary hT hTper hRange hRoot hVertical))
      (2^20/TaperedGenerator.epsilon) := by
  let h := PeriodicPropagation.taper_data_of_boundary hT hTper hRange hRoot hVertical
  apply taperRoot_hessian_bound h hT
    (PeriodicPropagation.taper_slope_from_phase_jet hT hTper hRange hRoot hVertical hRatio)
  intro x
  let z := TaperedGenerator.taperRoot h x
  have hz : T (TaperedGenerator.scaledPhase x) ≤ z/TaperedGenerator.epsilon+2 := by
    have hbase := (TaperedGenerator.taperRoot_spec h x).1.1
    have hh := div_le_div_of_nonneg_right hbase TaperedGenerator.epsilon_pos.le
    have he := TaperedGenerator.lowerRoot_unscale T x
    linarith only [hh,he]
  have hv := PeriodicPropagation.vertical_one_eighth_above_graph hT hTper
    (fun p => (hRange p).1) hVertical (TaperedGenerator.scaledPhase x) _ hz
  simpa only [min_eq_right (by norm_num : (1/8:ℝ) ≤ 1)] using
    TaperedGenerator.fieldVertical_lower x z hv

/-- The published 13/16 slope bound holds on every marked right triangle
formed by rounding the actual tapered graph from the periodic phase jet. -/
theorem r42_rounded_triangle_slope_from_phase_jet {T : Periodic.Phase → ℝ}
    (hT : Continuous T) (hTper : PeriodicPropagation.PhasePeriodic T)
    (hRange : ∀ p, T p ∈ Icc (0:ℝ) 2)
    (hRoot : ∀ p, Periodic.G p (T p) = 0)
    (hVertical : ∀ p, (1/8:ℝ) ≤ Periodic.vertical p (T p))
    (hRatio : ∀ p, (Periodic.phaseU p (T p)-Periodic.phaseV p (T p)/2)^2+
      (3/4:ℝ)*Periodic.phaseV p (T p)^2 ≤ ((79/100:ℝ)*Periodic.vertical p (T p))^2)
    (i : TriangleIndex) (x y : Ambient 2) :
    let h := PeriodicPropagation.taper_data_of_boundary hT hTper hRange hRoot hVertical
    let H := roundedNodeHeight (TaperedGenerator.taperRoot h)
    |triangleHeight H i x-triangleHeight H i y| ≤ (13/16:ℝ)*dist x y := by
  let h := PeriodicPropagation.taper_data_of_boundary hT hTper hRange hRoot hVertical
  have hs := r42_triangle_slope (TaperedGenerator.taperRoot_contDiff h hT)
    (fun x => (TaperedGenerator.taperRoot_depth h x).2)
    (PeriodicPropagation.taper_slope_from_phase_jet hT hTper hRange hRoot hVertical hRatio)
    (taper_hessian_from_phase_jet hT hTper hRange hRoot hVertical hRatio) i x y
  convert hs using 1
  norm_num [Certificate.slope]


/-- For a real C² function on the Euclidean plane the directional Hessian
bound is also an operator norm bound. -/
theorem hessian_norm_of_diagonal {f : Ambient 2 → ℝ} (hf : ContDiff ℝ 2 f)
    {H : ℝ} (hH : 0 ≤ H) (hdiag : DiagonalHessianBound f H) (x : Ambient 2) :
    ‖iteratedFDeriv ℝ 2 f x‖ ≤ H := by
  let B := fderiv ℝ (fderiv ℝ f) x
  have hSym (u v : Ambient 2) : B u v = B v u :=
    (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq u v
  have hQ (u : Ambient 2) : |B u u| ≤ H*‖u‖^2 := by
    have hh := hdiag x u
    rw [iteratedFDeriv_two_apply] at hh
    exact hh
  have hUnit (u v : Ambient 2) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
      |B u v| ≤ H := by
    have hPol : 4*B u v = B (u+v) (u+v)-B (u-v) (u-v) := by
      simp only [map_add,map_sub,add_apply,sub_apply,hSym v u]
      ring
    have hpar : ‖u+v‖^2+‖u-v‖^2 = 4 := by
      rw [norm_add_sq_real,norm_sub_sq_real,hu,hv]
      ring
    have hm := abs_add_le (B (u+v) (u+v)) (-B (u-v) (u-v))
    simp only [← sub_eq_add_neg,abs_neg,← hPol,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at hm
    have hb := add_le_add (hQ (u+v)) (hQ (u-v))
    have ht : H*‖u+v‖^2+H*‖u-v‖^2 = 4*H := by
      rw [← mul_add,hpar,mul_comm]
    linarith only [hm,hb,ht]
  have hB (u v : Ambient 2) : |B u v| ≤ H*‖u‖*‖v‖ := by
    by_cases hu : u = 0
    · simp [hu,B]
    by_cases hv : v = 0
    · simp [hv,B]
    have hu₀ : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hv₀ : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let U := ‖u‖⁻¹ • u
    let V := ‖v‖⁻¹ • v
    have hu₁ : ‖U‖ = 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hu₀.le),inv_mul_cancel₀ hu₀.ne']
    have hv₁ : ‖V‖ = 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hv₀.le),inv_mul_cancel₀ hv₀.ne']
    have he₁ : u = ‖u‖ • U := by dsimp only [U]; rw [smul_smul,mul_inv_cancel₀ hu₀.ne',one_smul]
    have he₂ : v = ‖v‖ • V := by dsimp only [V]; rw [smul_smul,mul_inv_cancel₀ hv₀.ne',one_smul]
    have he : B u v = (‖u‖*‖v‖)*B U V := calc
      _ = B (‖u‖ • U) (‖v‖ • V) := congrArg₂ (fun a b => B a b) he₁ he₂
      _ = _ := by simp only [map_smul,smul_apply,smul_eq_mul]; ring
    rw [he,abs_mul,abs_of_nonneg (mul_nonneg hu₀.le hv₀.le)]
    exact (mul_le_mul_of_nonneg_left (hUnit U V hu₁ hv₁) (mul_nonneg hu₀.le hv₀.le)).trans_eq (by ring)
  apply ContinuousMultilinearMap.opNorm_le_bound hH
  intro m
  rw [iteratedFDeriv_two_apply,Fin.prod_univ_two,Real.norm_eq_abs,← mul_assoc]
  exact hB (m 0) (m 1)

theorem taperRoot_hessian_operator_bound {T : Periodic.Phase → ℝ}
    (h : TaperedGenerator.PeriodicGraphData T) (hT : Continuous T)
    (hL : ∀ x, ‖fderiv ℝ (TaperedGenerator.taperRoot h) x‖ ≤ (4/5:ℝ))
    (hV : ∀ x, (1/8:ℝ) ≤ TaperedGenerator.fieldVertical x (TaperedGenerator.taperRoot h x))
    (x : Ambient 2) :
    ‖iteratedFDeriv ℝ 2 (TaperedGenerator.taperRoot h) x‖ ≤ 2^20/TaperedGenerator.epsilon :=
  hessian_norm_of_diagonal (TaperedGenerator.taperRoot_contDiff h hT)
    (div_nonneg (by positivity) TaperedGenerator.epsilon_pos.le)
    (taperRoot_hessian_bound h hT hL hV) x


theorem r42_profile_slope_from_phase_jet {T : Periodic.Phase → ℝ}
    (hT : Continuous T) (hTper : PeriodicPropagation.PhasePeriodic T)
    (hRange : ∀ p, T p ∈ Icc (0:ℝ) 2)
    (hRoot : ∀ p, Periodic.G p (T p) = 0)
    (hVertical : ∀ p, (1/8:ℝ) ≤ Periodic.vertical p (T p))
    (hRatio : ∀ p, (Periodic.phaseU p (T p)-Periodic.phaseV p (T p)/2)^2+
      (3/4:ℝ)*Periodic.phaseV p (T p)^2 ≤ ((79/100:ℝ)*Periodic.vertical p (T p))^2)
    (i : TriangleIndex) {x y : Ambient 2} (hx : x ∈ triangleCell i) (hy : y ∈ triangleCell i) :
    let h := PeriodicPropagation.taper_data_of_boundary hT hTper hRange hRoot hVertical
    |(TaperedGenerator.profile h).height x-(TaperedGenerator.profile h).height y| ≤
      (13/16:ℝ)*dist x y := by
  let h := PeriodicPropagation.taper_data_of_boundary hT hTper hRange hRoot hVertical
  have H (z : Ambient 2) (hz : z ∈ triangleCell i) : (TaperedGenerator.profile h).height z =
      triangleHeight (roundedNodeHeight (TaperedGenerator.taperRoot h)) i z :=
    roundedProfile_height_triangle _ _ _ hz
  change |(TaperedGenerator.profile h).height x-(TaperedGenerator.profile h).height y| ≤ _
  rw [H x hx,H y hy]
  exact r42_rounded_triangle_slope_from_phase_jet hT hTper hRange hRoot hVertical hRatio i x y


private theorem r42_mode_second_bound {m : ℕ} {k : ℤ × ℤ}
    (hk : k ∈ Periodic.modes m) (X W : Periodic.Space) (hX : 0 ≤ X 2) :
    |iteratedDeriv 2 (fun t : ℝ ↦ Periodic.physicalMode k m (X + t • W)) 0| ≤
      4 * m * ‖W‖^2 := by
  let a := -Real.sqrt (m : ℝ) * X 2
  let b := -Real.sqrt (m : ℝ) * W 2
  let c := Periodic.waveX k * X 0 + Periodic.waveY k * X 1
  let d := Periodic.waveX k * W 0 + Periodic.waveY k * W 1
  let C := Real.sqrt (m : ℝ) * ‖W‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcoord : |W 2| ≤ ‖W‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le W (2 : Fin 3)
  have hb : |b| ≤ C := by
    dsimp only [b, C]
    rw [abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left hcoord (Real.sqrt_nonneg _)
  have hwave := Periodic.wave_norm_sq k
  rw [(Finset.mem_filter.mp hk).2.2, Int.cast_natCast] at hwave
  have hW : W 0 ^ 2 + W 1 ^ 2 ≤ ‖W‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    linarith only [sq_nonneg (W 2)]
  have hcs : d ^ 2 ≤ (Periodic.waveX k ^ 2 + Periodic.waveY k ^ 2) *
      (W 0 ^ 2 + W 1 ^ 2) := by
    dsimp only [d]
    nlinarith only [sq_nonneg (Periodic.waveX k * W 1 - Periodic.waveY k * W 0)]
  have hd : |d| ≤ C := by
    apply (sq_le_sq₀ (abs_nonneg _) hC).mp
    rw [sq_abs, show C ^ 2 = (m : ℝ) * ‖W‖ ^ 2 by
      dsimp only [C]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]]
    rw [hwave] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg _))
  have he : (fun t : ℝ ↦ Periodic.physicalMode k m (X + t • W)) =
      (fun t : ℝ ↦ Real.exp (a + t * b) * Real.cos (c + t * d)) := by
    funext t
    simp only [Periodic.physicalMode, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, a, b, c, d]
    congr 2 <;> ring
  have hB := (exp_cos_affine_bounds a b c d
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _)) hX)).2
  rw [he]
  calc
    _ ≤ (|b| + |d|)^2 := hB.trans_eq (by ring)
    _ ≤ (2 * C)^2 := pow_le_pow_left₀ (by positivity) (by linarith only [hb, hd]) 2
    _ = _ := by dsimp only [C]; rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring

private theorem r42_second_spectral_mass :
    (∑ m ∈ Periodic.shells, ∑ _k ∈ Periodic.modes m, |Periodic.weight m| * (m : ℝ)) ≤ 24 := by
  have he (m : ℕ) (hm : m ∈ Periodic.shells) :
      (∑ _k ∈ Periodic.modes m, |Periodic.weight m| * (m : ℝ)) =
        |(Periodic.numerator m : ℝ)| / 10000000 * m := by
    rw [← Finset.sum_mul]
    have hc : (0 : ℝ) < (Periodic.modes m).card := by
      have hc' : 0 < (Periodic.modes m).card := by
        simp only [Periodic.shells, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact_mod_cast hc'
    rw [Finset.sum_const,nsmul_eq_mul,Periodic.weight,abs_div,abs_div,
      abs_of_pos hc,abs_of_pos (by norm_num : (0:ℝ)<10000000)]
    field_simp [hc.ne']
  rw [Finset.sum_congr rfl he]
  norm_num [Periodic.shells, Periodic.numerator, Finset.sum_insert]

private theorem r42_oscillation_second_sharp (X W : Periodic.Space) (hX : 0 ≤ X 2) :
    |iteratedDeriv 2 (fun t : ℝ ↦ oscillation (X + t • W)) 0| ≤ 96 * ‖W‖^2 := by
  rw [oscillation_iteratedDeriv_eq X W 2 (by decide)]
  calc
    _ ≤ ∑ m ∈ Periodic.shells, |∑ k ∈ Periodic.modes m, Periodic.weight m *
          iteratedDeriv 2 (fun t : ℝ ↦ Periodic.physicalMode k m (X + t • W)) 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Periodic.shells, ∑ k ∈ Periodic.modes m,
        |Periodic.weight m| * (4 * m * ‖W‖^2) := by
      apply Finset.sum_le_sum
      intro m _
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro k hk
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (r42_mode_second_bound hk X W hX) (abs_nonneg _)
    _ = (∑ m ∈ Periodic.shells, ∑ _k ∈ Periodic.modes m, |Periodic.weight m| * (m : ℝ)) *
        (4 * ‖W‖^2) := by
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right r42_second_spectral_mass (by positivity)).trans_eq (by ring)

/-- Sharpened directional Hessian of the actual normalized Fourier remainder
on the region used by the physical cap. -/
theorem r42_scaledRemainder_second_bound (q v : Ambient 2 × ℝ)
    (hq : -2*TaperedGenerator.epsilon ≤ q.2) :
    |iteratedDeriv 2 (fun t : ℝ ↦ scaledRemainder (q+t • v)) 0| ≤
      (384/TaperedGenerator.epsilon)*‖v‖^2 := by
  let ε := TaperedGenerator.epsilon
  have hε : 0 < ε := TaperedGenerator.epsilon_pos
  let X := TaperedGenerator.scaledPoint q.1 q.2
  let W := liftDirection v
  have hX : 0 ≤ X 2 := by
    change 0 ≤ q.2/ε+2
    have h := div_le_div_of_nonneg_right hq hε.le
    have he : (-2*ε)/ε = -2 := mul_div_cancel_right₀ _ hε.ne'
    change (-2*ε)/ε ≤ q.2/ε at h
    linarith only [h, he]
  have inv_one : ε*ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
  have inv_two : ε*ε⁻¹^2 = ε⁻¹ := by rw [pow_two,← mul_assoc,inv_one,one_mul]
  rw [scaledRemainder_line_iteratedDeriv q v 2 (by decide) (by decide)]
  change |(ε*ε⁻¹^2)*iteratedDeriv 2 (fun t : ℝ ↦ oscillation (X+t • W)) 0| ≤ _
  rw [inv_two,abs_mul,abs_of_nonneg (inv_nonneg.mpr hε.le)]
  have hn := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mpr (lift_norm_bound v)
  calc
    _ ≤ ε⁻¹*(96*‖W‖^2) := mul_le_mul_of_nonneg_left (r42_oscillation_second_sharp X W hX) (inv_nonneg.mpr hε.le)
    _ ≤ ε⁻¹*(96*(2*‖v‖)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (by norm_num)) (inv_nonneg.mpr hε.le)
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- The physical cutoff and actual Fourier coefficients yield the sharper
field Hessian bound needed for the R42 reflected trace. -/
theorem r42_field_hessian_bound (q v : Ambient 2 × ℝ)
    (hq : -2*TaperedGenerator.epsilon ≤ q.2) :
    |iteratedFDeriv ℝ 2 (fun p : Ambient 2 × ℝ ↦ TaperedGenerator.field p.1 p.2) q ![v,v]| ≤
      (2^9/TaperedGenerator.epsilon)*‖v‖^2 := by
  refine (field_hessian_le_of_scaled_remainder q v hq (r42_scaledRemainder_second_bound q v hq)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  norm_num [TaperedGenerator.width, TaperedGenerator.epsilon, Certificate.w, Certificate.eps]

/-- Sharp tapered-root Hessian using the certified vertical and slope bounds. -/
theorem r42_taperRoot_hessian_bound {T : Periodic.Phase → ℝ}
    (h : TaperedGenerator.PeriodicGraphData T) (hT : Continuous T)
    (hL : ∀ x, ‖fderiv ℝ (TaperedGenerator.taperRoot h) x‖ ≤ (4/5:ℝ))
    (hV : ∀ x, (1/8:ℝ) ≤ TaperedGenerator.fieldVertical x (TaperedGenerator.taperRoot h x)) :
    DiagonalHessianBound (TaperedGenerator.taperRoot h) (2^12/TaperedGenerator.epsilon) := by
  have hh := taperRoot_hessian_from_field h hT hL hV
    (M := (2^9/TaperedGenerator.epsilon))
    (div_nonneg (by positivity) TaperedGenerator.epsilon_pos.le)
    (fun x w => r42_field_hessian_bound (x,TaperedGenerator.taperRoot h x) w
      (TaperedGenerator.taperRoot_depth h x).1)
  have hc : 8 * (2^9/TaperedGenerator.epsilon) = 2^12/TaperedGenerator.epsilon := by
    rw [div_eq_mul_inv, ← mul_assoc, div_eq_mul_inv]
    norm_num
  simpa only [hc] using hh

#print axioms r42_scaledRemainder_second_bound
#print axioms r42_field_hessian_bound
#print axioms r42_taperRoot_hessian_bound

end ABG4.FacetSlopes
