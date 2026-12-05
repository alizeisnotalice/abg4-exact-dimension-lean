module

public import ABG4.FacetSlopes
public import ABG4.RellichPhysicalAffineSeams

@[expose] public section

namespace ABG4.Rellich

open ABG4.FacetSlopes ABG4.PhysicalStage ABG4.RoundedGenerator
open Filter Function Harmonic MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

private theorem taylor_segment {f : Ambient 2 → ℝ} (hf : ContDiff ℝ 2 f)
    {H : ℝ} (hH : DiagonalHessianBound f H) (x y : Ambient 2) :
    |f y - f x - fderiv ℝ f x (y - x)| ≤ H * ‖y - x‖^2 / 2 := by
  let v := y - x
  let g (t : ℝ) := f (x + t • v)
  have hg : ContDiff ℝ 2 g :=
    hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hg' : HasDerivAt g (fderiv ℝ f x v) 0 := by
    have hl : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hd := (hf.differentiable (by norm_num) (x + (0 : ℝ) • v)).hasFDerivAt
    have he := hd.comp_hasDerivAt 0 hl
    change HasDerivAt (f ∘ fun t : ℝ ↦ x + t • v) (fderiv ℝ f x v) 0
    simpa only [zero_smul, add_zero] using he
  obtain ⟨t, _, ht⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1)
    (by norm_num : (0 : ℝ) ≠ 1) hg.contDiffOn
  have hU : UniqueDiffOn ℝ (uIcc (0 : ℝ) 1) := uniqueDiffOn_uIcc (by norm_num)
  have h0 : (0 : ℝ) ∈ uIcc 0 1 := left_mem_uIcc
  have hD : iteratedDerivWithin 1 g (uIcc 0 1) 0 = fderiv ℝ f x v := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hU (hg.contDiffAt.of_le (by norm_num)) h0,
      iteratedDeriv_one, hg'.deriv]
  rw [show (1 : ℕ) = 0 + 1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval, hD] at ht
  norm_num [smul_eq_mul, g, v] at ht
  have hs : |iteratedDeriv 2 g t| ≤ H * ‖v‖^2 := by
    change |iteratedDeriv 2 (fun s : ℝ ↦ f (x + s • v)) t| ≤ _
    rw [line_second hf]
    exact hH (x + t • v) v
  rwa [show f y - f x - fderiv ℝ f x (y - x) = iteratedDeriv 2 g t / 2 by
      change _ = iteratedDeriv 2 (fun t : ℝ ↦ f (x + t • (y - x))) t / 2
      rw [map_sub]
      linarith only [ht],
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]

private theorem triangle_dist_sq_le {i : TriangleIndex} {x y : Ambient 2}
    (hx : x ∈ triangleCell i) (hy : y ∈ triangleCell i) :
    ‖y - x‖^2 ≤ 2 * tau^2 := by
  have hcoord (k : Fin 2) (j : Fin meshSize)
      (hxk : cellCoordinate k j x ∈ Icc (0 : ℝ) 1)
      (hyk : cellCoordinate k j y ∈ Icc (0 : ℝ) 1) :
      |(y - x).ofLp k| ≤ tau := by
    have heq : (y - x).ofLp k =
        tau * (cellCoordinate k j y - cellCoordinate k j x) := by
      simp only [WithLp.ofLp_sub, Pi.sub_apply, cellCoordinate_apply, meshCoordinate_apply]
      field_simp [tau_positive.ne']
      ring
    rw [heq, abs_mul, abs_of_pos tau_positive]
    exact mul_le_of_le_one_right tau_positive.le
      (abs_le.mpr ⟨by linarith only [hyk.1, hxk.2], by linarith only [hyk.2, hxk.1]⟩)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h0 := pow_le_pow_left₀ (abs_nonneg _) (hcoord 0 i.1 hx.1 hy.1) 2
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (hcoord 1 i.2.1 hx.2.1 hy.2.1) 2
  rw [sq_abs] at h0 h1
  linarith only [h0, h1]

private def triangleNode (i : TriangleIndex) (k : Fin 3) : NodeIndex :=
  if k = 0 then (i.1.castSucc, i.2.1.castSucc)
  else if k = 2 then (i.1.succ, i.2.1.succ)
  else if i.2.2 then (i.1.succ, i.2.1.castSucc)
  else (i.1.castSucc, i.2.1.succ)

private theorem node_triangleNode (i : TriangleIndex) (k : Fin 3) :
    node (triangleNode i k) = triangleVertex i k := by
  rcases i with ⟨i,j,b⟩
  cases b <;> fin_cases k <;> simp [triangleNode, triangleVertex]

private theorem triangleHeight_vertex (h : NodeIndex → ℝ) (i : TriangleIndex) (k : Fin 3) :
    triangleHeight h i (triangleVertex i k) = h (triangleNode i k) := by
  rw [← interpolant_eq_triangle h (triangleVertex_mem i k), ← node_triangleNode,
    interpolant_node]

/-- Actual upward-rounded height versus the smooth input, on a closed R42 triangle. -/
theorem roundedTriangle_height_error {f : Ambient 2 → ℝ} (hf : ContDiff ℝ 2 f)
    (hf₀ : ∀ x, f x ≤ 0) {H : ℝ} (hH₀ : 0 ≤ H) (hH : DiagonalHessianBound f H)
    {i : TriangleIndex} {x : Ambient 2} (hx : x ∈ triangleCell i) :
    |triangleHeight (roundedNodeHeight f) i x - f x| ≤ H * tau^2 + quantum := by
  let T : Ambient 2 →ᵃ[ℝ] ℝ :=
    (fderiv ℝ f x).toLinearMap.toAffineMap +
      AffineMap.const ℝ (Ambient 2) (f x - fderiv ℝ f x x)
  let J := triangleHeight (roundedNodeHeight f) i - T
  let B : ℝ := H * tau^2 + quantum
  have hT (y : Ambient 2) : T y = f x + fderiv ℝ f x (y - x) := by
    change fderiv ℝ f x y + (f x - fderiv ℝ f x x) = _
    rw [map_sub]
    ring
  have hConv : Convex ℝ (J ⁻¹' Icc (-B) B) := (convex_Icc (𝕜 := ℝ) (-B) B).affine_preimage J
  have hSub : range (triangleVertex i) ⊆ J ⁻¹' Icc (-B) B := by
    rintro y ⟨k, rfl⟩
    let y := triangleVertex i k
    let n := triangleNode i k
    have hy : y ∈ triangleCell i := triangleVertex_mem i k
    have hdist := triangle_dist_sq_le hx hy
    have he : |f y - f x - fderiv ℝ f x (y - x)| ≤ H * tau^2 :=
      (taylor_segment hf hH x y).trans (by nlinarith only [mul_le_mul_of_nonneg_left hdist hH₀])
    have hR := roundedNodeHeight_bounds f n (hf₀ _)
    have hn : node n = y := node_triangleNode i k
    rw [hn] at hR
    have ha : |roundedNodeHeight f n - f y| ≤ quantum := by
      rw [abs_of_nonneg (sub_nonneg.mpr hR.1)]
      unfold quantum
      linarith only [hR.2.1]
    change J y ∈ Icc (-B) B
    apply abs_le.mp
    change |triangleHeight (roundedNodeHeight f) i (triangleVertex i k) - T y| ≤ B
    rw [triangleHeight_vertex, hT]
    calc
      _ = |(roundedNodeHeight f n - f y) + (f y - f x - fderiv ℝ f x (y - x))| := by
        congr 1
        ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith only [ha, he])
  have hxJ := convexHull_min hSub hConv (triangleCell_eq_convexHull i ▸ hx)
  have ht := abs_le.mpr (show J x ∈ Icc (-B) B from hxJ)
  change |triangleHeight _ _ _ - T x| ≤ _ at ht
  simpa only [hT, sub_self, map_zero, add_zero] using ht

private abbrev planeBasis := EuclideanSpace.basisFun (Fin 2) ℝ

private def triangleEdge (i : TriangleIndex) (k : Fin 2) : Fin 3 × Fin 3 :=
  if (k = 0) = (i.2.2 = true) then (0, 1) else (1, 2)

private theorem triangleEdge_step (i : TriangleIndex) (k : Fin 2) :
    triangleVertex i (triangleEdge i k).2 =
      triangleVertex i (triangleEdge i k).1 + tau • planeBasis k := by
  have hstep (j : ℕ) :
      (r42MeshAxis (j + 1) : ℝ) = (r42MeshAxis j : ℝ) + tau := by
    have h := congrArg (fun r : ℚ ↦ (r : ℝ)) (r42_meshAxis_step j)
    rw [Rat.cast_sub] at h
    change (r42MeshAxis (j + 1) : ℝ) - (r42MeshAxis j : ℝ) = tau at h
    linarith only [h]
  rcases i with ⟨i,j,b⟩
  apply WithLp.ofLp_injective
  funext l
  cases b <;> fin_cases k <;> fin_cases l <;>
    norm_num [triangleEdge, triangleVertex, Fin.val_succ, hstep, EuclideanSpace.basisFun_apply,
      EuclideanSpace.single, WithLp.ofLp_add, WithLp.ofLp_smul, smul_eq_mul] <;>
    dsimp only <;> simp [Fin.val_succ, hstep]

/-- The horizontal derivative of the actual upward-rounded affine interpolant
differs from the smooth derivative by at most the two Taylor errors and one
rounding quantum per grid edge. -/
theorem roundedTriangle_fderiv_error {f : Ambient 2 → ℝ} (hf : ContDiff ℝ 2 f)
    (hf₀ : ∀ x, f x ≤ 0) {H : ℝ} (hH₀ : 0 ≤ H) (hH : DiagonalHessianBound f H)
    {i : TriangleIndex} {x : Ambient 2} (hx : x ∈ triangleCell i) :
    ‖(triangleHeight (roundedNodeHeight f) i).linear.toContinuousLinearMap -
        fderiv ℝ f x‖ ≤ 3 * H * tau + 3 * quantum / (2 * tau) := by
  let A := triangleHeight (roundedNodeHeight f) i
  let K := A.linear.toContinuousLinearMap - fderiv ℝ f x
  let E (y : Ambient 2) := f y - f x - fderiv ℝ f x (y - x)
  let C : ℝ := 2 * H * tau + quantum / tau
  have hC : 0 ≤ C :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hH₀) tau_positive.le)
      (div_nonneg quantum_nonneg tau_positive.le)
  have hE (k : Fin 3) : |E (triangleVertex i k)| ≤ H * tau^2 := by
    have hdist := triangle_dist_sq_le hx (triangleVertex_mem i k)
    exact (taylor_segment hf hH _ _).trans (by
      nlinarith only [mul_le_mul_of_nonneg_left hdist hH₀])
  have hcoord (k : Fin 2) : |K (planeBasis k)| ≤ C := by
    let a := (triangleEdge i k).1
    let b := (triangleEdge i k).2
    let u := triangleVertex i a
    let v := triangleVertex i b
    let na := triangleNode i a
    let nb := triangleNode i b
    let r := (roundedNodeHeight f nb - f v) - (roundedNodeHeight f na - f u)
    have hStep : v = u + tau • planeBasis k := triangleEdge_step i k
    have hR : |r| ≤ quantum := by
      have ha := roundedNodeHeight_bounds f na (hf₀ _)
      have hb := roundedNodeHeight_bounds f nb (hf₀ _)
      have hna : node na = u := node_triangleNode i a
      have hnb : node nb = v := node_triangleNode i b
      rw [hna] at ha
      rw [hnb] at hb
      apply abs_le.mpr
      dsimp only [r, quantum]
      exact ⟨by linarith only [ha.1, ha.2.1, hb.1, hb.2.1],
        by linarith only [ha.1, ha.2.1, hb.1, hb.2.1]⟩
    have hA : A v - A u = tau * A.linear.toContinuousLinearMap (planeBasis k) := by
      have he := A.map_vadd u (tau • planeBasis k)
      change A (tau • planeBasis k + u) = A.linear (tau • planeBasis k) + A u at he
      rw [add_comm (tau • planeBasis k) u, ← hStep, map_smul, smul_eq_mul] at he
      change A v = tau * A.linear.toContinuousLinearMap (planeBasis k) + A u at he
      linarith only [he]
    have hD : fderiv ℝ f x (v - x) - fderiv ℝ f x (u - x) =
        tau * fderiv ℝ f x (planeBasis k) := by
      rw [← map_sub, sub_sub_sub_cancel_right, hStep, add_sub_cancel_left, map_smul, smul_eq_mul]
    have ha : A u = roundedNodeHeight f na := triangleHeight_vertex _ i a
    have hb : A v = roundedNodeHeight f nb := triangleHeight_vertex _ i b
    have hKid : K (planeBasis k) * tau = E v - E u + r := by
      change (A.linear.toContinuousLinearMap (planeBasis k) - fderiv ℝ f x (planeBasis k)) *
        tau = _
      dsimp only [E, r]
      linarith only [hA, hD, ha, hb]
    have hbnd : |E v - E u + r| ≤ 2 * H * tau^2 + quantum := calc
      _ ≤ |E v - E u| + |r| := abs_add_le _ _
      _ ≤ (|E v| + |E u|) + |r| := add_le_add_left (abs_sub _ _) _
      _ ≤ _ := by linarith only [hE a, hE b, hR]
    rw [← hKid, abs_mul, abs_of_pos tau_positive] at hbnd
    change |K (planeBasis k)| ≤ C
    have hc : C * tau = 2 * H * tau^2 + quantum := by
      dsimp only [C]
      field_simp [tau_positive.ne']
    exact (le_of_mul_le_mul_right (hbnd.trans_eq hc.symm) tau_positive)
  have hn := planeBasis.norm_dual K
  rw [Fin.sum_univ_two] at hn
  have h0 := pow_le_pow_left₀ (abs_nonneg _) (hcoord 0) 2
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (hcoord 1) 2
  rw [sq_abs] at h0 h1
  have hbound : ‖K‖ ≤ (3 / 2 : ℝ) * C := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) hC)).mp
    nlinarith only [hn, h0, h1, sq_nonneg C]
  change ‖K‖ ≤ _
  refine hbound.trans_eq ?_
  dsimp only [C]
  field_simp [tau_positive.ne']

#print axioms roundedTriangle_fderiv_error

private theorem roundedProfile_flat_germ {f : Ambient 2 → ℝ} (hf₀ : ∀ x, f x ≤ 0)
    (hS : TaperedSupport f) {x : Ambient 2} {k : Fin 2}
    (hx : (Certificate.c : ℝ) ≤ |x.ofLp k|) :
    f =ᶠ[𝓝 x] (fun _ ↦ 0) ∧ (roundedProfile f hf₀ hS).height =ᶠ[𝓝 x] (fun _ ↦ 0) := by
  let m : ℝ := (Certificate.a : ℝ) + (Certificate.w : ℝ) + (Certificate.tau : ℝ)
  have hmc : m < (Certificate.c : ℝ) := by
    norm_num [m, Certificate.c, Certificate.a, Certificate.w, Certificate.tau, Certificate.eps,
      Certificate.delta]
  have hNear : ∀ᶠ y in 𝓝 x, m < |y.ofLp k| :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) k).continuous.abs.tendsto x).eventually
      (Ioi_mem_nhds (hmc.trans_le hx))
  constructor
  · filter_upwards [hNear] with y hy
    have hh : (Certificate.a : ℝ) + (Certificate.w : ℝ) ≤ |y.ofLp k| :=
      (le_add_of_nonneg_right tau_positive.le).trans hy.le
    fin_cases k
    · exact hS _ (Or.inl hh)
    · exact hS _ (Or.inr hh)
  · filter_upwards [hNear] with y hy
    rw [roundedProfile_height]
    fin_cases k
    · exact rounded_interpolant_zero_off_collar f hS _ (Or.inl hy.le)
    · exact rounded_interpolant_zero_off_collar f hS _ (Or.inr hy.le)

/-- The height estimate for the literal rounded profile, including its flat exterior. -/
theorem roundedProfile_height_error {f : Ambient 2 → ℝ} (hf : ContDiff ℝ 2 f)
    (hf₀ : ∀ x, f x ≤ 0) (hS : TaperedSupport f) {H : ℝ} (hH₀ : 0 ≤ H)
    (hH : DiagonalHessianBound f H) (x : Ambient 2) :
    |(roundedProfile f hf₀ hS).height x - f x| ≤ H * tau^2 + quantum := by
  by_cases hx : x.ofLp 0 ∈ Icc (-(Certificate.c : ℝ)) (Certificate.c : ℝ) ∧
      x.ofLp 1 ∈ Icc (-(Certificate.c : ℝ)) (Certificate.c : ℝ)
  · obtain ⟨i, hi⟩ := exists_triangleCell x hx.1 hx.2
    rw [roundedProfile_height_triangle f hf₀ hS hi]
    exact roundedTriangle_height_error hf hf₀ hH₀ hH hi
  · have he : ∃ k : Fin 2, (Certificate.c : ℝ) ≤ |x.ofLp k| := by
      by_contra! he
      have h0 := abs_lt.mp (he 0)
      have h1 := abs_lt.mp (he 1)
      exact hx ⟨⟨h0.1.le, h0.2.le⟩, ⟨h1.1.le, h1.2.le⟩⟩
    obtain ⟨k, hk⟩ := he
    obtain ⟨h₁, h₂⟩ := roundedProfile_flat_germ hf₀ hS hk
    rw [h₁.eq_of_nhds, h₂.eq_of_nhds, sub_self, abs_zero]
    exact add_nonneg (mul_nonneg hH₀ (sq_nonneg _)) quantum_nonneg

/-- The differentiated interpolation estimate holds almost everywhere in the
projected Cartesian variables for the actual rounded profile. -/
theorem ae_roundedProfile_fderiv_error {f : Ambient 2 → ℝ} (hf : ContDiff ℝ 2 f)
    (hf₀ : ∀ x, f x ≤ 0) (hS : TaperedSupport f) {H : ℝ} (hH₀ : 0 ≤ H)
    (hH : DiagonalHessianBound f H) (S : Set ABG4.Periodic.Phase) :
    ∀ᵐ p ∂volume.restrict S,
      let x := ABG4.Periodic.rellichHorizontalPoint p
      let P := (roundedProfile f hf₀ hS).height
      DifferentiableAt ℝ P x ∧
        ‖fderiv ℝ P x - fderiv ℝ f x‖ ≤ 3 * H * tau + 3 * quantum / (2 * tau) := by
  let P := roundedProfile f hf₀ hS
  filter_upwards [ABG4.Periodic.ae_capProfile_graph_off_physicalSeams P S] with p hp
  let x := ABG4.Periodic.rellichHorizontalPoint p
  change DifferentiableAt ℝ P.height x ∧
    ‖fderiv ℝ P.height x - fderiv ℝ f x‖ ≤ _
  by_cases hx : x.ofLp 0 ∈ Icc (-(Certificate.c : ℝ)) (Certificate.c : ℝ) ∧
      x.ofLp 1 ∈ Icc (-(Certificate.c : ℝ)) (Certificate.c : ℝ)
  · obtain ⟨i, hi⟩ := exists_triangleCell x hx.1 hx.2
    let a := profileIndex (.inl (.inl i))
    have ha : P.affineHeight a = triangleHeight (roundedNodeHeight f) i := by
      change profileAffineHeight (roundedNodeHeight f) (profileIndex.symm (profileIndex _)) = _
      rw [Equiv.symm_apply_apply]
      rfl
    obtain ⟨j, r, hr, he⟩ := ABG4.Periodic.capProfile_locally_affine_off_physicalSeams P p hp
    have hja : P.affineHeight j = P.affineHeight a := by
      by_contra hne
      have hneq := (ABG4.Periodic.graph_point_off_capProfilePhysicalSeams_iff P p).mp hp _ _ hne
      apply hneq
      apply (mem_capProfileCoincidence P j a x).mpr
      rw [← he (Metric.mem_ball_self hr), ha]
      exact roundedProfile_height_triangle f hf₀ hS hi
    have hG : P.height =ᶠ[𝓝 x] triangleHeight (roundedNodeHeight f) i := by
      filter_upwards [Metric.ball_mem_nhds x hr] with y hy
      rw [he hy, hja, ha]
    let A := triangleHeight (roundedNodeHeight f) i
    let L := A.linear.toContinuousLinearMap
    have hL : HasFDerivAt A L x := by
      have h₀ : A = fun y ↦ L y + A 0 := by
        funext y
        have hh := A.map_vadd 0 y
        change A (y + 0) = A.linear y + A 0 at hh
        change A y = A.linear y + A 0
        simpa only [add_zero] using hh
      rw [h₀]
      exact L.hasFDerivAt.add_const _
    have hd := hL.congr_of_eventuallyEq hG
    exact ⟨hd.differentiableAt, hd.fderiv ▸ roundedTriangle_fderiv_error hf hf₀ hH₀ hH hi⟩
  · have he : ∃ k : Fin 2, (Certificate.c : ℝ) ≤ |x.ofLp k| := by
      by_contra! he
      have h0 := abs_lt.mp (he 0)
      have h1 := abs_lt.mp (he 1)
      exact hx ⟨⟨h0.1.le, h0.2.le⟩, ⟨h1.1.le, h1.2.le⟩⟩
    obtain ⟨k, hk⟩ := he
    obtain ⟨h₁, h₂⟩ := roundedProfile_flat_germ hf₀ hS hk
    have h₀ := hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x
    have hf' := h₀.congr_of_eventuallyEq h₁
    have hP' := h₀.congr_of_eventuallyEq h₂
    refine ⟨hP'.differentiableAt, ?_⟩
    change ‖fderiv ℝ (roundedProfile f hf₀ hS).height x - fderiv ℝ f x‖ ≤ _
    rw [hP'.fderiv, hf'.fderiv, sub_self, norm_zero]
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hH₀) tau_positive.le)
      (div_nonneg (mul_nonneg (by norm_num) quantum_nonneg) (mul_nonneg (by norm_num) tau_positive.le))

#print axioms roundedProfile_height_error
#print axioms ae_roundedProfile_fderiv_error

/-- Actual R42 upward rounding, with constants suited to the trace chain rule. -/
theorem r42_taperedProfile_height_error {T : ABG4.Periodic.Phase → ℝ}
    (d : TaperedGenerator.PeriodicGraphData T) (hT : Continuous T)
    (hL : ∀ x, ‖fderiv ℝ (TaperedGenerator.taperRoot d) x‖ ≤ (4 / 5 : ℝ))
    (hV : ∀ x, (1 / 8 : ℝ) ≤ TaperedGenerator.fieldVertical x (TaperedGenerator.taperRoot d x))
    (x : Ambient 2) :
    |(TaperedGenerator.profile d).height x - TaperedGenerator.taperRoot d x| ≤
      4100 * TaperedGenerator.epsilon * (Certificate.delta : ℝ)^2 := by
  have hE := roundedProfile_height_error (TaperedGenerator.taperRoot_contDiff d hT)
    (fun x ↦ (TaperedGenerator.taperRoot_depth d x).2) (TaperedGenerator.taperRoot_off_core d)
    (div_nonneg (by norm_num) TaperedGenerator.epsilon_pos.le)
    (r42_taperRoot_hessian_bound d hT hL hV) x
  refine hE.trans ?_
  norm_num [tau, quantum, TaperedGenerator.epsilon, Certificate.tau, Certificate.eps,
    Certificate.delta]

/-- The R42 trace can use the actual rounded-profile derivative and its
quantitative distance to the derivative of the smooth tapered root. -/
theorem ae_r42_taperedProfile_fderiv_error {T : ABG4.Periodic.Phase → ℝ}
    (d : TaperedGenerator.PeriodicGraphData T) (hT : Continuous T)
    (hL : ∀ x, ‖fderiv ℝ (TaperedGenerator.taperRoot d) x‖ ≤ (4 / 5 : ℝ))
    (hV : ∀ x, (1 / 8 : ℝ) ≤ TaperedGenerator.fieldVertical x (TaperedGenerator.taperRoot d x))
    (S : Set ABG4.Periodic.Phase) :
    ∀ᵐ p ∂volume.restrict S,
      let x := ABG4.Periodic.rellichHorizontalPoint p
      let P := (TaperedGenerator.profile d).height
      DifferentiableAt ℝ P x ∧
        ‖fderiv ℝ P x - fderiv ℝ (TaperedGenerator.taperRoot d) x‖ ≤
          12500 * (Certificate.delta : ℝ) := by
  filter_upwards [ae_roundedProfile_fderiv_error (TaperedGenerator.taperRoot_contDiff d hT)
    (fun x ↦ (TaperedGenerator.taperRoot_depth d x).2) (TaperedGenerator.taperRoot_off_core d)
    (div_nonneg (by norm_num) TaperedGenerator.epsilon_pos.le)
    (r42_taperRoot_hessian_bound d hT hL hV) S] with p hp
  exact ⟨hp.1, hp.2.trans (by
    norm_num [tau, quantum, TaperedGenerator.epsilon, Certificate.tau, Certificate.eps,
      Certificate.delta])⟩

#print axioms r42_taperedProfile_height_error
#print axioms ae_r42_taperedProfile_fderiv_error

#print axioms roundedTriangle_height_error

end
end ABG4.Rellich
