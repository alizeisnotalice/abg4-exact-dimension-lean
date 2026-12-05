module

public import ABG4.PhysicalLongLag
public import ABG4.ReflectedKernel
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section
namespace ABG4.PhysicalCoarseAge
open Set Filter MeasureTheory Metric Harmonic PhysicalStage PhysicalAge
  PhysicalEdgeStrip OctadicWhitney RoundedGenerator ReflectedKernel
open scoped ENNReal BigOperators InnerProductSpace RealInnerProductSpace Laplacian

/-- The polynomial envelope for the paired angular factors in the paper. -/
noncomputable def evenEnvelope (w : ℝ) :=
  1+(35/8)*w+(1155/128)*w^2+27*w^3

private theorem inverseFiveHalf (x : ℝ) (hx : 0 ≤ x) :
    x ^ (-(5 : ℝ)/2) = (Real.sqrt x ^ 5)⁻¹ := by
  rw [show -(5:ℝ)/2 = (-5:ℝ)/2 by ring, Real.rpow_div_two_eq_sqrt _ hx,
    Real.rpow_neg (Real.sqrt_nonneg _), show (5:ℝ) = (↑(5:ℕ):ℝ) by norm_num, Real.rpow_natCast]

private theorem sqrt_one_sub_upper {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 31/100) :
    Real.sqrt (1-w) ≤ 1-w/2-w^2/8 := by
  have hq : 0 ≤ 1-w/2-w^2/8 := by nlinarith [mul_nonneg hw (sub_nonneg.mpr hw')]
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) hq).mp
  rw [Real.sq_sqrt (by linarith)]
  nlinarith [pow_nonneg hw 3, pow_nonneg hw 4]

/-- Exact polynomial certificate obtained by expanding the paired-kernel
bound in positive Bernstein terms on ([0,31/100]). -/
private theorem paired_polynomial_certificate {w : ℝ} (hw : 0 ≤ w) (h31 : w ≤ 31/100) :
    1+10*w+5*w^2+(1-w)^2*(1-w/2-w^2/8) ≤ 2*(1-w)^5*(evenEnvelope w)^2 := by
  let v := (100/31:ℝ)*w
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hv1 : 0 ≤ 1-v := by dsimp [v]; linarith
  have he :
      2*(1-w)^5*(evenEnvelope w)^2-(1+10*w+5*w^2+(1-w)^2*(1-w/2-w^2/8)) =
      w^3*(12617/256*(1-v)^8 +
        8*(293706679/6553600)*v*(1-v)^7 +
        28*(12994470353/327680000)*v^2*(1-v)^6 +
        56*(1118769947929/32768000000)*v^3*(1-v)^5 +
        70*(162072625662427/5734400000000)*v^4*(1-v)^4 +
        56*(14454034427850357/655360000000000)*v^5*(1-v)^3 +
        28*(718825139904167999/45875200000000000)*v^6*(1-v)^2 +
        8*(1528567442933906013/163840000000000000)*v^7*(1-v) +
        (16760585759159637139/5120000000000000000)*v^8) := by
    dsimp [evenEnvelope, v]
    ring
  apply sub_nonneg.mp
  rw [he]
  positivity

/-- Paired angular factor, with the exact coefficients (35/8),
(1155/128), and (27) used for the ring and group-start estimates. -/
theorem paired_angular_upper {z : ℝ} (hz : z^2 ≤ 31/100) :
    ((1-z) ^ (-(5:ℝ)/2) + (1+z) ^ (-(5:ℝ)/2))/2 ≤ evenEnvelope (z^2) := by
  let w := z^2
  have hw : 0 ≤ w := sq_nonneg _
  have ha0 : 0 < 1-z := by nlinarith
  have hb0 : 0 < 1+z := by nlinarith
  have hf : 0 < 1-w := by dsimp [w]; linarith
  let a := Real.sqrt (1-z)
  let b := Real.sqrt (1+z)
  have ha : 0 < a := Real.sqrt_pos.2 ha0
  have hb : 0 < b := Real.sqrt_pos.2 hb0
  have hA : a^2 = 1-z := Real.sq_sqrt ha0.le
  have hB : b^2 = 1+z := Real.sq_sqrt hb0.le
  have hProd : (a*b)^2 = 1-w := by rw [mul_pow,hA,hB]; dsimp [w]; ring
  have hProd5 : (a*b)^5 = (1-w)^2*Real.sqrt (1-w) := by
    have hs : a*b = Real.sqrt (1-w) := by
      rw [← hProd, Real.sqrt_sq (mul_nonneg ha.le hb.le)]
    calc
      _ = ((a*b)^2)^2*(a*b) := by ring
      _ = _ := by rw [hProd, hs]
  have hProd10 : (a*b)^10 = (1-w)^5 := by
    rw [show (10:ℕ) = 2*5 by decide, pow_mul, hProd]
  rw [inverseFiveHalf _ ha0.le, inverseFiveHalf _ hb0.le]
  change ((a^5)⁻¹+(b^5)⁻¹)/2 ≤ evenEnvelope w
  have hNorm (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      ((x^5)⁻¹+(y^5)⁻¹)/2 = (x^5+y^5)/(2*(x*y)^5) := by
    field_simp [hx.ne', hy.ne']
    ring
  have hSquare :
      (((a^5)⁻¹+(b^5)⁻¹)/2)^2*(2*(1-w)^5) =
        1+10*w+5*w^2+(1-w)^2*Real.sqrt (1-w) := by
    have hP : 0 < (a*b)^5 := pow_pos (mul_pos ha hb) _
    calc
      _ = (a^5+b^5)^2/2 := by
        rw [hNorm a b ha hb, ← hProd10, show (10:ℕ) = 5*2 by decide, pow_mul]
        field_simp [hP.ne']
      _ = (a^10+b^10)/2+(a*b)^5 := by ring
      _ = _ := by
        rw [show (10:ℕ) = 2*5 by decide, pow_mul, pow_mul, hA, hB, hProd5]
        dsimp [w]
        ring
  apply (sq_le_sq₀ (by positivity) (by unfold evenEnvelope; positivity)).mp
  apply (mul_le_mul_iff_of_pos_right (by positivity : 0 < 2*(1-w)^5)).mp
  rw [hSquare, mul_comm (evenEnvelope w ^ 2)]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sqrt_one_sub_upper hw hz) (sq_nonneg (1-w)))).trans
    (paired_polynomial_certificate hw hz)


/-- Four factors \(f_0(s)/(1+s)^{2j}\) of the paired envelope. -/
noncomputable def angularFactor (j : ℕ) (s : ℝ) :=
  (1-s)*(1+s)^(-((5:ℝ)/2+2*j))

noncomputable def secantSlope (j : Fin 4) : ℝ :=
  ![29/10,41/10,53/10,61/10] j

private theorem convex_inverse_shift {k : ℝ} (hk : 0 ≤ k) :
    ConvexOn ℝ (Ioi (-1 : ℝ)) (fun s : ℝ => (1+s)^(-k)) := by
  have hD (x : ℝ) (hx : x ∈ Ioi (-1 : ℝ)) :
      HasDerivAt (fun s : ℝ => (1+s)^(-k)) ((-k)*(1+x)^(-k-1)) x := by
    have hpos : 0 < 1+x := by have h := mem_Ioi.mp hx; linarith
    have h := (Real.hasDerivAt_rpow_const (p := -k) (Or.inl hpos.ne')).comp x
      ((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x))
    simpa only [Function.comp_def, zero_add, mul_one] using h
  refine MonotoneOn.convexOn_of_deriv (convex_Ioi _) (fun x hx => (hD x hx).continuousAt.continuousWithinAt)
    ?_ ?_
  · rw [isOpen_Ioi.interior_eq]
    exact fun x hx => (hD x hx).differentiableAt.differentiableWithinAt
  · rw [isOpen_Ioi.interior_eq]
    intro x hx y hy hxy
    rw [(hD x hx).deriv, (hD y hy).deriv]
    have hpos : 0 < 1+x := by have h := mem_Ioi.mp hx; linarith
    exact mul_le_mul_of_nonpos_left
      (Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by linarith)) (neg_nonpos.mpr hk)

private theorem angularFactor_convex (j : ℕ) :
    ConvexOn ℝ (Icc (0:ℝ) (1/11)) (angularFactor j) := by
  let k := (5:ℝ)/2+2*j
  have hJ : 0 ≤ k := by dsimp [k]; positivity
  have hc : Convex ℝ (Icc (0:ℝ) (1/11)) := convex_Icc _ _
  have h1 : ConvexOn ℝ (Icc (0:ℝ) (1/11)) (fun s : ℝ => 1-s) :=
    (convexOn_const (𝕜 := ℝ) (1:ℝ) hc).sub (concaveOn_id hc)
  have h2 : ConvexOn ℝ (Icc (0:ℝ) (1/11)) (fun s : ℝ => (1+s)^(-k)) :=
    (convex_inverse_shift hJ).subset (fun x hx => by have h := hx.1; exact mem_Ioi.mpr (by linarith)) hc
  have a1 : AntitoneOn (fun s : ℝ => 1-s) (Icc 0 (1/11)) := fun x _ y _ h => sub_le_sub_left h 1
  have a2 : AntitoneOn (fun s : ℝ => (1+s)^(-k)) (Icc 0 (1/11)) := by
    intro x hx y _ h
    exact Real.rpow_le_rpow_of_nonpos (by have h := hx.1; positivity)
      (add_le_add_right h 1) (neg_nonpos.mpr hJ)
  exact h1.mul h2 (fun x hx => by have h := hx.2; linarith)
    (fun x hx => by have h := hx.1; exact Real.rpow_nonneg (by positivity) _) (a1.monovaryOn a2)

private theorem angularFactor_endpoint (j : Fin 4) :
    angularFactor j.val (1/11) ≤ 1-secantSlope j*(1/11) := by
  have hpos : 0 < (12/11 : ℝ) := by norm_num
  let n := 5+4*j.val
  have hexp : -((5:ℝ)/2+2*j.val) = -(n:ℝ)/2 := by simp [n]; ring
  have hVal : angularFactor j.val (1/11) = (10/11)*(Real.sqrt (12/11)^n)⁻¹ := by
    unfold angularFactor
    rw [hexp, show (1+(1/11:ℝ)) = 12/11 by norm_num, Real.rpow_div_two_eq_sqrt _ hpos.le,
      Real.rpow_neg (Real.sqrt_nonneg _), Real.rpow_natCast]
    norm_num only [show (1-(1/11:ℝ)) = 10/11 by norm_num]
  have hP : 0 < Real.sqrt (12/11:ℝ)^n := pow_pos (Real.sqrt_pos.2 hpos) _
  have hSq : (Real.sqrt (12/11:ℝ)^n)^2 = (12/11)^n := by
    rw [← pow_mul, Nat.mul_comm n, pow_mul, Real.sq_sqrt hpos.le]
  have hT : 0 ≤ 1-secantSlope j*(1/11) := by fin_cases j <;> norm_num [secantSlope]
  rw [hVal, ← div_eq_mul_inv, div_le_iff₀ hP]
  apply (sq_le_sq₀ (by norm_num) (mul_nonneg hT hP.le)).mp
  rw [mul_pow, hSq]
  fin_cases j <;> norm_num [secantSlope, n]

/-- The exact four secants used for the averaged kernel. -/
theorem angularFactor_secant (j : Fin 4) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/11) :
    angularFactor j.val s ≤ 1-secantSlope j*s := by
  have hc := angularFactor_convex j.val
  have hA : 0 ≤ 1-11*s := by linarith
  have hB : 0 ≤ 11*s := by positivity
  have hAB : (1-11*s)+11*s = 1 := by ring
  have h := hc.2 (show (0:ℝ) ∈ Icc 0 (1/11) by norm_num)
    (show (1/11:ℝ) ∈ Icc 0 (1/11) by norm_num) hA hB hAB
  have hArg : (1-11*s) • (0:ℝ) + (11*s) • (1/11:ℝ) = s := by simp [smul_eq_mul]; ring
  rw [hArg, show angularFactor j.val 0 = 1 by simp [angularFactor], smul_eq_mul, smul_eq_mul,
    mul_one] at h
  exact h.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (angularFactor_endpoint j) hB)).trans_eq
    (by ring))

/-- The bound on the padded square, obtained directly from the radial
bound for the reflected Poisson kernel. -/
theorem plateKernel_le_six {Y v : Ambient 3} (hY : ‖Y‖ ≤ 3/10) (hv : ‖v‖ ≤ 1) :
    platePoissonNormalKernel Y v ≤ 6 :=
  (platePoissonNormalKernel_bounds hY (by norm_num) hv).2.trans (by norm_num)


private theorem angularFactor_ratio (j : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    angularFactor j s = angularFactor 0 s/(1+s)^(2*j) := by
  have hp : 0 < 1+s := by positivity
  unfold angularFactor
  rw [show -((5:ℝ)/2+2*j) = (-(5:ℝ)/2) + -(↑(2*j):ℝ) by push_cast; ring,
    Real.rpow_add hp, Real.rpow_neg hp.le, Real.rpow_natCast]
  simp only [Nat.cast_zero, mul_zero, add_zero, div_eq_mul_inv, mul_assoc, neg_mul]

/-- Average over a pair of opposite points with the same squared radius. -/
noncomputable def pairedKernel (s x : ℝ) :=
  (1-s)*(((1+s-2*x)^(-(5:ℝ)/2)+(1+s+2*x)^(-(5:ℝ)/2))/2)

private theorem pairedKernel_bound {s x : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/11) (hx : x^2 ≤ s) :
    pairedKernel s x ≤ angularFactor 0 s + (35/2)*x^2*angularFactor 1 s +
      (1155/8)*x^4*angularFactor 2 s+1728*x^6*angularFactor 3 s := by
  let d := 1+s
  let z := 2*x/d
  have hd : 0 < d := by dsimp [d]; positivity
  have hz : z^2 ≤ 31/100 := by
    dsimp [z]
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hd), mul_pow]
    dsimp [d]
    nlinarith only [hs', hx, sq_nonneg s]
  have hz0 : 0 ≤ 1-z := by nlinarith [sq_nonneg z]
  have hz1 : 0 ≤ 1+z := by nlinarith [sq_nonneg z]
  have hleft : 1+s-2*x = d*(1-z) := by dsimp [z]; field_simp [hd.ne']; rfl
  have hright : 1+s+2*x = d*(1+z) := by dsimp [z]; field_simp [hd.ne']; rfl
  have hpos : 0 ≤ (1-s)*d^(-(5:ℝ)/2) :=
    mul_nonneg (by linarith only [hs']) (Real.rpow_nonneg hd.le _)
  rw [pairedKernel, hleft, hright, Real.mul_rpow hd.le hz0, Real.mul_rpow hd.le hz1]
  calc
    _ = ((1-s)*d^(-(5:ℝ)/2))*(((1-z)^(-(5:ℝ)/2)+(1+z)^(-(5:ℝ)/2))/2) := by ring
    _ ≤ ((1-s)*d^(-(5:ℝ)/2))*evenEnvelope (z^2) :=
      mul_le_mul_of_nonneg_left (paired_angular_upper hz) hpos
    _ = _ := by
      rw [angularFactor_ratio 1 hs, angularFactor_ratio 2 hs, angularFactor_ratio 3 hs]
      have h0 : angularFactor 0 s = (1-s)*d^(-(5:ℝ)/2) := by
        norm_num [angularFactor, d]
      rw [h0]
      change ((1-s)*d^(-(5:ℝ)/2))*evenEnvelope ((2*x/d)^2) =
        (1-s)*d^(-(5:ℝ)/2)+(35/2)*x^2*((1-s)*d^(-(5:ℝ)/2)/d^(2*1))+
        (1155/8)*x^4*((1-s)*d^(-(5:ℝ)/2)/d^(2*2))+1728*x^6*((1-s)*d^(-(5:ℝ)/2)/d^(2*3))
      unfold evenEnvelope
      field_simp [hd.ne']
      ring

/-- The scalar polynomial after averaging the two orthogonal antipodal
pairs and replacing each factor by its secant. -/
noncomputable def ringKernelPolynomial (s : ℝ) :=
  (1-(29/10)*s)+(35/4)*s*(1-(41/10)*s)+(1155/16)*s^2*(1-(53/10)*s)+864*s^3*(1-(61/10)*s)

private theorem ringKernelPolynomial_le {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 25/288) :
    ringKernelPolynomial s ≤ 19/10 := by
  let S := (25/288 : ℝ)
  let t := s/S
  have ht : 0 ≤ t := by dsimp [t,S]; positivity
  have ht' : 0 ≤ 1-t := by
    dsimp [t,S]
    apply sub_nonneg.mpr ((div_le_iff₀ (by norm_num)).mpr _)
    simpa using hs'
  have he : ringKernelPolynomial S - ringKernelPolynomial s =
      (S-s)*(4513267/491520*(1-t)^3 + 3*(3794419/368640)*t*(1-t)^2 +
        3*(25356139/2211840)*t^2*(1-t) + (40907153/4423680)*t^3) := by
    dsimp [ringKernelPolynomial,S,t]
    ring
  have hn : 0 ≤ ringKernelPolynomial S - ringKernelPolynomial s := by
    rw [he]
    exact mul_nonneg (sub_nonneg.mpr hs') (by positivity)
  exact (sub_nonneg.mp hn).trans (by norm_num [S,ringKernelPolynomial])

/-- The kernel after the quarter-turn average; \(x,y\) are the two
orthogonal dot products of the scaled point against the pole direction. -/
theorem orthogonal_pairs_polynomial {s x y : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 25/288)
    (hxy : x^2+y^2 ≤ s) :
    (pairedKernel s x + pairedKernel s y)/2 ≤ ringKernelPolynomial s := by
  have hs'' : s ≤ 1/11 := hs'.trans (by norm_num)
  have hx : x^2 ≤ s := by nlinarith [sq_nonneg y]
  have hy : y^2 ≤ s := by nlinarith [sq_nonneg x]
  have h₀ := angularFactor_secant (0:Fin 4) hs hs''
  have h₁ := angularFactor_secant (1:Fin 4) hs hs''
  have h₂ := angularFactor_secant (2:Fin 4) hs hs''
  have h₃ := angularFactor_secant (3:Fin 4) hs hs''
  change angularFactor 0 s ≤ 1-(29/10)*s at h₀
  change angularFactor 1 s ≤ 1-(41/10)*s at h₁
  change angularFactor 2 s ≤ 1-(53/10)*s at h₂
  change angularFactor 3 s ≤ 1-(61/10)*s at h₃
  have h4 : x^4+y^4 ≤ s^2 := by
    have he := pow_le_pow_left₀ (by positivity : 0 ≤ x^2+y^2) hxy 2
    nlinarith only [he, mul_nonneg (sq_nonneg x) (sq_nonneg y)]
  have h6 : x^6+y^6 ≤ s^3 := by
    have he := pow_le_pow_left₀ (by positivity : 0 ≤ x^2+y^2) hxy 3
    nlinarith only [he, mul_nonneg (pow_nonneg (sq_nonneg x) 2) (sq_nonneg y),
      mul_nonneg (sq_nonneg x) (pow_nonneg (sq_nonneg y) 2)]
  have nonneg (j : ℕ) : 0 ≤ angularFactor j s :=
    mul_nonneg (by linarith only [hs'']) (Real.rpow_nonneg (by positivity) _)
  have hp := add_le_add (pairedKernel_bound hs hs'' hx) (pairedKernel_bound hs hs'' hy)
  have ha := mul_le_mul hxy h₁ (nonneg 1) hs
  have hb := mul_le_mul h4 h₂ (nonneg 2) (sq_nonneg s)
  have hc := mul_le_mul h6 h₃ (nonneg 3) (pow_nonneg hs 3)
  unfold ringKernelPolynomial
  nlinarith only [hp, h₀, ha, hb, hc]

theorem orthogonal_pairs_le {s x y : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 25/288)
    (hxy : x^2+y^2 ≤ s) :
    (pairedKernel s x + pairedKernel s y)/2 ≤ 19/10 :=
  (orthogonal_pairs_polynomial hs hs' hxy).trans (ringKernelPolynomial_le hs hs')


private theorem point_zero (x y : ℝ) : (point x y).ofLp 0 = x := rfl
private theorem point_one (x y : ℝ) : (point x y).ofLp 1 = y := rfl

private theorem point_xy (x : Ambient 2) : point (x.ofLp 0) (x.ofLp 1) = x := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> rfl

/-- The rotation of the normalized site plane by ninety degrees. -/
noncomputable def quarterTurn : Ambient 2 ≃ₗᵢ[ℝ] Ambient 2 where
  toFun x := point (-(x.ofLp 1)) (x.ofLp 0)
  invFun x := point (x.ofLp 1) (-(x.ofLp 0))
  left_inv x := by simp only [point_zero, point_one, neg_neg, point_xy]
  right_inv x := by simp only [point_zero, point_one, neg_neg, point_xy]
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i
    · change -(x.ofLp 1+y.ofLp 1) = -(x.ofLp 1) + -(y.ofLp 1)
      ring
    · rfl
  map_smul' a x := by
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i
    · change -(a*x.ofLp 1) = a * -(x.ofLp 1)
      ring
    · rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    change (-(x.ofLp 1))^2 + (x.ofLp 0)^2 = (x.ofLp 0)^2 + (x.ofLp 1)^2
    ring

private theorem quarterTurn_zero (x : Ambient 2) : (quarterTurn x).ofLp 0 = -(x.ofLp 1) := rfl
private theorem quarterTurn_one (x : Ambient 2) : (quarterTurn x).ofLp 1 = x.ofLp 0 := rfl

theorem quarterTurn_sq (x : Ambient 2) : quarterTurn (quarterTurn x) = -x := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i <;> rfl

private theorem planeEmbed_zero (x : Ambient 2) : (planeEmbed x).ofLp 0 = x.ofLp 0 := rfl
private theorem planeEmbed_one (x : Ambient 2) : (planeEmbed x).ofLp 1 = x.ofLp 1 := rfl
private theorem planeEmbed_two (x : Ambient 2) : (planeEmbed x).ofLp 2 = 0 := by
  change Fin.snoc (α := fun _ : Fin 3 => ℝ) x.ofLp 0 (Fin.last 2) = 0
  exact Fin.snoc_last _ _

private theorem inner_planeEmbed (x : Ambient 2) (v : Ambient 3) :
    ⟪planeEmbed x,v⟫_ℝ = x.ofLp 0*v.ofLp 0+x.ofLp 1*v.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three, planeEmbed_zero, planeEmbed_one, planeEmbed_two]
  simp
  ring

private theorem norm_planeEmbed (x : Ambient 2) : ‖planeEmbed x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three, Fin.sum_univ_two, planeEmbed_zero, planeEmbed_one, planeEmbed_two]
  ring

/-- One normalized reflected kernel, using the group-start radius \(12/5\).
Its pole directions are those of the genuine half-ball probability average. -/
noncomputable def groupKernel (x : Ambient 2) (v : Ambient 3) : ℝ :=
  platePoissonNormalKernel (planeEmbed ((5/12 : ℝ) • x)) v

private theorem groupKernel_pair (x : Ambient 2) (v : Ambient 3) :
    (groupKernel x v + groupKernel (-x) v)/2 =
      pairedKernel (‖(5/12 : ℝ) • x‖^2) ⟪planeEmbed ((5/12 : ℝ) • x),v⟫_ℝ := by
  unfold groupKernel platePoissonNormalKernel pairedKernel
  rw [norm_planeEmbed, norm_planeEmbed, smul_neg, norm_neg, inner_planeEmbed, inner_planeEmbed]
  have he : (((5/12 : ℝ) • x).ofLp 0*v.ofLp 0+((5/12 : ℝ) • x).ofLp 1*v.ofLp 1) =
      -(((-( (5/12 : ℝ) • x)).ofLp 0)*v.ofLp 0+
        ((-((5/12 : ℝ) • x)).ofLp 1)*v.ofLp 1) := by
    change _ = -(-((5/12 : ℝ) • x).ofLp 0*v.ofLp 0 + -((5/12 : ℝ) • x).ofLp 1*v.ofLp 1)
    ring
  rw [← neg_eq_iff_eq_neg] at he
  rw [← he]
  simp only [mul_neg, sub_neg_eq_add]
  ring

/-- Pointwise quarter-turn polynomial bound on the unpadded site square. -/
theorem groupKernel_fourfold_polynomial (x : Ambient 2) (v : Ambient 3)
    (hx : ‖x‖^2 ≤ 1/2) (hv : ‖v‖ ≤ 1) :
    (groupKernel x v + groupKernel (-x) v +
      groupKernel (quarterTurn x) v + groupKernel (-quarterTurn x) v)/4 ≤
      ringKernelPolynomial ((5/12:ℝ)^2*‖x‖^2) := by
  let y := (5/12 : ℝ) • x
  let a := ⟪planeEmbed y,v⟫_ℝ
  let b := ⟪planeEmbed (quarterTurn y),v⟫_ℝ
  have hRad : ‖y‖^2 ≤ 25/288 := by
    dsimp [y]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (5/12:ℝ)), mul_pow]
    nlinarith only [hx]
  have hV : v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 ≤ 1 := by
    have hs := pow_le_pow_left₀ (norm_nonneg v) hv 2
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hs
    nlinarith [sq_nonneg (v.ofLp 2)]
  have hDot : a^2+b^2 ≤ ‖y‖^2 := by
    dsimp only [a,b]
    rw [inner_planeEmbed, inner_planeEmbed, quarterTurn_zero, quarterTurn_one,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hEq : (y.ofLp 0*v.ofLp 0+y.ofLp 1*v.ofLp 1)^2 +
        (-(y.ofLp 1)*v.ofLp 0+y.ofLp 0*v.ofLp 1)^2 =
        (y.ofLp 0^2+y.ofLp 1^2)*(v.ofLp 0^2+v.ofLp 1^2) := by ring
    rw [hEq]
    exact mul_le_of_le_one_right (by positivity) hV
  have hP := orthogonal_pairs_polynomial (sq_nonneg ‖y‖) hRad hDot
  have hturn : (5/12 : ℝ) • quarterTurn x = quarterTurn y := (quarterTurn.map_smul _ _).symm
  have hPair := groupKernel_pair x v
  have hTurnPair := groupKernel_pair (quarterTurn x) v
  rw [hturn, quarterTurn.norm_map] at hTurnPair
  have hY : ‖y‖^2 = (5/12:ℝ)^2*‖x‖^2 := by
    dsimp [y]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 5/12), mul_pow]
  rw [← hY]
  linarith only [hP, hPair, hTurnPair]

/-- The pointwise quarter-turn mean is at most \(19/10\) on the
unpadded site square. -/
theorem groupKernel_fourfold_le (x : Ambient 2) (v : Ambient 3)
    (hx : ‖x‖^2 ≤ 1/2) (hv : ‖v‖ ≤ 1) :
    (groupKernel x v + groupKernel (-x) v +
      groupKernel (quarterTurn x) v + groupKernel (-quarterTurn x) v)/4 ≤ 19/10 :=
  (groupKernel_fourfold_polynomial x v hx hv).trans
    (ringKernelPolynomial_le (by positivity) (by nlinarith only [hx]))

theorem groupKernel_le_six (x : Ambient 2) (v : Ambient 3)
    (hx : ‖x‖^2 ≤ 2*(1/2+(Certificate.eta:ℝ))^2) (hv : ‖v‖ ≤ 1) :
    groupKernel x v ≤ 6 := by
  apply plateKernel_le_six _ hv
  rw [norm_planeEmbed, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (5/12 : ℝ))]
  apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
  have h := mul_le_mul_of_nonneg_left hx (show 0 ≤ (5/12:ℝ)^2 by positivity)
  have hcap : (5/12:ℝ)^2*(2*(1/2+(Certificate.eta:ℝ))^2) ≤ (3/10)^2 := by
    norm_num [Certificate.eta]
  rw [mul_pow]
  exact h.trans hcap


open OrientedFacetWindows

/-- The sum of the three actual marked edge lengths in a ring triangle. -/
noncomputable def ringPerimeter (i : Fin 4 × Bool) : ℝ :=
  dist (ringVertex i 0) (ringVertex i 1) + dist (ringVertex i 1) (ringVertex i 2) +
    dist (ringVertex i 2) (ringVertex i 0)

private theorem ring_dist_sq (r : Fin 4) (a b c d : ℝ) :
    dist (ringPoint r a b) (ringPoint r c d)^2 = (a-c)^2+(b-d)^2 := by
  fin_cases r <;> rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two] <;>
    simp [ringPoint, point_zero, point_one, Real.dist_eq] <;> ring

private theorem ring_dist (r : Fin 4) (a b c d : ℝ) :
    dist (ringPoint r a b) (ringPoint r c d) = Real.sqrt ((a-c)^2+(b-d)^2) := by
  apply (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
  rw [ring_dist_sq, Real.sq_sqrt (by positivity)]

private theorem perimeter_pair_lt_four (r : Fin 4) :
    ringPerimeter (r, false) + ringPerimeter (r, true) < 4 := by
  let c := (Certificate.c : ℝ)
  have hC : 1/4 ≤ c := by norm_num [c, Certificate.c, Certificate.a, Certificate.w]
  have hC' : c ≤ 251/1000 := by norm_num [c, Certificate.c, Certificate.a, Certificate.w]
  have hrad : Real.sqrt ((c-1/2)^2+(-c- -(1/2:ℝ))^2) ≤ 3/8 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hC) (show 0 ≤ 1/2-c by linarith)]
  have hrad' : Real.sqrt ((c-1/2)^2+(c-1/2)^2) ≤ 3/8 := by
    simpa only [neg_sub_neg, ← neg_sub c (1/2:ℝ), neg_sq] using hrad
  have hdiag : Real.sqrt ((1/2-c)^2+(1/2+c)^2) ≤ 4/5 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hC') (show 0 ≤ 251/1000+c by linarith)]
  have hin : Real.sqrt ((c-c)^2+(-c-c)^2) = 2*c := by
    have h : (-c-c)^2 = (2*c)^2 := by ring
    rw [sub_self, zero_pow (by decide : 2 ≠ 0), zero_add, h, Real.sqrt_sq (by linarith)]
  simp [ringPerimeter, ringVertex]
  simp_rw [ring_dist]
  rw [hin]
  have hout : Real.sqrt (((2:ℝ)⁻¹-2⁻¹)^2+(-1/2-2⁻¹)^2) = 1 := by norm_num
  rw [hout]
  simp only [one_div, neg_div, sub_neg_eq_add] at hrad hrad' hdiag ⊢
  linarith only [hC', hrad, hrad', hdiag]

/-- The recorded normalized perimeter bound for the eight actual ring
triangles, using their prescribed diagonals and rotations. -/
theorem total_ring_perimeter_lt_sixteen :
    (∑ i : Fin 4 × Bool, ringPerimeter i) < 16 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  simp_rw [add_comm (ringPerimeter (_, true)) _]
  exact (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun i _ => perimeter_pair_lt_four i)).trans_eq (by norm_num [nsmul_eq_mul])


/-- The same physical kernel with its denominator clipped away from
zero outside the chart. On the padded square with unit pole directions
the clipping is inactive. -/
noncomputable def measurableGroupKernel (x : Ambient 2) (v : Ambient 3) : ℝ :=
  let Y := planeEmbed ((5/12 : ℝ) • x)
  (1-‖Y‖^2) * (max (1/4) (1+‖Y‖^2-2*⟪Y,v⟫_ℝ))^(-(5:ℝ)/2)

theorem continuous_measurableGroupKernel :
    Continuous (fun w : Ambient 2 × Ambient 3 => measurableGroupKernel w.1 w.2) := by
  let Y (w : Ambient 2 × Ambient 3) := planeEmbed ((5/12 : ℝ) • w.1)
  have hY : Continuous Y := (continuous_planeEmbed 2).comp (continuous_const_smul _ |>.comp continuous_fst)
  let d (w : Ambient 2 × Ambient 3) := max (1/4:ℝ) (1+‖Y w‖^2-2*⟪Y w,w.2⟫_ℝ)
  have hd : Continuous d := continuous_const.max
    ((continuous_const.add (hY.norm.pow 2)).sub (continuous_const.mul (hY.inner continuous_snd)))
  refine (continuous_const.sub (hY.norm.pow 2)).mul (continuous_iff_continuousAt.2 fun w => ?_)
  have hp : 0 < d w := (by norm_num : (0:ℝ) < 1/4).trans_le (le_max_left _ _)
  exact (Real.continuousAt_rpow_const _ _ (Or.inl hp.ne')).comp hd.continuousAt

private theorem norm_group_point {x : Ambient 2}
    (hx : ‖x‖^2 ≤ 2*(1/2+(Certificate.eta:ℝ))^2) :
    ‖planeEmbed ((5/12:ℝ) • x)‖ ≤ 3/10 := by
  rw [norm_planeEmbed, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (5/12 : ℝ))]
  apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
  have h := mul_le_mul_of_nonneg_left hx (show 0 ≤ (5/12:ℝ)^2 by positivity)
  have hcap : (5/12:ℝ)^2*(2*(1/2+(Certificate.eta:ℝ))^2) ≤ (3/10)^2 := by
    norm_num [Certificate.eta]
  rw [mul_pow]
  exact h.trans hcap

theorem measurableGroupKernel_eq {x : Ambient 2} {v : Ambient 3}
    (hx : ‖x‖^2 ≤ 2*(1/2+(Certificate.eta:ℝ))^2) (hv : ‖v‖ ≤ 1) :
    measurableGroupKernel x v = groupKernel x v := by
  let Y := planeEmbed ((5/12:ℝ) • x)
  have hY : ‖Y‖ ≤ 3/10 := norm_group_point hx
  have hDot : ⟪Y,v⟫_ℝ ≤ ‖Y‖ :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hv))
  have hb : (1/4:ℝ) ≤ 1+‖Y‖^2-2*⟪Y,v⟫_ℝ := by
    nlinarith only [hY, hDot, sq_nonneg ‖Y‖]
  change (1-‖Y‖^2) * (max (1/4) (1+‖Y‖^2-2*⟪Y,v⟫_ℝ))^(-(5:ℝ)/2) =
    (1-‖Y‖^2) * (1+‖Y‖^2-2*⟪Y,v⟫_ℝ)^(-(5:ℝ)/2)
  rw [max_eq_right hb]

/-- The normalized projected density of the reflected law on pole
directions. -/
noncomputable def groupDensity (ν : Measure (Ambient 3)) (x : Ambient 2) : ℝ :=
  ∫ p, measurableGroupKernel x p ∂ν

theorem measurable_groupDensity (ν : Measure (Ambient 3)) [IsProbabilityMeasure ν] :
    Measurable (groupDensity ν) :=
  (continuous_measurableGroupKernel.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

set_option maxHeartbeats 1400000 in
private theorem groupKernel_integrable (ν : Measure (Ambient 3)) [IsProbabilityMeasure ν]
    (hvUnit : ∀ᵐ p ∂ν, ‖p‖ ≤ 1)
    {x : Ambient 2} (hx : ‖x‖^2 ≤ 2*(1/2+(Certificate.eta:ℝ))^2) :
    Integrable (measurableGroupKernel x) ν := by
  have hcont := continuous_measurableGroupKernel.comp
    (show Continuous (fun p : Ambient 3 => (x,p)) from continuous_const.prodMk continuous_id)
  change Continuous (measurableGroupKernel x) at hcont
  refine (integrable_const 6).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [hvUnit] with p hp
  rw [measurableGroupKernel_eq hx hp, Real.norm_of_nonneg]
  · exact groupKernel_le_six x p hx hp
  · exact (by norm_num : (0:ℝ) ≤ (1-3/10)/(1+3/10)^4).trans
      (platePoissonNormalKernel_bounds (norm_group_point hx) (by norm_num) hp).1

theorem groupDensity_le_six (ν : Measure (Ambient 3)) [IsProbabilityMeasure ν]
    (hvUnit : ∀ᵐ p ∂ν, ‖p‖ ≤ 1)
    {x : Ambient 2} (hx : ‖x‖^2 ≤ 2*(1/2+(Certificate.eta:ℝ))^2) :
    groupDensity ν x ≤ 6 := by
  have h := integral_mono_ae (groupKernel_integrable ν hvUnit hx) (integrable_const (6:ℝ))
    (hvUnit.mono fun p hp => (measurableGroupKernel_eq hx hp).le.trans (groupKernel_le_six x p hx hp))
  simpa [groupDensity] using h

theorem groupDensity_fourfold_polynomial (ν : Measure (Ambient 3)) [IsProbabilityMeasure ν]
    (hvUnit : ∀ᵐ p ∂ν, ‖p‖ ≤ 1) {x : Ambient 2} (hx : ‖x‖^2 ≤ 1/2) :
    (groupDensity ν x + groupDensity ν (-x) +
      groupDensity ν (quarterTurn x) + groupDensity ν (-quarterTurn x))/4 ≤
      ringKernelPolynomial ((5/12:ℝ)^2*‖x‖^2) := by
  have hBig : (1/2:ℝ) ≤ 2*(1/2+(Certificate.eta:ℝ))^2 := by norm_num [Certificate.eta]
  have h0 := hx.trans hBig
  have h1 : ‖-x‖^2 ≤ 2*(1/2+(Certificate.eta:ℝ))^2 := by simpa only [norm_neg]
  have h2 : ‖quarterTurn x‖^2 ≤ 2*(1/2+(Certificate.eta:ℝ))^2 := by simpa only [quarterTurn.norm_map]
  have h3 : ‖-quarterTurn x‖^2 ≤ 2*(1/2+(Certificate.eta:ℝ))^2 := by
    simpa only [norm_neg, quarterTurn.norm_map]
  let f0 := measurableGroupKernel x
  let f1 := measurableGroupKernel (-x)
  let f2 := measurableGroupKernel (quarterTurn x)
  let f3 := measurableGroupKernel (-quarterTurn x)
  have I0 : Integrable f0 ν := groupKernel_integrable ν hvUnit h0
  have I1 : Integrable f1 ν := groupKernel_integrable ν hvUnit h1
  have I2 : Integrable f2 ν := groupKernel_integrable ν hvUnit h2
  have I3 : Integrable f3 ν := groupKernel_integrable ν hvUnit h3
  let A := ringKernelPolynomial ((5/12:ℝ)^2*‖x‖^2)
  have hpt : ∀ᵐ p ∂ν, (f0+f1+f2+f3) p ≤ 4*A := by
    filter_upwards [hvUnit] with p hp
    change measurableGroupKernel x p+measurableGroupKernel (-x) p+
      measurableGroupKernel (quarterTurn x) p+measurableGroupKernel (-quarterTurn x) p ≤ _
    rw [measurableGroupKernel_eq h0 hp, measurableGroupKernel_eq h1 hp,
      measurableGroupKernel_eq h2 hp, measurableGroupKernel_eq h3 hp]
    exact ((div_le_iff₀ (by norm_num : 0 < (4:ℝ))).mp
      (groupKernel_fourfold_polynomial x p hx hp)).trans_eq (by ring)
  have h := integral_mono_ae (((I0.add I1).add I2).add I3) (integrable_const (4*A)) hpt
  have hI := calc
    (∫ p, (f0+f1+f2+f3) p ∂ν) =
        (∫ p, (f0+f1+f2) p ∂ν) + (∫ p, f3 p ∂ν) := integral_add ((I0.add I1).add I2) I3
    _ = (∫ p, (f0+f1) p ∂ν) + (∫ p, f2 p ∂ν) + (∫ p, f3 p ∂ν) := by
      exact congrArg (fun a => a+(∫ p, f3 p ∂ν)) (integral_add (I0.add I1) I2)
    _ = (∫ p, f0 p ∂ν)+(∫ p, f1 p ∂ν)+(∫ p, f2 p ∂ν)+(∫ p, f3 p ∂ν) := by
      exact congrArg (fun a => a+(∫ p, f2 p ∂ν)+(∫ p, f3 p ∂ν)) (integral_add I0 I1)
  rw [hI, integral_const,probReal_univ,one_smul] at h
  exact (div_le_iff₀ (by norm_num)).mpr (h.trans_eq (by ring))

theorem groupDensity_fourfold_le (ν : Measure (Ambient 3)) [IsProbabilityMeasure ν]
    (hvUnit : ∀ᵐ p ∂ν, ‖p‖ ≤ 1) {x : Ambient 2} (hx : ‖x‖^2 ≤ 1/2) :
    (groupDensity ν x + groupDensity ν (-x) +
      groupDensity ν (quarterTurn x) + groupDensity ν (-quarterTurn x))/4 ≤ 19/10 :=
  (groupDensity_fourfold_polynomial ν hvUnit hx).trans
    (ringKernelPolynomial_le (by positivity) (by nlinarith only [hx]))

private theorem norm_sq_ambient2 (x : Ambient 2) :
    ‖x‖^2 = x.ofLp 0^2+x.ofLp 1^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Orthonormal coordinates along a unit vector and its quarter turn. -/
noncomputable def sideFrame (e : Ambient 2) (he : ‖e‖ = 1) : Ambient 2 ≃ₗᵢ[ℝ] Ambient 2 where
  toFun x := point (e.ofLp 0*x.ofLp 0+e.ofLp 1*x.ofLp 1) (-(e.ofLp 1)*x.ofLp 0+e.ofLp 0*x.ofLp 1)
  invFun x := point (e.ofLp 0*x.ofLp 0-e.ofLp 1*x.ofLp 1) (e.ofLp 1*x.ofLp 0+e.ofLp 0*x.ofLp 1)
  left_inv x := by
    have he' : e.ofLp 0^2+e.ofLp 1^2 = 1 := by rw [← norm_sq_ambient2, he, one_pow]
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> dsimp [point] <;>
      nlinarith only [congrArg (fun t : ℝ => t*x.ofLp 0) he', congrArg (fun t : ℝ => t*x.ofLp 1) he']
  right_inv x := by
    have he' : e.ofLp 0^2+e.ofLp 1^2 = 1 := by rw [← norm_sq_ambient2, he, one_pow]
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> dsimp [point] <;>
      nlinarith only [congrArg (fun t : ℝ => t*x.ofLp 0) he', congrArg (fun t : ℝ => t*x.ofLp 1) he']
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> dsimp [point] <;> ring
  map_smul' a x := by
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> dsimp [point] <;> ring
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_ambient2, norm_sq_ambient2]
    change (e.ofLp 0*x.ofLp 0+e.ofLp 1*x.ofLp 1)^2+
      (-(e.ofLp 1)*x.ofLp 0+e.ofLp 0*x.ofLp 1)^2 = x.ofLp 0^2+x.ofLp 1^2
    have he' : e.ofLp 0^2+e.ofLp 1^2 = 1 := by rw [← norm_sq_ambient2, he, one_pow]
    have h := congrArg (fun t : ℝ => t*(x.ofLp 0^2+x.ofLp 1^2)) he'
    nlinarith only [h]

noncomputable def edgeDirection (a b : Ambient 2) : Ambient 2 :=
  if a = b then point 1 0 else ‖b-a‖⁻¹ • (b-a)

theorem norm_edgeDirection (a b : Ambient 2) : ‖edgeDirection a b‖ = 1 := by
  unfold edgeDirection
  split_ifs with h
  · apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [norm_sq_ambient2]
    norm_num [point_zero, point_one]
  · have hn : ‖b-a‖ ≠ 0 := by
      rw [norm_ne_zero_iff, sub_ne_zero]
      exact fun hh => h hh.symm
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ hn]

/-- Rigid coordinates for a marked edge, with the origin at its first vertex. -/
noncomputable def edgeCoordinates (a b : Ambient 2) (x : Ambient 2) : Ambient 2 :=
  sideFrame (edgeDirection a b) (norm_edgeDirection a b) (x-a)

theorem edgeCoordinates_volumePreserving (a b : Ambient 2) :
    MeasurePreserving (edgeCoordinates a b) volume volume := by
  let F := sideFrame (edgeDirection a b) (norm_edgeDirection a b)
  have h := (LinearIsometryEquiv.measurePreserving F).comp (measurePreserving_add_left volume (-a))
  have he : edgeCoordinates a b = F ∘ fun x => -a+x := by
    funext x
    change F (x-a) = F (-a+x)
    congr 1
    abel
  rw [he]
  exact h

/-- A rectangle in the actual orthonormal frame of a marked side. -/
noncomputable def sideRectangle (a b : Ambient 2) (l h s t : ℝ) : Set (Ambient 2) :=
  {x | (edgeCoordinates a b x).ofLp 0 ∈ Icc l h ∧ (edgeCoordinates a b x).ofLp 1 ∈ Icc s t}

theorem measurableSet_sideRectangle (a b : Ambient 2) (l h s t : ℝ) :
    MeasurableSet (sideRectangle a b l h s t) := by
  let I := (WithLp.ofLp (p := 2)) ⁻¹' Set.univ.pi (fun i : Fin 2 =>
    if i = 0 then Icc l h else Icc s t)
  have hI : MeasurableSet I := (PiLp.volume_preserving_ofLp (Fin 2)).measurable
    (MeasurableSet.univ_pi (fun i => by fin_cases i <;> simp))
  have he : sideRectangle a b l h s t = edgeCoordinates a b ⁻¹' I := by
    ext x
    simp [I, sideRectangle, Fin.forall_fin_two]
  rw [he]
  exact (edgeCoordinates_volumePreserving a b).measurable hI

theorem volume_sideRectangle (a b : Ambient 2) (l h s t : ℝ) :
    volume (sideRectangle a b l h s t) = ENNReal.ofReal (h-l)*ENNReal.ofReal (t-s) := by
  let I := (WithLp.ofLp (p := 2)) ⁻¹' Set.univ.pi (fun i : Fin 2 =>
    if i = 0 then Icc l h else Icc s t)
  have hI : MeasurableSet I := (PiLp.volume_preserving_ofLp (Fin 2)).measurable
    (MeasurableSet.univ_pi (fun i => by fin_cases i <;> simp))
  have hEq : sideRectangle a b l h s t = edgeCoordinates a b ⁻¹' I := by
    ext x
    simp [I, sideRectangle, Fin.forall_fin_two]
  rw [hEq, (edgeCoordinates_volumePreserving a b).measure_preimage hI.nullMeasurableSet]
  rw [show I = (WithLp.ofLp (p := 2)) ⁻¹' Set.univ.pi (fun i : Fin 2 =>
    if i = 0 then Icc l h else Icc s t) from rfl,
    (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
      (MeasurableSet.univ_pi (fun i => by fin_cases i <;> simp)).nullMeasurableSet,
    volume_pi_pi, Fin.prod_univ_two]
  simp [Real.volume_Icc]

abbrev RingSide := (Fin 4 × Bool) × Fin 3

noncomputable def ringSideStart (i : RingSide) := ringVertex i.1 i.2
noncomputable def ringSideEnd (i : RingSide) := ringVertex i.1 (i.2+1)
noncomputable def ringSideLength (i : RingSide) := dist (ringSideStart i) (ringSideEnd i)

theorem ringSideLength_sum : (∑ i : RingSide, ringSideLength i) < 16 := by
  rw [Fintype.sum_prod_type]
  convert total_ring_perimeter_lt_sixteen using 2
  rw [Fin.sum_univ_three]
  rfl

/-- Inner side strips have length equal to the edge and width \(r\).
The orientation of the normal changes between the two ring triangles. -/
noncomputable def ringInnerRect (i : RingSide) (r : ℝ) : Set (Ambient 2) :=
  if i.1.2 then sideRectangle (ringSideStart i) (ringSideEnd i) 0 (ringSideLength i) 0 r
  else sideRectangle (ringSideStart i) (ringSideEnd i) 0 (ringSideLength i) (-r) 0

/-- An exterior tube is covered by extending the side by \(r\) at each
end and taking width \(2r\). -/
noncomputable def ringOuterRect (i : RingSide) (r : ℝ) : Set (Ambient 2) :=
  sideRectangle (ringSideStart i) (ringSideEnd i) (-r) (ringSideLength i+r) (-r) r

theorem volume_ringInnerRect (i : RingSide) {r : ℝ} (_hr : 0 ≤ r) :
    volume (ringInnerRect i r) = ENNReal.ofReal (ringSideLength i*r) := by
  unfold ringInnerRect
  split_ifs <;> rw [volume_sideRectangle, sub_zero] <;>
    simp only [sub_zero, zero_sub, neg_neg, ← ENNReal.ofReal_mul (show 0 ≤ ringSideLength i from dist_nonneg)]

theorem volume_ringOuterRect (i : RingSide) {r : ℝ} (hr : 0 ≤ r) :
    volume (ringOuterRect i r) = ENNReal.ofReal (2*r*ringSideLength i+4*r^2) := by
  rw [ringOuterRect, volume_sideRectangle, ← ENNReal.ofReal_mul (by
    have h : 0 ≤ ringSideLength i := dist_nonneg
    linarith)]
  congr 1
  ring

/-- The total normalized area of the twenty-four side strips on the eight ring triangles. -/
theorem ring_rectangle_area_budgets {r : ℝ} (hr : 0 ≤ r) :
    volume (⋃ i : RingSide, ringInnerRect i r) ≤ ENNReal.ofReal (16*r) ∧
    volume (⋃ i : RingSide, ringOuterRect i r) ≤ ENNReal.ofReal (32*r+96*r^2) := by
  classical
  have hP := ringSideLength_sum.le
  constructor
  · refine (measure_iUnion_fintype_le _ _).trans ?_
    simp_rw [volume_ringInnerRect _ hr]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun (i : RingSide) _ =>
      mul_nonneg (show 0 ≤ ringSideLength i from dist_nonneg) hr), ← Finset.sum_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hP hr)
  · refine (measure_iUnion_fintype_le _ _).trans ?_
    simp_rw [volume_ringOuterRect _ hr]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun (i : RingSide) _ =>
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr)
        (show 0 ≤ ringSideLength i from dist_nonneg)) (by positivity)),
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    apply ENNReal.ofReal_le_ofReal
    rw [show Fintype.card RingSide = 24 by decide]
    norm_num only [Nat.cast_ofNat]
    have hh := mul_le_mul_of_nonneg_left hP (show 0 ≤ 2*r by positivity)
    linarith only [hh]

theorem groupDensity_nonneg (ν : Measure (Ambient 3))
    (hvUnit : ∀ᵐ p ∂ν, ‖p‖ ≤ 1)
    {x : Ambient 2} (hx : ‖x‖^2 ≤ 2*(1/2+(Certificate.eta:ℝ))^2) :
    0 ≤ groupDensity ν x := by
  apply integral_nonneg_of_ae
  filter_upwards [hvUnit] with p hp
  rw [measurableGroupKernel_eq hx hp]
  exact (by norm_num : (0:ℝ) ≤ (1-3/10)/(1+3/10)^4).trans
      (platePoissonNormalKernel_bounds (norm_group_point hx) (by norm_num) hp).1

set_option maxHeartbeats 1600000 in
/-- The normalized plane flux in a group-start half ball, from the
actual odd-reflected derivative. The physical stage chart supplying the
whole half ball is separate. -/
theorem reflected_group_density {n : Ambient 3} (hn : ‖n‖ = 1) {u : Ambient 3 → ℝ}
    (hu : Continuous u) (hu0 : ∀ x, 0 ≤ u x) (hZero : ∀ x, plateHeight n x = 0 → u x = 0)
    (hC : ContDiffOn ℝ 3 u (ball 0 (12/5) ∩ {x | 0 < plateHeight n x}))
    (hLap : ∀ x ∈ ball 0 (12/5) ∩ {x | 0 < plateHeight n x}, (Δ u) x = 0)
    (hNormalize : HasDerivAt (fun t : ℝ => oddHalfBallData (plateReflection n) (plateHeight n) u (t • n)) 1 0) :
    IsProbabilityMeasure (reflectedNormalMeasure (12/5) n u) ∧
      ∀ x : Ambient 2, ‖x‖^2 ≤ 2*(1/2+(Certificate.eta:ℝ))^2 → plateHeight n (planeEmbed x) = 0 →
        HasDerivAt (fun t : ℝ =>
          oddHalfBallData (plateReflection n) (plateHeight n) u (planeEmbed x+t • n))
          (groupDensity ((reflectedNormalMeasure (12/5) n u).map (platePoleDirection (12/5) n)) x) 0 := by
  have hR : (0:ℝ) < 12/5 := by norm_num
  obtain ⟨hProb, hD⟩ := oddHalfBallData_normal_probability_average hR hn hu hu0 hZero hC hLap hNormalize
  refine ⟨hProb, fun x hx hpx => ?_⟩
  have hInside : planeEmbed x ∈ ball (0:Ambient 3) (12/5) := by
    rw [mem_ball, dist_zero_right, norm_planeEmbed]
    have hPad : 2*(1/2+(Certificate.eta:ℝ))^2 < (12/5)^2 := by norm_num [Certificate.eta]
    exact (lt_of_pow_lt_pow_left₀ 2 (by norm_num : (0:ℝ) ≤ 12/5) (hx.trans_lt hPad))
  have hScale : (12/5:ℝ)⁻¹ • planeEmbed x = planeEmbed ((5/12:ℝ) • x) := by
    rw [show (12/5:ℝ)⁻¹ = 5/12 by norm_num]
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i
    · change (5/12:ℝ)*(planeEmbed x).ofLp 0 = (planeEmbed ((5/12:ℝ) • x)).ofLp 0
      rw [planeEmbed_zero, planeEmbed_zero]
      rfl
    · change (5/12:ℝ)*(planeEmbed x).ofLp 1 = (planeEmbed ((5/12:ℝ) • x)).ofLp 1
      rw [planeEmbed_one, planeEmbed_one]
      rfl
    · change (5/12:ℝ)*(planeEmbed x).ofLp 2 = (planeEmbed ((5/12:ℝ) • x)).ofLp 2
      rw [planeEmbed_two, planeEmbed_two, mul_zero]
  have hd := hD (planeEmbed x) hInside hpx
  rw [hScale] at hd
  have he : groupDensity ((reflectedNormalMeasure (12/5) n u).map (platePoleDirection (12/5) n)) x =
      ∫ z, platePoissonNormalKernel (planeEmbed ((5/12:ℝ) • x)) (platePoleDirection (12/5) n z)
        ∂reflectedNormalMeasure (12/5) n u := by
    have hv : Measurable (platePoleDirection (12/5) n) := by
      unfold platePoleDirection
      fun_prop
    have hC' := continuous_measurableGroupKernel.comp
      (show Continuous (fun p : Ambient 3 => (x,p)) from continuous_const.prodMk continuous_id)
    change Continuous (measurableGroupKernel x) at hC'
    unfold groupDensity
    rw [integral_map hv.aemeasurable hC'.aestronglyMeasurable]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => measurableGroupKernel_eq hx (norm_platePoleDirection_le_one hR hn z)
  exact he.symm ▸ hd

private theorem quarterTurn_restrict_volume {S : Set (Ambient 2)}
    (hS : MeasurableSet S) (hRot : quarterTurn ⁻¹' S = S) :
    MeasurePreserving quarterTurn (volume.restrict S) (volume.restrict S) := by
  let R := quarterTurn.toHomeomorph
  have hf : MeasurePreserving R volume volume := LinearIsometryEquiv.measurePreserving quarterTurn
  refine ⟨hf.measurable, ?_⟩
  ext T hT
  change Measure.map R (volume.restrict S) T = volume.restrict S T
  have hRotR : R ⁻¹' S = S := hRot
  rw [Measure.map_apply hf.measurable hT, Measure.restrict_apply (hf.measurable hT),
    Measure.restrict_apply hT]
  calc
    volume (R ⁻¹' T ∩ S) = volume (R ⁻¹' (T ∩ S)) := by rw [preimage_inter, hRotR]
    _ = _ := hf.measure_preimage (hT.inter hS).nullMeasurableSet

theorem groupDensity_integrableOn (ν : Measure (Ambient 3))
    [IsProbabilityMeasure ν] (hvUnit : ∀ᵐ p ∂ν, ‖p‖ ≤ 1) {S : Set (Ambient 2)} (hS : MeasurableSet S)
    (hfin : volume S ≠ ⊤) (hPad : ∀ x ∈ S, ‖x‖^2 ≤ 2*(1/2+(Certificate.eta:ℝ))^2) :
    IntegrableOn (groupDensity ν) S := by
  have hC : IntegrableOn (fun _ : Ambient 2 => (6:ℝ)) S := integrableOn_const hfin
  refine hC.mono' (measurable_groupDensity ν).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) hS] with x hx
  rw [Real.norm_of_nonneg (groupDensity_nonneg ν hvUnit (hPad x hx))]
  exact groupDensity_le_six ν hvUnit (hPad x hx)

/-- Quarter-turn invariance permits averaging the actual projected
density before taking its strip integral. -/
theorem groupDensity_integral_le_of_quarterTurn (ν : Measure (Ambient 3))
    [IsProbabilityMeasure ν] (hvUnit : ∀ᵐ p ∂ν, ‖p‖ ≤ 1) {S : Set (Ambient 2)}
    (hS : MeasurableSet S) (hfin : volume S ≠ ⊤)
    (hRot : quarterTurn ⁻¹' S = S) (hSquare : ∀ x ∈ S, ‖x‖^2 ≤ 1/2)
    {majorant : Ambient 2 → ℝ} (hMajorant : IntegrableOn majorant S)
    (hBound : ∀ x ∈ S, (groupDensity ν x+groupDensity ν (-x)+
      groupDensity ν (quarterTurn x)+groupDensity ν (-quarterTurn x))/4 ≤ majorant x) :
    (∫ x in S, groupDensity ν x) ≤ ∫ x in S, majorant x := by
  let f := groupDensity ν
  let μ := volume.restrict S
  have hPres : MeasurePreserving quarterTurn μ μ := quarterTurn_restrict_volume hS hRot
  have hEmb := quarterTurn.toHomeomorph.measurableEmbedding
  have hInt : Integrable f μ := groupDensity_integrableOn ν hvUnit hS hfin (fun x hx =>
    (hSquare x hx).trans (by norm_num [Certificate.eta]))
  have I0 : Integrable (fun x => f (quarterTurn x)) μ :=
    hPres.integrable_comp_of_integrable hInt
  have I1 : Integrable (fun x => f (-x)) μ := by
    simpa only [Function.comp_def, quarterTurn_sq] using hPres.integrable_comp_of_integrable I0
  have I2 : Integrable (fun x => f (-quarterTurn x)) μ := hPres.integrable_comp_of_integrable I1
  have hI0 : (∫ x, f (quarterTurn x) ∂μ) = ∫ x, f x ∂μ := hPres.integral_comp hEmb f
  have hI1 : (∫ x, f (-x) ∂μ) = ∫ x, f x ∂μ := by
    have h := hPres.integral_comp hEmb (fun x => f (quarterTurn x))
    rw [hI0] at h
    simpa only [quarterTurn_sq] using h
  have hI2 : (∫ x, f (-quarterTurn x) ∂μ) = ∫ x, f x ∂μ :=
    (hPres.integral_comp hEmb (fun x => f (-x))).trans hI1
  have H := integral_mono_ae (((hInt.add I1).add I0).add I2) (hMajorant.const_mul 4) (by
    filter_upwards [ae_restrict_mem (μ := volume) hS] with x hx
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mp (hBound x hx) |>.trans_eq (by ring))
  have hI := calc
    (∫ x, (((f + fun x => f (-x)) + fun x => f (quarterTurn x)) + fun x => f (-quarterTurn x)) x ∂μ) =
        (∫ x, ((f + fun x => f (-x)) + fun x => f (quarterTurn x)) x ∂μ) +
          (∫ x, f (-quarterTurn x) ∂μ) := integral_add ((hInt.add I1).add I0) I2
    _ = (∫ x, (f + fun x => f (-x)) x ∂μ) + (∫ x, f (quarterTurn x) ∂μ) +
          (∫ x, f (-quarterTurn x) ∂μ) := by
      exact congrArg (fun a => a+(∫ x, f (-quarterTurn x) ∂μ)) (integral_add (hInt.add I1) I0)
    _ = (∫ x, f x ∂μ)+(∫ x, f (-x) ∂μ)+(∫ x, f (quarterTurn x) ∂μ)+
          (∫ x, f (-quarterTurn x) ∂μ) := by
      exact congrArg (fun a => a+(∫ x, f (quarterTurn x) ∂μ)+(∫ x, f (-quarterTurn x) ∂μ))
        (integral_add hInt I1)
  rw [hI, hI0, hI1, hI2, integral_const_mul] at H
  linarith only [H]

theorem groupDensity_inner_mass (ν : Measure (Ambient 3))
    [IsProbabilityMeasure ν] (hvUnit : ∀ᵐ p ∂ν, ‖p‖ ≤ 1) {S : Set (Ambient 2)} (hS : MeasurableSet S)
    (hfin : volume S ≠ ⊤) (hRot : quarterTurn ⁻¹' S = S)
    (hSquare : ∀ x ∈ S, ‖x‖^2 ≤ 1/2) :
    (∫ x in S, groupDensity ν x) ≤ (19/10)*volume.real S := by
  have h := groupDensity_integral_le_of_quarterTurn ν hvUnit hS hfin hRot hSquare
    (majorant := fun _ => 19/10) (integrableOn_const hfin)
    (fun x hx => groupDensity_fourfold_le ν hvUnit (hSquare x hx))
  rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm] at h
  exact h

theorem groupDensity_outer_mass (ν : Measure (Ambient 3))
    [IsProbabilityMeasure ν] (hvUnit : ∀ᵐ p ∂ν, ‖p‖ ≤ 1) {S : Set (Ambient 2)} (hS : MeasurableSet S)
    (hfin : volume S ≠ ⊤)
    (hPad : ∀ x ∈ S, ‖x‖^2 ≤ 2*(1/2+(Certificate.eta:ℝ))^2) :
    (∫ x in S, groupDensity ν x) ≤ 6*volume.real S := by
  have hInt := groupDensity_integrableOn ν hvUnit hS hfin hPad
  have hC : IntegrableOn (fun _ : Ambient 2 => (6:ℝ)) S := integrableOn_const hfin
  have H := integral_mono_ae hInt hC (by
    filter_upwards [ae_restrict_mem (μ := volume) hS] with x hx
    exact groupDensity_le_six ν hvUnit (hPad x hx))
  rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm] at H
  exact H

end ABG4.PhysicalCoarseAge
