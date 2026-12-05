module

public import ABG4.PhysicalFineTileRatio
public import ABG4.FacetSlopes
public import ABG4.RellichR42FourierDecay

@[expose] public section
namespace ABG4.PhysicalFineModelVariation
open Set Metric MeasureTheory Harmonic ContinuousLinearMap WidthAgeGeometry PhysicalEdgeStrip WidthAgeFlux
  PhysicalActualFiniteAge PhysicalFineTileRatio PhysicalMixedFineTiles Periodic Rellich FacetSlopes ReflectedKernel TaperedGenerator InnerProductSpace
open scoped ENNReal ContDiff Gradient RealInnerProductSpace

noncomputable section

private theorem physicalG_smooth' {n : ℕ∞ω} : ContDiff ℝ n physicalG := by
  have h : physicalG = (fun w : Phase × ℝ => G w.1 w.2) ∘ phaseCoordinates := by
    funext x
    rw [Function.comp_apply,physicalG_eq]
    congr 1
    simp [phaseCoordinates,phase]
    ring
  exact h.symm ▸ G_smooth.comp phaseCoordinates.contDiff

private theorem oscillation_smooth' : ContDiff ℝ 2 FacetSlopes.oscillation := by
  have h : FacetSlopes.oscillation = fun x : Space => physicalG x-(x 2-523/500) := by
    funext x
    unfold physicalG FacetSlopes.oscillation
    ring
  rw [h]
  exact physicalG_smooth'.sub ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) (𝕜 := ℝ) 2).contDiff.sub contDiff_const)

private theorem oscillation_hessian_diagonal (x v : Space) (hx : 0 ≤ x 2) :
    |iteratedFDeriv ℝ 2 FacetSlopes.oscillation x ![v,v]| ≤ 96*‖v‖^2 := by
  let f : ℝ → Space := fun t => x+t • v
  have hF : ContDiff ℝ 2 f := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hDeriv (t : ℝ) : HasDerivAt f v t := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
  have hd : deriv f = fun _ => v := funext fun t => (hDeriv t).deriv
  have hZero : iteratedDeriv 2 f 0 = 0 := by
    rw [show (2:ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,hd,deriv_const]
  have hChain := second_chain oscillation_smooth' hF (0:ℝ)
  have hTerm : f (0:ℝ) = x := by simp [f]
  rw [hTerm,hd,hZero,map_zero,add_zero] at hChain
  rw [← hChain]
  exact r42_oscillation_second_sharp x v hx

private theorem local_hessian_operator_bound {f : Space → ℝ} (hf : ContDiff ℝ 2 f)
    {H : ℝ} (hH : 0 ≤ H) (x : Space)
    (hdiag : ∀ v : Space, |iteratedFDeriv ℝ 2 f x ![v,v]| ≤ H*‖v‖^2) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ H := by
  let B := fderiv ℝ (fderiv ℝ f) x
  have hSym (u v : Space) : B u v = B v u :=
    (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq u v
  have hQ (u : Space) : |B u u| ≤ H*‖u‖^2 := by
    have hh := hdiag u
    rw [iteratedFDeriv_two_apply] at hh
    exact hh
  have hUnit (u v : Space) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : |B u v| ≤ H := by
    have hPol : 4*B u v = B (u+v) (u+v)-B (u-v) (u-v) := by
      simp only [map_add,map_sub,add_apply,sub_apply,hSym v u]
      ring
    have hpar : ‖u+v‖^2+‖u-v‖^2 = 4 := by
      rw [norm_add_sq_real,norm_sub_sq_real,hu,hv]
      ring
    have hm := abs_add_le (B (u+v) (u+v)) (-B (u-v) (u-v))
    simp only [← sub_eq_add_neg,abs_neg,← hPol,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at hm
    have hb := add_le_add (hQ (u+v)) (hQ (u-v))
    have hh : H*‖u+v‖^2+H*‖u-v‖^2 = 4*H := by rw [← mul_add,hpar,mul_comm]
    linarith only [hm,hb,hh]
  have hB (u v : Space) : |B u v| ≤ H*‖u‖*‖v‖ := by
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
  apply ContinuousLinearMap.opNorm_le_bound _ hH
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hH (norm_nonneg _))
  intro v
  simpa only [Real.norm_eq_abs] using hB u v

/-- The actual R42 Fourier gradient changes by at most 96 times the
scaled Euclidean distance throughout the nonnegative-height half-space. -/
theorem physicalG_fderiv_variation {x y : Space} (hx : 0 ≤ x 2) (hy : 0 ≤ y 2) :
    ‖fderiv ℝ physicalG x-fderiv ℝ physicalG y‖ ≤ 96*‖x-y‖ := by
  let B : Set Space := {z | 0 ≤ z 2}
  let P := PiLp.proj 2 (fun _ : Fin 3 => ℝ) (𝕜 := ℝ) 2
  have hConv : Convex ℝ B := (convex_Ici (0:ℝ)).linear_preimage P.toLinearMap
  have hOsc := (oscillation_smooth'.fderiv_right (m := 1) (by decide)).differentiable (by decide)
  have hNorm (z : Space) (hz : z ∈ B) : ‖fderiv ℝ (fderiv ℝ FacetSlopes.oscillation) z‖ ≤ 96 :=
    local_hessian_operator_bound oscillation_smooth' (by norm_num) z
      (fun v => oscillation_hessian_diagonal z v hz)
  have e (z : Space) : fderiv ℝ physicalG z = P+fderiv ℝ FacetSlopes.oscillation z := by
    have h : physicalG = (fun z : Space => P z-523/500)+FacetSlopes.oscillation := rfl
    have hA : DifferentiableAt ℝ (fun z : Space => P z-523/500) z :=
      P.differentiableAt.sub_const _
    rw [h,fderiv_add hA (oscillation_smooth'.differentiable (by norm_num) z),
      fderiv_sub_const,P.fderiv]
  rw [e,e,add_sub_add_left_eq_sub]
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hOsc z) hNorm hConv hy hx

private theorem scaledPoint_eq_plane_normal (x : Ambient 2) (z : ℝ) :
    scaledPoint x z = epsilon⁻¹ • r42Plate x+(z/epsilon+2) • r42Normal := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> norm_num [scaledPoint,r42Plate,r42Normal,EuclideanSpace.basisFun_apply,
    EuclideanSpace.single,PiLp.add_apply,PiLp.smul_apply,div_eq_mul_inv] <;> ring

private theorem core_coord_strict {x : Ambient 2} (hx : x ∈ projectedCore) (i : Fin 2) :
    |x.ofLp i| < core := by
  have h : x ∈ square (Certificate.d:ℝ) := by rwa [square_d_eq_projectedCore]
  exact (h i).trans_lt (by norm_num [Certificate.d,Certificate.a,Certificate.w,core])

private theorem physical_gradient_norm_eq_fderiv (y : Space) :
    ‖∇ physicalG y‖ = ‖fderiv ℝ physicalG y‖ := by
  rw [← (toDual ℝ Space).norm_map (∇ physicalG y),toDual_gradient]

private theorem fderiv_vertical (y : Space) :
    fderiv ℝ physicalG y r42Normal = vertical (phase y) (y 2) := by
  have hN (s : ℝ) : y+s • r42Normal = WithLp.toLp 2 ![y 0,y 1,y 2+s] := by
    apply WithLp.ofLp_injective
    funext i
    fin_cases i <;> norm_num [r42Normal,EuclideanSpace.basisFun_apply,EuclideanSpace.single,
      PiLp.add_apply,PiLp.smul_apply]
  have hEq : (fun s : ℝ => physicalG (y+s • r42Normal)) = fun s : ℝ => G (phase y) (y 2+s) := by
    funext s
    rw [hN,physicalG_eq]
    simp [phase]
  have hLine : HasDerivAt (fun s : ℝ => y+s • r42Normal) r42Normal 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const r42Normal).const_add y
  have hF : HasFDerivAt physicalG (fderiv ℝ physicalG y) (y+(0:ℝ) • r42Normal) := by
    simpa only [zero_smul,add_zero] using
      ((physicalG_smooth' (n := 1)).differentiable (by norm_num) y).hasFDerivAt
  have hDeriv : HasDerivAt (fun s : ℝ => physicalG (y+s • r42Normal))
      (fderiv ℝ physicalG y r42Normal) 0 := by
    simpa only [Function.comp_def] using hF.comp_hasDerivAt (0:ℝ) hLine
  rw [hEq] at hDeriv
  have hVert := ((vertical_deriv (phase y) (y 2)).comp_of_eq (0:ℝ)
    ((hasDerivAt_id (0:ℝ)).const_add (y 2)) (by simp))
  exact hDeriv.unique (by simpa only [Function.comp_def, id_eq, mul_one] using hVert)

private theorem scaled_graph_difference {R : Ambient 2 → ℝ} {x y : Ambient 2}
    (hR : |R x-R y| ≤ (4/5:ℝ)*dist x y) :
    ‖scaledPoint x (R x)-scaledPoint y (R y)‖ ≤ (2/epsilon)*dist x y := by
  have he := epsilon_pos
  rw [scaledPoint_eq_plane_normal,scaledPoint_eq_plane_normal]
  have hEq : epsilon⁻¹ • r42Plate x+(R x/epsilon+2) • r42Normal-
      (epsilon⁻¹ • r42Plate y+(R y/epsilon+2) • r42Normal) =
      epsilon⁻¹ • r42Plate (x-y)+((R x-R y)/epsilon) • r42Normal := by
    rw [map_sub,smul_sub,sub_div,sub_smul,add_smul,add_smul]
    abel
  rw [hEq]
  calc
    _ ≤ ‖epsilon⁻¹ • r42Plate (x-y)‖ + ‖((R x-R y)/epsilon) • r42Normal‖ := norm_add_le _ _
    _ = epsilon⁻¹*dist x y + |R x-R y|/epsilon := by
      rw [norm_smul,norm_smul,r42Plate_norm,r42Normal_norm,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr he.le),abs_div,abs_of_pos he,mul_one,dist_eq_norm]
    _ ≤ epsilon⁻¹*dist x y + ((4/5:ℝ)*dist x y)/epsilon :=
      add_le_add le_rfl (div_le_div_of_nonneg_right hR he.le)
    _ ≤ _ := by
      simp_rw [div_eq_mul_inv]
      have hConst : (1+(4/5:ℝ)) ≤ 2 := by norm_num
      have hPos := mul_nonneg (inv_nonneg.mpr he.le) (dist_nonneg (x := x) (y := y))
      calc
        _ = (1+(4/5:ℝ))*(epsilon⁻¹*dist x y) := by ring
        _ ≤ 2*(epsilon⁻¹*dist x y) := mul_le_mul_of_nonneg_right hConst hPos
        _ = _ := by ring

/-- The actual periodic gradient along the physical strict core changes
by at most 192/ε times the physical horizontal distance. -/
theorem scaled_periodic_gradient_core_variation {T : Phase → ℝ}
    (d : PeriodicGraphData T) (hT : Continuous T)
    (hSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5:ℝ))
    {x y : Ambient 2} (hx : x ∈ projectedCore) (hy : y ∈ projectedCore) :
    ‖fderiv ℝ physicalG (scaledPoint x (lowerRoot T x)) -
       fderiv ℝ physicalG (scaledPoint y (lowerRoot T y))‖ ≤ (192/epsilon)*dist x y := by
  have hD := (taperRoot_contDiff d hT).differentiable (by norm_num)
  have hLip : |taperRoot d x-taperRoot d y| ≤ (4/5:ℝ)*dist x y := by
    simpa only [Real.norm_eq_abs,dist_eq_norm] using Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hD z) (fun z _ => hSlope z) (convex_univ : Convex ℝ (univ : Set (Ambient 2)))
      (mem_univ y) (mem_univ x)
  rw [← taperRoot_core d (core_coord_strict hx 0).le (core_coord_strict hx 1).le,
    ← taperRoot_core d (core_coord_strict hy 0).le (core_coord_strict hy 1).le]
  have hAbove (z : Ambient 2) : 0 ≤ scaledPoint z (taperRoot d z) 2 := by
    change 0 ≤ taperRoot d z/epsilon+2
    have h := (div_le_div_of_nonneg_right (taperRoot_depth d z).1 epsilon_pos.le)
    rw [show -2*epsilon/epsilon = -2 by field_simp [epsilon_pos.ne']] at h
    linarith only [h]
  exact (physicalG_fderiv_variation (hAbove x) (hAbove y)).trans <|
    (mul_le_mul_of_nonneg_left (scaled_graph_difference hLip) (by norm_num)).trans_eq (by ring)

private theorem space_decompose (v : Space) : r42Plate (dropLast v)+v 2 • r42Normal = v := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> norm_num [r42Plate,dropLast,r42Normal,EuclideanSpace.basisFun_apply,
    EuclideanSpace.single,PiLp.add_apply,PiLp.smul_apply] <;> rfl

private theorem norm_dropLast_le (v : Space) : ‖dropLast v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,Fin.sum_univ_three]
  change v 0^2+v 1^2 ≤ v 0^2+v 1^2+v 2^2
  linarith only [sq_nonneg (v 2)]

private theorem field_tangent_zero {T : Phase → ℝ} (d : PeriodicGraphData T) (hT : Continuous T)
    {x : Ambient 2} (hx : x ∈ projectedCore) (v : Ambient 2) :
    let R := taperRoot d
    let D := fderiv ℝ physicalG (scaledPoint x (R x))
    D (r42Plate v) = -(D r42Normal * (fderiv ℝ R x v)) := by
  let R := taperRoot d
  let L := fderiv ℝ R x
  let D := fderiv ℝ physicalG (scaledPoint x (R x))
  have hLine : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have hRoot : HasFDerivAt R L (x+(0:ℝ) • v) := by
    simpa only [zero_smul,add_zero] using ((taperRoot_contDiff d hT).differentiable (by norm_num) x).hasFDerivAt
  have hR : HasDerivAt (fun t : ℝ => R (x+t • v)) (L v) 0 := by
    simpa only [Function.comp_def] using hRoot.comp_hasDerivAt (0:ℝ) hLine
  have hX : HasDerivAt (fun t : ℝ => r42Plate (x+t • v)) (r42Plate v) 0 := by
    simpa only [Function.comp_def] using r42Plate.hasFDerivAt.comp_hasDerivAt (0:ℝ) hLine
  have hScaled : HasDerivAt (fun t : ℝ => scaledPoint (x+t • v) (R (x+t • v)))
      (epsilon⁻¹ • (r42Plate v+(L v) • r42Normal)) 0 := by
    have H := (hX.const_smul epsilon⁻¹).add (((hR.div_const epsilon).add_const 2).smul_const r42Normal)
    convert H using 1
    · funext t
      rw [scaledPoint_eq_plane_normal]
      rfl
    · rw [smul_add,smul_smul,div_eq_mul_inv,mul_comm epsilon⁻¹]
  have hAt : HasFDerivAt physicalG D (scaledPoint (x+(0:ℝ) • v) (R (x+(0:ℝ) • v))) := by
    simpa only [zero_smul,add_zero,D] using
      ((physicalG_smooth' (n := 1)).differentiable (by norm_num) (scaledPoint x (R x))).hasFDerivAt
  have hF : HasDerivAt (fun t : ℝ => physicalG (scaledPoint (x+t • v) (R (x+t • v))))
      (D (epsilon⁻¹ • (r42Plate v+(L v) • r42Normal))) 0 := by
    simpa only [Function.comp_def] using hAt.comp_hasDerivAt (0:ℝ) hScaled
  have hC (i : Fin 2) : Continuous (fun t : ℝ => |(x+t • v).ofLp i|) := by fun_prop
  have hN (i : Fin 2) : ∀ᶠ t : ℝ in nhds 0, |(x+t • v).ofLp i| < core := by
    change (fun t : ℝ => |(x+t • v).ofLp i|) ⁻¹' Iio core ∈ nhds (0:ℝ)
    apply (hC i).continuousAt.preimage_mem_nhds
    apply Iio_mem_nhds
    simpa only [zero_smul,add_zero] using core_coord_strict hx i
  have hEq : (fun t : ℝ => (0:ℝ)) =ᶠ[nhds 0] fun t => physicalG (scaledPoint (x+t • v) (R (x+t • v))) := by
    filter_upwards [hN 0,hN 1] with t h₀ h₁
    have hh := scaledG_lowerRoot d (x+t • v)
    rw [← taperRoot_core d h₀.le h₁.le,scaledG] at hh
    exact ((mul_eq_zero.mp hh).resolve_left epsilon_pos.ne').symm
  have H := (hF.congr_of_eventuallyEq hEq).unique (hasDerivAt_const 0 (0:ℝ))
  rw [map_smul,smul_eq_mul,map_add,map_smul,smul_eq_mul] at H
  have H' := (mul_eq_zero.mp H).resolve_left (inv_ne_zero epsilon_pos.ne')
  change D (r42Plate v) = -(D r42Normal * L v)
  linarith only [H',mul_comm (D r42Normal) (L v)]

/-- On the strict physical core, the graph slope bound gives the exact
`q ≤ 2 p_v` comparison for the genuine Fourier gradient. -/
theorem scaled_fourier_norm_le_twice_vertical {T : Phase → ℝ} (d : PeriodicGraphData T)
    (hT : Continuous T) (hSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5:ℝ))
    (hV : ∀ p, (1/8:ℝ) ≤ vertical p (T p)) {x : Ambient 2} (hx : x ∈ projectedCore) :
    √(Q (scaledPhase x) (T (scaledPhase x))) ≤ 2*vertical (scaledPhase x) (T (scaledPhase x)) := by
  let R := taperRoot d
  let pt := scaledPoint x (R x)
  let L := fderiv ℝ R x
  let D := fderiv ℝ physicalG pt
  let w := D r42Normal
  have hRoot : R x = lowerRoot T x := taperRoot_core d (core_coord_strict hx 0).le (core_coord_strict hx 1).le
  have hY : phase pt = scaledPhase x := rfl
  have hZ : pt 2 = T (scaledPhase x) := by
    change R x/epsilon+2 = _
    rw [hRoot,lowerRoot_unscale]
  have hW : w = vertical (scaledPhase x) (T (scaledPhase x)) := by
    change fderiv ℝ physicalG pt r42Normal = _
    rw [fderiv_vertical,hY,hZ]
  have hw : 0 ≤ w := by rw [hW]; exact (by norm_num : (0:ℝ) ≤ 1/8).trans (hV _)
  rw [← hW,← hZ,← hY,Q_eq_physical_gradient,physical_gradient_norm_eq_fderiv,
    Real.sqrt_sq (norm_nonneg _)]
  change ‖D‖ ≤ 2*w
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let z := dropLast v
  have hs : |L z| ≤ (4/5:ℝ)*‖v‖ := by
    have hl := L.le_opNorm z
    rw [Real.norm_eq_abs] at hl
    exact hl.trans (mul_le_mul (hSlope x) (norm_dropLast_le v) (norm_nonneg _) (by norm_num))
  have hZ' : |v 2| ≤ ‖v‖ := PiLp.norm_apply_le v 2
  have ht : D (r42Plate z) = -(w * L z) := field_tangent_zero d hT hx z
  calc
    _ = |-(w*L z)+(v 2)*w| := by
      have hDecomp : D v = D (r42Plate z+v 2 • r42Normal) :=
        congrArg (fun z : Space => D z) (space_decompose v).symm
      rw [Real.norm_eq_abs,hDecomp,map_add,map_smul,smul_eq_mul,ht]
    _ ≤ w* |L z| +|v 2| *w := by
      simpa only [abs_neg,abs_mul,abs_of_nonneg hw] using abs_add_le (-(w*L z)) ((v 2)*w)
    _ ≤ w*((4/5:ℝ)*‖v‖)+‖v‖*w := add_le_add (mul_le_mul_of_nonneg_left hs hw)
      (mul_le_mul_of_nonneg_right hZ' hw)
    _ ≤ _ := by nlinarith only [mul_nonneg hw (norm_nonneg v)]

/-- On the exact graph, the Euclidean model norm times the graph Jacobian
is `Q/p_v` in the physical chart's projected coordinates. -/
theorem scaled_fourier_projected_mass_eq {T : Phase → ℝ} (d : PeriodicGraphData T)
    (hT : Continuous T) (hV : ∀ p, (1/8:ℝ) ≤ vertical p (T p))
    {x : Ambient 2} (hx : x ∈ projectedCore) :
    let p := scaledPhase x
    √(1+‖fderiv ℝ (taperRoot d) x‖^2) * √(Q p (T p)) = Q p (T p)/vertical p (T p) := by
  dsimp only
  let R := taperRoot d
  let pt := scaledPoint x (R x)
  let L := fderiv ℝ R x
  let D := fderiv ℝ physicalG pt
  let w := D r42Normal
  let J := Real.sqrt (1+‖L‖^2)
  have hRoot : R x = lowerRoot T x := taperRoot_core d (core_coord_strict hx 0).le (core_coord_strict hx 1).le
  have hY : phase pt = scaledPhase x := rfl
  have hZ : pt 2 = T (scaledPhase x) := by
    change R x/epsilon+2 = _
    rw [hRoot,lowerRoot_unscale]
  have hW : w = vertical (scaledPhase x) (T (scaledPhase x)) := by
    change fderiv ℝ physicalG pt r42Normal = _
    rw [fderiv_vertical,hY,hZ]
  have hw : 0 < w := by rw [hW]; exact (by norm_num : (0:ℝ) < 1/8).trans_le (hV _)
  have hQ : Q (scaledPhase x) (T (scaledPhase x)) = ‖D‖^2 := by
    rw [← hZ,← hY,Q_eq_physical_gradient,physical_gradient_norm_eq_fderiv]
  let B₂ := EuclideanSpace.basisFun (Fin 2) ℝ
  let B₃ := EuclideanSpace.basisFun (Fin 3) ℝ
  have hPlate (i : Fin 2) : r42Plate (B₂ i) = B₃ i.castSucc := by
    apply WithLp.ofLp_injective
    funext j
    fin_cases i <;> fin_cases j <;> norm_num [B₂,B₃,r42Plate,EuclideanSpace.basisFun_apply,
      EuclideanSpace.single,Fin.castSucc,Fin.isValue]
  have h0 : D (B₃ 0) = -(w*L (B₂ 0)) := by
    rw [show B₃ 0 = r42Plate (B₂ 0) from (hPlate 0).symm]
    exact field_tangent_zero d hT hx _
  have h1 : D (B₃ 1) = -(w*L (B₂ 1)) := by
    rw [show B₃ 1 = r42Plate (B₂ 1) from (hPlate 1).symm]
    exact field_tangent_zero d hT hx _
  have h2 : D (B₃ 2) = w := rfl
  have hF : ‖D‖^2 = w^2*(1+‖L‖^2) := by
    rw [B₃.norm_dual D,B₂.norm_dual L,Fin.sum_univ_three,Fin.sum_univ_two,h0,h1,h2]
    ring
  have hEq : ‖D‖ = w*J := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hw.le (Real.sqrt_nonneg _))).mp
    rw [hF,mul_pow,show J^2 = 1+‖L‖^2 from Real.sq_sqrt (by positivity)]
  change J*√(Q (scaledPhase x) (T (scaledPhase x))) = _
  rw [hQ,← hW,Real.sqrt_sq (norm_nonneg _),hEq]
  field_simp [hw.ne']

/-- The positive unweighted projected periodic model has the bounds used
in the actual fine tile ratio. The graph Jacobian bound is written as
`√Q ≤ 2 p_v` on the exact zero graph. -/
theorem fine_periodic_model_core_bounds {T : Phase → ℝ}
    (d : PeriodicGraphData T) (hT : Continuous T)
    (hSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5:ℝ))
    (hV : ∀ p, (1/8:ℝ) ≤ vertical p (T p)) :
    let v := fun x => Q (scaledPhase x) (T (scaledPhase x))/vertical (scaledPhase x) (T (scaledPhase x))
    (∀ x ∈ projectedCore, (1/8:ℝ) ≤ v x ∧ v x ≤ 800) ∧
    (∀ x ∈ projectedCore, ∀ y ∈ projectedCore,
      |v x-v y| ≤ ((2:ℝ)^15/(Certificate.eps:ℝ))*dist x y) := by
  dsimp only
  let pt (x : Ambient 2) := scaledPoint x (lowerRoot T x)
  let L (x : Ambient 2) := fderiv ℝ physicalG (pt x)
  let q (x : Ambient 2) := ‖L x‖
  let w (x : Ambient 2) := L x r42Normal
  have hAbove (x : Ambient 2) : 0 ≤ pt x 2 := by
    change 0 ≤ lowerRoot T x/epsilon+2
    rw [lowerRoot_unscale]
    exact (d.height (scaledPhase x)).1
  have hPhase (x : Ambient 2) : phase (pt x) = scaledPhase x := rfl
  have hHeight (x : Ambient 2) : pt x 2 = T (scaledPhase x) := lowerRoot_unscale T x
  have hW (x : Ambient 2) : w x = vertical (scaledPhase x) (T (scaledPhase x)) := by
    change fderiv ℝ physicalG (pt x) r42Normal = _
    rw [fderiv_vertical,hPhase,hHeight]
  have hQ (x : Ambient 2) : Q (scaledPhase x) (T (scaledPhase x)) = q x^2 := by
    rw [← hHeight x,← hPhase x,Q_eq_physical_gradient,physical_gradient_norm_eq_fderiv]
  have hJ' (x : Ambient 2) (hx : x ∈ projectedCore) : q x ≤ 2*w x := by
    have H := scaled_fourier_norm_le_twice_vertical d hT hSlope hV hx
    rwa [← hW x,hQ x,Real.sqrt_sq (norm_nonneg _)] at H
  have hWLo (x : Ambient 2) : (1/8:ℝ) ≤ w x := by rw [hW]; exact hV _
  have hWpos (x : Ambient 2) : 0 < w x := (by norm_num : (0:ℝ) < 1/8).trans_le (hWLo x)
  refine ⟨fun x _ => ?_,fun x hx y hy => ?_⟩
  · rw [hQ,← hW]
    have hn : w x ≤ q x := by
      have H := (L x).le_opNorm r42Normal
      rw [r42Normal_norm,mul_one,Real.norm_eq_abs] at H
      exact (le_abs_self _).trans H
    have hq : q x ≤ 10 := physicalG_fderiv_norm_le_ten _ (hAbove x)
    constructor
    · apply (le_div_iff₀ (hWpos x)).mpr
      have hh := pow_le_pow_left₀ (hWpos x).le hn 2
      nlinarith only [hh,mul_le_mul_of_nonneg_right (hWLo x) (hWpos x).le]
    · apply (div_le_iff₀ (hWpos x)).mpr
      have hh := pow_le_pow_left₀ (norm_nonneg _) hq 2
      nlinarith only [hh,hWLo x]
  · rw [hQ,hQ,← hW,← hW]
    have hv := scaled_periodic_gradient_core_variation d hT hSlope hx hy
    change ‖L x-L y‖ ≤ (192/epsilon)*dist x y at hv
    have hq : |q x-q y| ≤ (192/epsilon)*dist x y := by
      exact (abs_norm_sub_norm_le (L x) (L y)).trans hv
    have hw : |w x-w y| ≤ (192/epsilon)*dist x y := by
      have hBW := (L x-L y).le_opNorm r42Normal
      rw [sub_apply,r42Normal_norm,mul_one,Real.norm_eq_abs] at hBW
      exact hBW.trans hv
    refine (model_projected_ratio_difference (hWpos x) (hWpos y) (norm_nonneg _) (norm_nonneg _)
      (hJ' x hx) (hJ' y hy)).trans ?_
    have hA := mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 4)
    have hB := mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 4)
    refine (add_le_add hA hB).trans ?_
    have hnum : 4*(192/epsilon)+4*(192/epsilon) ≤ (2:ℝ)^15/(Certificate.eps:ℝ) := by
      norm_num [epsilon,Certificate.eps]
    rw [← add_mul]
    convert mul_le_mul_of_nonneg_right hnum (dist_nonneg (x := x) (y := y)) using 1
    ring

/-- The actual old coefficient times the exact smooth projected Fourier
model satisfies the sharp ratio on every eligible whole mesh tile. -/
theorem actualFineTiles_model_ratio {T : Phase → ℝ} (d : PeriodicGraphData T)
    (hT : Continuous T) (hSlope : ∀ x, ‖fderiv ℝ (taperRoot d) x‖ ≤ (4/5:ℝ))
    (hV : ∀ p, (1/8:ℝ) ≤ vertical p (T p))
    {u : Space → ℝ} (data : R42FlatOldSiteData u) :
    let U := oddHalfBallData (plateReflection r42Normal) (plateHeight r42Normal) u
    let f := fun x => √(1+‖fderiv ℝ (taperRoot d) x‖^2) *
      (r42Alpha U x * √(Q (scaledPhase x) (T (scaledPhase x))))
    ∀ k ∈ actualFineTiles, ∃ m ≥ 0, ∀ᵐ x ∂volume.restrict (meshTile k),
      m ≤ f x ∧ f x ≤ (Certificate.ratio : ℝ)*m := by
  dsimp only
  intro k hk
  obtain ⟨hLo,hLip⟩ := fine_periodic_model_core_bounds d hT hSlope hV
  obtain ⟨m,hm,hM⟩ := actualFineTiles_ratio_of_projected_model data hLo hLip k hk
  refine ⟨m,hm,?_⟩
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_meshTile k),hM] with x hx h
  have hCore : x ∈ projectedCore := fineTiles_subset_projectedCore (mem_iUnion₂.mpr ⟨k,hk,hx⟩)
  have hh := scaled_fourier_projected_mass_eq d hT hV hCore
  rw [mul_left_comm,hh]
  exact h


end

end ABG4.PhysicalFineModelVariation
