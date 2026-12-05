module

public import ABG4.PeriodicTensorPeano4
public import ABG4.RealInterval

@[expose] public section
namespace ABG4.R42FourthQuadrature
open Set Finset MeasureTheory intervalIntegral ABG4.Periodic ABG4.PeriodicTensorPeano4
open scoped BigOperators ContDiff Interval

noncomputable def radius : ℝ := Real.pi/256

theorem radius_pos : 0 < radius := by unfold radius; positivity

theorem full_period : cut radius 256 = 2*Real.pi := by unfold cut radius; ring

private theorem vertical_iso {q : Phase} {z : ℝ} (h : vertical q z ≠ 0) :
    (fderiv ℝ (fun w : Phase × ℝ => G w.1 w.2) (q,z) ∘L
      ContinuousLinearMap.inr ℝ Phase ℝ).IsInvertible := by
  let L := fderiv ℝ (fun w : Phase × ℝ => G w.1 w.2) (q,z) ∘L
    ContinuousLinearMap.inr ℝ Phase ℝ
  have hL (r : ℝ) : L r = vertical q z * r := by
    calc
      L r = L (r • (1:ℝ)) := by simp
      _ = r • L 1 := L.map_smul r 1
      _ = vertical q z * r := by change r * vertical q z = _; ring
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := (vertical q z)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
  · apply ContinuousLinearMap.ext
    intro r
    change L ((vertical q z)⁻¹ * r) = r
    rw [hL, ← mul_assoc, mul_inv_cancel₀ h, one_mul]
  · apply ContinuousLinearMap.ext
    intro r
    change (vertical q z)⁻¹ * L r = r
    rw [hL, ← mul_assoc, inv_mul_cancel₀ h, one_mul]

/-- A continuously selected simple zero has all the regularity needed for
the fourth-order quadrature rule. -/
theorem root_smooth_four {T : Phase → ℝ} (hT : Continuous T)
    (hzero : ∀ q, G q (T q) = 0) (hpos : ∀ q, 0 < vertical q (T q)) :
    ContDiff ℝ 4 T := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  have hd : ContDiffAt ℝ 4 (fun w : Phase × ℝ => G w.1 w.2) (q,T q) :=
    G_smooth.contDiffAt
  let hne : (4 : ℕ∞ω) ≠ 0 := by norm_num
  let hi := vertical_iso (hpos q).ne'
  have H := hd.eventually_apply_eq_iff_implicitFunction hne hi
  have ht : Filter.Tendsto (fun yy => (yy,T yy)) (nhds q) (nhds (q,T q)) :=
    continuousAt_id.prodMk hT.continuousAt
  apply (hd.contDiffAt_implicitFunction hne hi).congr_of_eventuallyEq
  filter_upwards [ht.eventually H] with y hy
  exact (hy.mp ((hzero y).trans (hzero q).symm)).symm

theorem density_smooth_four {T : Phase → ℝ} (hT : ContDiff ℝ 4 T)
    (hpos : ∀ q, 0 < vertical q (T q)) : ContDiff ℝ 4 (H T) := by
  have hG : ContDiff ℝ 4 (fun q => (q,T q)) := contDiff_id.prodMk hT
  have hp : ContDiff ℝ 4 (fun q => vertical q (T q)) :=
    (partial_smooth ((0,0),1)).comp hG
  have hu : ContDiff ℝ 4 (fun q => phaseU q (T q)) :=
    (partial_smooth ((1,0),0)).comp hG
  have hv : ContDiff ℝ 4 (fun q => phaseV q (T q)) :=
    (partial_smooth ((0,1),0)).comp hG
  have hq : ContDiff ℝ 4 (fun q => Q q (T q)) := by
    unfold Q
    fun_prop
  have hl := hq.log (fun q => (Q_pos (hpos q)).ne')
  apply ContDiff.div _ contDiff_const (fun _ => two_ne_zero)
  exact (((hq.mul hl).div hp (fun q => (hpos q).ne')).sub hq).add contDiff_const

theorem directional_translate (v : Phase × ℝ) (q : Phase) (z : ℝ) (i j : ℤ) :
    directional v (q.1 + (i : ℝ)*(2*Real.pi),q.2 + (j : ℝ)*(2*Real.pi)) z =
      directional v q z := by
  let t : Phase × ℝ := (((i : ℝ)*(2*Real.pi),(j : ℝ)*(2*Real.pi)),0)
  let F := fun w : Phase × ℝ => G w.1 w.2
  have ht (w : Phase × ℝ) : w+t =
      ((w.1.1 + (i : ℝ)*(2*Real.pi),w.1.2 + (j : ℝ)*(2*Real.pi)),w.2) := by
    rcases w with ⟨⟨x,y⟩,r⟩
    simp [t, Prod.mk_add_mk]
  have htrans : (fun w : Phase × ℝ => F (w+t)) = F := by
    funext w
    rw [ht]
    exact G_translate w.1 w.2 i j
  have hF : Differentiable ℝ F := G_smooth.differentiable (n := 1) (by norm_num)
  have hd := (hF ((q,z)+t)).hasFDerivAt.comp (q,z)
    ((hasFDerivAt_id (𝕜 := ℝ) (q,z)).add_const t)
  have hd' : HasFDerivAt F (fderiv ℝ F ((q,z)+t)) (q,z) := by
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id, htrans] using hd
  have h := congrArg (fun D : (Phase × ℝ) →L[ℝ] ℝ => D v) hd'.fderiv
  simpa only [directional, F, ht] using h.symm

theorem density_translate {T : Phase → ℝ}
    (hT : ∀ (q : Phase) (i j : ℤ),
      T (q.1 + (i : ℝ)*(2*Real.pi),q.2 + (j : ℝ)*(2*Real.pi)) = T q)
    (q : Phase) (i j : ℤ) :
    H T (q.1 + (i : ℝ)*(2*Real.pi),q.2 + (j : ℝ)*(2*Real.pi)) = H T q := by
  simp only [H,Q,hT,vertical,phaseU,phaseV,directional_translate]

private theorem deriv_period_end {f : ℝ → ℝ} {P : ℝ}
    (hp : ∀ x, f (x+P) = f x) : deriv f P = deriv f 0 := by
  have hfun : (fun x => f (x+P)) = f := funext hp
  have h := deriv_comp_add_const f P 0
  rw [hfun, zero_add] at h
  exact h.symm

/-- Coarse exact target. The two rational comparison thresholds leave a
strict gap in the frozen entropy inequality. -/
theorem entropy_of_fourth_boxes {T : Phase → ℝ}
    (hT₄ : ContDiff ℝ 4 T) (hpos : ∀ q, 0 < vertical q (T q))
    (hTper : ∀ (q : Phase) (i j : ℤ),
      T (q.1 + (i : ℝ)*(2*Real.pi),q.2 + (j : ℝ)*(2*Real.pi)) = T q)
    (Mx My : ℕ → ℕ → ℝ)
    (hx : ∀ i < 256, ∀ j < 256, ∀ x ∈ tile radius i, ∀ y ∈ tile radius j,
      |iteratedDeriv 4 (fun t => H T (t,y)) x| ≤ Mx i j)
    (hy : ∀ i < 256, ∀ j < 256, ∀ y ∈ tile radius j,
      |iteratedDeriv 4 (fun t => H T (middle radius i,t)) y| ≤ My i j)
    (hm : (∑ i ∈ range 256, ∑ j ∈ range 256, H T (middle radius i,middle radius j)) /
      (256 : ℝ)^2 ≤ -35503/10^7)
    (hM : (∑ i ∈ range 256, ∑ j ∈ range 256, (Mx i j+My i j)) / (256:ℝ)^2 ≤ 755) :
    periodMean T < -(3549/1000000 : ℝ) := by
  have hfx (y : ℝ) :
      deriv (fun x => H T (x,y)) (cut radius 256) = deriv (fun x => H T (x,y)) 0 := by
    rw [full_period]
    apply deriv_period_end
    intro x
    simpa using density_translate hTper (x,y) 1 0
  have hfy (i : ℕ) :
      deriv (fun y => H T (middle radius i,y)) (cut radius 256) =
        deriv (fun y => H T (middle radius i,y)) 0 := by
    rw [full_period]
    apply deriv_period_end
    intro y
    simpa using density_translate hTper (middle radius i,y) 0 1
  have h := tensor_upper radius_pos (density_smooth_four hT₄ hpos) hfx (fun i _ => hfy i) Mx My hx hy
  have hscaled := div_le_div_of_nonneg_right h (show 0 ≤ (256 : ℝ)^2 by positivity)
  rw [full_period, intervalIntegral.integral_div] at hscaled
  have scale : (2*radius)*((2*radius)*(256:ℝ)^2) = (2*Real.pi)^2 := by unfold radius; ring
  rw [div_div, div_div, scale, add_div] at hscaled
  replace hscaled : periodMean T ≤ _ := hscaled
  have hr : radius ≤ ((22/7)/256 : ℝ) := by
    unfold radius
    gcongr
    linarith only [Real.pi_lt_d20]
  have e : 7*radius^4/360 * 755 ≤ (2210791/6629282021376 : ℝ) := by
    calc
      _ ≤ 7*((22/7)/256 : ℝ)^4/360 * 755 := by gcongr; exact radius_pos.le
      _ = _ := by norm_num
  have hquadrature : (7 * radius ^ 4 / 360) *
      (∑ i ∈ range 256, ∑ j ∈ range 256, (Mx i j+My i j)) / (256 : ℝ)^2 ≤
      (2210791/6629282021376 : ℝ) := by
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hM (by positivity)).trans e
  exact (hscaled.trans (add_le_add hm hquadrature)).trans_lt (by norm_num)

end ABG4.R42FourthQuadrature
