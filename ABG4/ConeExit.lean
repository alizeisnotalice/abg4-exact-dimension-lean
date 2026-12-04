module

public import ABG4.StoppedCone
public import Harmonic.SupermeanExit
public import Harmonic.Exhaustion
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section
namespace ABG4.Cone
open Filter Harmonic MeasureTheory Metric Set
open scoped Topology NNReal Laplacian

theorem physicalBarrier_contDiffOn_punctured (apex : Ambient 3) :
    ContDiffOn ℝ 3 (physicalBarrier apex) ({apex}ᶜ) := by
  intro y hy
  have hy' : y ≠ apex := hy
  have hr0 : dist y apex ≠ 0 := dist_ne_zero.mpr hy'
  have hShift : ContDiffAt ℝ 3 (fun w : Ambient 3 => w - apex) y :=
    contDiffAt_id.sub contDiffAt_const
  have hr : ContDiffAt ℝ 3 (fun w : Ambient 3 => dist w apex) y := by
    simpa only [dist_eq_norm] using hShift.norm ℝ (sub_ne_zero.mpr hy')
  have ht : ContDiffAt ℝ 3 (polarAngle apex) y := by
    unfold polarAngle
    let P : Ambient 3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) 2
    have hcoord : ContDiffAt ℝ 3 (fun w : Ambient 3 => (w - apex).ofLp 2) y :=
      P.contDiff.contDiffAt.comp y hShift
    exact (contDiffAt_const.sub (hcoord.div hr hr0)).div contDiffAt_const (by norm_num)
  have hq : ContDiff ℝ 3 q := by
    change ContDiff ℝ 3 (fun t : ℝ => barrierPolynomial.eval t)
    simp only [barrierPolynomial, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    fun_prop
  exact ((hr.sqrt hr0).mul (hq.contDiffAt.comp y ht)).contDiffWithinAt

private theorem polarAngle_mem_Icc (apex y : Ambient 3) :
    polarAngle apex y ∈ Icc (0 : ℝ) 2 := by
  have hc : |(y - apex).ofLp 2| ≤ dist y apex := by
    rw [dist_eq_norm, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (y - apex) 2
  by_cases h : y = apex
  · subst y
    norm_num [polarAngle]
  have hr : 0 < dist y apex := dist_pos.mpr h
  have hupper := (div_le_one hr).mpr (abs_le.mp hc).2
  have hlower : -1 ≤ (y - apex).ofLp 2 / dist y apex :=
    (le_div_iff₀ hr).mpr (by simpa using (abs_le.mp hc).1)
  unfold polarAngle
  constructor
  · positivity
  · exact (div_le_iff₀ (by norm_num)).mpr (by linarith)

theorem continuous_physicalBarrier (apex : Ambient 3) : Continuous (physicalBarrier apex) := by
  have hc : ContDiffOn ℝ 3 (physicalBarrier apex) ({apex}ᶜ) :=
    physicalBarrier_contDiffOn_punctured apex
  have ho : IsOpen ({apex}ᶜ : Set (Ambient 3)) := isClosed_singleton.isOpen_compl
  apply continuous_iff_continuousAt.2
  intro x
  by_cases hx : x = apex
  · subst x
    have hq : Continuous q := barrierPolynomial.continuous
    obtain ⟨t₀, ht₀, hm⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 2)) hq.abs.continuousOn
    have hUpper (y : Ambient 3) : ‖physicalBarrier apex y‖ ≤
        Real.sqrt (dist y apex) * |q t₀| := by
      rw [physicalBarrier, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hm (polarAngle_mem_Icc apex y)) (Real.sqrt_nonneg _)
    have hzero : physicalBarrier apex apex = 0 := by simp [physicalBarrier]
    rw [ContinuousAt, hzero]
    apply squeeze_zero_norm hUpper
    have hR : Continuous (fun y : Ambient 3 => Real.sqrt (dist y apex)) :=
      Real.continuous_sqrt.comp (continuous_id.dist continuous_const)
    simpa using (hR.continuousAt (x := apex)).tendsto.mul_const (|q t₀|)
  · exact (hc.contDiffAt (ho.mem_nhds hx)).continuousAt

private theorem second_along_eq {f : Ambient 3 → ℝ} {U : Set (Ambient 3)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 3 f U) {x : Ambient 3} (hx : x ∈ U)
    (v : Ambient 3) :
    deriv (deriv (fun t : ℝ => f (x + t • v))) 0 = iteratedFDeriv ℝ 2 f x ![v, v] := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x hx
  let K := closedBall x (r / 2)
  have hKU : K ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans hrU
  obtain ⟨g, hg, _, hEq⟩ :=
    exists_contDiff_compactSupport_eqOn_isCompact (isCompact_closedBall x _) hU hKU hf
  have hgf : g =ᶠ[𝓝 x] f := by
    filter_upwards [closedBall_mem_nhds x (half_pos hr)] with y hy
    exact hEq hy
  let L : ℝ →L[ℝ] Ambient 3 := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hL : Tendsto (fun t : ℝ => x + L t) (𝓝 0) (𝓝 x) := by
    have h : Continuous (fun t : ℝ => x + L t) := continuous_const.add L.continuous
    have hh := (h.continuousAt (x := (0 : ℝ))).tendsto
    simpa only [map_zero, add_zero] using hh
  have hline := hgf.comp_tendsto hL
  have hEqLine : (fun t : ℝ => g (x + t • v)) =ᶠ[𝓝 0] (fun t : ℝ => f (x + t • v)) := hline
  rw [← hEqLine.deriv.deriv.eq_of_nhds, ← (hgf.iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds]
  change deriv (deriv ((fun u : Ambient 3 => g (x + u)) ∘ L)) 0 = _
  have hga : ContDiff ℝ 3 (fun u : Ambient 3 => g (x + u)) := hg.comp (by fun_prop)
  rw [show deriv (deriv ((fun u : Ambient 3 => g (x + u)) ∘ L)) =
      iteratedDeriv 2 ((fun u : Ambient 3 => g (x + u)) ∘ L) by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]]
  rw [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hga _ (by norm_num),
    iteratedFDeriv_comp_add_left]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, add_zero, L,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]
  rw [show (fun _ : Fin 2 => v) = ![v, v] by ext i; fin_cases i <;> rfl]

theorem physicalBarrier_laplacian_eq (apex y : Ambient 3) (hy : y ≠ apex) :
    (Δ (physicalBarrier apex)) y = angularOperator (polarAngle apex y) /
      (dist y apex * Real.sqrt (dist y apex)) := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hU : IsOpen ({apex}ᶜ : Set (Ambient 3)) := isClosed_singleton.isOpen_compl
  have hLine (i : Fin 3) :=
    second_along_eq hU (physicalBarrier_contDiffOn_punctured apex) (show y ∈ ({apex}ᶜ) from hy) (e i)
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e, Fin.sum_univ_three,
    ← hLine 0, ← hLine 1, ← hLine 2]
  have hh : dist y apex ^ 2 =
      (y-apex).ofLp 0 ^ 2 + (y-apex).ofLp 1 ^ 2 + (y-apex).ofLp 2 ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have Y (i j : Fin 3) (t : ℝ) :
      (y + t • e i - apex).ofLp j = (y - apex).ofLp j + if j = i then t else 0 := by
    by_cases hij : j = i <;> simp [e, EuclideanSpace.basisFun_apply, hij, add_sub_right_comm]
  simp only [physicalBarrier_eq_cartesian apex (y + _), Y]
  have htrace := cartesian_laplacian_eq (dist_pos.mpr hy) hh.symm
  simpa [cartesianLaplacian, polarAngle, Y] using htrace

/-- The R42 angular barrier satisfies the stopped supermean inequality for
ordinary Brownian motion. The apex may be on the boundary. -/
theorem physicalBarrier_exit_supermean {D : Set (Ambient 3)} (hD : IsOpen D)
    (hb : Bornology.IsBounded D) (apex pole : Ambient 3) (hp : pole ∈ D)
    (hApex : apex ∉ D) (hSector : D ⊆ coneSector apex) :
    (∫ y, physicalBarrier apex y ∂harmonicMeasure D pole) ≤ physicalBarrier apex pole := by
  let Dn (j : ℕ) := D ∩ {y | 1 / (j + 1 : ℝ) < dist y apex}
  have hOpen (j : ℕ) : IsOpen (Dn j) :=
    hD.inter (isOpen_lt continuous_const (continuous_id.dist continuous_const))
  have hMono : Monotone Dn := by
    intro i j hij x hx
    refine ⟨hx.1, ?_⟩
    have hden : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
    exact (one_div_le_one_div_of_le (by positivity) hden).trans_lt hx.2
  have hbJ (j : ℕ) : Bornology.IsBounded (Dn j) := hb.subset inter_subset_left
  have hUnion : ⋃ j, Dn j = D := by
    apply le_antisymm
    · exact iUnion_subset fun _ => inter_subset_left
    · intro x hx
      have hne : x ≠ apex := fun e => hApex (e ▸ hx)
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
      exact mem_iUnion.mpr ⟨j, hx, hj⟩
  have hPol : ∀ᶠ j in atTop, pole ∈ Dn j := by
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hUnion.symm ▸ hp)
    exact (eventually_ge_atTop j).mono fun _ hj' => hMono hj' hj
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall apex).1 hb.closure
  have hVal (y : Ambient 3) (hy : y ∈ closure D) :
      0 ≤ physicalBarrier apex y ∧ physicalBarrier apex y ≤ Real.sqrt R := by
    have ha := angle_in_sector ((coneSector_closed apex).closure_subset_iff.2 hSector hy)
    have hq := angular_range ha.1 ha.2
    unfold physicalBarrier
    exact ⟨mul_nonneg (Real.sqrt_nonneg _) (by linarith [hq.1]),
      (mul_le_of_le_one_right (Real.sqrt_nonneg _) hq.2).trans (Real.sqrt_le_sqrt (hR hy))⟩
  let f := fun y : Ambient 3 => min (Real.sqrt R) (max 0 (physicalBarrier apex y))
  have hf : Continuous f := continuous_const.min (continuous_const.max (continuous_physicalBarrier apex))
  have hfeq : EqOn f (physicalBarrier apex) (closure D) := fun y hy => by
    have h := hVal y hy
    simp [f, max_eq_right h.1, min_eq_right h.2]
  let b := BoundedContinuousFunction.ofNormedAddCommGroup f hf (Real.sqrt R)
    (fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Real.sqrt_nonneg _) (le_max_left _ _))]
      exact min_le_left _ _)
  have hfin : ∀ᵐ path ∂euclideanWiener 3 pole, exitTime (⋃ j, Dn j) path ≠ ⊤ := by
    rw [hUnion]
    exact euclideanWiener_ae_finiteExit (by decide) pole hb
  have hl := tendsto_integral_firstExitLaw_iUnion hOpen hMono (euclideanWiener 3 pole) hfin b
  rw [hUnion] at hl
  change Tendsto (fun j => ∫ x, b x ∂harmonicMeasure (Dn j) pole) atTop
    (𝓝 (∫ x, b x ∂harmonicMeasure D pole)) at hl
  have hGlobal : (∫ y, b y ∂harmonicMeasure D pole) =
      ∫ y, physicalBarrier apex y ∂harmonicMeasure D pole := by
    apply integral_congr_ae
    filter_upwards [ae_iff.mpr (harmonicMeasure_frontier_compl hD hp)] with y hy
    exact hfeq (frontier_subset_closure hy)
  rw [← hGlobal]
  apply le_of_tendsto hl
  filter_upwards [hPol] with j hj
  have hClose := closure_mono (show Dn j ⊆ D from inter_subset_left)
  have hloc : closure (Dn j) ⊆ {apex}ᶜ := by
    intro y hy
    have hclosed : closure (Dn j) ⊆ {y | 1 / (j + 1 : ℝ) ≤ dist y apex} :=
      closure_minimal (fun w (hx : w ∈ Dn j) => by
        change 1 / (j + 1 : ℝ) ≤ dist w apex
        exact hx.2.le) (isClosed_le continuous_const (continuous_id.dist continuous_const))
    change y ≠ apex
    intro e
    have hBad := hclosed hy
    subst y
    exact (not_le_of_gt (by positivity : (0 : ℝ) < 1 / (j + 1 : ℝ))) (by simpa using hBad)
  have hLap (y : Ambient 3) (hy : y ∈ Dn j) : (Δ (physicalBarrier apex)) y ≤ 0 := by
    have hyne : y ≠ apex := hloc (subset_closure hy)
    rw [physicalBarrier_laplacian_eq apex y hyne]
    have hAngle := angle_in_sector (hSector hy.1)
    exact div_nonpos_of_nonpos_of_nonneg (angular_supersolution hAngle.1 hAngle.2) (by positivity)
  calc
    (∫ y, b y ∂harmonicMeasure (Dn j) pole) =
        ∫ y, physicalBarrier apex y ∂harmonicMeasure (Dn j) pole := by
      apply integral_congr_ae
      filter_upwards [ae_iff.mpr (harmonicMeasure_frontier_compl (hOpen j) hj)] with y hy
      exact hfeq (hClose (frontier_subset_closure hy))
    _ ≤ physicalBarrier apex pole := integral_harmonicMeasure_le_of_laplacian_nonpos
      (by decide) pole (hOpen j) (hbJ j) hj isClosed_singleton.isOpen_compl hloc
      (physicalBarrier_contDiffOn_punctured apex) hLap

theorem exit_charge_in_punctured_cone {D : Set (Ambient 3)} (hD : IsOpen D)
    (hb : Bornology.IsBounded D) (apex pole : Ambient 3) (hp : pole ∈ D)
    (hApex : apex ∉ D) (hSector : D ⊆ coneSector apex) (R : ℝ) (hR : 0 < R)
    (hstart : dist pole apex / R ≤ 4 / 8^24) :
    (harmonicMeasure D pole).real {y | R ≤ dist y apex} ≤ 390625 / 134971226324992 :=
  exit_charge_in_cone hD hb apex pole hp hSector R hR hstart
    (physicalBarrier_exit_supermean hD hb apex pole hp hApex hSector)

end ABG4.Cone
