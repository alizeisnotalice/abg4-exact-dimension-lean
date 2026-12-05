module

public import ABG4.ReflectedKernel
public import ABG4.RellichTraceIdentification
public import Harmonic.OutwardPotential
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Local affine-face continuation of the Brownian flux potential

An exact half-ball chart of an outward stage gives a smooth continuation of
the Brownian flux potential through the flat face. The one-sided agreement
includes the plate, and the exterior-ball argument is local to the chart.
-/

@[expose] public section

namespace ABG4.ReflectedKernel

open Filter Function Harmonic InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Laplacian Topology

noncomputable section

/-- Interior smoothness of the actual Brownian potential follows by clipping
its exit data to the frontier, where the height is bounded. -/
theorem contDiffOn_planarFluxPotential {D : Set (Ambient 3)} {H : ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ x ∈ D, -H ≤ planarHeight (n := 2) x) :
    ContDiffOn ℝ ∞ (planarFluxPotential (n := 2) D) D := by
  let height := planarHeight (n := 2)
  let f := (frontier D).indicator height
  have hCont : ContDiff ℝ ∞ height :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) (Fin.last 2)).contDiff
  have hf : Measurable f := continuous_planarHeight.measurable.indicator isClosed_frontier.measurableSet
  have hBound (x : Ambient 3) : ‖f x‖ ≤ |H| := by
    by_cases hx : x ∈ frontier D
    · have hlo : -H ≤ height x :=
        closure_minimal (show D ⊆ {y | -H ≤ height y} from hLower)
          (isClosed_le continuous_const continuous_planarHeight) (frontier_subset_closure hx)
      have hhi : height x ≤ 0 := by
        rw [frontier, hD.interior_eq] at hx
        exact le_of_not_gt (fun h ↦ hx.2 (hUpper h))
      rw [show f x = height x from indicator_of_mem hx _, Real.norm_eq_abs, abs_of_nonpos hhi]
      linarith [le_abs_self H]
    · simp [f, indicator_of_notMem hx]
  have hSmooth := contDiffOn_exitPotential (by decide : 0 < 3) hD
    (fun x _ ↦ planar_ae_finiteExit x hLower) hf hBound
  refine (hCont.contDiffOn.sub hSmooth).congr fun x hx ↦ ?_
  rw [planarFluxPotential_eq_exitPotential]
  change height x - exitPotential D height x = height x - exitPotential D f x
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_iff.2 (harmonicMeasure_frontier_compl hD hx)] with y hy
  exact (indicator_of_mem hy _).symm

private theorem continuousAt_planarFluxPotential_of_halfBall {D : Set (Ambient 3)} {H R : ℝ}
    {c n p : Ambient 3} (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ x ∈ D, -H ≤ planarHeight (n := 2) x) (hn : ‖n‖ = 1)
    (hHalf : ∀ x ∈ ball c R, x ∈ D ↔ 0 < plateHeight n (x - c)) (hp : p ∈ ball c R) :
    ContinuousAt (planarFluxPotential (n := 2) D) p := by
  by_cases hpD : p ∈ D
  · exact (harmonicOnNhd_planarFluxPotential hD hUpper hLower p hpD).1.continuousAt
  by_cases hpF : p ∈ frontier D
  · have hSide : plateHeight n (p - c) ≤ 0 := le_of_not_gt fun h ↦ hpD ((hHalf p hp).2 h)
    have hRem : 0 < R - dist p c := sub_pos.mpr (mem_ball.mp hp)
    refine continuousAt_planarFluxPotential_of_exteriorBalls hD hUpper hLower hpF
      (a := 1/4) (R := R - dist p c) (by norm_num) hRem fun s hs hsR ↦ ?_
    let z := p - (s/2) • n
    have hz : dist z p = s/2 := by
      rw [dist_eq_norm, show z - p = -((s/2) • n) by dsimp [z]; abel,
        norm_neg, norm_smul, hn, Real.norm_eq_abs, abs_of_pos (by positivity), mul_one]
    refine ⟨z, by linarith, fun y hy ↦ ?_⟩
    have hyz : dist y z < s/4 := by
      have h := mem_ball.mp hy
      linarith
    have hyB : y ∈ ball c R := by
      rw [mem_ball]
      linarith [dist_triangle y z c, dist_triangle z p c]
    have hY : plateHeight n (y - z) < s/4 := by
      rw [plateHeight_apply]
      exact (real_inner_le_norm _ _).trans_lt (by simpa [hn, dist_eq_norm] using hyz)
    have hN : plateHeight n n = 1 := by
      rw [plateHeight_apply, real_inner_self_eq_norm_sq, hn]
      norm_num
    have hSplit : y - c = (y - z) + (p - c) - (s/2) • n := by dsimp [z]; abel
    have hFinal : plateHeight n (y - c) ≤ 0 := by
      rw [hSplit, map_sub, map_add, map_smul, smul_eq_mul, hN]
      linarith
    exact fun hyD ↦ (not_lt_of_ge hFinal) ((hHalf y hyB).1 hyD)
  · have hpcl : p ∉ closure D := fun h ↦ hpF ⟨h, fun hi ↦ hpD (interior_subset hi)⟩
    have hOpen : (closure D)ᶜ ∈ 𝓝 p := isClosed_closure.isOpen_compl.mem_nhds hpcl
    have heq : planarFluxPotential (n := 2) D =ᶠ[𝓝 p] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [hOpen] with y hy
      exact planarFluxPotential_eq_zero_of_notMem hD (fun hyD ↦ hy (subset_closure hyD))
    exact continuousAt_const.congr heq.symm

private theorem fderiv_translate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Ambient 3 → F} {c x : Ambient 3} (hf : DifferentiableAt ℝ f (x + c)) :
    fderiv ℝ (fun y ↦ f (y + c)) x = fderiv ℝ f (x + c) := by
  have ht := (hasFDerivAt_id (𝕜 := ℝ) x).add_const c
  simpa [Function.comp_def] using (hf.hasFDerivAt.comp x ht).fderiv

private theorem laplacian_translate {f : Ambient 3 → ℝ} {c x : Ambient 3}
    (hf : ContDiffAt ℝ 2 f (x + c)) :
    (Δ (fun y ↦ f (y + c))) x = (Δ f) (x + c) := by
  have hNear : (fun y ↦ fderiv ℝ (fun z ↦ f (z + c)) y) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ f (y + c) := by
    have ht : Tendsto (fun y : Ambient 3 ↦ y + c) (𝓝 x) (𝓝 (x+c)) :=
      (continuous_id.add continuous_const).continuousAt
    filter_upwards [ht.eventually (hf.eventually (by norm_num))] with y hy
    exact fderiv_translate (hy.differentiableAt (by norm_num))
  have hF : DifferentiableAt ℝ (fderiv ℝ f) (x+c) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, hNear.fderiv_eq, fderiv_translate hF]


/-- On the closed physical half of a smaller affine chart, the actual Brownian
potential is the restriction of a globally smooth function. The chart itself
supplies the exterior balls needed for continuity at its plate. -/
theorem exists_smooth_planarFluxPotential_of_halfBall {D : Set (Ambient 3)} {H R : ℝ}
    {c n : Ambient 3} (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ x ∈ D, -H ≤ planarHeight (n := 2) x) (hR : 0 < R) (hn : ‖n‖ = 1)
    (hHalf : ∀ x ∈ ball c R, x ∈ D ↔ 0 < plateHeight n (x - c)) :
    ∃ W : Ambient 3 → ℝ, ContDiff ℝ ∞ W ∧
      EqOn W (planarFluxPotential (n := 2) D)
        (closedBall c (R/4) ∩ {x | 0 ≤ plateHeight n (x - c)}) := by
  let U := planarFluxPotential (n := 2) D
  let b : ContDiffBump (0 : Ambient 3) := ⟨R/2, 3*R/4, by positivity, by linarith⟩
  let u₀ (x : Ambient 3) := U (x + c)
  let u (x : Ambient 3) := b x * u₀ x
  have hMove (x : Ambient 3) (hx : x ∈ ball 0 R) : x + c ∈ ball c R := by
    simpa [mem_ball, dist_eq_norm] using hx
  have hDom (x : Ambient 3) (hx : x ∈ ball 0 R) :
      x + c ∈ D ↔ 0 < plateHeight n x := by
    simpa only [add_sub_cancel_right] using hHalf (x+c) (hMove x hx)
  have hOut (x : Ambient 3) (hx : x ∉ ball 0 R) : u =ᶠ[𝓝 x] fun _ ↦ 0 := by
    have hxR : R ≤ dist x 0 := le_of_not_gt hx
    have hB : (closedBall (0 : Ambient 3) (3*R/4))ᶜ ∈ 𝓝 x :=
      isClosed_closedBall.isOpen_compl.mem_nhds (by
        change ¬ dist x 0 ≤ 3*R/4
        linarith)
    filter_upwards [hB] with y hy
    have hy' : b.rOut ≤ dist y 0 := le_of_lt (lt_of_not_ge hy)
    simp [u, b.zero_of_le_dist hy']
  have hu : Continuous u := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ ball 0 R
    · have ht : ContinuousAt (fun y : Ambient 3 ↦ y+c) x :=
        (continuous_id.add continuous_const).continuousAt
      have hU := continuousAt_planarFluxPotential_of_halfBall hD hUpper hLower hn hHalf (hMove x hx)
      have hu₀ : ContinuousAt u₀ x := by
        simpa only [u₀, U, Function.comp_def] using
          hU.comp (f := fun y : Ambient 3 ↦ y+c) (x := x) ht
      exact b.continuous.continuousAt.mul hu₀
    · exact continuousAt_const.congr (hOut x hx).symm
  have hu0 (x : Ambient 3) : 0 ≤ u x :=
    mul_nonneg b.nonneg (planarFluxPotential_nonneg hD hUpper hLower _)
  have huPlane (x : Ambient 3) (hx : plateHeight n x = 0) : u x = 0 := by
    by_cases hB : x ∈ ball 0 R
    · have hxD : x + c ∉ D := by rw [hDom x hB, hx]; exact lt_irrefl _
      simp [u, u₀, U, planarFluxPotential_eq_zero_of_notMem hD hxD]
    · exact (hOut x hB).self_of_nhds
  have hC := contDiffOn_planarFluxPotential hD hUpper hLower
  have hH := harmonicOnNhd_planarFluxPotential hD hUpper hLower
  have hSmall : ball (0 : Ambient 3) (R/2) ⊆ ball 0 R := ball_subset_ball (by linarith)
  have hNear (x : Ambient 3) (hx : x ∈ ball 0 (R/2)) : u =ᶠ[𝓝 x] u₀ := by
    filter_upwards [b.eventuallyEq_one_of_mem_ball hx] with y hy
    change b y = (1 : ℝ) at hy
    exact show b y * u₀ y = u₀ y from by rw [hy, one_mul]
  have hReg : ContDiffOn ℝ 3 u (ball 0 (R/2) ∩ {x | 0 < plateHeight n x}) := by
    intro x hx
    have hxD := (hDom x (hSmall hx.1)).2 hx.2
    have hCx : ContDiffAt ℝ 3 U (x+c) :=
      ((hC.of_le (by simp)) (x+c) hxD).contDiffAt (hD.mem_nhds hxD)
    have ht : ContDiffAt ℝ 3 (fun y : Ambient 3 ↦ y+c) x := by fun_prop
    exact ((hCx.comp x ht).congr_of_eventuallyEq (hNear x hx.1)).contDiffWithinAt
  have hLap : ∀ x ∈ ball 0 (R/2) ∩ {x | 0 < plateHeight n x}, (Δ u) x = 0 := by
    intro x hx
    have hxD := (hDom x (hSmall hx.1)).2 hx.2
    calc
      (Δ u) x = (Δ u₀) x := (laplacian_congr_nhds (hNear x hx.1)).self_of_nhds
      _ = (Δ U) (x+c) := laplacian_translate (hH _ hxD).1
      _ = (0 : ℝ) := (hH _ hxD).2.self_of_nhds
  let g := oddHalfBallData (plateReflection n) (plateHeight n) u
  have hg : ContDiffOn ℝ ∞ g (ball 0 (R/2)) :=
    (harmonicOnNhd_contDiffOn_oddHalfBallData (by positivity) hn hu hu0 huPlane hReg hLap).2
  let e : ContDiffBump (0 : Ambient 3) := ⟨R/4, R/3, by positivity, by linarith⟩
  let W₀ (x : Ambient 3) := e x * g x
  have hW₀ : ContDiff ℝ ∞ W₀ := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ ball (0 : Ambient 3) (R/2)
    · exact e.contDiff.contDiffAt.mul ((hg x hx).contDiffAt (isOpen_ball.mem_nhds hx))
    · have hxR : R/2 ≤ dist x 0 := le_of_not_gt hx
      have hB : (closedBall (0 : Ambient 3) (R/3))ᶜ ∈ 𝓝 x :=
        isClosed_closedBall.isOpen_compl.mem_nhds (by
          change ¬ dist x 0 ≤ R/3
          linarith)
      have he : W₀ =ᶠ[𝓝 x] (fun _ ↦ 0) := by
        filter_upwards [hB] with y hy
        have hy' : e.rOut ≤ dist y 0 := le_of_lt (lt_of_not_ge hy)
        simp [W₀, e.zero_of_le_dist hy']
      exact contDiffAt_const.congr_of_eventuallyEq he
  refine ⟨fun x ↦ W₀ (x-c), hW₀.comp (contDiff_id.sub contDiff_const), ?_⟩
  intro x hx
  have hDist : dist (x-c) (0 : Ambient 3) ≤ R/4 := by
    simpa only [mem_closedBall, dist_eq_norm, sub_zero] using hx.1
  have he : e (x-c) = 1 := e.one_of_mem_closedBall hDist
  have hb : b (x-c) = 1 := b.one_of_mem_closedBall (show dist (x-c) 0 ≤ R/2 by linarith)
  have hUp : 0 ≤ plateHeight n (x-c) := hx.2
  change e (x-c) * g (x-c) = U x
  rw [he, one_mul]
  unfold g oddHalfBallData
  rw [ite_eq_left hUp]
  simp [u, u₀, hb]


open ABG4.Periodic

private theorem rellichCartesianPoint_cartCoordinates (x : Ambient 3) :
    rellichCartesianPoint (cartCoordinates x) = x := by
  ext i
  fin_cases i <;> rfl

private theorem contDiff_rellichCartesianPoint : ContDiff ℝ ∞ rellichCartesianPoint := by
  let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
  have h : ContDiff ℝ ∞ (fun w : Phase × ℝ ↦ (![w.1.1, w.1.2, w.2] : Fin 3 → ℝ)) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_fst.comp contDiff_fst
    · exact contDiff_snd.comp contDiff_fst
    · exact contDiff_snd
  exact E.contDiff.comp h

private theorem unit_affineGraph_normal (a p₁ p₂ : ℝ) (q : Phase) :
    let P := fun p : Phase ↦ a + p₁ * p.1 + p₂ * p.2
    ∃ (n : Ambient 3) (k : ℝ), ‖n‖ = 1 ∧ 0 < k ∧
      ∀ w : Phase × ℝ,
        plateHeight n (rellichCartesianPoint w - rellichCartesianPoint (q, P q)) =
          k * (w.2 - P w.1) := by
  let P := fun p : Phase ↦ a + p₁ * p.1 + p₂ * p.2
  let v : Ambient 3 := WithLp.toLp 2 ![-p₁, -p₂, 1]
  have hv : 0 < ‖v‖ := by
    apply norm_pos_iff.mpr
    intro he
    have h := congrArg (fun y : Ambient 3 ↦ y (2 : Fin 3)) he
    change (1 : ℝ) = 0 at h
    norm_num at h
  let k := ‖v‖⁻¹
  have hk : 0 < k := inv_pos.mpr hv
  refine ⟨k • v, k, ?_, hk, fun w ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk]
    exact inv_mul_cancel₀ hv.ne'
  · rw [plateHeight_apply, real_inner_smul_right]
    congr 1
    simp only [PiLp.inner_apply, Fin.sum_univ_three, Real.inner_apply]
    change ((w.1.1 - q.1) * -p₁ + (w.1.2 - q.2) * -p₂ + (w.2 - P q) * 1) = w.2 - P w.1
    dsimp [P]
    ring

/-- A Cartesian affine face chart supplies the continuation required by the
Rellich trace theorem on any cap contained in the smaller closed chart. -/
theorem exists_smooth_cartesianPlanarFluxPotential_of_affineGraph
    {D : Set (Ambient 3)} {H R a p₁ p₂ L M : ℝ} {q : Phase}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ x ∈ D, -H ≤ planarHeight (n := 2) x) (hR : 0 < R)
    (hGraph : let P := fun p : Phase ↦ a + p₁ * p.1 + p₂ * p.2
      ∀ w : Phase × ℝ, rellichCartesianPoint w ∈ ball (rellichCartesianPoint (q, P q)) R →
        (rellichCartesianPoint w ∈ D ↔ P w.1 < w.2))
    (hCap : let P := fun p : Phase ↦ a + p₁ * p.1 + p₂ * p.2
      ∀ w ∈ rellichGraphCap P L M,
        rellichCartesianPoint w ∈ closedBall (rellichCartesianPoint (q, P q)) (R/4)) :
    let P := fun p : Phase ↦ a + p₁ * p.1 + p₂ * p.2
    (∃ W : Phase × ℝ → ℝ, ContDiff ℝ ∞ W ∧
      EqOn W (fun w ↦ planarFluxPotential (n := 2) D (rellichCartesianPoint w))
        (rellichGraphCap P L M)) ∧
    (∀ p : Phase, (p, P p) ∈ rellichGraphCap P L M →
      rellichCartesianPoint (p, P p) ∉ D) := by
  let P := fun p : Phase ↦ a + p₁ * p.1 + p₂ * p.2
  let c := rellichCartesianPoint (q, P q)
  obtain ⟨n, k, hn, hk, hN⟩ := unit_affineGraph_normal a p₁ p₂ q
  have hHalf (x : Ambient 3) (hx : x ∈ ball c R) : x ∈ D ↔ 0 < plateHeight n (x-c) := by
    obtain ⟨w, rfl⟩ : ∃ w, rellichCartesianPoint w = x :=
      ⟨cartCoordinates x, rellichCartesianPoint_cartCoordinates x⟩
    rw [hGraph w hx, hN w, mul_pos_iff_of_pos_left hk, sub_pos]
  obtain ⟨W, hW, hEq⟩ := exists_smooth_planarFluxPotential_of_halfBall hD hUpper hLower hR hn hHalf
  constructor
  · refine ⟨W ∘ rellichCartesianPoint, hW.comp contDiff_rellichCartesianPoint, fun w hw ↦ ?_⟩
    apply hEq
    refine ⟨hCap w hw, ?_⟩
    change 0 ≤ plateHeight n (rellichCartesianPoint w - c)
    rw [hN w]
    exact mul_nonneg hk.le (sub_nonneg.mpr hw.2.1)
  · intro p hp
    have hpB := closedBall_subset_ball (show R/4 < R by linarith) (hCap (p,P p) hp)
    rw [hGraph (p, P p) hpB]
    exact lt_irrefl _

#print axioms contDiffOn_planarFluxPotential
#print axioms exists_smooth_planarFluxPotential_of_halfBall
#print axioms exists_smooth_cartesianPlanarFluxPotential_of_affineGraph

end

end ABG4.ReflectedKernel
