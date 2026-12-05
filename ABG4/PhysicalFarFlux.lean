module

public import ABG4.PhysicalFarGreen
public import ABG4.PhysicalEntropyFar
public import ABG4.PhysicalPotentialCorrection
public import Harmonic.AffineFaceFlux
import Harmonic.CarlesonExit
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The actual Brownian Green flux on an affine face

The pointwise exterior occupation identity gives a reflected expression
on the fluid side. Each remaining Newtonian source is away from the
face and can be averaged at the exit of a smaller full ball.
-/

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal Laplacian RealInnerProductSpace Topology

@[expose] public section

namespace ABG4.PhysicalFarFlux
open Harmonic

noncomputable section

private theorem newton_le_of_dist_ge {y x : Ambient 3} {d : ℝ}
    (hd : 0 < d) (hxy : d ≤ dist x y) :
    newtonKernel3 y x ≤ 1 / (4*Real.pi*d) := by
  unfold newtonKernel3
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hxy (by positivity))

private theorem dist_ge_of_radial_separation {c x y : Ambient 3} {r R : ℝ}
    (hx : x ∈ closedBall c r) (hy : y ∉ ball c R) : R-r ≤ dist x y := by
  have h := dist_triangle y x c
  rw [dist_comm y x] at h
  have hy' : R ≤ dist y c := le_of_not_gt hy
  have hx' : dist x c ≤ r := hx
  linarith

private def sourcePotential (θ : Measure (Ambient 3)) (x : Ambient 3) : ℝ :=
  ∫ y, newtonKernel3 y x ∂θ

private theorem measurable_sourcePotential (θ : Measure (Ambient 3)) [IsFiniteMeasure θ] :
    Measurable (sourcePotential θ) :=
  (measurable_newtonKernel3.stronglyMeasurable.integral_prod_left').measurable

private theorem sourcePotential_bound {θ : Measure (Ambient 3)} [IsFiniteMeasure θ]
    {c : Ambient 3} {r R : ℝ} (hrR : r < R)
    (hSource : ∀ᵐ y ∂θ, y ∉ ball c R) {x : Ambient 3} (hx : x ∈ closedBall c r) :
    ‖sourcePotential θ x‖ ≤ (1 / (4*Real.pi*(R-r))) * θ.real univ := by
  apply norm_integral_le_of_norm_le_const
  filter_upwards [hSource] with y hy
  rw [Real.norm_of_nonneg (newtonKernel3_nonneg y x)]
  exact newton_le_of_dist_ge (sub_pos.mpr hrR) (dist_ge_of_radial_separation hx hy)

private theorem sourcePotential_stopped {θ : Measure (Ambient 3)} [IsFiniteMeasure θ]
    {c : Ambient 3} {r R : ℝ} (hrR : r < R)
    (hSource : ∀ᵐ y ∂θ, y ∉ ball c R) {x : Ambient 3} (hx : x ∈ ball c r) :
    sourcePotential θ x =
      exitPotential (ball c r) ((closedBall c r).indicator (sourcePotential θ)) x := by
  let ν := harmonicMeasure (ball c r) x
  have hFin := euclideanWiener_ae_finiteExit (by norm_num : 0 < 3) x
    (domain := ball c r) isBounded_ball
  let : IsProbabilityMeasure ν := firstExitLaw_isProbabilityMeasure isOpen_ball _ hFin
  have hBoundary : ∀ᵐ z ∂ν, z ∈ closedBall c r :=
    (ae_iff.mpr (harmonicMeasure_frontier_compl isOpen_ball hx)).mono fun z hz =>
      closure_ball_subset_closedBall hz.1
  have hInt : Integrable (fun zy : Ambient 3 × Ambient 3 => newtonKernel3 zy.2 zy.1)
      (ν.prod θ) := by
    have hm : Measurable (fun zy : Ambient 3 × Ambient 3 => newtonKernel3 zy.2 zy.1) :=
      by unfold newtonKernel3; fun_prop
    apply (integrable_const (1 / (4*Real.pi*(R-r)) : ℝ)).mono' hm.aestronglyMeasurable
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hm.norm measurable_const)).mpr
    filter_upwards [hBoundary] with z hz
    filter_upwards [hSource] with y hy
    rw [Real.norm_of_nonneg (newtonKernel3_nonneg y z)]
    exact newton_le_of_dist_ge (sub_pos.mpr hrR) (dist_ge_of_radial_separation hz hy)
  calc
    sourcePotential θ x = ∫ y, ∫ z, newtonKernel3 y z ∂ν ∂θ := by
      apply integral_congr_ae
      filter_upwards [hSource] with y hy
      have hOut : y ∉ closure (ball c r) := fun hc =>
        hy ((closedBall_subset_ball hrR) (closure_ball_subset_closedBall hc))
      have h := (integral_exit_newtonKernel3_of_notMem_closure isOpen_ball hx hOut hFin).2
      simpa only [newtonKernel3, dist_comm] using h.symm
    _ = ∫ z, ∫ y, newtonKernel3 y z ∂θ ∂ν := (integral_integral_swap hInt).symm
    _ = _ := integral_congr_ae (hBoundary.mono fun z hz =>
      show sourcePotential θ z = ((closedBall c r).indicator (sourcePotential θ)) z from
        (indicator_of_mem hz _).symm)

private def flatReflection (c v : Ambient 3) (x : Ambient 3) : Ambient 3 :=
  c + (ℝ ∙ v)ᗮ.reflection (x-c)

private theorem flatReflection_isometry (c v : Ambient 3) :
    Isometry (flatReflection c v) := by
  apply Isometry.of_dist_eq
  intro x y
  simp [flatReflection]

private theorem flatReflection_continuous (c v : Ambient 3) : Continuous (flatReflection c v) :=
  (flatReflection_isometry c v).continuous

private theorem flatReflection_center (c v : Ambient 3) : flatReflection c v c = c := by
  simp [flatReflection]

private theorem flatReflection_dist_center (c v x : Ambient 3) :
    dist (flatReflection c v x) c = dist x c := by
  simpa only [flatReflection_center] using (flatReflection_isometry c v).dist_eq x c

private theorem flatReflection_involutive (c v : Ambient 3) : Involutive (flatReflection c v) := by
  intro x
  simp [flatReflection, add_comm c]

private theorem flatReflection_height (c v x : Ambient 3) :
    ⟪flatReflection c v x - c, v⟫_ℝ = -⟪x-c,v⟫_ℝ := by
  let L := (ℝ ∙ v)ᗮ.reflection
  have h : L v = -v := Submodule.reflection_orthogonalComplement_singleton_eq_neg v
  have hInner := L.inner_map_map (x-c) v
  rw [h, inner_neg_right] at hInner
  simp only [flatReflection, add_comm c, add_sub_cancel_right]
  apply neg_injective
  simpa using hInner

private theorem flatReflection_fixed {c v x : Ambient 3} (hx : ⟪x-c,v⟫_ℝ = 0) :
    flatReflection c v x = x := by
  rw [flatReflection, Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hx)]
  exact add_sub_cancel _ _

private theorem newton_flatReflection (c v y x : Ambient 3) :
    newtonKernel3 y (flatReflection c v x) = newtonKernel3 (flatReflection c v y) x := by
  have h := (flatReflection_isometry c v).dist_eq x (flatReflection c v y)
  rw [flatReflection_involutive c v y] at h
  simp only [newtonKernel3, h]

private theorem exists_smooth_sourcePotential {θ : Measure (Ambient 3)} [IsFiniteMeasure θ]
    {c : Ambient 3} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hSource : ∀ᵐ y ∂θ, y ∉ ball c R) :
    ∃ g : Ambient 3 → ℝ, ContDiff ℝ 2 g ∧
      (∀ x ∈ ball c (r/2), (Δ g) x = 0) ∧ EqOn g (sourcePotential θ) (ball c (r/2)) := by
  let f := (closedBall c r).indicator (sourcePotential θ)
  let u := exitPotential (ball c r) f
  let b : ContDiffBump c := ⟨r/2, 3*r/4, by positivity, by linarith⟩
  let g := (b : Ambient 3 → ℝ) * u
  have hf : Measurable f := (measurable_sourcePotential θ).indicator measurableSet_closedBall
  have hBnd (x : Ambient 3) : ‖f x‖ ≤ (1 / (4*Real.pi*(R-r))) * θ.real univ := by
    dsimp only [f]
    by_cases hx : x ∈ closedBall c r
    · rw [indicator_of_mem hx]
      exact sourcePotential_bound hrR hSource hx
    · rw [indicator_of_notMem hx, norm_zero]
      positivity
  have hFin (x : Ambient 3) (_ : x ∈ ball c r) :=
    euclideanWiener_ae_finiteExit (by norm_num : 0 < 3) x (domain := ball c r) isBounded_ball
  have hHar := harmonicOnNhd_exitPotential (by norm_num : 0 < 3) isOpen_ball hFin hf hBnd
  have hDiff : ContDiffOn ℝ 2 u (ball c r) :=
    (contDiffOn_exitPotential (by norm_num : 0 < 3) isOpen_ball hFin hf hBnd).of_le (by simp)
  have hGr : ContDiff ℝ 2 g := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ ball c r
    · exact b.contDiff.contDiffAt.mul ((hDiff x hx).contDiffAt (isOpen_ball.mem_nhds hx))
    · have hOut : x ∉ closedBall c (3*r/4) := fun hh =>
        hx ((closedBall_subset_ball (by linarith : 3*r/4 < r)) hh)
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hOut] with z hz
      have hz' : z ∉ ball c b.rOut := fun hh => hz (ball_subset_closedBall hh)
      have hb0 : b z = 0 := notMem_support.mp (by rwa [b.support_eq])
      simp [g, hb0]
  have hEq : EqOn g u (ball c (r/2)) := by
    intro x hx
    change b x * u x = u x
    rw [b.one_of_mem_closedBall (ball_subset_closedBall hx), one_mul]
  refine ⟨g, hGr, ?_, ?_⟩
  · intro x hx
    have hMem : ∀ᶠ z in 𝓝 x, z ∈ ball c (r/2) := isOpen_ball.mem_nhds hx
    have he : g =ᶠ[𝓝 x] u := hMem.mono (fun _ hz => hEq hz)
    have hx' : x ∈ ball c r := ball_subset_ball (by linarith : r/2 ≤ r) hx
    exact (laplacian_congr_nhds he).eq_of_nhds.trans (hHar x hx').2.eq_of_nhds
  · intro x hx
    have hx' : x ∈ ball c r := ball_subset_ball (by linarith : r/2 ≤ r) hx
    exact (hEq hx).trans (sourcePotential_stopped hrR hSource hx').symm

private theorem below_flat_face_notMem_closure {D : Set (Ambient 3)} {c v x : Ambient 3}
    {R : ℝ} (hFlat : ∀ y ∈ ball c R, y ∈ D ↔ 0 < ⟪y-c,v⟫_ℝ)
    (hx : x ∈ ball c R) (hBelow : ⟪x-c,v⟫_ℝ < 0) : x ∉ closure D := by
  let S : Set (Ambient 3) := ball c R ∩ {y | ⟪y-c,v⟫_ℝ < 0}
  have hs : IsOpen S := isOpen_ball.inter
    (isOpen_lt ((continuous_id.sub continuous_const).inner continuous_const) continuous_const)
  intro h
  obtain ⟨y, hy, hyD⟩ := mem_closure_iff_nhds.mp h S (hs.mem_nhds ⟨hx, hBelow⟩)
  exact (not_lt_of_ge ((hFlat y hy.1).mp hyD).le) hy.2

private theorem local_frontier_flat_face {D : Set (Ambient 3)} (hD : IsOpen D)
    {c v y : Ambient 3} {R : ℝ} (hFlat : ∀ z ∈ ball c R, z ∈ D ↔ 0 < ⟪z-c,v⟫_ℝ)
    (hy : y ∈ frontier D) (hyR : y ∈ ball c R) : ⟪y-c,v⟫_ℝ = 0 := by
  have hNot : y ∉ D := by
    have h := hy.2
    rwa [hD.interior_eq] at h
  apply le_antisymm (le_of_not_gt fun h => hNot ((hFlat y hyR).mpr h))
  exact le_of_not_gt fun h => below_flat_face_notMem_closure hFlat hyR h hy.1

private theorem measurable_newtonKernel3_left (x : Ambient 3) :
    Measurable (fun y => newtonKernel3 y x) := by
  unfold newtonKernel3
  fun_prop

private theorem sourcePotential_map_reflection (θ : Measure (Ambient 3)) (c v x : Ambient 3) :
    sourcePotential (θ.map (flatReflection c v)) x = sourcePotential θ (flatReflection c v x) := by
  unfold sourcePotential
  rw [integral_map (flatReflection_continuous c v).measurable.aemeasurable
    (measurable_newtonKernel3_left x).aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun y => (newton_flatReflection c v y x).symm)

/-- The actual killed Brownian Green admits a smooth harmonic continuation
across the flat chart away from its pole. The continuation vanishes on
the plane and agrees pointwise with Green on the fluid side. -/
theorem exists_brownianGreen3_affineFace_continuation
    (c : Ambient 3) (L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3) {D : Set (Ambient 3)} (hD : IsOpen D)
    {p : Ambient 3} (hp : p ∈ D)
    (hFin : ∀ᵐ w ∂euclideanWiener 3 p, exitTime D w ≠ ⊤)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hpFar : p ∉ ball c R)
    (hFlat : ∀ y ∈ ball c R, y ∈ D ↔ 0 < ⟪y-c,affineFaceNormal L⟫_ℝ) :
    ∃ g : Ambient 3 → ℝ, ContDiff ℝ 2 g ∧
      (∀ x ∈ ball c (r/2), (Δ g) x = 0) ∧
      (∀ x ∈ ball c (r/2), ⟪x-c,affineFaceNormal L⟫_ℝ = 0 → g x = 0) ∧
      (∀ x ∈ ball c (r/2), 0 < ⟪x-c,affineFaceNormal L⟫_ℝ →
        g x = brownianGreen3 D p x) := by
  let v := affineFaceNormal L
  let ρ := flatReflection c v
  let F := (ball c R)ᶜ
  let μ := harmonicMeasure D p
  let θ := μ.restrict F
  let θ' := θ.map ρ
  let : IsProbabilityMeasure μ := firstExitLaw_isProbabilityMeasure hD _ hFin
  have hMeasF : MeasurableSet F := isOpen_ball.measurableSet.compl
  have hFar : ∀ᵐ y ∂θ, y ∉ ball c R := ae_restrict_mem hMeasF
  have hMeasρ : Measurable ρ := (flatReflection_continuous c v).measurable
  have hFar' : ∀ᵐ y ∂θ', y ∉ ball c R := by
    apply (ae_map_iff hMeasρ.aemeasurable hMeasF).mpr
    filter_upwards [hFar] with y hy
    change ¬ dist (flatReflection c v y) c < R
    rw [flatReflection_dist_center]
    exact hy
  have hPole : ∀ᵐ y ∂Measure.dirac p, y ∉ ball c R :=
    (ae_dirac_iff hMeasF).mpr hpFar
  have hPole' : ∀ᵐ y ∂Measure.dirac (ρ p), y ∉ ball c R := by
    apply (ae_dirac_iff hMeasF).mpr
    change ¬ dist (flatReflection c v p) c < R
    rw [flatReflection_dist_center]
    exact hpFar
  obtain ⟨gp, hgp, hLgp, hEgp⟩ := exists_smooth_sourcePotential hr hrR hPole
  obtain ⟨gp', hgp', hLgp', hEgp'⟩ := exists_smooth_sourcePotential hr hrR hPole'
  obtain ⟨gm, hgm, hLgm, hEgm⟩ := exists_smooth_sourcePotential hr hrR hFar
  obtain ⟨gm', hgm', hLgm', hEgm'⟩ := exists_smooth_sourcePotential hr hrR hFar'
  let g := fun x => (gp x-gp' x) - (gm x-gm' x)
  have hCg : ContDiff ℝ 2 g := (hgp.sub hgp').sub (hgm.sub hgm')
  have hLg (x : Ambient 3) (hx : x ∈ ball c (r/2)) : (Δ g) x = 0 := by
    have hCgp := hgp.contDiffAt (x := x)
    have hCgp' := hgp'.contDiffAt (x := x)
    have hCgm := hgm.contDiffAt (x := x)
    have hCgm' := hgm'.contDiffAt (x := x)
    have hpSub : (Δ (fun z => gp z-gp' z)) x = (Δ gp) x - (Δ gp') x :=
      hCgp.laplacian_sub hCgp'
    have hmSub : (Δ (fun z => gm z-gm' z)) x = (Δ gm) x - (Δ gm') x :=
      hCgm.laplacian_sub hCgm'
    calc
      (Δ g) x = (Δ (fun z => gp z-gp' z)) x - (Δ (fun z => gm z-gm' z)) x :=
        (hCgp.sub hCgp').laplacian_sub (hCgm.sub hCgm')
      _ = (0 : ℝ) := by rw [hpSub, hmSub, hLgp x hx, hLgp' x hx, hLgm x hx, hLgm' x hx]; ring
  have hEq (x : Ambient 3) (hx : x ∈ ball c (r/2)) :
      g x = (newtonKernel3 p x - newtonKernel3 p (ρ x)) -
        (sourcePotential θ x - sourcePotential θ (ρ x)) := by
    have hd (y : Ambient 3) : sourcePotential (Measure.dirac y) x = newtonKernel3 y x :=
      integral_dirac' _ y (measurable_newtonKernel3_left x).stronglyMeasurable
    have hMap : sourcePotential θ' x = sourcePotential θ (ρ x) :=
      sourcePotential_map_reflection θ c v x
    have hN : newtonKernel3 p (ρ x) = newtonKernel3 (ρ p) x :=
      newton_flatReflection c v p x
    change (gp x-gp' x) - (gm x-gm' x) = _
    rw [hEgp hx, hEgp' hx, hEgm hx, hEgm' hx, hd, hd, hMap, hN]
  refine ⟨g, hCg, hLg, ?_, ?_⟩
  · intro x hx hPlane
    have hFix : ρ x = x := flatReflection_fixed hPlane
    simp only [hEq x hx, hFix, sub_self]
  · intro x hx hPos
    have hxR : x ∈ ball c R := ball_subset_ball (by linarith : r/2 ≤ R) hx
    have hxD : x ∈ D := (hFlat x hxR).mpr hPos
    have hρxR : ρ x ∈ ball c R := by
      change dist (flatReflection c v x) c < R
      rw [flatReflection_dist_center]
      exact hxR
    have hρxOut : ρ x ∉ closure D := below_flat_face_notMem_closure hFlat hρxR (by
      rw [flatReflection_height]
      exact neg_neg_of_pos hPos)
    obtain ⟨hInt, hG⟩ := brownianGreen3_pointwise_formula hD hp hxD hFin
    obtain ⟨hInt', hOutside⟩ := integral_exit_newtonKernel3_of_notMem_closure hD hp hρxOut hFin
    have hSplit : sourcePotential θ x - sourcePotential θ (ρ x) =
      (∫ y, newtonKernel3 y x ∂μ) - ∫ y, newtonKernel3 y (ρ x) ∂μ := by
      unfold sourcePotential
      rw [← integral_sub hInt hInt', ← integral_sub hInt.restrict hInt'.restrict,
        ← integral_indicator hMeasF]
      apply integral_congr_ae
      filter_upwards [ae_iff.mpr (harmonicMeasure_frontier_compl hD hp)] with y hy
      by_cases hyR : y ∈ ball c R
      · have hyPlane := local_frontier_flat_face hD hFlat hy hyR
        have hyFix : flatReflection c v y = y := flatReflection_fixed hyPlane
        rw [indicator_of_notMem (show y ∉ F from fun h => h hyR), newton_flatReflection,
          hyFix, sub_self]
      · exact indicator_of_mem (show y ∈ F from hyR) _
    rw [hEq x hx, hSplit, hG, hOutside]
    ring

private theorem eventually_mem_positive_side_ray {c v x : Ambient 3} (hv : ‖v‖ = 1)
    {V : Set (Ambient 3)} (hV : IsOpen V) (hx : x ∈ V) (hPlane : ⟪x-c,v⟫_ℝ = 0) :
    ∀ᶠ t : ℝ in 𝓝[Ioi 0] 0, x + t • v ∈ V ∧ 0 < ⟪x + t • v-c,v⟫_ℝ := by
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ V :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.tendsto
      (hV.mem_nhds (by simpa using hx))
  filter_upwards [hNear.filter_mono nhdsWithin_le_nhds,
    (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[Ioi 0] 0, 0 < t)] with t ht ht0
  refine ⟨ht, ?_⟩
  rw [add_sub_right_comm, inner_add_left, hPlane, zero_add,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
  exact ht0

/-- On the smaller affine chart, the actual finite-pole Brownian exit
law is surface area weighted by the inward Green derivative. -/
theorem brownianGreen3_affineFace_flux
    (c : Ambient 3) (L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3) {D : Set (Ambient 3)} (hD : IsOpen D)
    {p : Ambient 3} (hp : p ∈ D)
    (hFin : ∀ᵐ w ∂euclideanWiener 3 p, exitTime D w ≠ ⊤)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hpFar : p ∉ ball c R)
    (hFlat : ∀ y ∈ ball c R, y ∈ D ↔ 0 < ⟪y-c,affineFaceNormal L⟫_ℝ) :
    ∃ g : Ambient 3 → ℝ, ContDiff ℝ 2 g ∧
      (∀ x ∈ ball c (r/2), ⟪x-c,affineFaceNormal L⟫_ℝ = 0 → g x = 0) ∧
      (∀ x ∈ ball c (r/2), 0 < ⟪x-c,affineFaceNormal L⟫_ℝ →
        g x = brownianGreen3 D p x) ∧
      (harmonicMeasure D p).restrict (ball c (r/2)) =
        (affineFaceDerivativeMeasure c L g).restrict (ball c (r/2)) := by
  let v := affineFaceNormal L
  let V := ball c (r/2)
  let u := brownianGreen3 D p
  let μ := harmonicMeasure D p
  let : IsProbabilityMeasure μ := firstExitLaw_isProbabilityMeasure hD _ hFin
  have hVR : V ⊆ ball c R := ball_subset_ball (by linarith)
  obtain ⟨g, hg, hLap, hPlate, hAgree⟩ :=
    exists_brownianGreen3_affineFace_continuation c L hD hp hFin hr hrR hpFar hFlat
  have hOff : ∀ᵐ z ∂(volume : Measure (Ambient 3)), z ∉ D → u z = 0 :=
    ae_imp_of_ae_restrict (ae_brownianGreen3_eq_zero_on_compl hD p hFin)
  have hPos : ∀ z ∈ V, 0 < ⟪z-c,v⟫_ℝ → 0 ≤ g z := by
    let S := V ∩ {z | 0 < ⟪z-c,v⟫_ℝ}
    have hS : IsOpen S := isOpen_ball.inter (isOpen_lt continuous_const
      ((continuous_id.sub continuous_const).inner continuous_const))
    have hAe : (fun z => max (g z) 0) =ᵐ[(volume : Measure (Ambient 3)).restrict S] g := by
      filter_upwards [ae_restrict_mem hS.measurableSet,
        ae_restrict_of_ae (s := S) (ae_brownianGreen3_nonneg hD p hFin)] with z hz hge
      change 0 ≤ brownianGreen3 D p z at hge
      exact max_eq_left (by rw [hAgree z hz.1 hz.2]; exact hge)
    have hCont : ContinuousOn (fun z => max (g z) 0) S :=
      hg.continuous.continuousOn.sup continuousOn_const
    intro z hz hZ
    exact (le_max_right (g z) 0).trans_eq
      (Measure.eqOn_open_of_ae_eq hAe hS hCont hg.continuous.continuousOn ⟨hz,hZ⟩)
  refine ⟨g, hg, hPlate, hAgree, ?_⟩
  apply restrict_eq_affineFaceDerivativeMeasure_of_distributionalFlux c L isOpen_ball μ hg
    (u := u)
  · intro φ hφ hφc hφV
    have hpφ : φ p = 0 := image_eq_zero_of_notMem_tsupport (fun h => hpFar (hVR (hφV h)))
    have h := (brownianGreen3_distributional_laplacian hD p hFin hφ hφc).2
    simpa only [hpφ, sub_zero, mul_comm] using h.symm
  · filter_upwards [hOff] with z hz hzV
    by_cases h : 0 < ⟪z-c,v⟫_ℝ
    · rw [indicator_of_mem (show z ∈ {w | 0 < ⟪w-c,v⟫_ℝ} from h), hAgree z hzV h]
    · rw [indicator_of_notMem (show z ∉ {w | 0 < ⟪w-c,v⟫_ℝ} from h)]
      exact hz (fun hzD => h ((hFlat z (hVR hzV)).mp hzD))
  · exact hPlate
  · exact fun x hx _ => hLap x hx
  · intro x hx hPlane
    apply fderiv_apply_nonneg_of_eventually_nonneg_ray (hg.differentiable (by norm_num) x)
      (hPlate x hx hPlane)
    exact (eventually_mem_positive_side_ray (norm_affineFaceNormal L) isOpen_ball hx hPlane).mono
      (fun _ h => hPos _ h.1 h.2)

/-- The actual exit law preserves the Newton potential of a source on its
frontier when it is approached from the exterior with uniformly comparable
distances to the closed domain. This includes an exterior-cone approach. -/
theorem integral_exit_newtonKernel3_of_exterior_approach
    {D : Set (Ambient 3)} (hD : IsOpen D) {p y : Ambient 3} (hp : p ∈ D) (hy : y ∉ D)
    (hFin : ∀ᵐ w ∂euclideanWiener 3 p, exitTime D w ≠ ⊤)
    {a : ℕ → Ambient 3} (hA : Tendsto a atTop (𝓝 y))
    (hOut : ∀ n, a n ∉ closure D) {C : ℝ} (_hC : 0 < C)
    (hDist : ∀ n z, z ∈ closure D → dist z y ≤ C*dist z (a n)) :
    Integrable (newtonKernel3 y) (harmonicMeasure D p) ∧
      (∫ z, newtonKernel3 y z ∂harmonicMeasure D p) = newtonKernel3 y p := by
  have hSym (u v : Ambient 3) : newtonKernel3 u v = newtonKernel3 v u := by
    unfold newtonKernel3
    rw [dist_comm]
  have hSwap (u : Ambient 3) : (fun z => newtonKernel3 z u) = newtonKernel3 u :=
    funext fun z => hSym z u
  by_cases hyCl : y ∈ closure D
  · let μ := harmonicMeasure D p
    let : IsProbabilityMeasure μ := firstExitLaw_isProbabilityMeasure hD _ hFin
    have hAver (n : ℕ) : Integrable (newtonKernel3 (a n)) μ ∧
        (∫ z, newtonKernel3 (a n) z ∂μ) = newtonKernel3 (a n) p := by
      have h := integral_exit_newtonKernel3_of_notMem_closure hD hp (hOut n) hFin
      rw [hSwap (a n), hSym p (a n)] at h
      exact h
    have hTend (z : Ambient 3) (hz : z ≠ y) :
        Tendsto (fun n => newtonKernel3 (a n) z) atTop (𝓝 (newtonKernel3 y z)) := by
      have hNot : y ∈ ({z} : Set (Ambient 3))ᶜ := by
        rw [mem_compl_iff, mem_singleton_iff]
        exact Ne.symm hz
      have hCont := (continuousOn_newtonKernel3 z y hNot).continuousAt
        (isClosed_singleton.isOpen_compl.mem_nhds hNot)
      have h := hCont.tendsto.comp hA
      change Tendsto (fun n => newtonKernel3 z (a n)) atTop (𝓝 (newtonKernel3 z y)) at h
      simpa only [hSym z] using h
    have hTP := hTend p (fun h => hy (h ▸ hp))
    have hAtom n : μ.real {y} ≤ newtonKernel3 (a n) p * (4*Real.pi*dist y (a n)) := by
      have hh := setIntegral_le_integral (s := {y}) (hAver n).1
        (ae_of_all μ (newtonKernel3_nonneg (a n)))
      rw [integral_singleton, smul_eq_mul, (hAver n).2, newtonKernel3] at hh
      have hNe : y ≠ a n := fun h => hOut n (h ▸ hyCl)
      have hPos : 0 < 4*Real.pi*dist y (a n) := mul_pos (by positivity) (dist_pos.mpr hNe)
      exact (div_le_iff₀ hPos).mp (by simpa only [mul_one_div] using hh)
    have hTD : Tendsto (fun n => 4*Real.pi*dist y (a n)) atTop (𝓝 0) := by
      have h := ((continuous_const (y := 4*Real.pi)).mul
        ((continuous_const (y := y)).dist continuous_id)).continuousAt.tendsto.comp hA
      change Tendsto (fun n => 4*Real.pi*dist y (a n)) atTop (𝓝 (4*Real.pi*dist y y)) at h
      simpa only [dist_self, mul_zero] using h
    have hMass : μ {y} = 0 := (measureReal_eq_zero_iff (measure_ne_top μ {y})).mp
      (le_antisymm (ge_of_tendsto (by simpa only [mul_zero] using hTP.mul hTD)
        (Eventually.of_forall hAtom)) measureReal_nonneg)
    have hNe : ∀ᵐ z ∂μ, z ≠ y := ae_iff.mpr (by simpa using hMass)
    have hLim : ∀ᵐ z ∂μ, Tendsto (fun n => newtonKernel3 (a n) z) atTop (𝓝 (newtonKernel3 y z)) :=
      hNe.mono hTend
    have hLin (n : ℕ) : (∫⁻ z, ENNReal.ofReal (newtonKernel3 (a n) z) ∂μ) =
        ENNReal.ofReal (newtonKernel3 (a n) p) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hAver n).1
        (ae_of_all μ (newtonKernel3_nonneg (a n))), (hAver n).2]
    have hLInf : (fun z => liminf (fun n => ENNReal.ofReal (newtonKernel3 (a n) z)) atTop) =ᵐ[μ]
        (fun z => ENNReal.ofReal (newtonKernel3 y z)) :=
      hLim.mono fun z hz => (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hz).liminf_eq
    have hFatou := lintegral_liminf_le' (μ := μ) (u := atTop) fun n =>
      (hAver n).1.aemeasurable.ennreal_ofReal
    have hRHS : liminf (fun n => ∫⁻ z, ENNReal.ofReal (newtonKernel3 (a n) z) ∂μ) atTop =
        ENNReal.ofReal (newtonKernel3 y p) := by
      simp only [hLin]
      exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hTP).liminf_eq
    rw [lintegral_congr_ae hLInf, hRHS] at hFatou
    have hMeas : Measurable (newtonKernel3 y) := hSwap y ▸ measurable_newtonKernel3_left y
    have hInt : Integrable (newtonKernel3 y) μ := ⟨hMeas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all μ (newtonKernel3_nonneg y))).mpr
        (hFatou.trans_lt ENNReal.ofReal_lt_top)⟩
    have hFront : ∀ᵐ z ∂μ, z ∈ closure D :=
      (ae_iff.mpr (harmonicMeasure_frontier_compl hD hp)).mono fun _ hz => hz.1
    have hBound (n : ℕ) : ∀ᵐ z ∂μ,
        ‖newtonKernel3 (a n) z‖ ≤ C*newtonKernel3 y z := by
      filter_upwards [hNe, hFront] with z hz hzCl
      have haz : z ≠ a n := fun h => hOut n (h ▸ hzCl)
      have hPosA : 0 < 4*Real.pi*dist z (a n) := mul_pos (by positivity) (dist_pos.mpr haz)
      have hPosY : 0 < 4*Real.pi*dist z y := mul_pos (by positivity) (dist_pos.mpr hz)
      rw [Real.norm_of_nonneg (newtonKernel3_nonneg (a n) z), newtonKernel3, newtonKernel3,
        mul_one_div, div_le_div_iff₀ hPosA hPosY, one_mul]
      have h := mul_le_mul_of_nonneg_left (hDist n z hzCl) (show 0 ≤ 4*Real.pi by positivity)
      nlinarith only [h]
    have hIlim := tendsto_integral_of_dominated_convergence (fun z => C*newtonKernel3 y z)
      (fun n => (hAver n).1.aestronglyMeasurable) (hInt.const_mul C) hBound hLim
    have hTlim : Tendsto (fun n => ∫ z, newtonKernel3 (a n) z ∂μ) atTop (𝓝 (newtonKernel3 y p)) := by
      simp only [fun n => (hAver n).2]
      exact hTP
    exact ⟨hInt, tendsto_nhds_unique hIlim hTlim⟩
  · have h := integral_exit_newtonKernel3_of_notMem_closure hD hp hyCl hFin
    rw [hSwap y, hSym p y] at h
    exact h

/-- A source can be approached by exterior points without losing uniform
distance control on the closed fluid. -/
def HasExteriorNewtonApproach (D : Set (Ambient 3)) (y : Ambient 3) : Prop :=
  ∃ (a : ℕ → Ambient 3) (C : ℝ), Tendsto a atTop (𝓝 y) ∧
    (∀ n, a n ∉ closure D) ∧ 0 < C ∧
    ∀ n z, z ∈ closure D → dist z y ≤ C*dist z (a n)

/-- Exterior corkscrew balls give the exact distance control needed for
stopping the Newton potential at a boundary source. -/
theorem hasExteriorNewtonApproach_of_corkscrew {D : Set (Ambient 3)} {y : Ambient 3}
    {a : ℕ → Ambient 3} (hA : Tendsto a atTop (𝓝 y))
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) {C : ℝ} (hC : 0 ≤ C)
    (hBall : ∀ n, ball (a n) (r n) ⊆ Dᶜ)
    (hRadius : ∀ n, dist (a n) y ≤ C*r n) : HasExteriorNewtonApproach D y := by
  have hSep (n : ℕ) : Disjoint (ball (a n) (r n)) (closure D) := by
    apply disjoint_left.mpr
    intro z hz hCl
    obtain ⟨w, hw, hwD⟩ := mem_closure_iff_nhds.mp hCl _ (isOpen_ball.mem_nhds hz)
    exact hBall n hw hwD
  refine ⟨a, C+1, hA, fun n h => disjoint_left.mp (hSep n) (mem_ball_self (hr n)) h,
    by linarith, ?_⟩
  intro n z hCl
  have hFar : r n ≤ dist z (a n) := le_of_not_gt fun hz => disjoint_left.mp (hSep n) hz hCl
  calc
    _ ≤ dist z (a n) + dist (a n) y := dist_triangle _ _ _
    _ ≤ dist z (a n) + C*dist z (a n) := by
      gcongr
      exact (hRadius n).trans (mul_le_mul_of_nonneg_left hFar hC)
    _ = _ := by ring

/-- The actual Green profile is preserved by stopping in a subfluid that
excludes the pole and has exterior approach at almost every boundary source.
The subfluid may be unbounded. -/
theorem brownianGreen3_eq_stopped_of_exterior_approach
    {D W : Set (Ambient 3)} (hD : IsOpen D) (hW : IsOpen W) (hWD : W ⊆ D)
    {p x : Ambient 3} (hp : p ∈ D) (hx : x ∈ W) (hpOut : p ∉ closure W)
    (hFinD : ∀ᵐ w ∂euclideanWiener 3 p, exitTime D w ≠ ⊤)
    (hFinW : ∀ᵐ w ∂euclideanWiener 3 x, exitTime W w ≠ ⊤)
    (hSources : ∀ᵐ y ∂harmonicMeasure D p, y ∉ closure W ∨ HasExteriorNewtonApproach W y) :
    Integrable (brownianGreen3 D p) (harmonicMeasure W x) ∧
      (∫ z, brownianGreen3 D p z ∂harmonicMeasure W x) = brownianGreen3 D p x := by
  let μ := harmonicMeasure D p
  let ν := harmonicMeasure W x
  let : IsProbabilityMeasure μ := firstExitLaw_isProbabilityMeasure hD _ hFinD
  let : IsProbabilityMeasure ν := firstExitLaw_isProbabilityMeasure hW _ hFinW
  have hSym (u v : Ambient 3) : newtonKernel3 u v = newtonKernel3 v u := by
    unfold newtonKernel3
    rw [dist_comm]
  have hSwap (u : Ambient 3) : (fun z => newtonKernel3 z u) = newtonKernel3 u :=
    funext fun z => hSym z u
  have hPoleMean := integral_exit_newtonKernel3_of_notMem_closure hW hx hpOut hFinW
  rw [hSwap p, hSym x p] at hPoleMean
  have hIntX := (brownianGreen3_pointwise_formula hD hp (hWD hx) hFinD).1
  have hMeans : ∀ᵐ y ∂μ, Integrable (newtonKernel3 y) ν ∧
      (∫ z, newtonKernel3 y z ∂ν) = newtonKernel3 y x := by
    filter_upwards [hSources, ae_iff.mpr (harmonicMeasure_frontier_compl hD hp)] with y hy hFront
    rcases hy with hOut | ⟨a, C, hA, hOut, hC, hDist⟩
    · have h := integral_exit_newtonKernel3_of_notMem_closure hW hx hOut hFinW
      rw [hSwap y, hSym x y] at h
      exact h
    · have hNot : y ∉ W := fun hyW => hFront.2 (by rw [hD.interior_eq]; exact hWD hyW)
      exact integral_exit_newtonKernel3_of_exterior_approach hW hx hNot hFinW hA hOut hC hDist
  have hProd : Integrable (fun yz : Ambient 3 × Ambient 3 => newtonKernel3 yz.1 yz.2)
      (μ.prod ν) := by
    apply (integrable_prod_iff measurable_newtonKernel3.aestronglyMeasurable).mpr
    refine ⟨hMeans.mono (fun _ h => h.1), hIntX.congr ?_⟩
    filter_upwards [hMeans] with y h
    have hn (z : Ambient 3) : ‖newtonKernel3 y z‖ = newtonKernel3 y z :=
      Real.norm_of_nonneg (newtonKernel3_nonneg y z)
    simp only [hn, h.2]
  have hReal (z : Ambient 3) : brownianGreen3 D p z = newtonKernel3 p z-sourcePotential μ z := by
    unfold brownianGreen3 exitNewtonKernel3 sourcePotential
    rw [← integral_toReal (μ := μ)
      (measurable_newtonKernel3_left z).ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (newtonKernel3_nonneg _ _)]
  have hEq : brownianGreen3 D p = fun z => newtonKernel3 p z-sourcePotential μ z := funext hReal
  have hIntμ : Integrable (sourcePotential μ) ν := hProd.integral_prod_right
  refine ⟨hEq ▸ hPoleMean.1.sub hIntμ, ?_⟩
  rw [hEq, integral_sub hPoleMean.1 hIntμ, hPoleMean.2]
  have hPot : (∫ z, sourcePotential μ z ∂ν) = ∫ y, newtonKernel3 y x ∂μ := by
    unfold sourcePotential
    rw [← integral_integral_swap hProd]
    exact integral_congr_ae (hMeans.mono fun _ h => h.2)
  rw [hPot]
  rfl

/-- A nonnegative continuous harmonic profile satisfies the stopped
supermean on an unbounded subfluid with almost surely finite exit.
The mean is exact when the profile is uniformly bounded. -/
theorem unbounded_stopped_supermean_of_harmonic
    {D W : Set (Ambient 3)} (hD : IsOpen D) (hDc : Dᶜ.Nonempty) (hW : IsOpen W)
    (hWD : W ⊆ D) {x : Ambient 3} (hx : x ∈ W)
    (hFin : ∀ᵐ w ∂euclideanWiener 3 x, exitTime W w ≠ ⊤)
    {u : Ambient 3 → ℝ} (hU : Continuous u) (hU0 : ∀ z, 0 ≤ u z)
    (hDiff : ContDiffOn ℝ 3 u D) (hLap : ∀ z ∈ D, (Δ u) z = 0) :
    Integrable u (harmonicMeasure W x) ∧
      (∫ z, u z ∂harmonicMeasure W x) ≤ u x ∧
      (∀ M : ℝ, (∀ z, ‖u z‖ ≤ M) → (∫ z, u z ∂harmonicMeasure W x) = u x) := by
  let V (n : ℕ) : Set (Ambient 3) := W ∩ ball 0 (n:ℝ)
  let P := euclideanWiener 3 x
  have hOpen n : IsOpen (V n) := hW.inter isOpen_ball
  have hSub (n : ℕ) : V n ⊆ W := inter_subset_left
  have hBound n : Bornology.IsBounded (V n) := isBounded_ball.subset inter_subset_right
  have hMono : Monotone V := fun _ _ h _ hz => ⟨hz.1, ball_subset_ball (by exact_mod_cast h) hz.2⟩
  have hUnion : (⋃ n, V n) = W := by
    apply Subset.antisymm (iUnion_subset hSub)
    intro z hz
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
    exact mem_iUnion.mpr ⟨n, hz, by simpa only [mem_ball, dist_zero_right] using hn⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  have hXE : ∀ᶠ n in atTop, x ∈ V n := (eventually_ge_atTop N).mono fun n hn =>
    hMono hn (show x ∈ V N from ⟨hx, by simpa only [mem_ball, dist_zero_right] using hN⟩)
  have hMean : ∀ᶠ n in atTop, (∫ z, u z ∂harmonicMeasure (V n) x) = u x := by
    filter_upwards [hXE] with n hn
    exact (integral_harmonicMeasure_eq_of_laplacian_zero_on (by norm_num : 0 < 3) hD hDc
      (hOpen n) (hBound n) ((hSub n).trans hWD) hn hU hU0 hDiff hLap).symm
  have hFinite (n : ℕ) : ∀ᵐ w ∂P, exitTime (V n) w ≠ ⊤ :=
    euclideanWiener_ae_finiteExit (by norm_num : 0 < 3) x (hBound n)
  have hF (n : ℕ) : Measurable (fun w => u (exitPoint (V n) w)) :=
    hU.measurable.comp (measurable_exitPoint (hOpen n))
  have hPath : ∀ᵐ w ∂P, Tendsto (fun n => u (exitPoint (V n) w)) atTop
      (𝓝 (u (exitPoint W w))) := by
    filter_upwards [hFin] with w hw
    have h : exitTime (⋃ n, V n) w ≠ ⊤ := by rwa [hUnion]
    have hLoc := tendsto_exitPoint_iUnion hOpen hMono w h
    rw [hUnion] at hLoc
    exact hU.continuousAt.tendsto.comp hLoc
  have hPush (A : Set (Ambient 3)) (hA : IsOpen A)
      (hFA : ∀ᵐ w ∂P, exitTime A w ≠ ⊤) :
      harmonicMeasure A x = P.map (exitPoint A) := by
    rw [harmonicMeasure_eq_firstExitLaw, firstExitLaw_eq_map_of_ae_finiteExit _ _ hFA]
  have hRealPush (A : Set (Ambient 3)) (hA : IsOpen A)
      (hFA : ∀ᵐ w ∂P, exitTime A w ≠ ⊤) :
      (∫ z, u z ∂harmonicMeasure A x) = ∫ w, u (exitPoint A w) ∂P := by
    rw [hPush A hA hFA,
      integral_map (measurable_exitPoint hA).aemeasurable hU.measurable.aestronglyMeasurable]
  have hPathInt : ∀ᶠ n in atTop, Integrable (fun w => u (exitPoint (V n) w)) P := by
    filter_upwards [hXE] with n hn
    let μ := harmonicMeasure (V n) x
    let : IsProbabilityMeasure μ := firstExitLaw_isProbabilityMeasure (hOpen n) _ (hFinite n)
    obtain ⟨M, hM⟩ := (hBound n).isCompact_closure.exists_bound_of_continuousOn hU.continuousOn
    have hInt : Integrable u μ := by
      apply (integrable_const M).mono' hU.measurable.aestronglyMeasurable
      filter_upwards [ae_iff.mpr (harmonicMeasure_frontier_compl (hOpen n) hn)] with z hz
      exact hM z hz.1
    change Integrable u (harmonicMeasure (V n) x) at hInt
    rw [hPush (V n) (hOpen n) (hFinite n)] at hInt
    exact hInt.comp_aemeasurable (measurable_exitPoint (hOpen n)).aemeasurable
  have hPathMean : ∀ᶠ n in atTop, (∫ w, u (exitPoint (V n) w) ∂P) = u x :=
    hMean.mono fun n hn => (hRealPush (V n) (hOpen n) (hFinite n)).symm.trans hn
  have hFatou := lintegral_liminf_le (μ := P) (u := atTop) fun n => (hF n).ennreal_ofReal
  have hLInf : (fun w => liminf (fun n => ENNReal.ofReal (u (exitPoint (V n) w))) atTop) =ᵐ[P]
      (fun w => ENNReal.ofReal (u (exitPoint W w))) :=
    hPath.mono fun _ h => (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h).liminf_eq
  have hRLim : Tendsto (fun n => ∫⁻ w, ENNReal.ofReal (u (exitPoint (V n) w)) ∂P)
      atTop (𝓝 (ENNReal.ofReal (u x))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hPathInt, hPathMean] with n hInt hEq
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun w => hU0 _), hEq]
  rw [lintegral_congr_ae hLInf, hRLim.liminf_eq] at hFatou
  rw [← lintegral_map hU.measurable.ennreal_ofReal (measurable_exitPoint hW),
    ← hPush W hW hFin] at hFatou
  have hInt : Integrable u (harmonicMeasure W x) := ⟨hU.measurable.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hU0)).mpr (hFatou.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hInt, ?_, ?_⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hU0)] at hFatou
    exact (ENNReal.ofReal_le_ofReal_iff (hU0 x)).mp hFatou
  · intro M hM
    have hDC := tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun n => (hF n).aestronglyMeasurable) (integrable_const M)
      (fun n => ae_of_all _ fun w => hM (exitPoint (V n) w)) hPath
    rw [hRealPush W hW hFin]
    exact tendsto_nhds_unique hDC (tendsto_const_nhds.congr' (hPathMean.mono fun _ h => h.symm))

/-- The lower half-ball profiles and the two height regimes on the
artificial comparison sphere give the exact stopped-data constants. -/
theorem comparisonCap_bulk_inequalities {z U G W M : ℝ}
    (hz : 0 < z) (hM : 0 ≤ M) (hU : z/32 ≤ U) (hG : z/32 ≤ G)
    (hG1 : G ≤ 1) (hW : W ≤ M)
    (hSmallG : z < 1/64 → G ≤ 2^11*z)
    (hSmallW : z < 1/64 → W ≤ 2^11*M*z) :
    W ≤ (2:ℝ)^16*M*G ∧ G ≤ (2:ℝ)^16*U := by
  have hK : 2^11*z ≤ (2:ℝ)^16*U := by norm_num; linarith
  have hKM : 2^11*M*z ≤ (2:ℝ)^16*M*G := by
    have h := mul_le_mul_of_nonneg_left hG hM
    norm_num
    nlinarith only [h]
  by_cases h : z < 1/64
  · exact ⟨(hSmallW h).trans hKM, (hSmallG h).trans hK⟩
  · have hZ := le_of_not_gt h
    have hGz : (1:ℝ) ≤ 2^16*G := by norm_num; linarith
    have hUz : (1:ℝ) ≤ 2^16*U := by norm_num; linarith
    have hMG : M ≤ (2:ℝ)^16*M*G := calc
      M ≤ M*(2^16*G) := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hGz hM
      _ = _ := by ring
    exact ⟨hW.trans hMG, hG1.trans hUz⟩

/-- Integrating the two inequalities on the exterior exit law propagates
the artificial-sphere bounds. The lower comparison for the old profile
uses a stopped supermean inequality. -/
theorem exterior_bulk_inequalities_of_stopped
    {D : Set (Ambient 3)} {p : Ambient 3} {U G W : Ambient 3 → ℝ} {M : ℝ}
    (hU : Integrable U (harmonicMeasure D p)) (hG : Integrable G (harmonicMeasure D p))
    (hW : Integrable W (harmonicMeasure D p))
    (hMeanU : (∫ y, U y ∂harmonicMeasure D p) ≤ U p)
    (hMeanG : (∫ y, G y ∂harmonicMeasure D p) = G p)
    (hMeanW : (∫ y, W y ∂harmonicMeasure D p) = W p)
    (hCap : ∀ᵐ y ∂harmonicMeasure D p,
      W y ≤ (2:ℝ)^16*M*G y ∧ G y ≤ (2:ℝ)^16*U y) :
    W p ≤ (2:ℝ)^16*M*G p ∧ G p ≤ (2:ℝ)^16*U p := by
  constructor
  · rw [←hMeanW, ←hMeanG, ← integral_const_mul]
    exact integral_mono_ae hW (hG.const_mul _) (hCap.mono fun _ h => h.1)
  · rw [←hMeanG]
    calc
      _ ≤ ∫ y, (2:ℝ)^16*U y ∂harmonicMeasure D p :=
        integral_mono_ae hG (hU.const_mul _) (hCap.mono fun _ h => h.2)
      _ ≤ (2:ℝ)^16*U p := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hMeanU (by positivity)

private theorem fderiv_le_of_positive_side_le
    {f g : Ambient 3 → ℝ} {c x v : Ambient 3} (hv : ‖v‖ = 1)
    {V : Set (Ambient 3)} (hV : IsOpen V) (hx : x ∈ V) (hPlane : ⟪x-c,v⟫_ℝ = 0)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hZero : f x = g x)
    (hCompare : ∀ z ∈ V, 0 < ⟪z-c,v⟫_ℝ → f z ≤ g z) :
    fderiv ℝ f x v ≤ fderiv ℝ g x v := by
  have h := fderiv_apply_nonneg_of_eventually_nonneg_ray (hg.sub hf)
    (show g x - f x = 0 from sub_eq_zero.mpr hZero.symm)
    ((eventually_mem_positive_side_ray hv hV hx hPlane).mono fun _ h =>
      show 0 ≤ g _ - f _ from sub_nonneg.mpr (hCompare _ h.1 h.2))
  simpa only [fderiv_sub hg hf, sub_apply, sub_nonneg] using h

/-- The exterior bulk comparisons pass to inward fluxes on an affine
shared face. The last two bounds use the certified site size and the
actual trace maximum. -/
theorem far_flux_inequalities_of_bulk
    {O N B : Ambient 3 → ℝ} {c x v : Ambient 3} (hv : ‖v‖ = 1)
    {V : Set (Ambient 3)} (hV : IsOpen V) (hx : x ∈ V) (hPlane : ⟪x-c,v⟫_ℝ = 0)
    (hO : DifferentiableAt ℝ O x) (hN : DifferentiableAt ℝ N x)
    (hB : DifferentiableAt ℝ B x) (hO0 : O x = 0) (hN0 : N x = 0) (hB0 : B x = 0)
    {M : ℝ} (hM : M ≤ 2^13*(ABG4.Certificate.eps:ℝ))
    (hCompare : ∀ y ∈ V, 0 < ⟪y-c,v⟫_ℝ →
      0 ≤ O y ∧ O y ≤ N y ∧ 0 ≤ B y ∧
      N y-O y ≤ 2^16*M*B y ∧ B y ≤ 2^16*O y) :
    let qO := fderiv ℝ O x v
    let qN := fderiv ℝ N x v
    let b := fderiv ℝ B x v
    0 ≤ qO ∧ qO ≤ qN ∧ 0 ≤ b ∧ qN-qO ≤ 2^16*M*b ∧ b ≤ 2^16*qO ∧
      qN ≤ 2*qO ∧ qN-qO ≤ PhysicalEntropyFar.farIncrementCap*b := by
  dsimp only
  let qO := fderiv ℝ O x v
  let qN := fderiv ℝ N x v
  let b := fderiv ℝ B x v
  have hRay := eventually_mem_positive_side_ray hv hV hx hPlane
  have hqO : 0 ≤ qO := fderiv_apply_nonneg_of_eventually_nonneg_ray hO hO0
    (hRay.mono fun _ h => (hCompare _ h.1 h.2).1)
  have hb : 0 ≤ b := fderiv_apply_nonneg_of_eventually_nonneg_ray hB hB0
    (hRay.mono fun _ h => (hCompare _ h.1 h.2).2.2.1)
  have hqN : qO ≤ qN := fderiv_le_of_positive_side_le hv hV hx hPlane hO hN
    (hO0.trans hN0.symm) (fun y hy hz => (hCompare y hy hz).2.1)
  have hW := fderiv_le_of_positive_side_le hv hV hx hPlane (hN.sub hO)
    ((differentiableAt_const (c := (2:ℝ)^16*M)).mul hB)
    (by show N x-O x = 2^16*M*B x; rw [hO0, hN0, hB0]; ring)
    (fun y hy hz => (hCompare y hy hz).2.2.2.1)
  have hBO := fderiv_le_of_positive_side_le hv hV hx hPlane hB
    ((differentiableAt_const (c := (2:ℝ)^16)).mul hO)
    (by show B x = 2^16*O x; rw [hB0, hO0]; ring)
    (fun y hy hz => (hCompare y hy hz).2.2.2.2)
  have hWB : qN-qO ≤ 2^16*M*b := by
    change fderiv ℝ (fun y => N y-O y) x v ≤ fderiv ℝ (fun y => 2^16*M*B y) x v at hW
    have hSub : fderiv ℝ (fun y => N y-O y) x = fderiv ℝ N x - fderiv ℝ O x := fderiv_sub hN hO
    rw [hSub, fderiv_const_mul hB, sub_apply, smul_apply, smul_eq_mul] at hW
    exact hW
  have hBQ : b ≤ 2^16*qO := by
    change fderiv ℝ B x v ≤ fderiv ℝ (fun y => 2^16*O y) x v at hBO
    rw [fderiv_const_mul hO, smul_apply, smul_eq_mul] at hBO
    exact hBO
  have hScaled := mul_le_mul_of_nonneg_left hM (show 0 ≤ (2:ℝ)^16 by positivity)
  have hCap : (2:ℝ)^16*M ≤ PhysicalEntropyFar.farIncrementCap := by
    unfold PhysicalEntropyFar.farIncrementCap
    convert hScaled using 1
    ring
  have hWcert := hWB.trans (mul_le_mul_of_nonneg_right hCap hb)
  have hProduct : PhysicalEntropyFar.farIncrementCap*(2:ℝ)^16 ≤ 1 := by
    norm_num [PhysicalEntropyFar.farIncrementCap, ABG4.Certificate.eps]
  have hCap0 : 0 ≤ PhysicalEntropyFar.farIncrementCap := by
    norm_num [PhysicalEntropyFar.farIncrementCap, ABG4.Certificate.eps]
  have hWQ : qN-qO ≤ qO := calc
    _ ≤ PhysicalEntropyFar.farIncrementCap*b := hWcert
    _ ≤ PhysicalEntropyFar.farIncrementCap*(2^16*qO) := mul_le_mul_of_nonneg_left hBQ hCap0
    _ = (PhysicalEntropyFar.farIncrementCap*2^16)*qO := by ring
    _ ≤ qO := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hProduct hqO
  exact ⟨hqO, hqN, hb, hWB, hBQ, by linarith, hWcert⟩

open PhysicalFarGreen PhysicalPotentialCorrection ReflectedKernel

private theorem norm_axialPole (a : ℝ) : ‖pole a‖ = |a| := by
  rw [pole, PiLp.norm_single, Real.norm_eq_abs]

private theorem plateHeight_axialPole (z : Ambient 3) :
    plateHeight (pole 1) z = z (2 : Fin 3) := by
  rw [plateHeight_apply, pole, EuclideanSpace.inner_single_right]
  simp

private theorem plateHeight_smul_axialPole (a : ℝ) :
    plateHeight (pole 1) (a • pole 1) = a := by
  rw [map_smul, plateHeight_axialPole]
  simp [pole]

private theorem brownianGreen3_eq_sourcePotential (D : Set (Ambient 3))
    (p x : Ambient 3) :
    brownianGreen3 D p x = newtonKernel3 p x - sourcePotential (harmonicMeasure D p) x := by
  unfold brownianGreen3 exitNewtonKernel3 sourcePotential
  rw [← integral_toReal (measurable_newtonKernel3_left x).ennreal_ofReal.aemeasurable
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (newtonKernel3_nonneg _ _)]

/-- A Green potential vanishes at a boundary point with exterior approach. -/
theorem brownianGreen3_eq_zero_of_exterior_approach
    {D : Set (Ambient 3)} (hD : IsOpen D) {p x : Ambient 3} (hp : p ∈ D) (hx : x ∉ D)
    (hFin : ∀ᵐ w ∂euclideanWiener 3 p, exitTime D w ≠ ⊤)
    (hA : x ∉ closure D ∨ HasExteriorNewtonApproach D x) :
    brownianGreen3 D p x = 0 := by
  rw [brownianGreen3_eq_sourcePotential]
  unfold sourcePotential
  rcases hA with hOut | ⟨a, C, hA, hOut, hC, hDist⟩
  · rw [(integral_exit_newtonKernel3_of_notMem_closure hD hp hOut hFin).2, sub_self]
  · have hSym (y z : Ambient 3) : newtonKernel3 y z = newtonKernel3 z y := by
      unfold newtonKernel3
      rw [dist_comm]
    simp only [fun y => hSym y x]
    exact sub_eq_zero.mpr
      (integral_exit_newtonKernel3_of_exterior_approach hD hp hx hFin hA hOut hC hDist).2.symm

/-- Exterior approach in the old fluid also works in any of its stopping windows. -/
theorem HasExteriorNewtonApproach.mono {A D : Set (Ambient 3)} {x : Ambient 3}
    (h : HasExteriorNewtonApproach D x) (hAD : A ⊆ D) : HasExteriorNewtonApproach A x := by
  obtain ⟨a, C, ha, hout, hc, hd⟩ := h
  exact ⟨a, C, ha, fun n hn => hout n (closure_mono hAD hn), hc,
    fun n y hy => hd n y (closure_mono hAD hy)⟩

private theorem ae_approach_in_stopping_window {D W : Set (Ambient 3)} {p : Ambient 3}
    (hD : IsOpen D) (hp : p ∈ D) (hWD : W ⊆ D)
    (hApproach : ∀ y ∈ frontier D, HasExteriorNewtonApproach D y) :
    ∀ᵐ y ∂harmonicMeasure D p, y ∉ closure W ∨ HasExteriorNewtonApproach W y :=
  (ae_iff.mpr (harmonicMeasure_frontier_compl hD hp)).mono
    fun y hy => Or.inr ((hApproach y hy).mono hWD)

private theorem stopped_le_of_frontier {A C : Set (Ambient 3)} {x : Ambient 3}
    (hA : IsOpen A) (hx : x ∈ A)
    (hFin : ∀ᵐ w ∂euclideanWiener 3 x, exitTime A w ≠ ⊤)
    {u : Ambient 3 → ℝ} {M : ℝ}
    (hC : MeasurableSet C) (hInt : Integrable u (harmonicMeasure A x))
    (hMean : (∫ y, u y ∂harmonicMeasure A x) = u x)
    (hCap : ∀ y ∈ frontier A, y ∈ C → u y ≤ M)
    (hDisk : ∀ y ∈ frontier A, y ∉ C → u y = 0) :
    u x ≤ M * (harmonicMeasure A x).real C := by
  let μ := harmonicMeasure A x
  let : IsProbabilityMeasure μ := firstExitLaw_isProbabilityMeasure hA _ hFin
  have hIntC : Integrable (C.indicator (fun _ => M)) μ := (integrable_const M).indicator hC
  have hBound : ∀ᵐ y ∂μ, u y ≤ C.indicator (fun _ => M) y := by
    filter_upwards [ae_iff.mpr (harmonicMeasure_frontier_compl hA hx)] with y hy
    by_cases h : y ∈ C
    · rw [indicator_of_mem h]
      exact hCap y hy h
    · rw [indicator_of_notMem h, hDisk y hy h]
  have h := integral_mono_ae hInt hIntC hBound
  rw [hMean, integral_indicator hC, setIntegral_const, smul_eq_mul, mul_comm] at h
  exact h

private theorem comparisonHalfBall_subset_of_flat {D : Set (Ambient 3)}
    (hFlat : ∀ y ∈ ball 0 (74/100), y ∈ D ↔ 0 < plateHeight (pole 1) y) :
    comparisonHalfBall ⊆ D := by
  intro y hy
  exact (hFlat y (ball_subset_ball (by norm_num) hy.2)).mpr
    (by rw [plateHeight_axialPole]; exact hy.1)

private theorem pole_mem_of_flat {D : Set (Ambient 3)}
    (hFlat : ∀ y ∈ ball 0 (74/100), y ∈ D ↔ 0 < plateHeight (pole 1) y) :
    pole (1/8) ∈ D := by
  apply (hFlat _ ?_).mpr
  · rw [plateHeight_axialPole]
    norm_num [pole]
  · norm_num [mem_ball, dist_zero_right, norm_axialPole]

/-- The old normalized profile has the required lower bound on the
comparison hemisphere. A cutoff permits use of the reflected Poisson
estimate with data from the actual flat chart only. -/
theorem oldProfile_height_div_32_le_on_comparison_hemisphere
    {U : Ambient 3 → ℝ} (hU : Continuous U) (hU0 : ∀ y, 0 ≤ U y)
    (hZero : ∀ y ∈ ball 0 (74/100), plateHeight (pole 1) y = 0 → U y = 0)
    (hDiff : ContDiffOn ℝ 3 U (ball 0 (74/100) ∩ {y | 0 < plateHeight (pole 1) y}))
    (hLap : ∀ y ∈ ball 0 (74/100) ∩ {y | 0 < plateHeight (pole 1) y}, (Δ U) y = 0)
    (hNorm : HasDerivAt (fun s : ℝ =>
      oddHalfBallData (plateReflection (pole 1)) (plateHeight (pole 1)) U (s • pole 1)) 1 0)
    {y : Ambient 3} (hy : ‖y‖ = 42/100) (hz : 0 < plateHeight (pole 1) y) :
    plateHeight (pole 1) y/32 ≤ U y := by
  let K : ContDiffBump (0 : Ambient 3) := ⟨73/100, 74/100, by norm_num, by norm_num⟩
  let u : Ambient 3 → ℝ := fun z => K z * U z
  have hn : ‖pole 1‖ = 1 := by norm_num [norm_axialPole]
  have hEq : EqOn u U (closedBall 0 (73/100)) := fun z hz' => by
    dsimp [u]
    rw [K.one_of_mem_closedBall hz', one_mul]
  have hBall : ball (0 : Ambient 3) (73/100) ⊆ closedBall 0 (73/100) :=
    ball_subset_closedBall
  have huZero (z : Ambient 3) (hz0 : plateHeight (pole 1) z = 0) : u z = 0 := by
    by_cases hMem : z ∈ ball 0 (74/100)
    · simp [u, hZero z hMem hz0]
    · have hz' : (74/100:ℝ) ≤ dist z 0 := le_of_not_gt hMem
      simp [u, K.zero_of_le_dist hz']
  have hLocal : ∀ z ∈ ball 0 (73/100), u =ᶠ[𝓝 z] U :=
    fun z hz' => (show ∀ᶠ w in 𝓝 z, w ∈ ball 0 (73/100) from
      isOpen_ball.mem_nhds hz').mono fun _ hw => hEq (hBall hw)
  have hCont : Continuous u := K.continuous.mul hU
  have hSmooth : ContDiffOn ℝ 3 u (ball 0 (73/100) ∩ {y | 0 < plateHeight (pole 1) y}) :=
    (hDiff.mono (inter_subset_inter_left _ (ball_subset_ball (by norm_num)))).congr
      (fun _ hz' => hEq (hBall hz'.1))
  have hLap' (z : Ambient 3) (hz' : z ∈ ball 0 (73/100) ∩ {y | 0 < plateHeight (pole 1) y}) :
      (Δ u) z = 0 :=
    (laplacian_congr_nhds (hLocal z hz'.1)).eq_of_nhds.trans
      (hLap z ⟨(ball_subset_ball (by norm_num)) hz'.1, hz'.2⟩)
  have hNormEq : (fun s : ℝ => oddHalfBallData
      (plateReflection (pole 1)) (plateHeight (pole 1)) U (s • pole 1)) =ᶠ[𝓝 0]
      (fun s : ℝ => oddHalfBallData
        (plateReflection (pole 1)) (plateHeight (pole 1)) u (s • pole 1)) := by
    have hNormNear : ∀ᶠ s : ℝ in 𝓝 0, ‖s‖ < (73/100:ℝ) :=
      (continuous_norm.continuousAt (x := (0:ℝ))).tendsto
        (gt_mem_nhds (by norm_num))
    filter_upwards [hNormNear] with s hs
    have hm : s • pole 1 ∈ closedBall 0 (73/100) := by
      rw [mem_closedBall, dist_zero_right, norm_smul, hn, mul_one]
      exact hs.le
    have hR := plateReflection_apply hn (s • pole 1)
    have hNeg : plateReflection (pole 1) (s • pole 1) = (-s) • pole 1 := by
      rw [hR, ← plateHeight_apply, plateHeight_smul_axialPole, ← sub_smul]
      congr 1
      ring
    have hm' : plateReflection (pole 1) (s • pole 1) ∈ closedBall 0 (73/100) := by
      rw [hNeg, mem_closedBall, dist_zero_right, norm_smul, hn, mul_one, norm_neg]
      exact hs.le
    simp only [oddHalfBallData, hEq hm, hEq hm']
  have hb := halfBallProfile_div_height_bounds (R := 73/100) (r := 42/73)
    (by norm_num) hn hCont (fun z => mul_nonneg K.nonneg (hU0 z)) huZero hSmooth hLap'
      (hNorm.congr_of_eventuallyEq hNormEq.symm) (by norm_num [hy]) (by norm_num) hz
  rw [hEq (by norm_num [mem_closedBall, dist_zero_right, hy])] at hb
  have hNum : (1/32:ℝ) ≤ (1 - 42/73) / (1 + 42/73)^4 := by norm_num
  simpa only [div_eq_mul_inv, one_mul, mul_comm] using
    (le_div_iff₀ hz).mp (hNum.trans hb.1)


private theorem on_flat_site_frontier {D : Set (Ambient 3)}
    (hFlat : ∀ y ∈ ball 0 (74/100), y ∈ D ↔ 0 < plateHeight (pole 1) y)
    {y : Ambient 3} (hy : y ∈ ball 0 (74/100)) (hz : plateHeight (pole 1) y = 0) :
    y ∈ frontier D := by
  refine ⟨?_, fun h => ?_⟩
  · apply Metric.mem_closure_iff.mpr
    intro δ hδ
    have hn : ‖pole 1‖ = 1 := by norm_num [norm_axialPole]
    have hPlane : ⟪y-(0:Ambient 3),pole 1⟫_ℝ = 0 := by
      simpa only [sub_zero, plateHeight_apply] using hz
    have hPos := eventually_mem_positive_side_ray hn isOpen_ball hy hPlane
    have hNear : ∀ᶠ u : ℝ in 𝓝[Ioi 0] 0, ‖u‖ < δ :=
      (show ∀ᶠ u : ℝ in 𝓝 0, ‖u‖ < δ from
        (continuous_norm.continuousAt (x := (0:ℝ))).tendsto
          (gt_mem_nhds (by simpa using hδ))).filter_mono nhdsWithin_le_nhds
    obtain ⟨u, hu, huNear⟩ := (hPos.and hNear).exists
    refine ⟨y+u • pole 1, (hFlat _ hu.1).mpr (by simpa only [sub_zero, plateHeight_apply]
      using hu.2), ?_⟩
    rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, hn, mul_one]
    exact huNear
  · have hIn : y ∈ D := interior_subset h
    exact (ne_of_lt ((hFlat y hy).mp hIn)) hz.symm

private theorem green_le_one_of_radial_ge {D : Set (Ambient 3)} {y : Ambient 3}
    (hy : (37/100:ℝ) ≤ ‖y‖) : brownianGreen3 D (pole (1/8)) y ≤ 1 := by
  have htri := dist_triangle y (pole (1/8)) 0
  rw [dist_zero_right, dist_zero_right, norm_axialPole, abs_of_nonneg (by norm_num)] at htri
  have hdist : (1/5:ℝ) ≤ dist y (pole (1/8)) := by linarith
  apply (sub_le_self _ ENNReal.toReal_nonneg).trans
  have hN := newton_le_of_dist_ge (y := pole (1/8)) (by norm_num : 0 < (1/5:ℝ)) hdist
  exact hN.trans ((div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_gt_three]))

/-- On the low part of the comparison hemisphere, inward Green and trace
profiles are controlled by the actual Brownian escape probability from a
radius (1/32) half-ball at the plane projection. -/
theorem comparison_hemisphere_low_bounds
    {D : Set (Ambient 3)} (hD : IsOpen D)
    (hFlat : ∀ y ∈ ball 0 (74/100), y ∈ D ↔ 0 < plateHeight (pole 1) y)
    (hFin : ∀ᵐ w ∂euclideanWiener 3 (pole (1/8)), exitTime D w ≠ ⊤)
    (hApproach : ∀ y ∈ frontier D, HasExteriorNewtonApproach D y)
    {W : Ambient 3 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hW : Continuous W) (hW0 : ∀ y, 0 ≤ W y)
    (hWB : ∀ y, W y ≤ M) (hWDiff : ContDiffOn ℝ 3 W D)
    (hWLap : ∀ y ∈ D, (Δ W) y = 0)
    (hWZero : ∀ y ∈ frontier D, (355/1000:ℝ) < ‖y‖ → W y = 0)
    {x : Ambient 3} (hx : ‖x‖ = 42/100)
    (hPos : 0 < plateHeight (pole 1) x) (hSmall : plateHeight (pole 1) x < 1/64) :
    brownianGreen3 D (pole (1/8)) x ≤ 2^11*plateHeight (pole 1) x ∧
      W x ≤ 2^11*M*plateHeight (pole 1) x := by
  let v := pole 1
  let z := plateHeight v x
  let c := x-z • v
  let A := siteHalfBall v c (1/32)
  let C := siteHalfBallCap v c (1/32)
  let p := pole (1/8)
  have hv : ‖v‖ = 1 := by norm_num [v, norm_axialPole]
  have hcz : plateHeight v c = 0 := by
    dsimp only [c]
    rw [map_sub, plateHeight_smul_axialPole, sub_self]
  have haxis : c + z • v = x := by simp [c]
  have hxA : x ∈ A := haxis ▸ axis_mem_siteHalfBall hv c hPos (by linarith)
  have hxc : dist x c = z := by
    rw [dist_eq_norm, show x-c = z • v by dsimp [c]; abel, norm_smul,
      Real.norm_of_nonneg hPos.le, hv, mul_one]
  have hRange {y : Ambient 3} (hy : y ∈ closedBall c (1/32)) :
      (37/100:ℝ) ≤ ‖y‖ ∧ y ∈ ball 0 (74/100) := by
    have hyc := mem_closedBall.mp hy
    have hxy := dist_triangle x c y
    have hyx := dist_triangle y c x
    rw [dist_comm c y, hxc] at hxy
    rw [dist_comm c x, hxc] at hyx
    have h1 := dist_triangle x y 0
    have h2 := dist_triangle y x 0
    rw [dist_zero_right, dist_zero_right, hx] at h1 h2
    refine ⟨by linarith, ?_⟩
    rw [mem_ball, dist_zero_right]
    linarith
  have hAD : A ⊆ D := fun y hy => by
    have h := (hRange (ball_subset_closedBall hy.1)).2
    apply (hFlat y h).2
    have hyz : 0 < plateHeight v (y-c) := hy.2
    simpa only [map_sub, hcz, sub_zero] using hyz
  have hOpen := isOpen_siteHalfBall v c (1/32)
  have hFinA := euclideanWiener_ae_finiteExit (by norm_num : 0 < 3) x (isBounded_siteHalfBall v c (1/32))
  have hPoleOut : p ∉ closure A := fun hp => by
    have hCl : closure A ⊆ closedBall c (1/32) :=
      closure_minimal (fun _ h => ball_subset_closedBall h.1) isClosed_closedBall
    have h := (hRange (hCl hp)).1
    norm_num [p, norm_axialPole] at h
  have hpD : p ∈ D := pole_mem_of_flat hFlat
  have hMeanG := brownianGreen3_eq_stopped_of_exterior_approach hD hOpen hAD hpD hxA hPoleOut
    hFin hFinA (ae_approach_in_stopping_window hD hpD hAD hApproach)
  have hDc : Dᶜ.Nonempty := ⟨0, fun h =>
    by simpa using (hFlat 0 (mem_ball_self (by norm_num))).mp h⟩
  have hMeanW := unbounded_stopped_supermean_of_harmonic hD hDc hOpen hAD hxA hFinA
    hW hW0 hWDiff hWLap
  have hDisk {y : Ambient 3} (hy : y ∈ frontier A) (hyC : y ∉ C) :
      y ∈ frontier D ∧ (355/1000:ℝ) < ‖y‖ := by
    have hy' := (frontier_siteHalfBall_subset v c (1/32) hy).resolve_left hyC
    have h := hRange hy'.1
    have hyz : plateHeight v (y-c) = 0 := hy'.2
    have hZero : plateHeight v y = 0 := by simpa only [map_sub, hcz, sub_zero] using hyz
    exact ⟨on_flat_site_frontier hFlat h.2 hZero, (show (355/1000:ℝ) < 37/100 by norm_num).trans_le h.1⟩
  have hG := stopped_le_of_frontier (M := 1) hOpen hxA hFinA
    (measurableSet_siteHalfBallCap v c (1/32)) hMeanG.1 hMeanG.2
    (fun y _ hy => green_le_one_of_radial_ge (hRange (sphere_subset_closedBall hy.1)).1)
    (fun y hy hyC => by
      have hyD := (hDisk hy hyC).1
      exact brownianGreen3_eq_zero_of_exterior_approach hD hpD
        (fun h => hyD.2 (hD.interior_eq.symm ▸ h)) hFin (Or.inr (hApproach _ hyD)))
  have hI := stopped_le_of_frontier (M := M) hOpen hxA hFinA
    (measurableSet_siteHalfBallCap v c (1/32)) hMeanW.1
    (hMeanW.2.2 M (fun y => by simpa only [Real.norm_of_nonneg (hW0 y)] using hWB y))
    (fun y _ _ => hWB y) (fun y hy hyC => hWZero y (hDisk hy hyC).1 (hDisk hy hyC).2)
  have hP := harmonicMeasure_siteHalfBall_cap_axis_le hv c (by norm_num : 0 < (1/32:ℝ))
    hPos (by linarith : z ≤ (1/32:ℝ)/2)
  rw [haxis] at hP
  change (harmonicMeasure A x).real C ≤ 32*z/(1/32) at hP
  have hz0 : 0 ≤ z := hPos.le
  change brownianGreen3 D p x ≤ 2^11*z ∧ W x ≤ 2^11*M*z
  constructor
  · rw [one_mul] at hG
    exact hG.trans (hP.trans (by norm_num; linarith only [hz0]))
  · exact hI.trans ((mul_le_mul_of_nonneg_left hP hM).trans (by norm_num; nlinarith only [mul_nonneg hM hz0]))


/-- The actual finite-pole Green potential compares the old profile and the
normalized correction throughout the exterior of the R42 comparison sphere. -/
theorem exterior_bulk_inequalities_of_site
    {D : Set (Ambient 3)} (hD : IsOpen D)
    (hFlat : ∀ y ∈ ball 0 (74/100), y ∈ D ↔ 0 < plateHeight (pole 1) y)
    (hFinite : ∀ y : Ambient 3, ∀ᵐ w ∂euclideanWiener 3 y, exitTime D w ≠ ⊤)
    (hApproach : ∀ y ∈ frontier D, HasExteriorNewtonApproach D y)
    {U W : Ambient 3 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hU : Continuous U) (hU0 : ∀ y, 0 ≤ U y)
    (hUZero : ∀ y ∉ D, U y = 0)
    (hUDiff : ContDiffOn ℝ 3 U D) (hULap : ∀ y ∈ D, (Δ U) y = 0)
    (hNorm : HasDerivAt (fun s : ℝ =>
      oddHalfBallData (plateReflection (pole 1)) (plateHeight (pole 1)) U (s • pole 1)) 1 0)
    (hW : Continuous W) (hW0 : ∀ y, 0 ≤ W y) (hWB : ∀ y, W y ≤ M)
    (hWDiff : ContDiffOn ℝ 3 W D) (hWLap : ∀ y ∈ D, (Δ W) y = 0)
    (hWZero : ∀ y ∈ frontier D, (355/1000:ℝ) < ‖y‖ → W y = 0)
    {x : Ambient 3} (hxD : x ∈ D) (hxFar : (42/100:ℝ) < ‖x‖) :
    W x ≤ 2^16*M*brownianGreen3 D (pole (1/8)) x ∧
      brownianGreen3 D (pole (1/8)) x ≤ 2^16*U x := by
  let A := D ∩ (closedBall (0 : Ambient 3) (42/100))ᶜ
  let p := pole (1/8)
  let G := brownianGreen3 D p
  have hA : IsOpen A := hD.inter isClosed_closedBall.isOpen_compl
  have hAD : A ⊆ D := inter_subset_left
  have hxA : x ∈ A := ⟨hxD, by simpa only [mem_compl_iff, mem_closedBall,
    dist_zero_right, not_le] using hxFar⟩
  have hRad : closure A ⊆ {y | (42/100:ℝ) ≤ ‖y‖} :=
    closure_minimal (fun y hy => by
      have ht : ¬ dist y 0 ≤ (42/100:ℝ) := hy.2
      rw [dist_zero_right] at ht
      exact (lt_of_not_ge ht).le) (isClosed_le continuous_const continuous_norm)
  have hpOut : p ∉ closure A := fun hp => by
    have hr := hRad hp
    norm_num [p, norm_axialPole] at hr
  have hpD : p ∈ D := pole_mem_of_flat hFlat
  have hFinA := (hFinite x).mono fun w hw =>
    ne_top_of_le_ne_top hw (exitTime_mono_domain hAD w)
  have hDc : Dᶜ.Nonempty := ⟨0, fun h =>
    by simpa using (hFlat 0 (mem_ball_self (by norm_num))).mp h⟩
  have hMeanG := brownianGreen3_eq_stopped_of_exterior_approach hD hA hAD hpD hxA hpOut
    (hFinite p) hFinA (ae_approach_in_stopping_window hD hpD hAD hApproach)
  have hMeanU := unbounded_stopped_supermean_of_harmonic hD hDc hA hAD hxA hFinA
    hU hU0 hUDiff hULap
  have hMeanW := unbounded_stopped_supermean_of_harmonic hD hDc hA hAD hxA hFinA
    hW hW0 hWDiff hWLap
  apply exterior_bulk_inequalities_of_stopped hMeanU.1 hMeanG.1 hMeanW.1 hMeanU.2.1 hMeanG.2
    (hMeanW.2.2 M fun y => by simpa only [Real.norm_of_nonneg (hW0 y)] using hWB y)
  filter_upwards [ae_iff.mpr (harmonicMeasure_frontier_compl hA hxA)] with y hy
  have hRy : (42/100:ℝ) ≤ ‖y‖ := hRad hy.1
  change W y ≤ 2^16*M*G y ∧ G y ≤ 2^16*U y
  by_cases hyD : y ∈ D
  · have hSphere : ‖y‖ = 42/100 := by
      refine hRy.antisymm' (le_of_not_gt fun hyR => hy.2 (hA.interior_eq.symm ▸ ?_))
      exact ⟨hyD, by simpa only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] using hyR⟩
    have hyNear : y ∈ ball 0 (74/100) := by norm_num [mem_ball, dist_zero_right, hSphere]
    have hz := (hFlat y hyNear).mp hyD
    have hSub : ball 0 (74/100) ∩ {z | 0 < plateHeight (pole 1) z} ⊆ D :=
      fun z hz => (hFlat z hz.1).2 hz.2
    have hUlow := oldProfile_height_div_32_le_on_comparison_hemisphere hU hU0
      (fun z hz h0 => hUZero z (fun h => (ne_of_lt ((hFlat z hz).1 h)) h0.symm))
      (hUDiff.mono hSub) (fun z hz => hULap z (hSub hz)) hNorm hSphere hz
    have hGlow : plateHeight (pole 1) y/32 ≤ G y := by
      rw [plateHeight_axialPole] at hz ⊢
      exact height_div_32_le_brownianGreen3_of_subset_halfBall hD
        (comparisonHalfBall_subset_of_flat hFlat) (hFinite p) hSphere hz
    have hCap := comparison_hemisphere_low_bounds hD hFlat (hFinite p) hApproach
      hM hW hW0 hWB hWDiff hWLap hWZero hSphere hz
    exact comparisonCap_bulk_inequalities hz hM hUlow hGlow
      (brownianGreen3_axial_lt_one D y hRy).le (hWB y)
      (fun h => (hCap h).1) (fun h => (hCap h).2)
  · have hyFront : y ∈ frontier D := ⟨closure_mono hAD hy.1,
      fun h => hyD (interior_subset h)⟩
    have hG0 := brownianGreen3_eq_zero_of_exterior_approach hD hpD hyD (hFinite p)
      (Or.inr (hApproach y hyFront))
    rw [show G y = 0 from hG0, hWZero y hyFront (by linarith), hUZero y hyD]
    simp


/-- The small-scale exterior balls in the stage charts give a sequence
with the distance control needed by Newtonian stopping. -/
theorem hasExteriorNewtonApproach_of_local_exteriorBalls {D : Set (Ambient 3)}
    {x : Ambient 3} {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hHole : ∀ s, 0 < s → s ≤ R → ∃ z : Ambient 3, dist z x ≤ s ∧ ball z (a*s) ⊆ Dᶜ) :
    HasExteriorNewtonApproach D x := by
  let s (n : ℕ) : ℝ := R * (1 / ((n:ℝ)+1))
  have hs (n : ℕ) : 0 < s n := by dsimp [s]; positivity
  have hsR (n : ℕ) : s n ≤ R := by
    have h : (1:ℝ) / (n+1) ≤ 1 := by
      apply (div_le_iff₀ (by positivity : (0:ℝ) < n+1)).mpr
      have hn : 0 ≤ (n:ℝ) := by positivity
      linarith
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h hR.le
  choose z hz hball using fun n => hHole (s n) (hs n) (hsR n)
  have ht : Tendsto s atTop (𝓝 0) := by
    simpa only [mul_zero, s] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul R)
  have hzLim : Tendsto z atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hz ht)
  apply hasExteriorNewtonApproach_of_corkscrew hzLim (fun n => mul_pos ha (hs n))
    (inv_nonneg.mpr ha.le) hball
  intro n
  rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  exact hz n

private theorem normalizedPotential_smooth_harmonic
    {D : Set (Ambient 3)} (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D) {H : ℝ}
    (hLower : ∀ y ∈ D, -H ≤ planarHeight y) (scale : ℝ) :
    ContDiffOn ℝ 3 (normalizedPotential D scale) D ∧
      ∀ y ∈ D, (Δ (normalizedPotential D scale)) y = 0 := by
  refine ⟨(contDiffOn_planarFluxPotential hD hUpper hLower |>.of_le (by simp)).div_const _, ?_⟩
  intro y hy
  have h := harmonicOnNhd_planarFluxPotential hD hUpper hLower y hy
  have he : normalizedPotential D scale = scale⁻¹ • planarFluxPotential D := by
    funext x
    simp [normalizedPotential, div_eq_mul_inv, mul_comm]
  rw [he, InnerProductSpace.laplacian_smul _ h.1, h.2.eq_of_nhds]
  simp only [Pi.zero_apply, smul_zero]

/-- Exterior comparison for the actual normalized planar Brownian profiles
in an axial unit site, with the trace constant certified by the local
graft geometry. -/
theorem exterior_bulk_inequalities_of_axial_site
    {D E : Set (Ambient 3)} (hD : IsOpen D) (hE : IsOpen E) (hDE : D ⊆ E)
    (hUpper : upperHalfSpace 2 ⊆ D) {H : ℝ} (hLower : ∀ y ∈ E, -H ≤ planarHeight y)
    (hGraft : Bornology.IsBounded (E \ D))
    (hExtD : ∀ y ∈ frontier D, ∃ a R : ℝ, 0 < a ∧ 0 < R ∧
      ∀ s, 0 < s → s ≤ R → ∃ z : Ambient 3, dist z y ≤ s ∧ ball z (a*s) ⊆ Dᶜ)
    (hExtE : ∀ y ∈ frontier E, ∃ a R : ℝ, 0 < a ∧ 0 < R ∧
      ∀ s, 0 < s → s ≤ R → ∃ z : Ambient 3, dist z y ≤ s ∧ ball z (a*s) ⊆ Eᶜ)
    (hTrace : ∀ y ∈ frontier D ∩ E, ‖y‖ ≤ 355/1000 ∧ plateHeight (pole 1) y = 0)
    (hFlat : ∀ y, ‖y‖ ≤ 74/100 → (y ∈ D ↔ 0 < plateHeight (pole 1) y))
    (hDepth : ∀ y ∈ E, ‖y‖ ≤ 39/100 → -(2*(Certificate.eps:ℝ)) < plateHeight (pole 1) y)
    {scale : ℝ} (hs : 0 < scale)
    (hRight : HasDerivWithinAt (fun z : ℝ => planarFluxPotential D (z • pole 1))
      scale (Ici 0) 0)
    (hNorm : HasDerivAt (fun s : ℝ =>
      oddHalfBallData (plateReflection (pole 1)) (plateHeight (pole 1))
        (normalizedPotential D scale) (s • pole 1)) 1 0) :
    let M := traceBound D E scale
    let U := normalizedPotential D scale
    let V := normalizedPotential E scale
    let G := brownianGreen3 D (pole (1/8))
    0 ≤ M ∧ M < (2:ℝ)^13*(Certificate.eps:ℝ) ∧
      ∀ x ∈ D, (42/100:ℝ) < ‖x‖ →
        U x ≤ V x ∧ V x-U x ≤ 2^16*M*G x ∧ G x ≤ 2^16*U x := by
  let M := traceBound D E scale
  let U := normalizedPotential D scale
  let V := normalizedPotential E scale
  let W : Ambient 3 → ℝ := fun x => V x-U x
  have hUpperE := hUpper.trans hDE
  have hLowerD : ∀ y ∈ D, -H ≤ planarHeight y := fun y hy => hLower y (hDE hy)
  have hContD := continuous_planarFluxPotential_of_exteriorBalls hD hUpper hLowerD hExtD
  have hContE := continuous_planarFluxPotential_of_exteriorBalls hE hUpperE hLower hExtE
  have hv : ‖pole 1‖ = 1 := by norm_num [norm_axialPole]
  obtain ⟨hM, hMmax, hInner, hInserted⟩ :=
    traceBound_lt_two_pow_thirteen_eps_of_physical_site hD hE hDE hUpper hLower hContD hContE
      hGraft 0 (pole 1) hv (by norm_num : (0:ℝ)<1) hs
      (by norm_num [Certificate.eps] : (0:ℝ)<(Certificate.eps:ℝ))
      (by norm_num [Certificate.eps] : (Certificate.eps:ℝ)<1/(2:ℝ)^12)
      (by simpa only [sub_zero, mul_one] using hTrace)
      (by simpa only [sub_zero, mul_one] using hFlat)
      (by simpa only [sub_zero, mul_one] using hDepth)
      (by simpa only [zero_add] using hRight)
  simp only [one_mul] at hM hMmax hInner hInserted
  have hU0 : ∀ y, 0 ≤ U y := normalizedPotential_nonneg hD hUpper hLowerD hs.le
  have hV0 : ∀ y, 0 ≤ V y := normalizedPotential_nonneg hE hUpperE hLower hs.le
  have hUZ : ∀ y ∉ D, U y = 0 := fun _ hy => normalizedPotential_eq_zero_of_notMem hD scale hy
  have hVZ : ∀ y ∉ E, V y = 0 := fun _ hy => normalizedPotential_eq_zero_of_notMem hE scale hy
  have hW0 (y : Ambient 3) : 0 ≤ W y := by
    by_cases hy : y ∈ D
    · exact (hInner y hy).1
    · simpa only [W, hUZ y hy, sub_zero] using hV0 y
  have hWB (y : Ambient 3) : W y ≤ M := by
    by_cases hy : y ∈ D
    · exact (hInner y hy).2
    by_cases hyE : y ∈ E
    · simpa only [W, hUZ y hy, sub_zero] using (hInserted y ⟨hyE, hy⟩).2
    · simpa only [W, hUZ y hy, hVZ y hyE, sub_zero] using hM
  have hWZ (y : Ambient 3) (hy : y ∈ frontier D) (hFar : (355/1000:ℝ) < ‖y‖) : W y = 0 := by
    have hyD : y ∉ D := fun h => hy.2 (hD.interior_eq.symm ▸ h)
    have hyE : y ∉ E := fun h => (hTrace y ⟨hy, h⟩).1.not_gt hFar
    simp only [W, hUZ y hyD, hVZ y hyE, sub_zero]
  have hUH := normalizedPotential_smooth_harmonic hD hUpper hLowerD scale
  have hVH := normalizedPotential_smooth_harmonic hE hUpperE hLower scale
  have hWL (y : Ambient 3) (hy : y ∈ D) : (Δ W) y = 0 := by
    have hU := (hUH.1 y hy).contDiffAt (hD.mem_nhds hy)
    have hV := (hVH.1 y (hDE hy)).contDiffAt (hE.mem_nhds (hDE hy))
    have hDiffU : ContDiffAt ℝ 2 U y := hU.of_le (by norm_num)
    have hDiffV : ContDiffAt ℝ 2 V y := hV.of_le (by norm_num)
    change (Δ (V-U)) y = 0
    rw [hDiffV.laplacian_sub hDiffU, hVH.2 y (hDE hy), hUH.2 y hy, sub_self]
  refine ⟨hM, hMmax, fun x hxD hxR => ⟨sub_nonneg.mp (hW0 x), ?_⟩⟩
  exact exterior_bulk_inequalities_of_site hD
    (fun y hy => hFlat y (by simpa only [mem_ball, dist_zero_right] using
      (show dist y (0:Ambient 3) < 74/100 from hy).le))
    (fun y => planar_ae_finiteExit y hLowerD)
    (fun y hy => by
      obtain ⟨a, R, ha, hR, hb⟩ := hExtD y hy
      exact hasExteriorNewtonApproach_of_local_exteriorBalls ha hR hb)
    hM (hContD.div_const scale) hU0 hUZ hUH.1 hUH.2 hNorm
    ((hContE.div_const scale).sub (hContD.div_const scale)) hW0 hWB
    ((hVH.1.mono hDE).sub hUH.1) hWL hWZ hxD hxR


/-- The Green flux on any measurable piece of the affine chart is
dominated by the actual pole's exit law. -/
theorem brownianGreen3_affineFace_density_le
    {D : Set (Ambient 3)} {p c : Ambient 3} {L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3}
    {g : Ambient 3 → ℝ} {S V : Set (Ambient 3)} (hS : MeasurableSet S) (hSV : S ⊆ V)
    (hDensity : (harmonicMeasure D p).restrict V =
      (affineFaceDerivativeMeasure c L g).restrict V) :
    ((affineFaceArea c L).restrict S).withDensity
        (fun x => ENNReal.ofReal (fderiv ℝ g x (affineFaceNormal L))) ≤
      harmonicMeasure D p := by
  rw [← restrict_withDensity hS]
  change (affineFaceDerivativeMeasure c L g).restrict S ≤ _
  have he := congrArg (fun μ : Measure (Ambient 3) => μ.restrict S) hDensity
  simp only [Measure.restrict_restrict_of_subset hSV] at he
  rw [← he]
  exact Measure.restrict_le_self

/-- A shared affine patch in the physical exterior has all three
flux comparisons in the R42 normalization. The Green continuation
also realizes the restriction of the actual Brownian pole law. -/
theorem far_flux_of_site_on_affine_face_oriented
    {D : Set (Ambient 3)} (hD : IsOpen D)
    {p c : Ambient 3} (L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hpD : p ∈ D) (hpFar : p ∉ ball c R)
    (hFin : ∀ᵐ w ∂euclideanWiener 3 p, exitTime D w ≠ ⊤)
    (hFlat : ∀ y ∈ ball c R, y ∈ D ↔ 0 < ⟪y-c,affineFaceNormal L⟫_ℝ)
    {U V O N : Ambient 3 → ℝ} {M : ℝ} (hM : M ≤ 2^13*(Certificate.eps:ℝ))
    (hO : ContDiff ℝ 2 O) (hN : ContDiff ℝ 2 N)
    (hO0 : ∀ x ∈ ball c (r/2), ⟪x-c,affineFaceNormal L⟫_ℝ = 0 → O x = 0)
    (hN0 : ∀ x ∈ ball c (r/2), ⟪x-c,affineFaceNormal L⟫_ℝ = 0 → N x = 0)
    (hOEq : EqOn O U (ball c (r/2) ∩ {x | 0 < ⟪x-c,affineFaceNormal L⟫_ℝ}))
    (hNEq : EqOn N V (ball c (r/2) ∩ {x | 0 < ⟪x-c,affineFaceNormal L⟫_ℝ}))
    (hU0 : ∀ x ∈ D, 0 ≤ U x)
    (hBulk : ∀ x ∈ D, (42/100:ℝ) < ‖x‖ → U x ≤ V x ∧
      V x-U x ≤ 2^16*M*brownianGreen3 D p x ∧
      brownianGreen3 D p x ≤ 2^16*U x) :
    ∃ B : Ambient 3 → ℝ, ContDiff ℝ 2 B ∧
      (harmonicMeasure D p).restrict (ball c (r/2)) =
        (affineFaceDerivativeMeasure c L B).restrict (ball c (r/2)) ∧
      ∀ x ∈ ball c (r/2), (42/100:ℝ) < ‖x‖ → ⟪x-c,affineFaceNormal L⟫_ℝ = 0 →
        let qO := fderiv ℝ O x (affineFaceNormal L)
        let qN := fderiv ℝ N x (affineFaceNormal L)
        let b := fderiv ℝ B x (affineFaceNormal L)
        0 ≤ qO ∧ qO ≤ qN ∧ 0 ≤ b ∧ qN-qO ≤ 2^16*M*b ∧ b ≤ 2^16*qO ∧
          qN ≤ 2*qO ∧ qN-qO ≤ PhysicalEntropyFar.farIncrementCap*b := by
  obtain ⟨B, hB, hB0, hBEq, hDensity⟩ :=
    brownianGreen3_affineFace_flux c L hD hpD hFin hr hrR hpFar hFlat
  refine ⟨B, hB, hDensity, fun x hx hxFar hxPlate => ?_⟩
  let A := ball c (r/2) ∩ {y | (42/100:ℝ) < ‖y‖}
  have hA : IsOpen A := isOpen_ball.inter (isOpen_lt continuous_const continuous_norm)
  apply far_flux_inequalities_of_bulk (norm_affineFaceNormal L) hA
    (show x ∈ A from ⟨hx, hxFar⟩) hxPlate
    (hO.differentiable (by norm_num) x) (hN.differentiable (by norm_num) x)
    (hB.differentiable (by norm_num) x) (hO0 x hx hxPlate) (hN0 x hx hxPlate)
    (hB0 x hx hxPlate) hM
  intro y hy hz
  have hyD := (hFlat y ((ball_subset_ball (by linarith)) hy.1)).mpr hz
  have h0 := hU0 y hyD
  obtain ⟨hV, hW, hG⟩ := hBulk y hyD hy.2
  have hG0 : 0 ≤ brownianGreen3 D p y := by
    have hAvoid : D \ {p} ⊆ {p}ᶜ := sdiff_subset_compl _ _
    have hAway : D \ {p} ⊆ (frontier D)ᶜ := fun z hz' hzF =>
      hzF.2 (hD.interior_eq.symm ▸ hz'.1)
    have hCont : ContinuousOn (brownianGreen3 D p) (D \ {p}) :=
      ((continuousOn_newtonKernel3 _).mono hAvoid).sub
        ((continuousOn_exitNewtonKernel3_toReal hD hpD hFin).mono hAway)
    have hOpen : IsOpen (D \ {p}) :=
      hD.sdiff isClosed_singleton
    have hyP : y ≠ p := fun he => hpFar (he ▸ (ball_subset_ball (by linarith)) hy.1)
    have hLoc : ∀ᵐ z ∂((volume : Measure (Ambient 3)).restrict (D \ {p})),
        max (brownianGreen3 D p z) 0 =
          brownianGreen3 D p z :=
      (ae_restrict_of_ae (ae_brownianGreen3_nonneg hD _ hFin)).mono fun _ hz => max_eq_left hz
    exact (le_max_right _ _).trans_eq
      (Measure.eqOn_open_of_ae_eq hLoc hOpen (hCont.sup continuousOn_const) hCont
        (show y ∈ D \ {p} from ⟨hyD, hyP⟩))
  rw [hOEq ⟨hy.1, hz⟩, hNEq ⟨hy.1, hz⟩, hBEq y hy.1 hz]
  exact ⟨h0, hV, hG0, hW, hG⟩

/-- The fixed axial-pole specialization of the affine-face flux comparison. -/
theorem far_flux_of_site_on_affine_face
    {D : Set (Ambient 3)} (hD : IsOpen D)
    {c : Ambient 3} (L : Ambient 3 ≃ₗᵢ[ℝ] Ambient 3)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hpD : pole (1/8) ∈ D) (hpFar : pole (1/8) ∉ ball c R)
    (hFin : ∀ᵐ w ∂euclideanWiener 3 (pole (1/8)), exitTime D w ≠ ⊤)
    (hFlat : ∀ y ∈ ball c R, y ∈ D ↔ 0 < ⟪y-c,affineFaceNormal L⟫_ℝ)
    {U V O N : Ambient 3 → ℝ} {M : ℝ} (hM : M ≤ 2^13*(Certificate.eps:ℝ))
    (hO : ContDiff ℝ 2 O) (hN : ContDiff ℝ 2 N)
    (hO0 : ∀ x ∈ ball c (r/2), ⟪x-c,affineFaceNormal L⟫_ℝ = 0 → O x = 0)
    (hN0 : ∀ x ∈ ball c (r/2), ⟪x-c,affineFaceNormal L⟫_ℝ = 0 → N x = 0)
    (hOEq : EqOn O U (ball c (r/2) ∩ {x | 0 < ⟪x-c,affineFaceNormal L⟫_ℝ}))
    (hNEq : EqOn N V (ball c (r/2) ∩ {x | 0 < ⟪x-c,affineFaceNormal L⟫_ℝ}))
    (hU0 : ∀ x ∈ D, 0 ≤ U x)
    (hBulk : ∀ x ∈ D, (42/100:ℝ) < ‖x‖ → U x ≤ V x ∧
      V x-U x ≤ 2^16*M*brownianGreen3 D (pole (1/8)) x ∧
      brownianGreen3 D (pole (1/8)) x ≤ 2^16*U x) :
    ∃ B : Ambient 3 → ℝ, ContDiff ℝ 2 B ∧
      (harmonicMeasure D (pole (1/8))).restrict (ball c (r/2)) =
        (affineFaceDerivativeMeasure c L B).restrict (ball c (r/2)) ∧
      ∀ x ∈ ball c (r/2), (42/100:ℝ) < ‖x‖ → ⟪x-c,affineFaceNormal L⟫_ℝ = 0 →
        let qO := fderiv ℝ O x (affineFaceNormal L)
        let qN := fderiv ℝ N x (affineFaceNormal L)
        let b := fderiv ℝ B x (affineFaceNormal L)
        0 ≤ qO ∧ qO ≤ qN ∧ 0 ≤ b ∧ qN-qO ≤ 2^16*M*b ∧ b ≤ 2^16*qO ∧
          qN ≤ 2*qO ∧ qN-qO ≤ PhysicalEntropyFar.farIncrementCap*b := by
  exact far_flux_of_site_on_affine_face_oriented hD L hr hrR hpD hpFar hFin hFlat
    hM hO hN hO0 hN0 hOEq hNEq hU0 hBulk

#print axioms far_flux_of_site_on_affine_face

/-- An actual finite-pole exit-law bound and the R42 comparisons give
the signed far-entropy bound once the shell caps and flux floor are supplied. -/
theorem far_correction_of_actual_flux
    {D : Set (Ambient 3)} (hD : IsOpen D)
    (hFinite : ∀ y : Ambient 3, ∀ᵐ w ∂euclideanWiener 3 y, exitTime D w ≠ ⊤)
    {p : Ambient 3} (hp : p ∈ D ∩ ball 0 (1/2)) {σ : Measure (Ambient 3)}
    (hStep : ∀ j y, y ∈ frontier (PhysicalEntropyFar.escapeWindow D 0 j) → y ∈ D →
      harmonicMeasure (PhysicalEntropyFar.escapeWindow D 0 (j+1)) y D ≤
        ENNReal.ofReal PhysicalEntropyFar.escapeRatio)
    {S : Set (Ambient 3)} (hS : MeasurableSet S) (hFar : S ⊆ {x | (1/3:ℝ) ≤ ‖x‖})
    {b qO qN : Ambient 3 → ℝ} (hb : AEStronglyMeasurable b σ)
    (ho : AEStronglyMeasurable qO σ) (hn : AEStronglyMeasurable qN σ)
    (hb0 : 0 ≤ᵐ[σ] b) (ho0 : 0 ≤ᵐ[σ] qO)
    (hCompare : ∀ᵐ x ∂(σ.restrict S), qO x ≤ qN x ∧ qN x ≤ 2*qO x ∧
      qN x-qO x ≤ PhysicalEntropyFar.farIncrementCap*b x)
    (hGreen : σ.withDensity (fun x => ENNReal.ofReal (b x)) ≤ harmonicMeasure D p)
    (hLocal : ∀ j z, z ∈ S ∩ PhysicalEntropyFar.radialShell 0 j →
      let C := ball z ((1:ℝ)/2^12)
      IntegrableOn (fun x => (b x)^2) C σ ∧ IntegrableOn (fun x => (qO x)^2) C σ ∧
        (∫ x in C, (b x)^2 ∂σ) ≤ (2:ℝ)^20 ∧
        (∫ x in C, (qO x)^2 ∂σ) ≤ (2:ℝ)^20*(PhysicalEntropyFar.oldValueCap j)^2)
    {exceptional : Set (Ambient 3)} (hExceptional : MeasurableSet exceptional)
    (hArea : σ.restrict S exceptional < ⊤) {a : ℝ} (ha : 0 < a)
    (hFloor : ∀ᵐ x ∂(σ.restrict S), x ∉ exceptional → a ≤ qO x) :
    IntegrableOn (fun x => fluxEntropy (qN x)-fluxEntropy (qO x)) S σ ∧
      (∫ x in S, fluxEntropy (qN x)-fluxEntropy (qO x) ∂σ) ≤
        (ABG4.PhysicalEntropyNear.farCost:ℝ) := by
  obtain ⟨⟨hInt, hMass⟩, hLog, hLogBound⟩ :=
    PhysicalEntropyFar.brownian_far_log_moment_of_local_caps hD hFinite hp hStep hS
      (fun x hx => by simpa only [mem_ofPred_eq, dist_zero_right] using hFar hx)
      hb ho hb0 ho0 hGreen hLocal
  have hMono : qO ≤ᵐ[σ.restrict S] qN := hCompare.mono fun _ h => h.1
  exact PhysicalEntropyFar.far_correction ho.restrict hn.restrict hInt
    (ae_restrict_of_ae hb0) (ae_restrict_of_ae ho0) hMono
    (hCompare.mono fun _ h => h.2.1) (hCompare.mono fun _ h => h.2.2)
    hMass hLog hLogBound.le hExceptional hArea ha hFloor



end
end ABG4.PhysicalFarFlux
