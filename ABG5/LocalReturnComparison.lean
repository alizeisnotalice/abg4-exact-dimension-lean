module

public import Harmonic.PlanarFlux
public import Harmonic.CorkscrewEscape
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Brownian exit by repeated visits to a local window

The inner and outer spherical stopping surfaces allow a decomposition
using only successive first-exit kernels of deterministic open sets.
-/

open Harmonic MeasureTheory Metric ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators

@[expose] public section

namespace ABG5

noncomputable section

/-- A local window with an inner entrance sphere and a larger exit sphere. -/
structure ReturnWindow (n : ℕ) where
  domain : Set (Ambient (n + 1))
  isOpen_domain : IsOpen domain
  center : Ambient (n + 1)
  innerRadius : ℝ
  outerRadius : ℝ
  radius_lt : innerRadius < outerRadius

namespace ReturnWindow

variable {n : ℕ} (W : ReturnWindow n)

/-- The exterior stage before reaching the inner entrance sphere. -/
def outside : Set (Ambient (n + 1)) :=
  W.domain \ closedBall W.center W.innerRadius

/-- The local domain used until reaching the outer exit sphere. -/
def inside : Set (Ambient (n + 1)) :=
  W.domain ∩ ball W.center W.outerRadius

/-- Inner-sphere points where the path has not exited the full domain. -/
def entrySet : Set (Ambient (n + 1)) :=
  W.domain ∩ sphere W.center W.innerRadius

/-- Outer-sphere points where the path has not exited the full domain. -/
def returnSet : Set (Ambient (n + 1)) :=
  W.domain ∩ sphere W.center W.outerRadius

theorem isOpen_outside : IsOpen W.outside :=
  W.isOpen_domain.inter isClosed_closedBall.isOpen_compl

theorem isOpen_inside : IsOpen W.inside :=
  W.isOpen_domain.inter isOpen_ball

theorem outside_subset : W.outside ⊆ W.domain := sdiff_subset

theorem inside_subset : W.inside ⊆ W.domain := inter_subset_left

theorem entrySet_subset_inside : W.entrySet ⊆ W.inside := by
  rintro z ⟨hz, hr⟩
  exact ⟨hz, mem_ball.mpr ((mem_sphere.mp hr).trans_lt W.radius_lt)⟩

theorem returnSet_subset_outside : W.returnSet ⊆ W.outside := by
  rintro z ⟨hz, hr⟩
  exact ⟨hz, fun hz' ↦ (not_le_of_gt W.radius_lt) ((mem_sphere.mp hr) ▸ mem_closedBall.mp hz')⟩

/-- Surviving first entries into the inner sphere from an exterior source. -/
def firstEntry (μ : Measure (Ambient (n + 1))) : Measure (Ambient (n + 1)) :=
  (exitKernel W.isOpen_outside ∘ₘ μ).restrict W.domain

/-- Surviving exits from the local window, ready to restart from outside. -/
def outerReturn (α : Measure (Ambient (n + 1))) : Measure (Ambient (n + 1)) :=
  (exitKernel W.isOpen_inside ∘ₘ α).restrict W.domain

/-- The first entry and then the inner-sphere entries after successive local returns. -/
def entries (μ : Measure (Ambient (n + 1))) : ℕ → Measure (Ambient (n + 1))
  | 0 => W.firstEntry μ
  | j + 1 => W.firstEntry (W.outerReturn (entries μ j))

private theorem ae_bind_exit_on_frontier {U : Set (Ambient (n + 1))} (hU : IsOpen U)
    {μ : Measure (Ambient (n + 1))} (hStart : ∀ᵐ z ∂μ, z ∈ U) :
    ∀ᵐ z ∂exitKernel hU ∘ₘ μ, z ∈ frontier U :=
  Measure.ae_comp_of_ae_ae isClosed_frontier.measurableSet
    (hStart.mono fun _ hz ↦ ae_iff.mpr (harmonicMeasure_frontier_compl hU hz))

private theorem closure_outside_subset_compl_ball :
    closure W.outside ⊆ (ball W.center W.innerRadius)ᶜ :=
  closure_minimal (fun _ hz hBall ↦ hz.2 (ball_subset_closedBall hBall)) isOpen_ball.isClosed_compl

private theorem closure_inside_subset_closedBall :
    closure W.inside ⊆ closedBall W.center W.outerRadius :=
  closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall

/-- First entries from outside are supported on the inner sphere of the window. -/
theorem ae_firstEntry_mem_entrySet {μ : Measure (Ambient (n + 1))}
    (hStart : ∀ᵐ z ∂μ, z ∈ W.outside) : ∀ᵐ z ∂W.firstEntry μ, z ∈ W.entrySet := by
  filter_upwards [ae_restrict_mem W.isOpen_domain.measurableSet
    (μ := exitKernel W.isOpen_outside ∘ₘ μ),
    ae_restrict_of_ae (ae_bind_exit_on_frontier W.isOpen_outside hStart)] with z hz hFr
  have hCl := W.closure_outside_subset_compl_ball (frontier_subset_closure hFr)
  have hNot : z ∉ W.outside := by
    rw [frontier, W.isOpen_outside.interior_eq] at hFr
    exact hFr.2
  have hBall : z ∈ closedBall W.center W.innerRadius :=
    not_not.mp fun h ↦ hNot ⟨hz, h⟩
  exact ⟨hz, mem_sphere.mpr ((mem_closedBall.mp hBall).antisymm
    (le_of_not_gt fun h ↦ hCl (mem_ball.mpr h)))⟩

/-- Surviving exits from the inner window are supported on the outer sphere. -/
theorem ae_outerReturn_mem_returnSet {α : Measure (Ambient (n + 1))}
    (hStart : ∀ᵐ z ∂α, z ∈ W.inside) : ∀ᵐ z ∂W.outerReturn α, z ∈ W.returnSet := by
  filter_upwards [ae_restrict_mem W.isOpen_domain.measurableSet
    (μ := exitKernel W.isOpen_inside ∘ₘ α),
    ae_restrict_of_ae (ae_bind_exit_on_frontier W.isOpen_inside hStart)] with z hz hFr
  have hCl := W.closure_inside_subset_closedBall (frontier_subset_closure hFr)
  have hNot : z ∉ W.inside := by
    rw [frontier, W.isOpen_inside.interior_eq] at hFr
    exact hFr.2
  exact ⟨hz, mem_sphere.mpr ((mem_closedBall.mp hCl).antisymm
    (le_of_not_gt fun h ↦ hNot ⟨hz, mem_ball.mpr h⟩))⟩

theorem ae_entries_mem_entrySet {μ : Measure (Ambient (n + 1))}
    (hStart : ∀ᵐ z ∂μ, z ∈ W.outside) (j : ℕ) :
    ∀ᵐ z ∂W.entries μ j, z ∈ W.entrySet := by
  induction j with
  | zero => exact W.ae_firstEntry_mem_entrySet hStart
  | succ j ih =>
      exact W.ae_firstEntry_mem_entrySet
        ((W.ae_outerReturn_mem_returnSet (ih.mono fun _ hz ↦ W.entrySet_subset_inside hz)).mono
          fun _ hz ↦ W.returnSet_subset_outside hz)

private theorem exit_comp_eq_continue {A D : Set (Ambient (n + 1))}
    (hA : IsOpen A) (hD : IsOpen D) (hSub : A ⊆ D)
    (hFin : ∀ z : Ambient (n + 1), ∀ᵐ w ∂euclideanWiener (n + 1) z, exitTime D w ≠ ⊤)
    (μ : Measure (Ambient (n + 1))) :
    exitKernel hD ∘ₘ μ = exitKernel hD ∘ₘ (exitKernel hA ∘ₘ μ) := by
  ext S hS
  rw [Measure.bind_apply hS (exitKernel hD).aemeasurable,
    Measure.bind_apply hS (exitKernel hD).aemeasurable,
    Measure.lintegral_bind (exitKernel hA).aemeasurable
      ((exitKernel hD).measurable_coe hS).aemeasurable]
  exact lintegral_congr fun z ↦ harmonicMeasure_nested_apply_of_ae_finite z hA hD hSub hFin hS

private theorem exit_comp_restrict_compl {D : Set (Ambient (n + 1))}
    (hD : IsOpen D) (μ : Measure (Ambient (n + 1))) :
    exitKernel hD ∘ₘ μ.restrict Dᶜ = μ.restrict Dᶜ := by
  calc
    _ = Kernel.id ∘ₘ μ.restrict Dᶜ := by
      apply Measure.comp_congr
      filter_upwards [ae_restrict_mem hD.measurableSet.compl (μ := μ)] with z hz
      exact (harmonicMeasure_of_notMem hD hz).trans (Kernel.id_apply z).symm
    _ = _ := Measure.id_comp

private theorem exit_comp_eq_split {A D : Set (Ambient (n + 1))}
    (hA : IsOpen A) (hD : IsOpen D) (hSub : A ⊆ D)
    (hFin : ∀ z : Ambient (n + 1), ∀ᵐ w ∂euclideanWiener (n + 1) z, exitTime D w ≠ ⊤)
    (μ : Measure (Ambient (n + 1))) :
    exitKernel hD ∘ₘ μ =
      (exitKernel hD ∘ₘ (exitKernel hA ∘ₘ μ).restrict D) + (exitKernel hA ∘ₘ μ).restrict Dᶜ := by
  calc
    _ = exitKernel hD ∘ₘ (exitKernel hA ∘ₘ μ) := exit_comp_eq_continue hA hD hSub hFin μ
    _ = exitKernel hD ∘ₘ ((exitKernel hA ∘ₘ μ).restrict D +
      (exitKernel hA ∘ₘ μ).restrict Dᶜ) := by rw [Measure.restrict_add_restrict_compl hD.measurableSet]
    _ = _ := by rw [Measure.comp_add, exit_comp_restrict_compl hD]

private theorem exit_comp_outside_zero_inner {μ : Measure (Ambient (n + 1))}
    (hStart : ∀ᵐ z ∂μ, z ∈ W.outside) {E : Set (Ambient (n + 1))}
    (hE : E ⊆ ball W.center W.innerRadius) :
    (exitKernel W.isOpen_outside ∘ₘ μ) E = 0 := by
  apply measure_mono_null hE
  simpa only [mem_compl_iff, not_not, ofPred_mem_eq] using
    (ae_iff.mp ((ae_bind_exit_on_frontier W.isOpen_outside hStart).mono fun z hz ↦
      show z ∈ (ball W.center W.innerRadius)ᶜ from
        W.closure_outside_subset_compl_ball (frontier_subset_closure hz)))

private theorem exit_comp_inside_closedBall {α : Measure (Ambient (n + 1))}
    (hStart : ∀ᵐ z ∂α, z ∈ W.inside) :
    ∀ᵐ z ∂exitKernel W.isOpen_inside ∘ₘ α, z ∈ closedBall W.center W.outerRadius :=
  (ae_bind_exit_on_frontier W.isOpen_inside hStart).mono fun _ hz ↦
    W.closure_inside_subset_closedBall (frontier_subset_closure hz)

/-- The first entrance into the window carries all full-domain exit mass
on an inner target when the starting measure is supported outside. -/
theorem exit_inner_eq_firstEntry {μ : Measure (Ambient (n + 1))}
    (hStart : ∀ᵐ z ∂μ, z ∈ W.outside)
    (hFin : ∀ z : Ambient (n + 1), ∀ᵐ w ∂euclideanWiener (n + 1) z,
      exitTime W.domain w ≠ ⊤)
    {E : Set (Ambient (n + 1))} (hE : MeasurableSet E)
    (hInner : E ⊆ ball W.center W.innerRadius) :
    (exitKernel W.isOpen_domain ∘ₘ μ) E =
      (exitKernel W.isOpen_domain ∘ₘ W.firstEntry μ) E := by
  rw [exit_comp_eq_split W.isOpen_outside W.isOpen_domain W.outside_subset hFin μ, add_apply,
    Measure.restrict_apply hE]
  rw [exit_comp_outside_zero_inner W hStart (inter_subset_left.trans hInner), add_zero]
  rfl

/-- A local visit either exits on the target or sends the path out to the
outer sphere, from which the first-entry experiment starts again. -/
theorem exit_inner_eq_local_add_return {α : Measure (Ambient (n + 1))}
    (hStart : ∀ᵐ z ∂α, z ∈ W.entrySet)
    (hFin : ∀ z : Ambient (n + 1), ∀ᵐ w ∂euclideanWiener (n + 1) z,
      exitTime W.domain w ≠ ⊤)
    {E : Set (Ambient (n + 1))} (hE : MeasurableSet E)
    (hInner : E ⊆ ball W.center W.innerRadius) (hOut : E ⊆ W.domainᶜ) :
    (exitKernel W.isOpen_domain ∘ₘ α) E =
      (exitKernel W.isOpen_inside ∘ₘ α) E +
        (exitKernel W.isOpen_domain ∘ₘ W.firstEntry (W.outerReturn α)) E := by
  have hRestart : ∀ᵐ z ∂W.outerReturn α, z ∈ W.outside :=
    (W.ae_outerReturn_mem_returnSet (hStart.mono fun _ hz ↦ W.entrySet_subset_inside hz)).mono
      fun _ hz ↦ W.returnSet_subset_outside hz
  calc
    _ = (exitKernel W.isOpen_domain ∘ₘ W.outerReturn α) E +
        ((exitKernel W.isOpen_inside ∘ₘ α).restrict W.domainᶜ) E := by
      rw [exit_comp_eq_split W.isOpen_inside W.isOpen_domain W.inside_subset hFin α, add_apply]
      rfl
    _ = _ := by
      rw [Measure.restrict_apply hE, inter_eq_left.mpr hOut,
        W.exit_inner_eq_firstEntry hRestart hFin hE hInner, add_comm]

private theorem firstEntry_univ_le (μ : Measure (Ambient (n + 1))) {a : ℝ}
    (hLower : ∀ z ∈ W.domain, a ≤ z.ofLp (Fin.last n)) :
    W.firstEntry μ univ ≤ μ univ := by
  have := exitKernel_isMarkov W.isOpen_outside (fun z hz ↦ hLower z (W.outside_subset hz))
  calc
    _ ≤ (exitKernel W.isOpen_outside ∘ₘ μ) univ := Measure.restrict_le_self _
    _ = _ := Measure.comp_apply_univ

private theorem outerReturn_univ_le {α : Measure (Ambient (n + 1))}
    (hStart : ∀ᵐ z ∂α, z ∈ W.entrySet) {q : ℝ≥0∞}
    (hEscape : ∀ z ∈ W.entrySet, harmonicMeasure W.inside z W.domain ≤ q) :
    W.outerReturn α univ ≤ q * α univ := by
  rw [outerReturn, Measure.restrict_apply_univ,
    Measure.bind_apply W.isOpen_domain.measurableSet (exitKernel W.isOpen_inside).aemeasurable,
    ← lintegral_const]
  exact lintegral_mono_ae (hStart.mono hEscape)

/-- Each completed local return loses at least a fixed fraction of mass
when the surviving exit probability of the local window is at most `q`. -/
theorem entries_univ_le_pow {μ : Measure (Ambient (n + 1))}
    (hStart : ∀ᵐ z ∂μ, z ∈ W.outside) {a : ℝ}
    (hLower : ∀ z ∈ W.domain, a ≤ z.ofLp (Fin.last n)) {q : ℝ≥0∞}
    (hEscape : ∀ z ∈ W.entrySet, harmonicMeasure W.inside z W.domain ≤ q) (j : ℕ) :
    W.entries μ j univ ≤ q ^ j * W.firstEntry μ univ := by
  induction j with
  | zero => simp [entries]
  | succ j ih =>
      calc
        _ ≤ W.outerReturn (W.entries μ j) univ := W.firstEntry_univ_le _ hLower
        _ ≤ q * W.entries μ j univ := W.outerReturn_univ_le (W.ae_entries_mem_entrySet hStart j)
          hEscape
        _ ≤ q * (q ^ j * W.firstEntry μ univ) := by gcongr
        _ = _ := by rw [pow_succ', mul_assoc]

/-- Each first entry yields a uniformly positive local contribution to
the global first-exit law in the closed outer ball. -/
theorem firstEntry_univ_mul_le_exit_closedBall {μ : Measure (Ambient (n + 1))}
    (hStart : ∀ᵐ z ∂μ, z ∈ W.outside) {a : ℝ}
    (hLower : ∀ z ∈ W.domain, a ≤ z.ofLp (Fin.last n)) {q : ℝ≥0∞}
    (hEscape : ∀ z ∈ W.entrySet, harmonicMeasure W.inside z W.domain ≤ q) :
    (1 - q) * W.firstEntry μ univ ≤
      (exitKernel W.isOpen_domain ∘ₘ μ) (closedBall W.center W.outerRadius) := by
  let α := W.firstEntry μ
  let η := exitKernel W.isOpen_inside ∘ₘ α
  let T := closedBall W.center W.outerRadius
  have hD := W.isOpen_domain.measurableSet
  have hT : MeasurableSet T := isClosed_closedBall.measurableSet
  have hFin := fun z ↦ euclideanWiener_ae_finiteExit_of_lower_coordinate_bound z (Fin.last n) hLower
  have hEntry := W.ae_firstEntry_mem_entrySet hStart
  have hInside : ∀ᵐ z ∂α, z ∈ W.inside :=
    hEntry.mono fun _ hz ↦ W.entrySet_subset_inside hz
  have hSupport : ∀ᵐ z ∂η, z ∈ T := W.exit_comp_inside_closedBall hInside
  have hPoint (z : Ambient (n + 1)) (hz : z ∈ W.entrySet) :
      1 - q ≤ harmonicMeasure W.inside z W.domainᶜ := by
    have : IsProbabilityMeasure (harmonicMeasure W.inside z) :=
      (exitKernel_isMarkov W.isOpen_inside (fun y hy ↦ hLower y (W.inside_subset hy))).isProbabilityMeasure z
    rw [prob_compl_eq_one_sub hD]
    exact tsub_le_tsub_left (hEscape z hz) _
  have hPart : (η.restrict W.domainᶜ) T = η W.domainᶜ := by
    rw [Measure.restrict_apply hT]
    apply measure_congr
    filter_upwards [hSupport] with z hz
    change (z ∈ T ∧ z ∈ W.domainᶜ) ↔ (z ∈ W.domainᶜ)
    simp [hz]
  calc
    _ = ∫⁻ _ : Ambient (n + 1), 1 - q ∂α := (lintegral_const _).symm
    _ ≤ η W.domainᶜ := by
      rw [Measure.bind_apply hD.compl (exitKernel W.isOpen_inside).aemeasurable]
      exact lintegral_mono_ae (hEntry.mono hPoint)
    _ = (η.restrict W.domainᶜ) T := hPart.symm
    _ ≤ (exitKernel W.isOpen_domain ∘ₘ α) T := by
      rw [exit_comp_eq_split W.isOpen_inside W.isOpen_domain W.inside_subset hFin α, add_apply]
      exact le_add_of_nonneg_left bot_le
    _ ≤ _ := by
      rw [exit_comp_eq_split W.isOpen_outside W.isOpen_domain W.outside_subset hFin μ, add_apply]
      exact le_add_of_nonneg_right bot_le

/-- Local finiteness of the global exit law forces the first-entry
measure to be finite when there is a uniform escape chance. -/
theorem firstEntry_isFinite {μ : Measure (Ambient (n + 1))}
    (hStart : ∀ᵐ z ∂μ, z ∈ W.outside) {a : ℝ}
    (hLower : ∀ z ∈ W.domain, a ≤ z.ofLp (Fin.last n)) {q : ℝ≥0∞}
    (hq : q < 1) (hEscape : ∀ z ∈ W.entrySet, harmonicMeasure W.inside z W.domain ≤ q)
    (hLocal : (exitKernel W.isOpen_domain ∘ₘ μ) (closedBall W.center W.outerRadius) < ∞) :
    IsFiniteMeasure (W.firstEntry μ) := by
  constructor
  have hBound := W.firstEntry_univ_mul_le_exit_closedBall hStart hLower hEscape
  by_contra! hInfinite
  rw [top_le_iff.mp hInfinite, ENNReal.mul_top (tsub_pos_of_lt hq).ne'] at hBound
  exact (not_le_of_gt hLocal) hBound

private theorem tsum_of_geometric_remainder {f g : ℕ → ℝ≥0∞} {q M : ℝ≥0∞}
    (hq : q < 1) (hM : M < ∞)
    (hRecur : ∀ j, g j = f j + g (j + 1)) (hBound : ∀ j, g j ≤ q ^ j * M) :
    g 0 = ∑' j, f j := by
  have hPartial (j : ℕ) : g 0 = (∑ i ∈ Finset.range j, f i) + g j := by
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ, ih, hRecur j, add_assoc]
  have hgBound : Tendsto (fun j : ℕ ↦ q ^ j * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const (b := M)
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq) (Or.inr hM.ne)
  have hg : Tendsto g atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgBound (fun _ ↦ zero_le) hBound
  have hSum : Tendsto (fun j ↦ (∑ i ∈ Finset.range j, f i) + g j) atTop (𝓝 (∑' j, f j)) := by
    simpa only [add_zero] using (ENNReal.tendsto_nat_tsum f).add hg
  exact tendsto_nhds_unique (by simpa only [← hPartial] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ g 0) atTop (𝓝 (g 0)))) hSum

/-- The full-domain mass of an inner target is the sum of its local exit
masses over successive entries. The displayed finite sums carry a remainder
bounded by the first-entry mass times the geometric survival probability. -/
theorem neumann_exit_series {μ : Measure (Ambient (n + 1))}
    (hStart : ∀ᵐ z ∂μ, z ∈ W.outside) {a : ℝ}
    (hLower : ∀ z ∈ W.domain, a ≤ z.ofLp (Fin.last n)) {q : ℝ≥0∞}
    (hq : q < 1) (hEscape : ∀ z ∈ W.entrySet, harmonicMeasure W.inside z W.domain ≤ q)
    (hLocal : (exitKernel W.isOpen_domain ∘ₘ μ) (closedBall W.center W.outerRadius) < ∞)
    {E : Set (Ambient (n + 1))} (hE : MeasurableSet E)
    (hInner : E ⊆ ball W.center W.innerRadius) (hOut : E ⊆ W.domainᶜ) :
    (exitKernel W.isOpen_domain ∘ₘ μ) E =
        ∑' j, (exitKernel W.isOpen_inside ∘ₘ W.entries μ j) E ∧
      ∀ k : ℕ, ∃ rem : ℝ≥0∞, rem ≤ q ^ k * W.firstEntry μ univ ∧
        (exitKernel W.isOpen_domain ∘ₘ μ) E =
          (∑ j ∈ Finset.range k, (exitKernel W.isOpen_inside ∘ₘ W.entries μ j) E) + rem := by
  let f j := (exitKernel W.isOpen_inside ∘ₘ W.entries μ j) E
  let g j := (exitKernel W.isOpen_domain ∘ₘ W.entries μ j) E
  have hFin := fun z ↦ euclideanWiener_ae_finiteExit_of_lower_coordinate_bound z (Fin.last n) hLower
  have hFirst : (exitKernel W.isOpen_domain ∘ₘ μ) E = g 0 :=
    W.exit_inner_eq_firstEntry hStart hFin hE hInner
  have hRecur (j : ℕ) : g j = f j + g (j + 1) :=
    W.exit_inner_eq_local_add_return (W.ae_entries_mem_entrySet hStart j) hFin hE hInner hOut
  have hBound (j : ℕ) : g j ≤ q ^ j * W.firstEntry μ univ := by
    have := exitKernel_isMarkov W.isOpen_domain hLower
    calc
      _ ≤ (exitKernel W.isOpen_domain ∘ₘ W.entries μ j) univ := measure_mono (subset_univ _)
      _ = W.entries μ j univ := Measure.comp_apply_univ
      _ ≤ _ := W.entries_univ_le_pow hStart hLower hEscape j
  have : IsFiniteMeasure (W.firstEntry μ) := W.firstEntry_isFinite hStart hLower hq hEscape hLocal
  refine ⟨hFirst.trans (tsum_of_geometric_remainder hq (measure_lt_top _ _) hRecur hBound), ?_⟩
  intro k
  refine ⟨g k, hBound k, hFirst.trans ?_⟩
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, hRecur k, add_assoc]

private theorem continuous_horizontalLayer_at (n : ℕ) (v : ℝ) :
    Continuous (horizontalLayer v : Ambient n → Ambient (n + 1)) :=
  continuous_horizontalLayer.comp (continuous_const.prodMk continuous_id)

/-- Lebesgue entrance from a horizontal plane at a given height. -/
def elevatedEntrance (n : ℕ) (v : ℝ) : Measure (Ambient (n + 1)) :=
  volume.map (horizontalLayer v : Ambient n → Ambient (n + 1))

/-- The true full-domain exit of elevated Lebesgue entrance equals the
planar flux when the domain is outward. -/
theorem exit_elevatedEntrance_eq_planar (hOutward : upperHalfSpace n ⊆ W.domain) {a : ℝ}
    (hLower : ∀ z ∈ W.domain, a ≤ z.ofLp (Fin.last n)) {v : ℝ} (hv : 0 ≤ v) :
    exitKernel W.isOpen_domain ∘ₘ elevatedEntrance n v = planarEntranceMeasure W.isOpen_domain := by
  ext E hE
  rw [Measure.bind_apply hE (exitKernel W.isOpen_domain).aemeasurable, elevatedEntrance,
    lintegral_map ((exitKernel W.isOpen_domain).measurable_coe hE)
      (continuous_horizontalLayer_at n v).measurable]
  exact (planarEntranceMeasure_apply_eq_layer W.isOpen_domain hOutward hLower hv hE).symm

/-- Entrance above the inner ball starts in the exterior stage. -/
theorem ae_elevatedEntrance_mem_outside (hOutward : upperHalfSpace n ⊆ W.domain) {v : ℝ}
    (hv : 0 < v) (hAbove : W.center.ofLp (Fin.last n) + W.innerRadius < v) :
    ∀ᵐ z ∂elevatedEntrance n v, z ∈ W.outside := by
  apply (ae_map_iff (p := fun z ↦ z ∈ W.outside) (continuous_horizontalLayer_at n v).measurable.aemeasurable
    W.isOpen_outside.measurableSet).mpr
  exact ae_of_all _ fun x ↦ by
    have hPole : horizontalLayer v x ∈ upperHalfSpace n := by
      change 0 < (horizontalLayer v x).ofLp (Fin.last n)
      simpa only [horizontalLayer_height] using hv
    have hDist : v - W.center.ofLp (Fin.last n) ≤ dist (horizontalLayer v x) W.center := by
      refine (le_abs_self _).trans ?_
      simpa only [Real.dist_eq, horizontalLayer_height] using
        PiLp.dist_apply_le (horizontalLayer v x) W.center (Fin.last n)
    exact ⟨hOutward hPole, fun hx ↦ by linarith [mem_closedBall.mp hx]⟩

/-- A positive-height entrance gives the Neumann exit series for the
actual planar flux, with the first-entry mass controlled by local flux. -/
theorem neumann_planar_exit_series (hOutward : upperHalfSpace n ⊆ W.domain) {a : ℝ}
    (hLower : ∀ z ∈ W.domain, a ≤ z.ofLp (Fin.last n)) {v : ℝ}
    (hv : 0 < v) (hAbove : W.center.ofLp (Fin.last n) + W.innerRadius < v) {q : ℝ≥0∞}
    (hq : q < 1) (hEscape : ∀ z ∈ W.entrySet, harmonicMeasure W.inside z W.domain ≤ q) :
    let μ := elevatedEntrance n v
    IsFiniteMeasure (W.firstEntry μ) ∧
      (1 - q) * W.firstEntry μ univ ≤
        planarEntranceMeasure W.isOpen_domain (closedBall W.center W.outerRadius) ∧
      (∀ j, W.entries μ j univ ≤ q ^ j * W.firstEntry μ univ) ∧
      ∀ {E : Set (Ambient (n + 1))}, MeasurableSet E →
        E ⊆ ball W.center W.innerRadius → E ⊆ W.domainᶜ →
        (planarEntranceMeasure W.isOpen_domain E =
          ∑' j, (exitKernel W.isOpen_inside ∘ₘ W.entries μ j) E) ∧
          ∀ k : ℕ, ∃ rem : ℝ≥0∞, rem ≤ q ^ k * W.firstEntry μ univ ∧
            planarEntranceMeasure W.isOpen_domain E =
              (∑ j ∈ Finset.range k, (exitKernel W.isOpen_inside ∘ₘ W.entries μ j) E) + rem := by
  dsimp only
  have hStart := W.ae_elevatedEntrance_mem_outside hOutward hv hAbove
  have hEq := W.exit_elevatedEntrance_eq_planar hOutward hLower hv.le
  have hLocal : (exitKernel W.isOpen_domain ∘ₘ elevatedEntrance n v)
      (closedBall W.center W.outerRadius) < ∞ := by
    rw [hEq]
    let _ := (planarEntranceMeasure_distributionalFlux (H := -a) W.isOpen_domain hOutward
      (by simpa only [neg_neg, planarHeight] using hLower)).1
    exact (isCompact_closedBall _ _).measure_lt_top
  refine ⟨W.firstEntry_isFinite hStart hLower hq hEscape hLocal, ?_,
    W.entries_univ_le_pow hStart hLower hEscape, ?_⟩
  · rw [← hEq]
    exact W.firstEntry_univ_mul_le_exit_closedBall hStart hLower hEscape
  · intro E hE hInner hOut
    rw [← hEq]
    exact W.neumann_exit_series hStart hLower hq hEscape hLocal hE hInner hOut

/-- An exterior corkscrew at the inner scale supplies the strict survival
bound for every entrance point, at a dimension-dependent outer scale. -/
theorem exists_corkscrew_return_bound (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ L : ℝ, 1 < L ∧ ∃ q : ℝ≥0∞, 0 < q ∧ q < 1 ∧
      ∀ W : ReturnWindow n, 0 < W.innerRadius → W.outerRadius = L * W.innerRadius →
        (∃ z : Ambient (n + 1), dist z W.center ≤ W.innerRadius ∧
          ball z (b * W.innerRadius) ⊆ W.domainᶜ) →
        ∀ p ∈ W.entrySet, harmonicMeasure W.inside p W.domain ≤ q := by
  obtain ⟨R, hR, c, hc, hc1, hEscape⟩ := exteriorBall_escape_bound (Nat.zero_lt_succ n) hb
  refine ⟨R + 1, by linarith, 1 - c, tsub_pos_of_lt hc1,
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hc.ne', ?_⟩
  intro W hRadius hOuter hBall p hp
  obtain ⟨z, hz, hOutside⟩ := hBall
  let r : Time := ⟨W.innerRadius, hRadius.le⟩
  have hr : r ≠ 0 := pos_iff_ne_zero.mp hRadius
  have hp' : dist p W.center ≤ (r : ℝ) := (mem_sphere.mp hp.2).le
  have hBound := hEscape W.isOpen_domain (z := z) hr hp' hz hOutside
  simpa only [inside, hOuter, show (r : ℝ) = W.innerRadius from rfl] using hBound

/-- The integrated occupation of the inner entrance sphere over all visits. -/
def visitMeasure (μ : Measure (Ambient (n + 1))) : Measure (Ambient (n + 1)) :=
  Measure.sum (W.entries μ)

theorem ae_visitMeasure_mem_entrySet {μ : Measure (Ambient (n + 1))}
    (hStart : ∀ᵐ z ∂μ, z ∈ W.outside) : ∀ᵐ z ∂W.visitMeasure μ, z ∈ W.entrySet := by
  rw [visitMeasure, Measure.ae_sum_iff]
  exact W.ae_entries_mem_entrySet hStart

/-- Summed entrance mass is bounded by the geometric series of return masses. -/
theorem visitMeasure_univ_le {μ : Measure (Ambient (n + 1))}
    (hStart : ∀ᵐ z ∂μ, z ∈ W.outside) {a : ℝ}
    (hLower : ∀ z ∈ W.domain, a ≤ z.ofLp (Fin.last n)) {q : ℝ≥0∞}
    (hEscape : ∀ z ∈ W.entrySet, harmonicMeasure W.inside z W.domain ≤ q) :
    W.visitMeasure μ univ ≤ (1 - q)⁻¹ * W.firstEntry μ univ := by
  rw [visitMeasure, Measure.sum_apply _ MeasurableSet.univ]
  calc
    _ ≤ ∑' j, q ^ j * W.firstEntry μ univ :=
      tsum_le_tsum (W.entries_univ_le_pow hStart hLower hEscape)
    _ = _ := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]

/-- The Neumann series is equivalently one continuation of the total
entrance measure through the local window. -/
theorem planar_inner_eq_exit_visitMeasure (hOutward : upperHalfSpace n ⊆ W.domain) {a : ℝ}
    (hLower : ∀ z ∈ W.domain, a ≤ z.ofLp (Fin.last n)) {v : ℝ}
    (hv : 0 < v) (hAbove : W.center.ofLp (Fin.last n) + W.innerRadius < v) {q : ℝ≥0∞}
    (hq : q < 1) (hEscape : ∀ z ∈ W.entrySet, harmonicMeasure W.inside z W.domain ≤ q)
    {E : Set (Ambient (n + 1))} (hE : MeasurableSet E)
    (hInner : E ⊆ ball W.center W.innerRadius) (hOut : E ⊆ W.domainᶜ) :
    planarEntranceMeasure W.isOpen_domain E =
      (exitKernel W.isOpen_inside ∘ₘ W.visitMeasure (elevatedEntrance n v)) E := by
  rw [((W.neumann_planar_exit_series hOutward hLower hv hAbove hq hEscape).2.2.2
    hE hInner hOut).1]
  simp only [Measure.bind_apply hE (exitKernel W.isOpen_inside).aemeasurable,
    visitMeasure, lintegral_sum_measure]

/-- A good/bad entrance split for any Markov exit kernel. The bad mass is
controlled using the enclosing target `F`, so the lower bound uses
the good mass certified by the same full exit measurement. -/
theorem kernel_good_bad_bounds {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) [IsMarkovKernel κ] (α : Measure X) {G : Set X}
    (hG : MeasurableSet G) {E F : Set Y} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hSub : E ⊆ F) {lo hi b : ℝ≥0∞}
    (hGood : ∀ᵐ z ∂α, z ∈ G → lo ≤ κ z E ∧ κ z E ≤ hi)
    (hBad : ∀ᵐ z ∂α, z ∉ G → κ z F ≤ b) :
    lo * ((κ ∘ₘ α) F - b * α univ) ≤ (κ ∘ₘ α) E ∧
      (κ ∘ₘ α) E ≤ (hi + b) * α univ := by
  let αG := α.restrict G
  let αB := α.restrict Gᶜ
  have hSplit : κ ∘ₘ α = (κ ∘ₘ αG) + (κ ∘ₘ αB) := by
    rw [← Measure.comp_add]
    exact congrArg (fun μ ↦ κ ∘ₘ μ) (Measure.restrict_add_restrict_compl hG).symm
  have hGbounds : ∀ᵐ z ∂αG, lo ≤ κ z E ∧ κ z E ≤ hi := by
    filter_upwards [ae_restrict_of_ae hGood, ae_restrict_mem hG (μ := α)] with z hz hzG
    exact hz hzG
  have hBbound : ∀ᵐ z ∂αB, κ z F ≤ b := by
    filter_upwards [ae_restrict_of_ae hBad, ae_restrict_mem hG.compl (μ := α)] with z hz hzG
    exact hz hzG
  have hLowerE : lo * α G ≤ (κ ∘ₘ αG) E := by
    rw [Measure.bind_apply hE κ.aemeasurable, ← Measure.restrict_apply_univ (μ := α) G,
      ← lintegral_const]
    exact lintegral_mono_ae (hGbounds.mono fun _ hz ↦ hz.1)
  have hUpperE : (κ ∘ₘ αG) E ≤ hi * α G := by
    rw [Measure.bind_apply hE κ.aemeasurable, ← Measure.restrict_apply_univ (μ := α) G,
      ← lintegral_const]
    exact lintegral_mono_ae (hGbounds.mono fun _ hz ↦ hz.2)
  have hBadF : (κ ∘ₘ αB) F ≤ b * α univ := by
    calc
      _ ≤ b * αB univ := by
        rw [Measure.bind_apply hF κ.aemeasurable, ← lintegral_const]
        exact lintegral_mono_ae hBbound
      _ ≤ _ := by
        have hUniv : αB univ ≤ α univ := Measure.restrict_le_self _
        gcongr
  have hGoodF : (κ ∘ₘ αG) F ≤ α G := by
    calc
      _ ≤ (κ ∘ₘ αG) univ := measure_mono (subset_univ _)
      _ = _ := Measure.comp_apply_univ.trans (Measure.restrict_apply_univ G)
  have hGoodMass : (κ ∘ₘ α) F - b * α univ ≤ α G := by
    apply tsub_le_iff_right.mpr
    rw [hSplit, add_apply]
    gcongr
  constructor
  · calc
      _ ≤ lo * α G := by gcongr
      _ ≤ (κ ∘ₘ αG) E := hLowerE
      _ ≤ _ := by rw [hSplit, add_apply]; exact le_add_of_nonneg_right bot_le
  · rw [hSplit, add_apply]
    calc
      _ ≤ hi * α univ + b * α univ := by
        exact add_le_add (hUpperE.trans (by gcongr; exact subset_univ _))
          ((measure_mono hSub).trans hBadF)
      _ = _ := (add_mul _ _ _).symm

/-- The total returning entrance mass is bounded by the true exit mass
in the outer ball and the square of the inverse one-visit escape probability. -/
theorem planar_visitMeasure_univ_le (hOutward : upperHalfSpace n ⊆ W.domain) {a : ℝ}
    (hLower : ∀ z ∈ W.domain, a ≤ z.ofLp (Fin.last n)) {v : ℝ}
    (hv : 0 < v) (hAbove : W.center.ofLp (Fin.last n) + W.innerRadius < v) {q : ℝ≥0∞}
    (hq : q < 1) (hEscape : ∀ z ∈ W.entrySet, harmonicMeasure W.inside z W.domain ≤ q) :
    W.visitMeasure (elevatedEntrance n v) univ ≤
      (1 - q)⁻¹ * ((1 - q)⁻¹ *
        planarEntranceMeasure W.isOpen_domain (closedBall W.center W.outerRadius)) := by
  let μ := elevatedEntrance n v
  let c := 1 - q
  have hStart := W.ae_elevatedEntrance_mem_outside hOutward hv hAbove
  have hc : c ≠ 0 := (tsub_pos_of_lt hq).ne'
  have hcTop : c ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hFirst := (W.neumann_planar_exit_series hOutward hLower hv hAbove hq hEscape).2.1
  have hFirst' : W.firstEntry μ univ ≤
      c⁻¹ * planarEntranceMeasure W.isOpen_domain (closedBall W.center W.outerRadius) := by
    calc
      _ = c⁻¹ * (c * W.firstEntry μ univ) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc hcTop, one_mul]
      _ ≤ _ := by gcongr
  exact (W.visitMeasure_univ_le hStart hLower hEscape).trans (by gcongr)

/-- With pointwise local estimates on good and bad entrances, the actual
planar flux satisfies the corresponding two-sided bounds on an inner target. -/
theorem planar_inner_good_bad_bounds (hOutward : upperHalfSpace n ⊆ W.domain) {a : ℝ}
    (hLower : ∀ z ∈ W.domain, a ≤ z.ofLp (Fin.last n)) {v : ℝ}
    (hv : 0 < v) (hAbove : W.center.ofLp (Fin.last n) + W.innerRadius < v) {q : ℝ≥0∞}
    (hq : q < 1) (hEscape : ∀ z ∈ W.entrySet, harmonicMeasure W.inside z W.domain ≤ q)
    {G E F : Set (Ambient (n + 1))} (hG : MeasurableSet G)
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hSub : E ⊆ F)
    (hInner : F ⊆ ball W.center W.innerRadius) (hOut : F ⊆ W.domainᶜ)
    {lo hi b : ℝ≥0∞}
    (hGood : ∀ z ∈ W.entrySet, z ∈ G →
      lo ≤ harmonicMeasure W.inside z E ∧ harmonicMeasure W.inside z E ≤ hi)
    (hBad : ∀ z ∈ W.entrySet, z ∉ G → harmonicMeasure W.inside z F ≤ b) :
    let M := W.visitMeasure (elevatedEntrance n v) univ
    lo * (planarEntranceMeasure W.isOpen_domain F - b * M) ≤
      planarEntranceMeasure W.isOpen_domain E ∧
      planarEntranceMeasure W.isOpen_domain E ≤ (hi + b) * M := by
  have hα := W.ae_visitMeasure_mem_entrySet (W.ae_elevatedEntrance_mem_outside hOutward hv hAbove)
  have := exitKernel_isMarkov W.isOpen_inside (fun z hz ↦ hLower z (W.inside_subset hz))
  dsimp only
  rw [W.planar_inner_eq_exit_visitMeasure hOutward hLower hv hAbove hq hEscape
      hF hInner hOut,
    W.planar_inner_eq_exit_visitMeasure hOutward hLower hv hAbove hq hEscape
      hE (hSub.trans hInner) (hSub.trans hOut)]
  exact kernel_good_bad_bounds (exitKernel W.isOpen_inside) _ hG hE hF hSub
    (hα.mono hGood) (hα.mono hBad)

end ReturnWindow

end

end ABG5
