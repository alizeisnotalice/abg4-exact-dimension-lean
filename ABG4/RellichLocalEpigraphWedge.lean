module

public import ABG4.RellichCenteredWedgeAlongAxis
public import ABG4.RellichHalfspaceChart
public import ABG4.RellichWedgeCylinderFit
public import ABG4.RellichQuantitativeSeamProfile
public import ABG4.RellichTrueGraphSeams

/-!
# Centered rigid charts for the actual local affine epigraph
-/

@[expose] public section

namespace ABG4.Rellich

open Filter InnerProductSpace MeasureTheory Metric Set Harmonic InnerProductGeometry
open ABG4.PhysicalStage ABG4.Periodic
open scoped InnerProductSpace Topology

noncomputable section

/-- The upward normal to the physical graph of a horizontal slope. -/
def physicalGraphNormal (p : Ambient 2) : Space :=
  WithLp.toLp 2 ![-p 0,-p 1,1]

theorem physicalGraphNormal_ne_zero (p : Ambient 2) : physicalGraphNormal p ≠ 0 := by
  intro h
  have hh := congrArg (fun y : Space ↦ y 2) h
  simp [physicalGraphNormal] at hh

private theorem physicalGraphNormals_inner (p q : Ambient 2) :
    ⟪physicalGraphNormal p,physicalGraphNormal q⟫_ℝ = ⟪p,q⟫_ℝ+1 := by
  simp [physicalGraphNormal, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_two]

private theorem physicalGraphNormals_acute {p q : Ambient 2} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    angle (physicalGraphNormal p) (physicalGraphNormal q) ≤ Real.pi/2 := by
  have hprod : ‖p‖ * ‖q‖ ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hp hq (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  have hh := (abs_le.mp (abs_real_inner_le_norm p q)).1
  by_contra h
  have hneg := inner_neg_iff_pi_div_two_lt_angle.mpr (lt_of_not_ge h)
  rw [physicalGraphNormals_inner] at hneg
  linarith

private theorem physicalGraphNormals_angle_pos {p q : Ambient 2} (hpq : p ≠ q) :
    0 < angle (physicalGraphNormal p) (physicalGraphNormal q) := by
  refine lt_of_le_of_ne (angle_nonneg _ _) ?_
  intro h
  obtain ⟨_,r,_,hr⟩ := angle_eq_zero_iff.mp h.symm
  have hlast := congrArg (fun y : Space ↦ y 2) hr
  have hr' : r = 1 := by simpa [physicalGraphNormal] using hlast.symm
  rw [hr',one_smul] at hr
  apply hpq
  ext i
  fin_cases i
  · have hh := congrArg (fun y : Space ↦ y 0) hr
    simpa [physicalGraphNormal] using hh.symm
  · have hh := congrArg (fun y : Space ↦ y 1) hr
    simpa [physicalGraphNormal] using hh.symm

/-- Riesz slope of a marked affine graph. -/
def physicalAffineSlope (f : Ambient 2 →ᵃ[ℝ] ℝ) : Ambient 2 :=
  (toDual ℝ (Ambient 2)).symm f.linear.toContinuousLinearMap

theorem physicalAffineSlope_norm (f : Ambient 2 →ᵃ[ℝ] ℝ) :
    ‖physicalAffineSlope f‖ = ‖f.linear.toContinuousLinearMap‖ :=
  (toDual ℝ (Ambient 2)).symm.norm_map _

theorem physical_graph_normal_pairing (f : Ambient 2 →ᵃ[ℝ] ℝ) (x c : Space)
    (hc : planarHeight (n := 2) c = f (dropLast c)) :
    ⟪physicalGraphNormal (physicalAffineSlope f),x-c⟫_ℝ =
      planarHeight (n := 2) x - f (dropLast x) := by
  let s := physicalAffineSlope f
  have hN : ⟪physicalGraphNormal s,x-c⟫_ℝ =
      planarHeight (n := 2) x - planarHeight (n := 2) c -
        ⟪s,dropLast x-dropLast c⟫_ℝ := by
    simp only [physicalGraphNormal,planarHeight,PiLp.inner_apply,Fin.sum_univ_three,Fin.sum_univ_two,
      Real.inner_apply,dropLast]
    change -s 0 * (x 0-c 0) + -s 1 * (x 1-c 1) + (1:ℝ)*(x 2-c 2) =
      x 2-c 2 - (s 0*(x 0-c 0) + s 1*(x 1-c 1))
    ring
  have hs : ⟪s,dropLast x-dropLast c⟫_ℝ = f.linear (dropLast x-dropLast c) :=
    congrArg (fun F : Ambient 2 →L[ℝ] ℝ ↦ F (dropLast x-dropLast c))
      ((toDual ℝ (Ambient 2)).apply_symm_apply _)
  have hA := f.map_vadd (dropLast c) (dropLast x-dropLast c)
  change f (dropLast x-dropLast c+dropLast c) =
    f.linear (dropLast x-dropLast c) + f (dropLast c) at hA
  rw [sub_add_cancel] at hA
  rw [hN,hc,hs]
  linarith

theorem physical_graph_halfspace_iff (f : Ambient 2 →ᵃ[ℝ] ℝ) (x c : Space)
    (hc : planarHeight (n := 2) c = f (dropLast c)) :
    0 < ⟪physicalGraphNormal (physicalAffineSlope f),x-c⟫_ℝ ↔
      f (dropLast x) < planarHeight (n := 2) x := by
  rw [physical_graph_normal_pairing f x c hc,sub_pos]

/-- A minimum or maximum of two affine planes with slope at most one
gives a centered wedge chart along the prescribed common edge. Equal
planes give the half-space chart with the same prescribed axis. -/
theorem exists_centered_wedgeChart_of_local_epigraph
    {D : Set Space} {c v : Space} {R : ℝ} {f g : Ambient 2 →ᵃ[ℝ] ℝ}
    (hf : ‖f.linear.toContinuousLinearMap‖ ≤ 1) (hg : ‖g.linear.toContinuousLinearMap‖ ≤ 1)
    (hv : ‖v‖ = 1)
    (hnv : ⟪physicalGraphNormal (physicalAffineSlope f),v⟫_ℝ = 0)
    (hmv : ⟪physicalGraphNormal (physicalAffineSlope g),v⟫_ℝ = 0)
    (hfc : planarHeight (n := 2) c = f (dropLast c))
    (hgc : planarHeight (n := 2) c = g (dropLast c))
    (united : Bool)
    (hD : ∀ x ∈ ball c R, x ∈ D ↔
      (if united then min (f (dropLast x)) (g (dropLast x))
        else max (f (dropLast x)) (g (dropLast x))) < planarHeight (n := 2) x) :
    ∃ (θ : ℝ) (e : WedgePoint ≃ᵃⁱ[ℝ] Space),
      0 < θ ∧ θ ≤ 3*Real.pi/4 ∧ e 0 = c ∧
      (∀ t : ℝ, e (WithLp.toLp 2 ((0 : ℂ),t)) = c+t•v) ∧
      (∀ x, e x ∈ ball c R →
        (e x ∈ D ↔ 0 < ‖x.fst‖ ∧ |x.fst.arg| < θ)) ∧
      (∀ x, e x ∈ ball c R →
        ‖x.fst‖ * Real.cos θ = x.fst.re → e x ∉ D) := by
  let p := physicalAffineSlope f
  let q := physicalAffineSlope g
  let n := physicalGraphNormal p
  let m := physicalGraphNormal q
  by_cases hfg : f = g
  · subst g
    obtain ⟨e,he,_,hAxis,hTest⟩ := exists_centered_halfspace_chart_along_axis
      (E := Space) (by simp [Space]) n v c (physicalGraphNormal_ne_zero p) hv hnv
    have hD' (x : WedgePoint) (hx : e x ∈ ball c R) :
        e x ∈ D ↔ 0 < x.fst.re := by
      rw [hD _ hx]
      simp only [min_self,max_self,ite_self]
      exact (physical_graph_halfspace_iff f _ _ hfc).symm.trans (hTest x).2.1
    refine ⟨Real.pi/2,e,by positivity,by linarith [Real.pi_pos],he,hAxis,?_,?_⟩
    · intro x hx
      have ha := wedgeAngularCondition_strict_iff (by positivity : 0 ≤ Real.pi/2)
        (by linarith [Real.pi_pos] : Real.pi/2 ≤ Real.pi) x.fst
      rw [Real.cos_pi_div_two,mul_zero] at ha
      exact (hD' x hx).trans ha
    · intro x hx hw h
      rw [Real.cos_pi_div_two,mul_zero] at hw
      exact (ne_of_gt ((hD' x hx).mp h)) hw.symm
  have hpq : p ≠ q := by
    intro h
    apply hfg
    have hlin : f.linear = g.linear := by
      ext z
      have hf' : (toDual ℝ (Ambient 2)) p = f.linear.toContinuousLinearMap :=
        (toDual ℝ _).apply_symm_apply _
      have hg' : (toDual ℝ (Ambient 2)) q = g.linear.toContinuousLinearMap :=
        (toDual ℝ _).apply_symm_apply _
      rw [h] at hf'
      exact congrArg (fun L : Ambient 2 →L[ℝ] ℝ ↦ L z) (hf'.symm.trans hg')
    ext z
    have hf' := f.map_vadd (dropLast c) (z-dropLast c)
    have hg' := g.map_vadd (dropLast c) (z-dropLast c)
    change f (z-dropLast c+dropLast c) = f.linear (z-dropLast c) + f (dropLast c) at hf'
    change g (z-dropLast c+dropLast c) = g.linear (z-dropLast c) + g (dropLast c) at hg'
    rw [sub_add_cancel, hlin, ← hfc] at hf'
    rw [sub_add_cancel, ← hgc] at hg'
    exact hf'.trans hg'.symm
  have hna : 0 < angle n m := physicalGraphNormals_angle_pos hpq
  have hnb : angle n m ≤ Real.pi/2 :=
    physicalGraphNormals_acute ((physicalAffineSlope_norm f).trans_le hf)
      ((physicalAffineSlope_norm g).trans_le hg)
  obtain ⟨e,he,hAxis,hw⟩ := exists_centered_rigid_wedge_chart_along_axis (E := Space)
    (by simp [Space]) n m v c (physicalGraphNormal_ne_zero p) (physicalGraphNormal_ne_zero q)
    hna hnb hv hnv hmv
  cases united with
  | false =>
      refine ⟨Real.pi/2-angle n m/2,e,by linarith [Real.pi_pos],by linarith [Real.pi_pos],he,hAxis,?_,?_⟩
      · intro x hx
        rw [hD _ hx]
        simp only [Bool.false_eq_true,ite_false,max_lt_iff]
        rw [← physical_graph_halfspace_iff f (e x) c hfc, ← physical_graph_halfspace_iff g (e x) c hgc]
        exact (hw x).2.1
      · intro x hx hs hd
        have hs' := (hw x).2.2.2 hs
        rcases max_lt_iff.mp ((hD _ hx).mp hd) with ⟨hf',hg'⟩
        exact hs'.elim
          (fun ht ↦ (not_lt_of_ge ht) ((physical_graph_halfspace_iff f _ _ hfc).mpr hf'))
          (fun ht ↦ (not_lt_of_ge ht) ((physical_graph_halfspace_iff g _ _ hgc).mpr hg'))
  | true =>
      refine ⟨Real.pi/2+angle n m/2,e,by linarith [Real.pi_pos],by linarith [Real.pi_pos],he,hAxis,?_,?_⟩
      · intro x hx
        rw [hD _ hx]
        simp only [ite_true,min_lt_iff]
        rw [← physical_graph_halfspace_iff f (e x) c hfc, ← physical_graph_halfspace_iff g (e x) c hgc]
        exact (hw x).1
      · intro x hx hs hd
        have hs' := (hw x).2.2.1 hs
        rcases min_lt_iff.mp ((hD _ hx).mp hd) with hf' | hg'
        · exact (not_lt_of_ge hs'.1) ((physical_graph_halfspace_iff f _ _ hfc).mpr hf')
        · exact (not_lt_of_ge hs'.2) ((physical_graph_halfspace_iff g _ _ hgc).mpr hg')

#print axioms exists_centered_wedgeChart_of_local_epigraph

end
end ABG4.Rellich
