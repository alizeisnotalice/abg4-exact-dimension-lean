module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Tactic

@[expose] public section

namespace ABG4.PhysicalStage

open InnerProductGeometry Set
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E]

/-- Upward conormal to the graph of an affine height of slope `p`. -/
def graphUpwardNormal (p : E) : WithLp 2 (E × ℝ) := WithLp.toLp 2 (-p, 1)

theorem graph_upward_normal_ne_zero (p : E) : graphUpwardNormal p ≠ 0 := by
  intro h
  have hvertical := congrArg (fun v : WithLp 2 (E × ℝ) => v.snd) h
  norm_num [graphUpwardNormal] at hvertical

variable [InnerProductSpace ℝ E]

theorem graph_upward_normal_inner (p q : E) :
    ⟪graphUpwardNormal p, graphUpwardNormal q⟫_ℝ = ⟪p, q⟫_ℝ + 1 := by
  simp [graphUpwardNormal]

/-- The positive half-space of the upward conormal lies above the affine
plane of slope `p` through `(x₀,z₀)`. -/
theorem graph_upward_halfspace_iff (p x x₀ : E) (z z₀ : ℝ) :
    0 < ⟪graphUpwardNormal p, WithLp.toLp 2 (x, z) - WithLp.toLp 2 (x₀, z₀)⟫_ℝ ↔
      z₀ + ⟪p, x - x₀⟫_ℝ < z := by
  simp [graphUpwardNormal, WithLp.prod_inner_apply]
  constructor <;> intro h <;> linarith

theorem graph_upward_normals_inner_nonneg (p q : E) (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    0 ≤ ⟪graphUpwardNormal p, graphUpwardNormal q⟫_ℝ := by
  have hnorm : ‖p‖ * ‖q‖ ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hp hq (norm_nonneg q) (zero_le_one' ℝ)
  have hinner := (abs_le.mp (abs_real_inner_le_norm p q)).1
  rw [graph_upward_normal_inner]
  linarith

theorem graph_upward_normals_angle_le (p q : E) (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    angle (graphUpwardNormal p) (graphUpwardNormal q) ≤ Real.pi / 2 := by
  by_contra h
  exact (not_lt_of_ge (graph_upward_normals_inner_nonneg p q hp hq))
    (inner_neg_iff_pi_div_two_lt_angle.mpr (lt_of_not_ge h))

theorem graph_upward_normals_angle_pos (p q : E) (hpq : p ≠ q) :
    0 < angle (graphUpwardNormal p) (graphUpwardNormal q) := by
  refine lt_of_le_of_ne (angle_nonneg _ _) ?_
  intro h
  obtain ⟨_, r, _, hr⟩ := angle_eq_zero_iff.mp h.symm
  have hvertical := congrArg (fun v : WithLp 2 (E × ℝ) => v.snd) hr
  have hrone : r = 1 := by simpa [graphUpwardNormal, WithLp.smul_snd] using hvertical.symm
  rw [hrone, one_smul] at hr
  have hhorizontal := congrArg (fun v : WithLp 2 (E × ℝ) => v.fst) hr
  exact hpq (by simpa [graphUpwardNormal] using hhorizontal.symm)

private theorem cos_pos_iff_on_three_half_pi {φ : ℝ}
    (hlo : -(3 * Real.pi / 2) ≤ φ) (hhi : φ ≤ 3 * Real.pi / 2) :
    0 < Real.cos φ ↔ φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  refine ⟨fun h => ⟨?_, ?_⟩, Real.cos_pos_of_mem_Ioo⟩
  · by_contra hlow
    have hneg := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -φ)
      (by linarith : Real.pi / 2 ≤ -φ) (by linarith)
    rw [Real.cos_neg] at hneg
    exact (not_le_of_gt h) hneg
  · by_contra hhigh
    have hneg := Real.cos_nonpos_of_pi_div_two_le_of_le (x := φ)
      (by linarith : Real.pi / 2 ≤ φ) (by linarith)
    exact (not_le_of_gt h) hneg

/-- Exact angular membership in the union of two open half-planes whose
normal directions have separation `θ ≤ π/2`. -/
theorem transverse_halfplanes_angle_iff {θ φ : ℝ} (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ ≤ Real.pi / 2) (hφ : φ ∈ Icc (-(Real.pi / 2)) (3 * Real.pi / 2)) :
    (0 < Real.cos φ ∨ 0 < Real.cos (φ - θ)) ↔ φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2 + θ) := by
  have hπ := Real.pi_pos
  obtain ⟨hφ₀, hφ₁⟩ := hφ
  rw [cos_pos_iff_on_three_half_pi (by linarith) hφ₁,
    cos_pos_iff_on_three_half_pi (by linarith) (by linarith)]
  constructor
  · rintro (⟨hl, hr⟩ | ⟨hl, hr⟩) <;> exact ⟨by linarith, by linarith⟩
  · intro h
    by_cases hlt : φ < Real.pi / 2
    · exact Or.inl ⟨h.1, hlt⟩
    · exact Or.inr ⟨by linarith, by linarith [h.2]⟩

/-- The open angular interval of the reentrant wedge has length `π + θ`. -/
theorem transverse_halfplanes_opening_le {θ : ℝ} (hθ : θ ≤ Real.pi / 2) :
    (Real.pi / 2 + θ) - (-(Real.pi / 2)) = Real.pi + θ ∧
      Real.pi + θ ≤ 3 * Real.pi / 2 := by
  constructor <;> linarith

/-- An orthonormal frame in the span of two nonparallel acute normals. -/
theorem exists_transverse_normal_frame (n m : E) (hn : n ≠ 0) (hm : m ≠ 0)
    (hθ₀ : 0 < angle n m) (hθ₁ : angle n m ≤ Real.pi / 2) :
    ∃ u v : E, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫_ℝ = 0 ∧ n = ‖n‖ • u ∧
      m = ‖m‖ • (Real.cos (angle n m) • u + Real.sin (angle n m) • v) := by
  let u := ‖n‖⁻¹ • n
  let w := ‖m‖⁻¹ • m
  let c := Real.cos (angle n m)
  let s := Real.sin (angle n m)
  let v := s⁻¹ • (w - c • u)
  have hnpos := norm_pos_iff.mpr hn
  have hmpos := norm_pos_iff.mpr hm
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, hnpos.ne']
  have hw : ‖w‖ = 1 := by
    simp [w, norm_smul, hmpos.ne']
  have huw : ⟪u, w⟫_ℝ = c := by
    simp only [u, w, c, real_inner_smul_left, inner_smul_right, cos_angle]
    field_simp
  have huortho : ⟪u, w - c • u⟫_ℝ = 0 := by
    simp [inner_sub_right, inner_smul_right, huw, hu]
  have hcw : ⟪w, c • u⟫_ℝ = c * c := by
    rw [inner_smul_right, real_inner_comm, huw]
  have hcnorm : ‖c • u‖ ^ 2 = c ^ 2 := by
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
  have hvnormSq : ‖w - c • u‖ ^ 2 = s ^ 2 := by
    rw [norm_sub_sq_real, hw, hcw, hcnorm]
    linarith only [show s ^ 2 + c ^ 2 = 1 from Real.sin_sq_add_cos_sq (angle n m)]
  have hvnorm : ‖w - c • u‖ = s := (sq_eq_sq₀ (norm_nonneg _) hs.le).mp hvnormSq
  have hv : ‖v‖ = 1 := by
    simp [v, norm_smul, Real.norm_eq_abs, abs_of_pos hs, hs.ne', hvnorm]
  have huv : ⟪u, v⟫_ℝ = 0 := by simp [v, inner_smul_right, huortho]
  refine ⟨u, v, hu, hv, huv, (smul_inv_smul₀ hnpos.ne' _).symm, ?_⟩
  calc
    m = ‖m‖ • w := (smul_inv_smul₀ hmpos.ne' _).symm
    _ = ‖m‖ • (c • u + s • v) := by
      congr 1
      dsimp [v]
      rw [smul_inv_smul₀ hs.ne', add_sub_cancel]

/-- In the transverse normal frame, the physical union of half-spaces has
exactly the angular membership of the open wedge. The vector `z` lies along
the common edge, and the edge origin is any point of intersection. -/
theorem transverse_halfspaces_angle_iff (n m u v z origin : E)
    (hn : n ≠ 0) (hm : m ≠ 0) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫_ℝ = 0) (hnrep : n = ‖n‖ • u)
    (hmrep : m = ‖m‖ • (Real.cos (angle n m) • u + Real.sin (angle n m) • v))
    (hzn : ⟪n, z⟫_ℝ = 0) (hzm : ⟪m, z⟫_ℝ = 0)
    (hθ : angle n m ≤ Real.pi / 2) {r φ : ℝ} (hr : 0 < r)
    (hφ : φ ∈ Icc (-(Real.pi / 2)) (3 * Real.pi / 2)) :
    let x := origin + (z + r • (Real.cos φ • u + Real.sin φ • v))
    (0 < ⟪n, x - origin⟫_ℝ ∨ 0 < ⟪m, x - origin⟫_ℝ) ↔
      φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2 + angle n m) := by
  let y := r • (Real.cos φ • u + Real.sin φ • v)
  have huy : ⟪u, y⟫_ℝ = r * Real.cos φ := by
    simp [y, inner_smul_right, inner_add_right, hu, huv]
  have hvy : ⟪v, y⟫_ℝ = r * Real.sin φ := by
    have hvu : ⟪v, u⟫_ℝ = 0 := by rwa [real_inner_comm]
    simp [y, inner_smul_right, inner_add_right, hv, hvu]
  have hny : ⟪n, y⟫_ℝ = ‖n‖ * (r * Real.cos φ) := by
    calc
      ⟪n, y⟫_ℝ = ⟪‖n‖ • u, y⟫_ℝ := congrArg (fun a => ⟪a, y⟫_ℝ) hnrep
      _ = _ := by rw [real_inner_smul_left, huy]
  have hmy : ⟪m, y⟫_ℝ = ‖m‖ * (r * Real.cos (φ - angle n m)) := by
    calc
      ⟪m, y⟫_ℝ = ⟪‖m‖ • (Real.cos (angle n m) • u + Real.sin (angle n m) • v), y⟫_ℝ :=
        congrArg (fun a => ⟪a, y⟫_ℝ) hmrep
      _ = _ := by
        simp only [real_inner_smul_left, inner_add_left, huy, hvy, Real.cos_sub]
        ring
  change (0 < ⟪n, origin + (z + y) - origin⟫_ℝ ∨ 0 < ⟪m, origin + (z + y) - origin⟫_ℝ) ↔ _
  simp only [add_sub_cancel_left, inner_add_right, hzn, hzm, zero_add, hny, hmy,
    mul_pos_iff_of_pos_left (norm_pos_iff.mpr hn), mul_pos_iff_of_pos_left (norm_pos_iff.mpr hm),
    mul_pos_iff_of_pos_left hr]
  exact transverse_halfplanes_angle_iff (angle_nonneg n m) hθ hφ

private theorem exists_transverse_polar_coordinates (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ r > 0, ∃ φ ∈ Icc (-(Real.pi / 2)) (3 * Real.pi / 2),
      r * Real.cos φ = a ∧ r * Real.sin φ = b := by
  let w : ℂ := ⟨b, -a⟩
  have hw : w ≠ 0 := by
    intro he
    have ha := congrArg Complex.im he
    have hb := congrArg Complex.re he
    simp [w] at ha hb
    exact hab.elim (fun h => h ha) (fun h => h hb)
  refine ⟨‖w‖, norm_pos_iff.mpr hw, Complex.arg w + Real.pi / 2, ⟨?_, ?_⟩, ?_, ?_⟩
  · linarith [Complex.neg_pi_lt_arg w]
  · linarith [Complex.arg_le_pi w]
  · rw [Real.cos_add_pi_div_two, mul_neg, Complex.norm_mul_sin_arg]
    exact neg_neg a
  · rw [Real.sin_add_pi_div_two, Complex.norm_mul_cos_arg]

/-- The union of two open half-spaces is exactly an open transverse wedge
translated along the joint kernel of their normals. -/
theorem transverse_halfspaces_eq_wedge (n m u v origin : E)
    (hn : n ≠ 0) (hm : m ≠ 0) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫_ℝ = 0) (hnrep : n = ‖n‖ • u)
    (hmrep : m = ‖m‖ • (Real.cos (angle n m) • u + Real.sin (angle n m) • v))
    (hθ : angle n m ≤ Real.pi / 2) :
    {x | 0 < ⟪n, x - origin⟫_ℝ ∨ 0 < ⟪m, x - origin⟫_ℝ} =
      {x | ∃ z : E, ⟪n, z⟫_ℝ = 0 ∧ ⟪m, z⟫_ℝ = 0 ∧
        ∃ r : ℝ, 0 < r ∧ ∃ φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2 + angle n m),
          x = origin + (z + r • (Real.cos φ • u + Real.sin φ • v))} := by
  have horth (d : E) (hdu : ⟪u, d⟫_ℝ = 0) (hdv : ⟪v, d⟫_ℝ = 0) :
      ⟪n, d⟫_ℝ = 0 ∧ ⟪m, d⟫_ℝ = 0 := by
    constructor
    · rw [hnrep, real_inner_smul_left, hdu, mul_zero]
    · rw [hmrep, real_inner_smul_left, inner_add_left]
      simp [real_inner_smul_left, hdu, hdv]
  ext x
  simp only [mem_ofPred_eq]
  constructor
  · intro hx
    let d := x - origin
    let a := ⟪u, d⟫_ℝ
    let b := ⟪v, d⟫_ℝ
    let z := d - (a • u + b • v)
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra! h
      obtain ⟨hnx, hmx⟩ := horth d h.1 h.2
      exact hx.elim (fun hh => (ne_of_gt hh) hnx) (fun hh => (ne_of_gt hh) hmx)
    have hzu : ⟪u, z⟫_ℝ = 0 := by
      simp [z, inner_sub_right, inner_add_right, inner_smul_right, hu, huv, a]
    have hzv : ⟪v, z⟫_ℝ = 0 := by
      have hvu : ⟪v, u⟫_ℝ = 0 := by rwa [real_inner_comm]
      simp [z, inner_sub_right, inner_add_right, inner_smul_right, hv, hvu, b]
    obtain ⟨hzn, hzm⟩ := horth z hzu hzv
    obtain ⟨r, hr, φ, hφ, hcos, hsin⟩ := exists_transverse_polar_coordinates a b hab
    have hrep : x = origin + (z + r • (Real.cos φ • u + Real.sin φ • v)) := by
      simp only [smul_add, smul_smul, hcos, hsin, z, d]
      abel
    rw [hrep] at hx
    exact ⟨z, hzn, hzm, r, hr, φ,
      (transverse_halfspaces_angle_iff n m u v z origin
        hn hm hu hv huv hnrep hmrep hzn hzm hθ hr hφ).mp hx, hrep⟩
  · rintro ⟨z, hzn, hzm, r, hr, φ, hφ, rfl⟩
    have hbranch : φ ∈ Icc (-(Real.pi / 2)) (3 * Real.pi / 2) :=
      ⟨hφ.1.le, by linarith [hφ.2, Real.pi_pos]⟩
    exact (transverse_halfspaces_angle_iff n m u v z origin
      hn hm hu hv huv hnrep hmrep hzn hzm hθ hr hbranch).mpr hφ

/-- Distinct graph slopes of norm at most one give a reentrant wedge of
opening at most `3π/2`, when the open fluid is the union of the two half-spaces. -/
theorem graph_open_halfspaces_eq_transverse_wedge (p q : E) (origin : WithLp 2 (E × ℝ))
    (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (hpq : p ≠ q) :
    let n := graphUpwardNormal p
    let m := graphUpwardNormal q
    let θ := angle n m
    ∃ u v : WithLp 2 (E × ℝ), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫_ℝ = 0 ∧
      Real.pi + θ ≤ 3 * Real.pi / 2 ∧
      {x | 0 < ⟪n, x - origin⟫_ℝ ∨ 0 < ⟪m, x - origin⟫_ℝ} =
        {x | ∃ z : WithLp 2 (E × ℝ), ⟪n, z⟫_ℝ = 0 ∧ ⟪m, z⟫_ℝ = 0 ∧
          ∃ r : ℝ, 0 < r ∧ ∃ φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2 + θ),
            x = origin + (z + r • (Real.cos φ • u + Real.sin φ • v))} := by
  let n := graphUpwardNormal p
  let m := graphUpwardNormal q
  have hn : n ≠ 0 := graph_upward_normal_ne_zero p
  have hm : m ≠ 0 := graph_upward_normal_ne_zero q
  have hθ : angle n m ≤ Real.pi / 2 := graph_upward_normals_angle_le p q hp hq
  obtain ⟨u, v, hu, hv, huv, hnrep, hmrep⟩ :=
    exists_transverse_normal_frame n m hn hm (graph_upward_normals_angle_pos p q hpq) hθ
  exact ⟨u, v, hu, hv, huv, (transverse_halfplanes_opening_le hθ).2,
    transverse_halfspaces_eq_wedge n m u v origin hn hm hu hv huv hnrep hmrep hθ⟩

end ABG4.PhysicalStage
