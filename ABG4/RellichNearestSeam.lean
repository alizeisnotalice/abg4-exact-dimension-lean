module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Nearest points on seams

The displacement from a nearest point is perpendicular to every affine line
whose segment around that point is contained in the seam.
-/

@[expose] public section

namespace ABG4.Rellich

open Filter InnerProductSpace Metric Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Distance to a nonempty closed seam in a Euclidean space is attained. -/
theorem exists_nearest_seam_point [FiniteDimensional ℝ E] {S : Set E}
    (hS : IsClosed S) (hne : S.Nonempty) (x : E) :
    ∃ c ∈ S, dist x c = infDist x S ∧ ∀ y ∈ S, dist x c ≤ dist x y := by
  obtain ⟨c, hc, hdist⟩ := hS.exists_infDist_eq_dist hne x
  exact ⟨c, hc, hdist.symm, fun y hy ↦ hdist.symm.le.trans (infDist_le_dist_of_mem hy)⟩

/-- A nearest point on a seam has normal displacement whenever the seam
contains the line in the specified direction near the point. -/
theorem inner_sub_eq_zero_of_nearest_seam {S : Set E} {x c v : E}
    (hnearest : ∀ y ∈ S, dist x c ≤ dist x y)
    (hline : ∀ᶠ t : ℝ in 𝓝 0, c + t • v ∈ S) : ⟪x - c, v⟫_ℝ = 0 := by
  let D := ‖x - c‖ ^ 2
  let B := ⟪x - c, v⟫_ℝ
  let N := ‖v‖ ^ 2
  let f (t : ℝ) := D - 2 * t * B + t ^ 2 * N
  have heq (t : ℝ) : dist x (c + t • v) ^ 2 = f t := by
    rw [dist_eq_norm, sub_add_eq_sub_sub, norm_sub_sq_real, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp [f, D, B, N]
    ring
  have hmin : IsLocalMin f 0 := by
    change ∀ᶠ t in 𝓝 0, f 0 ≤ f t
    filter_upwards [hline] with t ht
    rw [← heq 0, ← heq t, zero_smul, add_zero]
    exact pow_le_pow_left₀ dist_nonneg (hnearest _ ht) _
  have hder : HasDerivAt f (-2 * B) 0 := by
    have h₁ := (HasDerivAt.const_mul (2 : ℝ) (hasDerivAt_id' (0 : ℝ))).mul_const B
    have h₂ := (hasDerivAt_pow 2 (0 : ℝ)).mul_const N
    simpa [f, neg_mul] using (h₁.const_sub D).fun_add h₂
  have hzero := hmin.hasDerivAt_eq_zero hder
  change B = 0
  linarith

/-- A symmetric line segment in a seam already supplies the local condition
for orthogonality at a nearest point. -/
theorem inner_sub_eq_zero_of_nearest_seam_segment {S : Set E} {x c v : E} {r : ℝ}
    (hnearest : ∀ y ∈ S, dist x c ≤ dist x y) (hr : 0 < r)
    (hline : ∀ t : ℝ, |t| < r → c + t • v ∈ S) : ⟪x - c, v⟫_ℝ = 0 := by
  apply inner_sub_eq_zero_of_nearest_seam hnearest
  have hb : ∀ᶠ t : ℝ in 𝓝 0, t ∈ ball 0 r := ball_mem_nhds 0 hr
  exact hb.mono fun t ht ↦ hline t (by simpa only [mem_ball, Real.dist_eq, sub_zero] using ht)

end ABG4.Rellich
