module

public import ABG4.RellichWedgeBarrier

@[expose] public section

namespace ABG4.Rellich

open InnerProductSpace

/-- Every point in the centered unit wedge cylinder has norm at most two. -/
theorem norm_le_two_of_mem_centered_wedgeCylinder {θ : ℝ} {x : WedgePoint}
    (hx : x ∈ wedgeCylinderClosed θ 0) : ‖x‖ ≤ 2 := by
  have hz : ‖x.fst‖ ^ 2 ≤ (1 : ℝ) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hx.1
  have hs : ‖x.snd‖ ≤ 1 := by
    simpa only [sub_zero, Real.norm_eq_abs] using hx.2.1
  have hs2 : ‖x.snd‖ ^ 2 ≤ (1 : ℝ) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hs
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  linarith

private theorem rpow_square {x : ℝ} (hx : 0 ≤ x) (α : ℝ) :
    (x ^ α) ^ 2 = x ^ (2 * α) := by
  calc
    (x ^ α) ^ 2 = (x ^ α) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
    _ = x ^ (α * 2) := (Real.rpow_mul hx _ _).symm
    _ = _ := by rw [mul_comm]

private theorem scaled_edge_rate_sq {A β k d ρ : ℝ}
    (hk : 0 < k) (hd : 0 < d) (hρ : 0 ≤ ρ) :
    (A * d ^ β * (ρ / (k * d)) ^ (3 / 5 : ℝ)) ^ 2 =
      (A / k ^ (3 / 5 : ℝ)) ^ 2 * ρ ^ (6 / 5 : ℝ) *
        d ^ (2 * β - 6 / 5 : ℝ) := by
  rw [Real.div_rpow hρ (mul_nonneg hk.le hd.le), Real.mul_rpow hk.le hd.le]
  have h₁ : A * d ^ β * (ρ ^ (3 / 5 : ℝ) / (k ^ (3 / 5 : ℝ) * d ^ (3 / 5 : ℝ))) =
      (A / k ^ (3 / 5 : ℝ)) * ρ ^ (3 / 5 : ℝ) * (d ^ β / d ^ (3 / 5 : ℝ)) := by
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [h₁, ← Real.rpow_sub hd, mul_pow, mul_pow, rpow_square hρ, rpow_square hd.le]
  rw [show (2 * (3 / 5 : ℝ)) = 6 / 5 by norm_num,
    show 2 * (β - 3 / 5) = 2 * β - 6 / 5 by ring]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- A vertex bound of exponent `β` improves near an edge to the squared mixed rate
`ρ^(6/5) d^(2β-6/5)`, where `d` is the center's distance from the vertex and `ρ`
is the evaluation point's distance from the physical axis. -/
theorem wedgeChart_edge_value_sq (e : WedgePoint ≃ᵃⁱ[ℝ] F) {u : F → ℝ} {a : F}
    {r k d θ β C : ℝ} {K D W : Set F}
    (hd : 0 < d) (hd_eq : d = dist (e 0) a) (hk : 0 < k) (hr_eq : r = k * d)
    (hθ₀ : 0 ≤ θ) (hθ : θ ≤ 3 * Real.pi / 4) (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (hK : Set.MapsTo (fun y : WedgePoint ↦ e (r • y)) (wedgeCylinderClosed θ 0) K)
    (hD : Set.MapsTo (fun y : WedgePoint ↦ e (r • y)) (wedgeCylinderOpen θ 0) D)
    (hW : Set.MapsTo (fun y : WedgePoint ↦ e (r • y))
      (wedgeCylinderClosed θ 0 ∩ {y | ‖y.fst‖ * Real.cos θ = y.fst.re}) W)
    (hc : ContinuousOn u K) (hu : HarmonicOnNhd u D)
    (hwall : ∀ y ∈ W, u y ≤ 0)
    (hcone : ∀ y ∈ wedgeCylinderClosed θ 0, |u (e (r • y))| ≤ C * dist (e (r • y)) a ^ β)
    {x : WedgePoint} (hx : x ∈ wedgeCylinderClosed θ 0) (hs : x.snd = 0)
    (hx₀ : 0 ≤ u (e (r • x))) :
    u (e (r • x)) ^ 2 ≤
      (C * (1 + 2 * k) ^ β * (2 / wedgeAngularMin) / k ^ (3 / 5 : ℝ)) ^ 2 *
        Metric.infDist (e (r • x)) (wedgeChartAxis e) ^ (6 / 5 : ℝ) *
          d ^ (2 * β - 6 / 5 : ℝ) := by
  let M : ℝ := C * (1 + 2 * k) ^ β * d ^ β
  let ρ := Metric.infDist (e (r • x)) (wedgeChartAxis e)
  let I := (fun y : WedgePoint ↦ e (r • y)) '' wedgeCylinderClosed θ 0
  have hr : 0 < r := hr_eq.symm ▸ mul_pos hk hd
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hIK : I ⊆ K := by
    rintro _ ⟨y, hy, rfl⟩
    exact hK hy
  have hI : Set.MapsTo (fun y : WedgePoint ↦ e (r • y)) (wedgeCylinderClosed θ 0) I :=
    fun y hy ↦ ⟨y, hy, rfl⟩
  have hbound : ∀ y ∈ I, u y ≤ M := by
    rintro _ ⟨y, hy, rfl⟩
    have hdist : dist (e (r • y)) a ≤ (1 + 2 * k) * d := by
      calc
        _ ≤ dist (e (r • y)) (e 0) + dist (e 0) a := dist_triangle _ _ _
        _ = r * ‖y‖ + d := by
          rw [e.dist_map, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le, ← hd_eq]
        _ ≤ r * 2 + d := add_le_add
          (mul_le_mul_of_nonneg_left (norm_le_two_of_mem_centered_wedgeCylinder hy) hr.le) le_rfl
        _ = _ := by rw [hr_eq]; ring
    calc
      u (e (r • y)) ≤ |u (e (r • y))| := le_abs_self _
      _ ≤ C * dist (e (r • y)) a ^ β := hcone y hy
      _ ≤ C * ((1 + 2 * k) * d) ^ β :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdist hβ) hC
      _ = M := by rw [Real.mul_rpow (by positivity) hd.le]; exact (mul_assoc _ _ _).symm
  have hv : u (e (r • x)) ≤ M * (2 / wedgeAngularMin) * (ρ / r) ^ (3 / 5 : ℝ) :=
    wedgeChart_decay_on_midplane e hr hθ₀ hθ hM hI hD hW (hc.mono hIK) hu hbound hwall hx hs
  have hρ : 0 ≤ ρ := Metric.infDist_nonneg
  change u (e (r • x)) ^ 2 ≤
    (C * (1 + 2 * k) ^ β * (2 / wedgeAngularMin) / k ^ (3 / 5 : ℝ)) ^ 2 *
      ρ ^ (6 / 5 : ℝ) * d ^ (2 * β - 6 / 5 : ℝ)
  calc
    _ ≤ (M * (2 / wedgeAngularMin) * (ρ / r) ^ (3 / 5 : ℝ)) ^ 2 :=
      (sq_le_sq₀ hx₀ (hx₀.trans hv)).mpr hv
    _ = (C * (1 + 2 * k) ^ β * (2 / wedgeAngularMin) * d ^ β *
          (ρ / (k * d)) ^ (3 / 5 : ℝ)) ^ 2 := by rw [hr_eq]; dsimp only [M]; ring
    _ = _ := scaled_edge_rate_sq hk hd hρ

end ABG4.Rellich
