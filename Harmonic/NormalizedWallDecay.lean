module

public import Harmonic.RetainedWallGeometry
public import Harmonic.WallPowerComparison

/-!
# Normalized wall-strip decay for double-pyramid roots

Adapted from ABG5's `RootWallCover.lean` (SHA-256 `d17778b22dc783f97ccc8c8fb06a8f211b5b1eb424219bac833872740fd8a529`).
-/

@[expose] public section

namespace Harmonic

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal Topology

variable {n : ℕ}

section WallMass

/-- The wall strip of a normalized root law is power-small. The constants
`C,γ` from the affine edge estimate are uniform in the center and side of
the cube. The enclosing-ball / root-mass ratio is explicit. -/
theorem normalized_doublePyramid_wall_strip_decay {D : Set (Ambient (n+1))}
    {μ : Measure (Ambient (n+1))} (hn : 0 < n)
    (hfin : ∀ x r, μ (ball x r) ≠ ∞) (hsupp : μ (frontier D)ᶜ = 0)
    {a B : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1/4) (hB : 0 < B)
    (hcork : ∀ z ∈ frontier D, ∀ r > 0, ∃ x y,
      ball x (a*r) ⊆ D ∩ ball z (r/4) ∧ ball y (a*r) ⊆ Dᶜ ∩ ball z (r/4))
    (hdoub : ∀ p ∈ frontier D, ∀ r > 0, μ (ball p (2*r)) ≤ ENNReal.ofReal B * μ (ball p r)) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ (o : Ambient (n+1)) {ell b b' : ℝ},
      0 < ell → 0 ≤ b' → doublePyramidRoot D o ell b ⊆ closedThinPyramid o ell b' →
      0 < μ (doublePyramidRoot D o ell b) → ∀ {δ : ℝ}, 0 < δ →
      (1+b') * δ < (n+2 : ℝ)*((1+b')*ell) →
      let R := (n+2 : ℝ)*((1+b')*ell)
      (normalizeOn μ (doublePyramidRoot D o ell b)).real (doublePyramidBadWall D o ell b δ) ≤
        (2*(n : ℝ)) * C * (((1+b') / R) ^ γ) *
          (μ.real (ball o (2*R)) / μ.real (doublePyramidRoot D o ell b)) * δ ^ γ := by
  obtain ⟨C, γ, hC, hγ, htube⟩ := affine_edge_tube_decay hfin hsupp ha ha₁ hB hcork hdoub
  refine ⟨C, γ, hC, hγ, ?_⟩
  intro o ell b b' hell hb' hthin hpos δ hδ hδR R
  let F := doublePyramidRoot D o ell b
  let Bad := doublePyramidBadWall D o ell b δ
  let d := (1+b')*δ
  let u := d/R
  have hR : 0 < R := by dsimp [R]; positivity
  have hU : 0 < u := div_pos (mul_pos (by positivity) hδ) hR
  have hU1 : u < 1 := (div_lt_one hR).mpr hδR
  have huR : u*R = d := div_mul_cancel₀ d hR.ne'
  have hF : F ⊆ ball o R := hthin.trans (closedThinPyramid_subset_ball hn hell hb')
  have hFfin : μ F ≠ ∞ := measure_ne_top_of_subset hF (hfin o R)
  have hRootPos : 0 < μ.real F := ENNReal.toReal_pos hpos.ne' hFfin
  let U (j : Fin n × Bool) := entryTube (pyramidWallEdge o ell j.1 j.2) d ∩ ball o R
  have hsub : Bad ∩ F ⊆ ⋃ j, U j := by
    intro x hx
    have hxWall : x ∈ pyramidWallStrip o ell δ := hx.1.resolve_left (not_not.mpr hx.2)
    obtain ⟨i, hi⟩ := hxWall
    obtain ⟨s, hs⟩ := thin_pyramid_wall_tube hb' (hthin hx.2) i hi
    exact mem_iUnion.mpr ⟨(i,s), hs, hF hx.2⟩
  have hBall : (⋃ j, U j) ⊆ ball o R := iUnion_subset fun _ => inter_subset_right
  have hPiece (j : Fin n × Bool) : μ.real (U j) ≤ C * u^γ * μ.real (ball o (2*R)) := by
    simpa only [U, pyramidWallEdge, huR] using htube _ (pyramidWallDirection_codim j.1)
      (pyramidWallOrigin o ell j.1 j.2) o R hR u hU hU1
  have hcount : μ.real (Bad ∩ F) ≤ (2*(n : ℝ)) * (C * u^γ * μ.real (ball o (2*R))) := by
    calc
      _ ≤ μ.real (⋃ j, U j) := measureReal_mono hsub (measure_ne_top_of_subset hBall (hfin o R))
      _ ≤ ∑ j : Fin n × Bool, μ.real (U j) := measureReal_iUnion_fintype_le U
      _ ≤ ∑ _j : Fin n × Bool, C * u^γ * μ.real (ball o (2*R)) := Finset.sum_le_sum fun j _ => hPiece j
      _ = _ := by simp [Fintype.card_prod, Nat.cast_mul, nsmul_eq_mul, mul_comm (n : ℝ) 2]
  rw [normalizeOn_real μ F (measurableSet_doublePyramidBadWall D o ell b δ)]
  refine (div_le_div_of_nonneg_right hcount hRootPos.le).trans_eq ?_
  have hufact : u = ((1+b') / R) * δ := by dsimp [u, d]; ring
  rw [hufact, Real.mul_rpow (by positivity) hδ.le]
  ring

end WallMass
end
end Harmonic
