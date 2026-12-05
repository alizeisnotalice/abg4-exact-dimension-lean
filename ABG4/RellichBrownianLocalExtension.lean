module

public import ABG4.BrownianAffineReflection

@[expose] public section

namespace ABG4.Periodic

open ABG4.ReflectedKernel Filter Function Harmonic InnerProductSpace Metric Set
open scoped ContDiff InnerProductSpace Topology

private theorem cartesianPoint_cartCoordinates (x : Ambient 3) :
    rellichCartesianPoint (cartCoordinates x) = x := by
  ext i
  fin_cases i <;> rfl

private theorem cartesianPoint_contDiff : ContDiff ℝ ∞ rellichCartesianPoint := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  have h : ContDiff ℝ ∞
      (fun w : Phase × ℝ => (![w.1.1, w.1.2, w.2] : Fin 3 → ℝ)) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_fst.comp contDiff_fst
    · exact contDiff_snd.comp contDiff_fst
    · exact contDiff_snd
  exact e.contDiff.comp h

private theorem affineGraph_unitNormal (a p₁ p₂ : ℝ) (q : Phase) :
    let A := fun p : Phase => a + p₁ * p.1 + p₂ * p.2
    ∃ (n : Ambient 3) (k : ℝ), ‖n‖ = 1 ∧ 0 < k ∧
      ∀ w : Phase × ℝ,
        plateHeight n (rellichCartesianPoint w - rellichCartesianPoint (q, A q)) =
          k * (w.2 - A w.1) := by
  let A := fun p : Phase => a + p₁ * p.1 + p₂ * p.2
  let b : Ambient 3 := WithLp.toLp 2 ![-p₁, -p₂, 1]
  have hb : 0 < ‖b‖ := by
    apply norm_pos_iff.mpr
    intro he
    have h2 := congrArg (fun x : Ambient 3 => x (2 : Fin 3)) he
    change (1 : ℝ) = 0 at h2
    norm_num at h2
  let k := ‖b‖⁻¹
  have hk : 0 < k := inv_pos.mpr hb
  refine ⟨k • b, k, ?_, hk, fun w => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk]
    exact inv_mul_cancel₀ hb.ne'
  · rw [plateHeight_apply, real_inner_smul_right]
    congr 1
    simp only [PiLp.inner_apply, Fin.sum_univ_three, Real.inner_apply]
    change ((w.1.1 - q.1) * -p₁ + (w.1.2 - q.2) * -p₂ + (w.2 - A q) * 1) = w.2 - A w.1
    dsimp [A]
    ring

/-- The actual Brownian correction has a local ambient `C²` extension at a
point of the closed cap where the domain has the stated epigraph germ. At a
lower boundary point the height must also have an affine germ. -/
theorem exists_contDiffAt_brownianCorrection_eqOn_cap {D : Set (Ambient 3)}
    {B L M : ℝ} {H : Phase → ℝ} {G : Phase × ℝ → ℝ} {w : Phase × ℝ}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ x ∈ D, -B ≤ planarHeight (n := 2) x)
    (hG : ContDiffAt ℝ 2 G w) (hw : w ∈ rellichGraphCap H L M)
    (hGraph : ∀ᶠ x in 𝓝 w, rellichCartesianPoint x ∈ D ↔ H x.1 < x.2)
    (hFace : w.2 = H w.1 → ∃ a p₁ p₂ : ℝ,
      H =ᶠ[𝓝 w.1] fun p => a + p₁ * p.1 + p₂ * p.2) :
    ∃ V : Phase × ℝ → ℝ, ContDiffAt ℝ 2 V w ∧
      V =ᶠ[𝓝[rellichGraphCap H L M] w]
        fun x => G x - planarFluxPotential (n := 2) D (rellichCartesianPoint x) := by
  have hC : ContDiff ℝ 2 rellichCartesianPoint := cartesianPoint_contDiff.of_le (by simp)
  rcases lt_or_eq_of_le hw.2.1 with hInt | hEq
  · have hwD := hGraph.self_of_nhds.mpr hInt
    have hU : ContDiffAt ℝ 2 (planarFluxPotential (n := 2) D) (rellichCartesianPoint w) :=
      (((contDiffOn_planarFluxPotential hD hUpper hLower).of_le (by simp))
        (rellichCartesianPoint w) hwD).contDiffAt (hD.mem_nhds hwD)
    exact ⟨fun x => G x - planarFluxPotential (n := 2) D (rellichCartesianPoint x),
      hG.sub (hU.comp w hC.contDiffAt), EventuallyEq.rfl⟩
  · obtain ⟨a, p₁, p₂, hAff⟩ := hFace hEq.symm
    let A := fun p : Phase => a + p₁ * p.1 + p₂ * p.2
    let c := rellichCartesianPoint w
    have hAt : w.2 = A w.1 := hEq.symm.trans hAff.self_of_nhds
    have hc : c = rellichCartesianPoint (w.1, A w.1) :=
      congrArg rellichCartesianPoint (Prod.ext rfl hAt)
    have hAffNear : ∀ᶠ y in 𝓝 w, H y.1 = A y.1 :=
      (continuous_fst.tendsto w).eventually hAff
    have hGerm : ∀ᶠ y in 𝓝 w, rellichCartesianPoint y ∈ D ↔ A y.1 < y.2 := by
      filter_upwards [hGraph, hAffNear] with y hy he
      rw [← he, hy]
    have hCart : Tendsto cartCoordinates (𝓝 c) (𝓝 w) := by
      simpa only [c, cartCoordinates_rellichCartesianPoint] using
        cartCoordinates.continuous.tendsto c
    have hPhysGerm : ∀ᶠ x in 𝓝 c, x ∈ D ↔ A (cartCoordinates x).1 < (cartCoordinates x).2 := by
      filter_upwards [hCart.eventually hGerm] with x hx
      simpa only [cartesianPoint_cartCoordinates] using hx
    obtain ⟨R, hR, hBall⟩ := Metric.mem_nhds_iff.mp hPhysGerm
    obtain ⟨n, k, hn, hk, hNorm⟩ := affineGraph_unitNormal a p₁ p₂ w.1
    have hNormal (y : Phase × ℝ) :
        plateHeight n (rellichCartesianPoint y - c) = k * (y.2 - A y.1) := by
      rw [hc]
      exact hNorm y
    have hHalf (x : Ambient 3) (hx : x ∈ ball c R) :
        x ∈ D ↔ 0 < plateHeight n (x - c) := by
      have hnormal := hNormal (cartCoordinates x)
      rw [cartesianPoint_cartCoordinates] at hnormal
      have hdomain : x ∈ D ↔ A (cartCoordinates x).1 < (cartCoordinates x).2 := hBall hx
      rw [hdomain, hnormal, mul_pos_iff_of_pos_left hk, sub_pos]
    obtain ⟨W, hW, hWV⟩ :=
      exists_smooth_planarFluxPotential_of_halfBall hD hUpper hLower hR hn hHalf
    have hNear : ∀ᶠ y in 𝓝 w, rellichCartesianPoint y ∈ ball c (R / 4) :=
      (hC.continuous.tendsto w).eventually
        (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
    refine ⟨fun x => G x - W (rellichCartesianPoint x),
      hG.sub (((hW.of_le (by simp)).comp hC).contDiffAt), ?_⟩
    filter_upwards [eventually_mem_nhdsWithin, hNear.filter_mono nhdsWithin_le_nhds,
      hAffNear.filter_mono nhdsWithin_le_nhds] with y hy hnY hAY
    have hs : 0 ≤ plateHeight n (rellichCartesianPoint y - c) := by
      rw [hNormal, ← hAY]
      exact mul_nonneg hk.le (sub_nonneg.mpr hy.2.1)
    exact congrArg (G y - ·) (hWV ⟨ball_subset_closedBall hnY, hs⟩)

/-- An epigraph identification on one neighborhood of the closed cap supplies
all its local Brownian extensions on the subset with affine lower-face germs. -/
theorem brownianCorrection_localExtensions_of_exactEpigraph {D : Set (Ambient 3)}
    {B L M : ℝ} {H : Phase → ℝ} {G : Phase × ℝ → ℝ} {O Good : Set (Phase × ℝ)}
    (hD : IsOpen D) (hUpper : upperHalfSpace 2 ⊆ D)
    (hLower : ∀ x ∈ D, -B ≤ planarHeight (n := 2) x) (hG : ContDiff ℝ 2 G)
    (hO : IsOpen O) (hCap : rellichGraphCap H L M ⊆ O)
    (hGraph : ∀ x ∈ O, rellichCartesianPoint x ∈ D ↔ H x.1 < x.2)
    (hFace : ∀ w ∈ rellichGraphCap H L M, w ∈ Good → w.2 = H w.1 →
      ∃ a p₁ p₂ : ℝ, H =ᶠ[𝓝 w.1] fun p => a + p₁ * p.1 + p₂ * p.2) :
    ∀ w ∈ rellichGraphCap H L M, w ∈ Good →
      ∃ V : Phase × ℝ → ℝ, ContDiffAt ℝ 2 V w ∧
        V =ᶠ[𝓝[rellichGraphCap H L M] w]
          fun x => G x - planarFluxPotential (n := 2) D (rellichCartesianPoint x) := by
  intro w hw hgood
  have hNear : ∀ᶠ x in 𝓝 w, x ∈ O := hO.mem_nhds (hCap hw)
  exact exists_contDiffAt_brownianCorrection_eqOn_cap hD hUpper hLower hG.contDiffAt hw
    (hNear.mono hGraph) (hFace w hw hgood)

end ABG4.Periodic
