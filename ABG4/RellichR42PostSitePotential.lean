module

public import ABG4.RellichR42Comparison

@[expose] public section

namespace ABG4.Periodic

open ABG4.PhysicalPotentialCorrection Filter Harmonic InnerProductSpace Set
open scoped ContDiff Laplacian Topology

noncomputable section

/-- Pull the physical modified domain into unit site coordinates. -/
def r42PostSiteDomain (E : Set Space) (o : Space) (t : ℝ) : Set Space :=
  (fun y : Space ↦ o + t • y) ⁻¹' E

/-- The actual normalized post-site planar Brownian potential. -/
def r42PostSitePotential (E : Set Space) (o : Space) (t lam : ℝ) (y : Space) : ℝ :=
  normalizedPotential E (t*lam) (o+t • y)

theorem r42PostSiteDomain_isOpen {E : Set Space} (hE : IsOpen E)
    (o : Space) (t : ℝ) : IsOpen (r42PostSiteDomain E o t) :=
  hE.preimage (by fun_prop : Continuous (fun y : Space ↦ o+t • y))

theorem r42PostSitePotential_continuous {E : Set Space} (hE : Continuous (planarFluxPotential E))
    (o : Space) (t lam : ℝ) : Continuous (r42PostSitePotential E o t lam) := by
  unfold r42PostSitePotential
  exact (hE.div_const _).comp (by fun_prop)

/-- All local derivatives remain smooth after affine site normalization. -/
theorem r42PostSitePotential_contDiffOn_infty
    {E : Set Space} (hE : IsOpen E) (hUpper : upperHalfSpace 2 ⊆ E)
    {H : ℝ} (hLower : ∀ x ∈ E, -H ≤ planarHeight x) (o : Space) (t lam : ℝ) :
    ContDiffOn ℝ ∞ (r42PostSitePotential E o t lam) (r42PostSiteDomain E o t) := by
  let A := fun y : Space ↦ o + t • y
  have hA : ContDiff ℝ ∞ A := by dsimp [A]; fun_prop
  have h := (Harmonic.contDiffOn_planarFluxPotential hE hUpper hLower).div_const (t*lam)
  exact h.comp hA.contDiffOn (fun _ hy ↦ hy)

theorem r42PostSitePotential_contDiffOn_three
    {E : Set Space} (hE : IsOpen E) (hUpper : upperHalfSpace 2 ⊆ E)
    {H : ℝ} (hLower : ∀ x ∈ E, -H ≤ planarHeight x) (o : Space) (t lam : ℝ) :
    ContDiffOn ℝ 3 (r42PostSitePotential E o t lam) (r42PostSiteDomain E o t) :=
  (r42PostSitePotential_contDiffOn_infty hE hUpper hLower o t lam).of_le (by simp)

theorem r42PostSitePotential_harmonic
    {E : Set Space} (hE : IsOpen E) (hUpper : upperHalfSpace 2 ⊆ E)
    {H : ℝ} (hLower : ∀ x ∈ E, -H ≤ planarHeight x)
    (o : Space) {t : ℝ} (ht : t ≠ 0) (lam : ℝ) :
    HarmonicOnNhd (r42PostSitePotential E o t lam) (r42PostSiteDomain E o t) := by
  let D := r42PostSiteDomain E o t
  have hD := r42PostSiteDomain_isOpen hE o t
  intro y hy
  have hV := (((Harmonic.contDiffOn_planarFluxPotential hE hUpper hLower).of_le
    (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).div_const (t * lam) (o+t • y) hy).contDiffAt (hE.mem_nhds hy)
  have hMap : ContDiffAt ℝ 2 (fun x : Space ↦ o+t • x) y := by fun_prop
  refine ⟨hV.comp y hMap, ?_⟩
  filter_upwards [hD.mem_nhds hy] with x hx
  change (Δ (fun q : Space ↦ normalizedPotential E (t*lam) (o+t • q))) x = 0
  rw [laplacian_comp_site_dilation o x ht, laplacian_normalizedPotential hE hUpper hLower (t*lam) hx, mul_zero]

theorem r42PostSitePotential_positive
    {E : Set Space} (hE : IsOpen E) (hConn : IsConnected E) (hUpper : upperHalfSpace 2 ⊆ E)
    {H : ℝ} (hLower : ∀ x ∈ E, -H ≤ planarHeight x)
    (o : Space) {t lam : ℝ} (ht : 0 < t) (hlam : 0 < lam) :
    ∀ y ∈ r42PostSiteDomain E o t, 0 < r42PostSitePotential E o t lam y :=
  fun _ hy ↦ div_pos (planarFluxPotential_pos hE hConn hUpper hLower hy) (mul_pos ht hlam)

theorem r42PostSitePotential_zero
    {E : Set Space} (hE : IsOpen E) (o : Space) (t lam : ℝ) :
    ∀ y ∉ r42PostSiteDomain E o t, r42PostSitePotential E o t lam y = 0 :=
  fun _ hy ↦ normalizedPotential_eq_zero_of_notMem hE (t*lam) hy

end

end ABG4.Periodic
