module

public import Harmonic.ExitSimilarity
public import Harmonic.VaryingDomains
import Mathlib.MeasureTheory.Group.LIntegral

@[expose] public section

namespace Harmonic

open MeasureTheory Set
open scoped ENNReal

/-- Horizontal translation of the ambient space by a point in the
entrance plane. -/
def horizontalTranslate {n : ℕ} (a : Ambient n) : Ambient (n+1) ≃ₜ Ambient (n+1) :=
  Homeomorph.addLeft (planeEmbed a)

@[simp] theorem horizontalTranslate_apply {n : ℕ} (a : Ambient n) (z : Ambient (n+1)) :
    horizontalTranslate a z = planeEmbed a + z := rfl

theorem isometry_horizontalTranslate {n : ℕ} (a : Ambient n) : Isometry (horizontalTranslate a) :=
  isometry_iff_dist_eq.mpr fun x y => dist_add_left (planeEmbed a) x y

@[simp] theorem horizontalTranslate_height {n : ℕ} (a : Ambient n) (z : Ambient (n+1)) :
    (horizontalTranslate a z).ofLp (Fin.last n) = z.ofLp (Fin.last n) := by
  change Fin.snoc (α := fun _ : Fin (n+1) => ℝ) a.ofLp 0 (Fin.last n) +
    z.ofLp (Fin.last n) = z.ofLp (Fin.last n)
  rw [Fin.snoc_last,zero_add]

theorem horizontalTranslate_eq_similarity {n : ℕ} (a : Ambient n) :
    horizontalTranslate a =
      exitSimilarity (planeEmbed a) (show (0 : ℝ) < 1 by norm_num) (LinearIsometryEquiv.refl ℝ _) := by
  ext z
  simp

private theorem planeEmbed_add_points {n : ℕ} (a x : Ambient n) :
    planeEmbed (a+x) = planeEmbed a + planeEmbed x := by
  apply WithLp.ofLp_injective 2
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change Fin.snoc (α := fun _ : Fin (n+1) => ℝ) (a+x).ofLp 0 (Fin.last n) =
      Fin.snoc (α := fun _ : Fin (n+1) => ℝ) a.ofLp 0 (Fin.last n) +
      Fin.snoc (α := fun _ : Fin (n+1) => ℝ) x.ofLp 0 (Fin.last n)
    rw [Fin.snoc_last,Fin.snoc_last,Fin.snoc_last,add_zero]
  · change Fin.snoc (α := fun _ : Fin (n+1) => ℝ) (a+x).ofLp 0 j.castSucc =
      Fin.snoc (α := fun _ : Fin (n+1) => ℝ) a.ofLp 0 j.castSucc +
      Fin.snoc (α := fun _ : Fin (n+1) => ℝ) x.ofLp 0 j.castSucc
    simp only [Fin.snoc_castSucc]
    rfl

/-- The ordinary Brownian exit law is transported exactly along the entrance
plane, including arbitrarily placed finite poles. -/
theorem harmonicMeasure_map_horizontalTranslate {n : ℕ} (a : Ambient n)
    {D : Set (Ambient (n+1))} (hD : IsOpen D) (p : Ambient (n+1)) :
    (harmonicMeasure D p).map (horizontalTranslate a) =
      harmonicMeasure (horizontalTranslate a '' D) (horizontalTranslate a p) := by
  rw [horizontalTranslate_eq_similarity]
  exact harmonicMeasure_map_similarity _ _ _ hD p

/-- Both the Brownian exit laws and the entrance-plane Lebesgue measure
are translated, so there is no Jacobian factor. -/
theorem planarEntranceMeasure_map_horizontalTranslate {n : ℕ} (a : Ambient n)
    {D : Set (Ambient (n+1))} (hD : IsOpen D) :
    (planarEntranceMeasure hD).map (horizontalTranslate a) =
      planarEntranceMeasure ((horizontalTranslate a).isOpenMap D hD) := by
  let T := horizontalTranslate a
  have hT : IsOpen (T '' D) := T.isOpenMap D hD
  ext S hS
  rw [Measure.map_apply T.measurable hS, planarEntranceMeasure_apply hD (T.measurable hS),
    planarEntranceMeasure_apply hT hS]
  calc
    _ = ∫⁻ x : Ambient n, harmonicMeasure (T '' D) (planeEmbed (a+x)) S := by
      apply lintegral_congr
      intro x
      have h := harmonicMeasure_map_horizontalTranslate a hD (planeEmbed x)
      have hApply := congrArg (fun μ : Measure (Ambient (n+1)) => μ S) h
      rw [Measure.map_apply T.measurable hS, horizontalTranslate_apply, ← planeEmbed_add_points] at hApply
      exact hApply
    _ = _ := lintegral_add_left_eq_self (μ := volume)
      (fun x : Ambient n => harmonicMeasure (T '' D) (planeEmbed x) S) a

/-- The entrance-plane coordinates shift by the same horizontal vector. -/
theorem horizontalTranslate_planeEmbed {n : ℕ} (a x : Ambient n) :
    horizontalTranslate a (planeEmbed x) = planeEmbed (a+x) := by
  rw [horizontalTranslate_apply, planeEmbed_add_points]

@[simp] theorem horizontalTranslate_image_upperHalfSpace {n : ℕ} (a : Ambient n) :
    horizontalTranslate a '' upperHalfSpace n = upperHalfSpace n := by
  let T := horizontalTranslate a
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    change 0 < (T z).ofLp (Fin.last n)
    rw [horizontalTranslate_height]
    exact hz
  · intro hx
    refine ⟨T.symm x, ?_, T.apply_symm_apply x⟩
    change 0 < (T.symm x).ofLp (Fin.last n)
    have h := horizontalTranslate_height a (T.symm x)
    change (T (T.symm x)).ofLp (Fin.last n) = _ at h
    rw [T.apply_symm_apply] at h
    exact h ▸ hx

/-- Compact interior and exterior persistence is invariant under a fixed
ambient homeomorphism. -/
theorem CompactSideConvergence.image_homeomorph {n : ℕ}
    {domains : ℕ → Set (Ambient n)} {D : Set (Ambient n)}
    (h : CompactSideConvergence domains D) (e : Ambient n ≃ₜ Ambient n) :
    CompactSideConvergence (fun j => e '' domains j) (e '' D) := by
  have hCompact (K : Set (Ambient n)) (hK : IsCompact K) : IsCompact (e ⁻¹' K) := by
    have hEq : e ⁻¹' K = e.symm '' K := by
      ext z
      exact ⟨fun hz => ⟨e z,hz,e.symm_apply_apply z⟩, fun ⟨y,hy,he⟩ => he ▸
        (show e.symm y ∈ e ⁻¹' K by simpa only [mem_preimage, e.apply_symm_apply] using hy)⟩
    rw [hEq]
    exact hK.image e.symm.continuous
  constructor
  · intro K hK hInside
    have hPull := preimage_mono (f := e) hInside
    rw [← e.image_interior, e.injective.preimage_image] at hPull
    filter_upwards [h.1 (e ⁻¹' K) (hCompact K hK) hPull] with j hj
    intro z hz
    exact ⟨e.symm z,hj (by simpa only [mem_preimage, e.apply_symm_apply] using hz),
      e.apply_symm_apply z⟩
  · intro K hK hOutside
    have hPull := preimage_mono (f := e) hOutside
    rw [← e.image_closure, preimage_compl, e.injective.preimage_image] at hPull
    filter_upwards [h.2 (e ⁻¹' K) (hCompact K hK) hPull] with j hj
    intro z hz hzCl
    rw [← e.image_closure] at hzCl
    obtain ⟨y,hy,rfl⟩ := hzCl
    exact hj (show y ∈ e ⁻¹' K from hz) hy

/-- Exterior corkscrews are transported at their original scales. -/
theorem HasExteriorCorkscrews.horizontalTranslate {n : ℕ} {D : Set (Ambient (n+1))}
    (hD : HasExteriorCorkscrews D) (a : Ambient n) :
    HasExteriorCorkscrews (horizontalTranslate a '' D) := by
  let T := Harmonic.horizontalTranslate a
  have hIso : Isometry T := isometry_horizontalTranslate a
  obtain ⟨s, hs, hHole⟩ := hD
  refine ⟨s,hs,?_⟩
  intro y hy
  rw [← T.image_frontier] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  obtain ⟨r₀,hr₀,hr⟩ := hHole x hx
  refine ⟨r₀,hr₀,?_⟩
  intro r hr₁ hr₂
  obtain ⟨z,hz,hOut⟩ := hr r hr₁ hr₂
  refine ⟨T z, ?_, ?_⟩
  · rw [hIso.dist_eq]
    exact hz
  · rintro _ hw ⟨u,hu,rfl⟩
    have hUz : u ∈ Metric.ball z (s*r) := by
      change dist (T u) (T z) < s*r at hw
      rw [hIso.dist_eq] at hw
      exact hw
    exact hOut hUz hu

/-- Evaluation on a translated Borel set agrees with evaluation before
translation. -/
theorem map_horizontalTranslate_apply_image {n : ℕ} (a : Ambient n)
    (μ : Measure (Ambient (n+1))) {F : Set (Ambient (n+1))} (hF : MeasurableSet F) :
    (μ.map (horizontalTranslate a)) (horizontalTranslate a '' F) = μ F := by
  let T := horizontalTranslate a
  rw [Measure.map_apply T.measurable (T.measurableEmbedding.measurableSet_image.mpr hF),
    T.injective.preimage_image]

theorem map_horizontalTranslate_real_image {n : ℕ} (a : Ambient n)
    (μ : Measure (Ambient (n+1))) {F : Set (Ambient (n+1))} (hF : MeasurableSet F) :
    (μ.map (horizontalTranslate a)).real (horizontalTranslate a '' F) = μ.real F :=
  congrArg ENNReal.toReal (map_horizontalTranslate_apply_image a μ hF)

/-- Outside a translated entrance-plane footprint, the translated planar
starting point is outside the translated set. -/
theorem planeEmbed_notMem_horizontalTranslate {n : ℕ} (a : Ambient n)
    {F : Set (Ambient n)} {D : Set (Ambient (n+1))}
    (h : ∀ x ∉ F, planeEmbed x ∉ D) {x : Ambient n}
    (hx : x ∉ (Homeomorph.addLeft a) '' F) :
    planeEmbed x ∉ horizontalTranslate a '' D := by
  have hEq : a+(x-a) = x := by abel
  have hout : x-a ∉ F := fun hxF => hx ⟨x-a,hxF,hEq⟩
  rw [← hEq, ← horizontalTranslate_planeEmbed]
  rintro ⟨y,hy,he⟩
  exact h (x-a) hout ((horizontalTranslate a).injective he ▸ hy)

end Harmonic
