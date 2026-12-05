module

public import ABG4.RellichSmooth
public import ABG4.RellichSmoothExtension

/-!
# Interior integration and smooth extension in a closed graph cap
-/

@[expose] public section

namespace ABG4.Periodic

open Filter MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

/-- Strict inequalities for both the horizontal walls and the vertical
interval define the open part of the graph cap. -/
def rellichOpenCap (H : Phase → ℝ) (L M : ℝ) : Set (Phase × ℝ) :=
  {w | w.1 ∈ Ioo (0 : ℝ) L ×ˢ Ioo (0 : ℝ) L ∧ H w.1 < w.2 ∧ w.2 < M}

theorem isOpen_rellichOpenCap {H : Phase → ℝ} (hH : Continuous H) (L M : ℝ) :
    IsOpen (rellichOpenCap H L M) :=
  ((isOpen_Ioo.prod isOpen_Ioo).preimage continuous_fst).inter
    ((isOpen_lt (hH.comp continuous_fst) continuous_snd).inter
      (isOpen_lt continuous_snd continuous_const))

theorem rellichOpenCap_subset (H : Phase → ℝ) (L M : ℝ) :
    rellichOpenCap H L M ⊆ rellichGraphCap H L M := by
  rintro ⟨p,z⟩ ⟨⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩,h₅,h₆⟩
  exact ⟨⟨⟨h₁.le,h₃.le⟩,⟨h₂.le,h₄.le⟩⟩,h₅.le,h₆.le⟩

/-- Horizontal and vertical endpoints may be included in the cap for
volume integration, since the corresponding sections are Lebesgue null. -/
theorem rellichOpenCap_ae_eq {H : Phase → ℝ} (hH : Continuous H) (L M : ℝ) :
    rellichOpenCap H L M =ᵐ[(volume : Measure (Phase × ℝ))] rellichGraphCap H L M := by
  rw [Measure.volume_eq_prod]
  have hO := isOpen_rellichOpenCap hH L M
  have hC := isCompact_rellichGraphCap hH L M
  let A := {w | w ∈ rellichOpenCap H L M ↔ w ∈ rellichGraphCap H L M}
  have hA : MeasurableSet A := by
    rw [show A = (rellichOpenCap H L M ∩ rellichGraphCap H L M) ∪
        ((rellichOpenCap H L M)ᶜ ∩ (rellichGraphCap H L M)ᶜ) by
      ext w
      change (_ ↔ _) ↔ (_ ∧ _) ∨ (¬ _ ∧ ¬ _)
      tauto]
    exact (hO.measurableSet.inter hC.measurableSet).union
      (hO.measurableSet.compl.inter hC.measurableSet.compl)
  change ∀ᵐ w ∂(volume : Measure Phase).prod (volume : Measure ℝ), w ∈ A
  rw [Measure.ae_prod_mem_iff_ae_ae_mem hA]
  have hBase : Ioo (0 : ℝ) L ×ˢ Ioo (0 : ℝ) L =ᵐ[(volume : Measure Phase)] rellichSquare L := by
    rw [Measure.volume_eq_prod, show rellichSquare L = Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L by
      ext p
      change (_ ∧ _) ∧ (_ ∧ _) ↔ (_ ∧ _) ∧ (_ ∧ _)
      tauto]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  filter_upwards [hBase] with p hp
  filter_upwards [Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := H p) (b := M)] with z hz
  change (p ∈ Ioo 0 L ×ˢ Ioo 0 L ∧ z ∈ Ioo (H p) M) ↔
    (p ∈ rellichSquare L ∧ z ∈ Icc (H p) M)
  exact and_congr hp hz

theorem restrict_rellichGraphCap_eq_open {H : Phase → ℝ} (hH : Continuous H) (L M : ℝ) :
    volume.restrict (rellichGraphCap H L M) = volume.restrict (rellichOpenCap H L M) :=
  Measure.restrict_congr_set (rellichOpenCap_ae_eq hH L M).symm

/-- A smooth continuation on a neighborhood of the active compact set has
the exact gradient and Laplacian of the physical correction at interior
points of that set. -/
theorem exists_smooth_cap_extension {L M : ℝ} {H : Phase → ℝ}
    (hH : Continuous H) {v : Phase × ℝ → ℝ} {K : Set (Phase × ℝ)}
    (hK : IsCompact K)
    (hLocal : ∀ w ∈ K, ∃ g : Phase × ℝ → ℝ,
      ContDiffAt ℝ 2 g w ∧ g =ᶠ[𝓝[rellichGraphCap H L M] w] v) :
    ∃ (U : Set (Phase × ℝ)) (g : Phase × ℝ → ℝ),
      IsOpen U ∧ K ⊆ U ∧ ContDiff ℝ 2 g ∧ EqOn g v (rellichGraphCap H L M ∩ U) ∧
        EqOn (cartGradSq g) (cartGradSq v) (rellichOpenCap H L M ∩ U) ∧
        EqOn (cartLaplacian g) (cartLaplacian v) (rellichOpenCap H L M ∩ U) := by
  obtain ⟨U, hU, hKU, g, hg, hEq⟩ :=
    ABG4.Rellich.exists_contDiff_two_extension_of_localAt hK hLocal
  have hOpen : IsOpen (rellichOpenCap H L M ∩ U) := (isOpen_rellichOpenCap hH L M).inter hU
  have hNbr (w : Phase × ℝ) (hw : w ∈ rellichOpenCap H L M ∩ U) :
      ∀ᶠ x in 𝓝 w, x ∈ rellichOpenCap H L M ∩ U := hOpen.mem_nhds hw
  have hGerm (w : Phase × ℝ) (hw : w ∈ rellichOpenCap H L M ∩ U) : g =ᶠ[𝓝 w] v :=
    (hNbr w hw).mono fun _ hx ↦ hEq ⟨rellichOpenCap_subset H L M hx.1,hx.2⟩
  have hD (i : Fin 3) (w : Phase × ℝ) (hw : w ∈ rellichOpenCap H L M ∩ U) :
      cartPartial g i w = cartPartial v i w := by
    rw [cartPartial, cartPartial, (hGerm w hw).fderiv_eq]
  refine ⟨U,g,hU,hKU,hg,hEq,?_,?_⟩
  · intro w hw
    unfold cartGradSq
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ 2) (hD i w hw)
  · intro w hw
    unfold cartLaplacian
    apply Finset.sum_congr rfl
    intro i _
    have hPartialGerm : cartPartial g i =ᶠ[𝓝 w] cartPartial v i :=
      (hNbr w hw).mono fun x hx ↦ hD i x hx
    rw [cartPartial, cartPartial, hPartialGerm.fderiv_eq]

/-- Squared Cartesian gradient of the one-sided derivative on the cap. -/
def cartGradSqWithin (cap : Set (Phase × ℝ)) (v : Phase × ℝ → ℝ)
    (w : Phase × ℝ) : ℝ :=
  ∑ i : Fin 3, (fderivWithin ℝ v cap w (cartAxis i))^2

theorem cartGradSq_eq_within_of_extension {cap U : Set (Phase × ℝ)} {v g : Phase × ℝ → ℝ}
    (hU : IsOpen U) (hg : Differentiable ℝ g) (hEq : EqOn g v (cap ∩ U))
    {w : Phase × ℝ} (hw : w ∈ cap ∩ U) (hUnique : UniqueDiffWithinAt ℝ cap w) :
    cartGradSq g w = cartGradSqWithin cap v w := by
  have hS : ∀ᶠ x in 𝓝[cap] w, x ∈ cap := self_mem_nhdsWithin
  have hN : ∀ᶠ x in 𝓝[cap] w, x ∈ U := nhdsWithin_le_nhds (hU.mem_nhds hw.2)
  have hG : g =ᶠ[𝓝[cap] w] v := by
    filter_upwards [hN,hS] with x hx hx'
    exact hEq ⟨hx',hx⟩
  have hDv := hG.fderivWithin_eq_of_mem (𝕜 := ℝ) hw.1
  rw [fderivWithin_eq_fderiv hUnique (hg w)] at hDv
  simp only [cartGradSq, cartGradSqWithin, cartPartial, hDv]

#print axioms restrict_rellichGraphCap_eq_open
#print axioms exists_smooth_cap_extension
#print axioms cartGradSq_eq_within_of_extension

end
end ABG4.Periodic
