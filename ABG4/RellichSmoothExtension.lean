module

public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

namespace ABG4.Rellich

open Filter Function Set
open scoped ContDiff Manifold Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Local ambient `C²` extensions along a closed set `K` glue to a global
`C²` function agreeing with the original function on `A` near `K`. The
additional chart `Kᶜ` carries a zero function. -/
theorem exists_contDiff_two_extension_of_local {A K : Set E} {v : E → F}
    (hK : IsClosed K)
    (hLocal : ∀ x ∈ K, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃ g : E → F, ContDiffOn ℝ 2 g U ∧ EqOn g v (A ∩ U)) :
    ∃ U : Set E, IsOpen U ∧ K ⊆ U ∧
      ∃ g : E → F, ContDiff ℝ 2 g ∧ EqOn g v (A ∩ U) := by
  classical
  choose V hVo hVx g hg hEq using fun x : K => hLocal x x.property
  let U : Option K → Set E := fun i => i.elim Kᶜ V
  let G : Option K → E → F := fun i => i.elim (fun _ => 0) g
  have hUo (i : Option K) : IsOpen (U i) := by
    cases i with
    | none => exact hK.isOpen_compl
    | some x => exact hVo x
  have hUc : (univ : Set E) ⊆ ⋃ i, U i := by
    intro x _
    by_cases hx : x ∈ K
    · exact mem_iUnion.mpr ⟨some ⟨x, hx⟩, hVx ⟨x, hx⟩⟩
    · exact mem_iUnion.mpr ⟨none, hx⟩
  have hG (i : Option K) : ContDiffOn ℝ 2 (G i) (U i) := by
    cases i with
    | none => exact contDiffOn_const
    | some x => exact hg x
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ, E)) isClosed_univ U hUo hUc
  let W : Set E := (tsupport (ρ none))ᶜ
  let f : E → F := fun x => ∑ᶠ i, ρ i x • G i x
  have hWo : IsOpen W := (isClosed_tsupport _).isOpen_compl
  have hKW : K ⊆ W := fun x hx hx' => hρ none hx' hx
  refine ⟨W, hWo, hKW, f, ?_, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    have hd (i : Option K) (hi : x ∈ tsupport (ρ i)) :
        ContDiffAt ℝ 2 (G i) x :=
      (hG i).contDiffAt ((hUo i).mem_nhds (hρ i hi))
    simpa using ρ.contDiffAt_finsum (n := 2) (fun i hi => by simpa using hd i hi)
  · intro x hx
    have hTerm (i : Option K) : ρ i x • G i x = ρ i x • v x := by
      by_cases hi : ρ i x = 0
      · simp [hi]
      have hs : x ∈ tsupport (ρ i) := subset_closure hi
      cases i with
      | none => exact (hx.2 hs).elim
      | some a =>
        have heq : G (some a) x = v x := hEq a ⟨hx.1, hρ (some a) hs⟩
        rw [heq]
    change (∑ᶠ i, ρ i x • G i x) = v x
    simp_rw [hTerm]
    rw [← finsum_smul, ρ.sum_eq_one (mem_univ x), one_smul]

/-- The same gluing statement for local extensions presented as pointwise smoothness
and equality in a relative neighborhood. Compact sets are closed in the ambient space. -/
theorem exists_contDiff_two_extension_of_localAt {A K : Set E} {v : E → F}
    (hK : IsCompact K)
    (hLocal : ∀ x ∈ K, ∃ g : E → F, ContDiffAt ℝ 2 g x ∧ g =ᶠ[𝓝[A] x] v) :
    ∃ U : Set E, IsOpen U ∧ K ⊆ U ∧
      ∃ g : E → F, ContDiff ℝ 2 g ∧ EqOn g v (A ∩ U) := by
  apply exists_contDiff_two_extension_of_local hK.isClosed
  intro x hx
  obtain ⟨g, hg, hEq⟩ := hLocal x hx
  obtain ⟨V, hV, hDiff⟩ := hg.contDiffOn (m := 2) le_rfl (by simp)
  have hSame : {y | g y = v y} ∈ 𝓝[A] x := hEq
  obtain ⟨W, hW, hSub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hSame
  obtain ⟨U, hUsub, hUo, hxU⟩ := mem_nhds_iff.mp (inter_mem hV hW)
  exact ⟨U, hUo, hxU, g, hDiff.mono (fun _ hy => (hUsub hy).1),
    fun _ hy => hSub ⟨(hUsub hy.2).2, hy.1⟩⟩

end ABG4.Rellich
