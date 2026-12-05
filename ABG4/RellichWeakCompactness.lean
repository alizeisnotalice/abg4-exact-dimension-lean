module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Weak cluster points in real Hilbert spaces

Banach–Alaoglu applied to the Riesz representatives gives a weak limit along
a nontrivial filter refining the tail filter of a bounded sequence.
-/

@[expose] public section

namespace ABG4.Rellich

open Filter InnerProductSpace Set
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A bounded sequence has a weak cluster point with the same norm bound. -/
theorem exists_weak_cluster_point (u : ℕ → H) {C : ℝ} (hu : ∀ n, ‖u n‖ ≤ C) :
    ∃ (l : Filter ℕ) (_ : l.NeBot) (v : H), l ≤ atTop ∧ ‖v‖ ≤ C ∧
      ∀ test : H, Tendsto (fun n ↦ ⟪u n, test⟫_ℝ) l (𝓝 ⟪v, test⟫_ℝ) := by
  let F := Ultrafilter.of (atTop : Filter ℕ)
  let d (n : ℕ) : WeakDual ℝ H := ((toDual ℝ H) (u n)).toWeakDual
  have hball : WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) C ∈ F.map d := by
    rw [Ultrafilter.mem_map, ← Ultrafilter.mem_coe]
    exact Eventually.of_forall fun n ↦ mem_closedBall_zero_iff.mpr (by simpa [d] using hu n)
  obtain ⟨φ, hφ, hlim⟩ := IsCompact.ultrafilter_le_nhds'
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) C) (F.map d) hball
  have hd : Tendsto d (F : Filter ℕ) (𝓝 φ) := by
    simpa only [Tendsto, Ultrafilter.coe_map] using hlim
  refine ⟨F, F.neBot, (toDual ℝ H).symm φ.toStrongDual, Ultrafilter.of_le _, ?_, ?_⟩
  · simpa only [LinearIsometryEquiv.norm_map] using mem_closedBall_zero_iff.mp hφ
  · intro test
    simpa [Function.comp_def, d] using ((WeakDual.eval_continuous test).tendsto φ).comp hd

end ABG4.Rellich
