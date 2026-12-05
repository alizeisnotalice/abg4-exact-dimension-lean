module

public import ABG4.PhysicalMixedPreGroup
public import ABG4.Renewal
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

@[expose] public section
namespace ABG4.PhysicalMixedAgeRenewal
open Set Filter MeasureTheory Harmonic PhysicalMixedLayout PhysicalMixedLongWidth
  PhysicalMixedAgePartition PhysicalMixedPreGroup PhysicalEdgeFlux SixFaces
open scoped ENNReal Topology

/-- Running average of a physical mass, divided by the true terminal mass. -/
noncomputable def normalizedMassMean (M : ℝ≥0∞) (f : ℕ → ℝ≥0∞) (N : ℕ) : ℝ :=
  ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (f k).toReal)/M.toReal

/-- The actual incoming mass entering the normalized renewal inequality
has limiting average one. -/
theorem tendsto_actual_incoming_mean {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ) :
    Tendsto (normalizedMassMean (horizontalRootMeasure (mixedGraft B p) univ)
      (preGroupMass B p)) atTop (𝓝 1) := by
  let M := horizontalRootMeasure (mixedGraft B p) univ
  have hM : M ≠ ⊤ := measure_ne_top _ _
  have hPos : 0 < M := horizontalRootMeasure_univ_pos (mixedGraft_topology B p).1
    (mixedGraft_topology B p).2.2.2.1
  have hReal : 0 < M.toReal := ENNReal.toReal_pos hPos.ne' hM
  have h := ((ENNReal.continuousAt_toReal hM).tendsto.comp
    (tendsto_preGroupMass B p)).cesaro.div_const M.toReal
  change Tendsto (fun (N : ℕ) => ((↑N : ℝ)⁻¹ *
    ∑ k ∈ Finset.range N, (preGroupMass B p k).toReal)/M.toReal) atTop (𝓝 1)
  simpa only [Function.comp_apply,div_self hReal.ne'] using h

/-- Only the finite window of actual ages is an input to the normalized
renewal budget. Its terminal mass partition, infinite tail, and incoming
mass limit all come from the physical mixed construction. -/
theorem actual_mixed_normalized_age_budget {tapered : Ambient 2 → ℝ}
    (B : GeneratorBounds tapered) (p : ℝ)
    (groupCore actualCore : ℕ → ℝ≥0∞)
    (hG : ∀ k, groupCore k ≠ ⊤) (hA : ∀ k, actualCore k ≠ ⊤)
    (hCg : 0 ≤ (Certificate.groupAge : ℝ)) (hCa : 0 ≤ (Certificate.actualAge : ℝ))
    (hShort : ∀ k, (∑ j ∈ Finset.range 8192, horizontalRootMeasure (mixedGraft B p)
        (actualMixedWidthLag B p k j)) ≤
      ENNReal.ofReal (Certificate.groupAge : ℝ)*groupCore k +
      ENNReal.ofReal (Certificate.actualAge : ℝ)*actualCore k +
      8192*ENNReal.ofReal (Certificate.theta : ℝ)*preGroupMass B p k) :
    let M := horizontalRootMeasure (mixedGraft B p) univ
    ∀ᶠ N in atTop, 1 ≤ (Certificate.groupAge : ℝ)*normalizedMassMean M groupCore N+
      (Certificate.actualAge : ℝ)*normalizedMassMean M actualCore N+
      8192*(Certificate.theta : ℝ)*normalizedMassMean M (preGroupMass B p) N+
      (Certificate.tail : ℝ) := by
  dsimp only
  let μ := horizontalRootMeasure (mixedGraft B p)
  let M := μ univ
  let Cg := (Certificate.groupAge : ℝ)
  let Ca := (Certificate.actualAge : ℝ)
  let θ := (Certificate.theta : ℝ)
  let tail := (Certificate.tail : ℝ)
  have hθ : 0 ≤ θ := by norm_num [θ,Certificate.theta]
  have hTail : 0 ≤ tail := by
    unfold tail Certificate.tail
    push_cast
    have hq : (Certificate.theta : ℝ) < 1 := by norm_num [Certificate.theta]
    positivity
  have hM : 0 < M.toReal := ENNReal.toReal_pos
    (horizontalRootMeasure_univ_pos (mixedGraft_topology B p).1
      (mixedGraft_topology B p).2.2.2.1).ne' (measure_ne_top _ _)
  filter_upwards [Ici_mem_atTop (1:ℕ)] with N hN
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr (by exact hN)
  have hDen : 0 < (N:ℝ)*M.toReal := mul_pos hN' hM
  have h := physical_age_sum_of_charges (fun k j => μ (actualMixedWidthLag B p k j)) M
    groupCore actualCore (preGroupMass B p)
    (fun k => (actual_mixed_age_partition B p k).symm) hShort
    (fun k j => actual_mixed_long_width_charge B p k (by omega : 4 ≤ 8192+j)) N
  have hP (k : ℕ) : preGroupMass B p k ≠ ⊤ := measure_ne_top _ _
  let Sg := ∑ k ∈ Finset.range N, groupCore k
  let Sa := ∑ k ∈ Finset.range N, actualCore k
  let Sp := ∑ k ∈ Finset.range N, preGroupMass B p k
  have hfG : Sg ≠ ⊤ := ENNReal.sum_ne_top.2 (fun k _ => hG k)
  have hfA : Sa ≠ ⊤ := ENNReal.sum_ne_top.2 (fun k _ => hA k)
  have hfP : Sp ≠ ⊤ := ENNReal.sum_ne_top.2 (fun k _ => hP k)
  have hfM : M ≠ ⊤ := measure_ne_top _ _
  have fG := ENNReal.mul_ne_top (a := ENNReal.ofReal Cg) ENNReal.ofReal_ne_top hfG
  have fA := ENNReal.mul_ne_top (a := ENNReal.ofReal Ca) ENNReal.ofReal_ne_top hfA
  have fP := ENNReal.mul_ne_top (ENNReal.mul_ne_top (show (8192:ℝ≥0∞) ≠ ⊤ by simp)
    (a := (8192:ℝ≥0∞)) (b := ENNReal.ofReal θ) ENNReal.ofReal_ne_top) hfP
  have fT := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (a := (N:ℝ≥0∞)) (by simp) hfM)
    (b := ENNReal.ofReal tail) ENNReal.ofReal_ne_top
  have fGA := ENNReal.add_ne_top.mpr ⟨fG,fA⟩
  have fGAP := ENNReal.add_ne_top.mpr ⟨fGA,fP⟩
  have fAll := ENNReal.add_ne_top.mpr ⟨fGAP,fT⟩
  change (N : ℝ≥0∞)*M ≤ ENNReal.ofReal Cg * Sg + ENNReal.ofReal Ca * Sa +
    8192 * ENNReal.ofReal θ * Sp + (N : ℝ≥0∞)*M*ENNReal.ofReal tail at h
  have hh := ENNReal.toReal_mono fAll h
  rw [ENNReal.toReal_add fGAP fT,ENNReal.toReal_add fGA fP,ENNReal.toReal_add fG fA] at hh
  dsimp only [Sg,Sa,Sp] at hh
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal hθ,ENNReal.toReal_ofReal hTail,
    ENNReal.toReal_sum (fun k _ => hG k),ENNReal.toReal_sum (fun k _ => hA k),
    ENNReal.toReal_sum (fun k _ => hP k)] at hh
  rw [ENNReal.toReal_ofReal (show 0 ≤ Cg from hCg),
    ENNReal.toReal_ofReal (show 0 ≤ Ca from hCa)] at hh
  change 1 ≤ Cg*normalizedMassMean M groupCore N+Ca*normalizedMassMean M actualCore N+
      8192*θ*normalizedMassMean M (preGroupMass B p) N+tail
  calc
    _ = ((N:ℝ)*M.toReal)/((N:ℝ)*M.toReal) := (div_self hDen.ne').symm
    _ ≤ _ := (div_le_div_iff_of_pos_right hDen).2 hh
    _ = _ := by
      unfold normalizedMassMean
      field_simp [hN'.ne',hM.ne']

end ABG4.PhysicalMixedAgeRenewal
