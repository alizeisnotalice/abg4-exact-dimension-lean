module

public import ABG4.FixedR42Midpoint256Group0
public import ABG4.FixedR42Midpoint256Group1
public import ABG4.FixedR42Midpoint256Group2
public import ABG4.FixedR42Midpoint256Group3
public import ABG4.FixedRow256Replay

@[expose] public section
namespace ABG4.FixedR42Midpoint256

open Set
open ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42RowCache ABG4.FixedR42Row
  ABG4.FixedR42Entropy ABG4.FixedRow256 ABG4.Periodic ABG4.RowReplay ABG4.MaterializedPhase256

set_option maxRecDepth 30000

def blocks : List (List (Candidate × Fixed precision)) :=
  [chunk0.zip midpointBoxes0,
   chunk1.zip midpointBoxes1,
   chunk2.zip midpointBoxes2,
   chunk3.zip midpointBoxes3,
   chunk4.zip midpointBoxes4,
   chunk5.zip midpointBoxes5,
   chunk6.zip midpointBoxes6,
   chunk7.zip midpointBoxes7,
   chunk8.zip midpointBoxes8,
   chunk9.zip midpointBoxes9,
   chunk10.zip midpointBoxes10,
   chunk11.zip midpointBoxes11,
   chunk12.zip midpointBoxes12,
   chunk13.zip midpointBoxes13,
   chunk14.zip midpointBoxes14,
   chunk15.zip midpointBoxes15,
   chunk16.zip midpointBoxes16,
   chunk17.zip midpointBoxes17,
   chunk18.zip midpointBoxes18,
   chunk19.zip midpointBoxes19,
   chunk20.zip midpointBoxes20,
   chunk21.zip midpointBoxes21,
   chunk22.zip midpointBoxes22,
   chunk23.zip midpointBoxes23,
   chunk24.zip midpointBoxes24,
   chunk25.zip midpointBoxes25,
   chunk26.zip midpointBoxes26,
   chunk27.zip midpointBoxes27,
   chunk28.zip midpointBoxes28,
   chunk29.zip midpointBoxes29,
   chunk30.zip midpointBoxes30,
   chunk31.zip midpointBoxes31]

def rowPairs : List (Candidate × Fixed precision) := blocks.flatten

theorem pair_checks : ∀ r ∈ rowPairs, midpointDensity r.1 = some r.2 := by
  intro r hr
  obtain ⟨L,hL,hr⟩ := List.mem_flatten.mp hr
  have h : ∀ r ∈ L, midpointDensity r.1 = some r.2 := by
    simp only [blocks,List.mem_cons,List.not_mem_nil,or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact checked0
    · exact checked1
    · exact checked2
    · exact checked3
    · exact checked4
    · exact checked5
    · exact checked6
    · exact checked7
    · exact checked8
    · exact checked9
    · exact checked10
    · exact checked11
    · exact checked12
    · exact checked13
    · exact checked14
    · exact checked15
    · exact checked16
    · exact checked17
    · exact checked18
    · exact checked19
    · exact checked20
    · exact checked21
    · exact checked22
    · exact checked23
    · exact checked24
    · exact checked25
    · exact checked26
    · exact checked27
    · exact checked28
    · exact checked29
    · exact checked30
    · exact checked31
  exact h r hr

theorem pair_indices : rowPairs.map Prod.fst = row := by rfl

theorem pair_upper_sum : (rowPairs.map fun r => r.2.hi).sum = 2561452832432710478170797 := by decide +kernel

private theorem sum_le_units {α : Type} (L : List α) (F : α → ℝ) (V : α → ℤ)
    (h : ∀ r ∈ L, F r*(denom precision : ℝ) ≤ (V r : ℝ)) :
    (L.map F).sum*(denom precision : ℝ) ≤ ((L.map V).sum : ℤ) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have h₀ := h a List.mem_cons_self
    have h₁ := ih (fun r hr => h r (List.mem_cons_of_mem a hr))
    simpa only [List.map_cons, List.sum_cons, Int.cast_add, add_mul] using add_le_add h₀ h₁

theorem actual_midpoint_row_sum {T : Phase → ℝ} (hzero : ∀ q, G q (T q) = 0)
    (hdepth : ∀ c ∈ row, T (center c.cell.i c.cell.j) ∈
      Icc (q48 c.cell.lo : ℝ) (q48 c.cell.hi)) :
    ((row.map fun c => H T (center c.cell.i c.cell.j)).sum) * (denom precision : ℝ) ≤
      (2561452832432710478170797 : ℝ) := by
  have hb := sum_le_units rowPairs
    (fun r => H T (center r.1.cell.i r.1.cell.j)) (fun r => r.2.hi) (by
      intro r hr
      have hc : r.1 ∈ row := by
        rw [← pair_indices]
        exact List.mem_map.mpr ⟨r,hr,rfl⟩
      have hg := guards r.1 hc
      exact (midpointDensity_sound r.1 hg.1 hg.2 hzero (hdepth r.1 hc) (pair_checks r hr)).2)
  rw [← pair_indices, List.map_map]
  rw [pair_upper_sum] at hb
  exact hb

end ABG4.FixedR42Midpoint256
