module

public import ABG4.SlopeBlock32Data

@[expose] public section
namespace ABG4.SlopeBlock32
open Set
open ABG4.SlopeBlockReplay ABG4.RowReplay ABG4.DyadicInterval ABG4.Periodic

def jets (d : Proposal) (a : ABG4.ModalPartialJet.Index) := (centerModel d a).toBox

def consecutive : List (Proposal × Proposal) := cells.zip (cells.drop 1)

theorem cell_indexes : cells.map (fun d => (d.i,d.j)) = (List.range 32).map (0,·) := by
  decide +kernel

def chunk (k : Fin 8) : List Proposal := (cells.drop (4*k.val)).take 4

abbrev Accepted (L : List Proposal) := ∀ d ∈ L, Accepts d (jets d) (lowerModel d)

section Chunks
set_option maxRecDepth 24000
set_option maxHeartbeats 160000000
set_option profiler true

theorem check₀ : Accepted (chunk 0) := by decide +kernel
theorem check₁ : Accepted (chunk 1) := by decide +kernel
theorem check₂ : Accepted (chunk 2) := by decide +kernel
theorem check₃ : Accepted (chunk 3) := by decide +kernel
theorem check₄ : Accepted (chunk 4) := by decide +kernel
theorem check₅ : Accepted (chunk 5) := by decide +kernel
theorem check₆ : Accepted (chunk 6) := by decide +kernel
theorem check₇ : Accepted (chunk 7) := by decide +kernel
end Chunks

theorem verified_guards : Accepted cells := by
  have chunks : (List.ofFn chunk).flatten = cells := by rfl
  intro d hd
  rw [← chunks] at hd
  obtain ⟨part,hpart,hd⟩ := List.mem_flatten.mp hd
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hpart
  have checked : ∀ k : Fin 8, Accepted (chunk k) := by
    intro k
    fin_cases k
    · exact check₀
    · exact check₁
    · exact check₂
    · exact check₃
    · exact check₄
    · exact check₅
    · exact check₆
    · exact check₇
  exact checked k d hd

theorem verified_blocks : ∀ d ∈ cells, Result d (verticalLo d (jets d) (lowerModel d)) := by
  intro d hd
  have h := verified_guards d hd
  have hlo : 0 ≤ d.lo := h.1.le
  have hz : 0 ≤ d.z := (h.1.trans h.2.1).le
  exact accepts_sound d (jets d) (lowerModel d)
    (fun a => Fixed.toBox_sound (centerModel_sound d hz a))
    (lowerModel_sound d hlo) h

theorem consecutive_checks : ∀ t ∈ consecutive,
    t.1.i = t.2.i ∧ t.1.j+1 = t.2.j ∧
    max t.1.lo t.2.lo ≤ min t.1.hi t.2.hi := by decide +kernel

theorem consecutive_overlap (t : Proposal × Proposal) (ht : t ∈ consecutive) :
    (Icc (q48 t.1.lo : ℝ) (q48 t.1.hi) ∩ Icc (q48 t.2.lo : ℝ) (q48 t.2.hi)).Nonempty := by
  let z := max t.1.lo t.2.lo
  have hh : z ≤ min t.1.hi t.2.hi := (consecutive_checks t ht).2.2
  have hcast {u v : ℤ} (h : u ≤ v) : (q48 u : ℝ) ≤ q48 v := by
    unfold q48
    push_cast
    gcongr
  exact ⟨q48 z, ⟨⟨hcast (le_max_left _ _), hcast (hh.trans (min_le_left _ _))⟩,
    ⟨hcast (le_max_right _ _), hcast (hh.trans (min_le_right _ _))⟩⟩⟩

theorem consecutive_roots (t : Proposal × Proposal) (ht : t ∈ consecutive)
    (h₁ : t.1 ∈ cells) (h₂ : t.2 ∈ cells) {q : Phase}
    (hq₁ : q ∈ t.1.phaseCell) (hq₂ : q ∈ t.2.phaseCell) :
    ∃ z, t.1.height.Has z ∧ t.2.height.Has z ∧ G q z = 0 := by
  have s₁ := (verified_blocks t.1 h₁).slab
  have s₂ := (verified_blocks t.2 h₂).slab
  obtain ⟨z₁, hz₁,hG₁⟩ := s₁.exists_root hq₁
  obtain ⟨z₂, hz₂,hG₂⟩ := s₂.exists_root hq₂
  have hc₁ : t.1.height.Has z₁ := Ioo_subset_Icc_self hz₁
  have hc₂ : t.2.height.Has z₂ := Ioo_subset_Icc_self hz₂
  have hmatch := s₁.agree s₂ hq₁ hq₂ (consecutive_overlap t ht) hc₁ hc₂ hG₁ hG₂
  exact ⟨z₁,hc₁,hmatch.symm ▸ hc₂,hG₁⟩

end ABG4.SlopeBlock32
