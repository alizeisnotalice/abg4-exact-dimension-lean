import ABG4.SlopeBlock32
import ABG4.IntegerRectSlabs
import ABG4.R42FourthQuadrature
import ABG4.EntropyTaylorRecurrence
import ABG4.ExprAxisDerivative

open ABG4.RowReplay ABG4.Periodic ABG4.RealInterval

theorem replayed_consecutive_roots (t : Proposal × Proposal) (ht : t ∈ ABG4.SlopeBlock32.consecutive)
    {q : Phase} (h₁ : q ∈ t.1.phaseCell) (h₂ : q ∈ t.2.phaseCell) :
    ∃ z, t.1.height.Has z ∧ t.2.height.Has z ∧ G q z = 0 := by
  rcases t with ⟨d,e⟩
  obtain ⟨hd,he⟩ := List.of_mem_zip ht
  exact ABG4.SlopeBlock32.consecutive_roots (d,e) ht hd (List.mem_of_mem_drop he) h₁ h₂

#print axioms ABG4.SlopeBlockReplay.accepts_sound
#print axioms ABG4.SlopeBlock32.cell_indexes
#print axioms ABG4.SlopeBlock32.verified_guards
#print axioms ABG4.SlopeBlock32.verified_blocks
#print axioms ABG4.SlopeBlock32.consecutive_checks
#print axioms replayed_consecutive_roots
#print axioms ABG4.IntegerRectSlabs.rect_subdivide
#print axioms ABG4.IntegerRectSlabs.rect_chains
#print axioms ABG4.IntegerRectSlabs.periodic_rect_graph
#print axioms ABG4.PeriodicTensorPeano4.tensor_upper
#print axioms ABG4.R42FourthQuadrature.root_smooth_four
#print axioms ABG4.R42FourthQuadrature.density_translate
#print axioms ABG4.R42FourthQuadrature.entropy_of_fourth_boxes
#print axioms ABG4.EntropyTaylorRecurrence.coeff_mul
#print axioms ABG4.EntropyTaylorRecurrence.coeff_div_succ
#print axioms ABG4.EntropyTaylorRecurrence.coeff_log_succ
#print axioms ABG4.EntropyTaylorRecurrence.fourth_density
#print axioms ABG4.ExprAxisDerivative.H_line_fourth
#print axioms ABG4.ExprAxisDerivative.H_line_fourth_box
