module

public import ABG4.FixedR42ParentMirror

@[expose] public section
namespace ABG4.FixedR42Parent

open ABG4.FixedR42ParentGraph ABG4.FixedR42RowCache

private theorem share_symm {a b : Candidate} (h : ShareGuard a b) : ShareGuard b a := by
  simpa only [ShareGuard, max_comm, min_comm] using h

private theorem mirror_next {j : ℕ} (hj : j < 128) :
    (127-(j+1)%128+1)%128 = 127-j := by
  by_cases he : j = 127
  · subst j
    decide
  · have hj' : j+1 < 128 := by omega
    rw [Nat.mod_eq_of_lt hj', Nat.mod_eq_of_lt (by omega : 127-(j+1)+1 < 128)]
    omega

/-- The 64 source rows require their cyclic horizontal edges, the 63 ordinary
vertical comparisons, and the two reflected seams at the top and bottom. -/
theorem folded_edges_of_half (p : ℕ → ℕ → Candidate)
    (hh : ∀ i < 64, ∀ j < 128, ShareGuard (p i j) (p i ((j+1)%128)))
    (hv : ∀ i < 63, ∀ j < 128, ShareGuard (p i j) (p (i+1) j))
    (hfirst : ∀ j < 128, ShareGuard (p 0 j) (p 0 (127-j)))
    (hlast : ∀ j < 128, ShareGuard (p 63 j) (p 63 (127-j))) :
    (∀ i < 128, ∀ j < 128, ShareGuard (foldedCandidate p i j)
      (foldedCandidate p i ((j+1)%128))) ∧
    (∀ i < 128, ∀ j < 128, ShareGuard (foldedCandidate p i j)
      (foldedCandidate p ((i+1)%128) j)) := by
  constructor
  · intro i hi j hj
    by_cases h : i < 64
    · simpa only [foldedCandidate,foldParentRow,ite_eq_left h] using hh i h j hj
    · have hi' : 127-i < 64 := by omega
      have hj' : 127-(j+1)%128 < 128 := by omega
      have h' := share_symm (hh (127-i) hi' (127-(j+1)%128) hj')
      rw [mirror_next hj] at h'
      simpa only [foldedCandidate,foldParentRow,ite_eq_right h] using h'
  · intro i hi j hj
    by_cases h0 : i < 63
    · have hn : (i+1)%128 = i+1 := Nat.mod_eq_of_lt (by omega)
      have hi' : i < 64 := by omega
      have hn' : i+1 < 64 := by omega
      simpa only [hn,foldedCandidate,foldParentRow,ite_eq_left hi',ite_eq_left hn'] using hv i h0 j hj
    · by_cases h1 : i = 63
      · subst i
        simpa only [foldedCandidate,foldParentRow,show 63 < 64 by decide,
          show ((63+1)%128 : ℕ) = 64 by decide, if_true,
          show ¬ (64 : ℕ) < 64 by decide, if_false,
          show (127-64 : ℕ) = 63 by decide] using hlast j hj
      · by_cases h2 : i = 127
        · subst i
          simpa only [foldedCandidate,foldParentRow,show ¬ (127 : ℕ) < 64 by decide,
            show ((127+1)%128 : ℕ) = 0 by decide, if_false,
            show (0 : ℕ) < 64 by decide, if_true,
            show (127-127 : ℕ) = 0 by decide] using share_symm (hfirst j hj)
        · have hi' : ¬ i < 64 := by omega
          have hn' : ¬ i+1 < 64 := by omega
          have hh' : 127-(i+1) < 63 := by omega
          have hj' : 127-j < 128 := by omega
          have hn : (i+1)%128 = i+1 := Nat.mod_eq_of_lt (by omega)
          have hex : 127-(i+1)+1 = 127-i := by omega
          have hb := share_symm (hv (127-(i+1)) hh' (127-j) hj')
          rw [hex] at hb
          simpa only [hn,foldedCandidate,foldParentRow,ite_eq_right hi',ite_eq_right hn'] using hb

#print axioms folded_edges_of_half

end ABG4.FixedR42Parent
