module

public import ABG4.R42QuarterParent

@[expose] public section
namespace ABG4.R42QuarterParent

open ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42RowCache ABG4.FixedR42Parent
  ABG4.FixedR42ParentGraph ABG4.RowReplay

/-- A usable receipt slot is tied to its literal parent index. -/
structure CertifiedRepresentative (r : ParentIndex) where
  candidate : Candidate
  boxes : Fixed precision × Fixed precision
  index : candidate.cell.i = r.1 ∧ candidate.cell.j = r.2
  checked : CheckedCell candidate boxes

/-- Instantiate a representative directly from the checked batch lemma.
This applies to an inherited half-grid chunk or a fresh sparse chunk. -/
def CertifiedRepresentative.ofBatch {r : ParentIndex}
    {entries : List (Candidate × (Fixed precision × Fixed precision))}
    (check : ∀ b ∈ entries, CheckedCell b.1 b.2) {entry : Candidate × (Fixed precision × Fixed precision)}
    (hEntry : entry ∈ entries) (hIndex : entry.1.cell.i = r.1 ∧ entry.1.cell.j = r.2) :
    CertifiedRepresentative r :=
  ⟨entry.1,entry.2,hIndex,check entry hEntry⟩

/-- The noncanonical entries of a merged table are irrelevant to every
representative-certified lookup. -/
def representativeCandidate (lookup : ∀ r, Canonical r → CertifiedRepresentative r)
    (fallback : Candidate) (r : ParentIndex) : Candidate :=
  if h : Canonical r then (lookup r h).candidate else fallback

def representativeBoxes (lookup : ∀ r, Canonical r → CertifiedRepresentative r)
    (fallback : Fixed precision × Fixed precision) (r : ParentIndex) : Fixed precision × Fixed precision :=
  if h : Canonical r then (lookup r h).boxes else fallback

theorem representativeCandidate_index (lookup : ∀ r, Canonical r → CertifiedRepresentative r)
    (fallback : Candidate) {r : ParentIndex} (hr : Canonical r) :
    (representativeCandidate lookup fallback r).cell.i = r.1 ∧
      (representativeCandidate lookup fallback r).cell.j = r.2 := by
  simpa [representativeCandidate,hr] using (lookup r hr).index

theorem representativeCandidate_checked (lookup : ∀ r, Canonical r → CertifiedRepresentative r)
    (fallback : Candidate) (fallbackBoxes : Fixed precision × Fixed precision)
    {r : ParentIndex} (hr : Canonical r) :
    CheckedCell (representativeCandidate lookup fallback r) (representativeBoxes lookup fallbackBoxes r) := by
  simpa [representativeCandidate,representativeBoxes,hr] using (lookup r hr).checked

/-- Merge by indexed receipt evidence. Geometry and fourth proofs for
noncanonical cells are never required by this constructor. -/
def parentGuardsOfReceipts (lookup : ∀ r, Canonical r → CertifiedRepresentative r)
    (fallback : Candidate) (fallbackBoxes : Fixed precision × Fixed precision)
    (hh : ∀ i < 128, ∀ j < 128,
      ShareGuard (representativeCandidate lookup fallback (representative (i,j)))
        (representativeCandidate lookup fallback (representative (i,(j+1)%128))))
    (hv : ∀ i < 128, ∀ j < 128,
      ShareGuard (representativeCandidate lookup fallback (representative (i,j)))
        (representativeCandidate lookup fallback (representative ((i+1)%128,j)))) :
    ParentGuards :=
  ⟨representativeCandidate lookup fallback,representativeBoxes lookup fallbackBoxes,
    fun _ hr => representativeCandidate_index lookup fallback hr,
    fun _ hr => representativeCandidate_checked lookup fallback fallbackBoxes hr,hh,hv⟩

#print axioms representativeCandidate_checked
#print axioms parentGuardsOfReceipts

end ABG4.R42QuarterParent
