module

public import ABG4.R42QuarterSlope
public import ABG4.R42AdaptiveSlopeReplay

@[expose] public section

namespace ABG4.R42SlopeLedger

open ABG4.R42CatalogAssembly ABG4.R42QuarterSlope ABG4.R42AdaptiveSlopeReplay
  ABG4.FoldedParent ABG4.FixedR42RowCache ABG4.RowReplay ABG4.Periodic
  ABG4.IntegerRectSlabs ABG4.FixedR42Parent

/-- One arithmetic proof is stored per leaf, even if sixteen finest cells
read it. Its indices are part of the checked type. -/
structure CheckedProposal (k : Fin 3) (i j : ℕ) where
  proposal : Proposal
  row : proposal.i = i
  col : proposal.j = j
  model : CharacterModel
  horizontal : HorizontalModel
  certificate : AcceptsUsing horizontal model (factor k) proposal

theorem factor_pos (k : Fin 3) : 0 < factor k := by
  fin_cases k <;> decide

noncomputable def CheckedProposal.leaf {k : Fin 3} {i j : ℕ} (P : CheckedProposal k i j) :
    SlopeLeaf (factor k) i j := by
  cases P with
  | mk d hi hj C M h =>
    subst i
    subst j
    exact checkedLeafUsing M C (factor k) d (factor_pos k) h

theorem CheckedProposal.leaf_endpoints {k : Fin 3} {i j : ℕ} (P : CheckedProposal k i j) :
    P.leaf.lo = P.proposal.lo ∧ P.leaf.hi = P.proposal.hi := by
  cases P with
  | mk d hi hj C M ha =>
    subst i
    subst j
    exact ⟨rfl,rfl⟩

abbrev Ledger := (k : Fin 3) → (i j : ℕ) → Option (CheckedProposal k i j)
abbrev Choice (i j : ℕ) := Σ k : Fin 3, CheckedProposal k (i / factor k) (j / factor k)

def tryLevel (L : Ledger) (i j : ℕ) (k : Fin 3) : Option (Choice i j) :=
  (L k (i / factor k) (j / factor k)).map fun d => ⟨k,d⟩

/-- At query time the same checked 256 or 512 leaf serves all of its finest
children. The only fallbacks are the other numerical levels. -/
def route (L : Ledger) (i j : ℕ) : Option (Choice i j) :=
  (tryLevel L i j 0).orElse fun _ => (tryLevel L i j 1).orElse fun _ => tryLevel L i j 2

theorem route_lookup {L : Ledger} {i j : ℕ} {d : Choice i j}
    (h : route L i j = some d) :
    L d.1 (i/factor d.1) (j/factor d.1) = some d.2 := by
  unfold route tryLevel at h
  cases h0 : L 0 (i/factor 0) (j/factor 0) with
  | some p =>
    simp only [h0,Option.map_some,Option.orElse_some,Option.some.injEq] at h
    cases h
    exact h0
  | none =>
    simp only [h0,Option.map_none,Option.orElse_none] at h
    cases h1 : L 1 (i/factor 1) (j/factor 1) with
    | some p =>
      simp only [h1,Option.map_some,Option.orElse_some,Option.some.injEq] at h
      cases h
      exact h1
    | none =>
      simp only [h1,Option.map_none,Option.orElse_none] at h
      cases h2 : L 2 (i/factor 2) (j/factor 2) with
      | some p =>
        simp only [h2,Option.map_some,Option.some.injEq] at h
        cases h
        exact h2
      | none => simp [h2] at h

/-- The independently checked modules are accessed by grid, row and
sixteen-column block. The chosen module checks the original leaf index. -/
def assemble (find : ℕ → ℕ → ℕ → Option Ledger) : Ledger := fun k i j =>
  (find k.val i (j/16)).bind fun read => read k i j

/-- Only the lookup and two integer coordinates are evaluated by the
atlas guard. The arithmetic leaf proposition is already proved. -/
def routeGuard (L : Ledger) (p : Candidate) (i j : ℕ) : Prop :=
  match route L i j with
  | none => False
  | some d => max p.cell.lo d.2.proposal.lo ≤ min p.cell.hi d.2.proposal.hi

instance (L : Ledger) (p : Candidate) (i j : ℕ) : Decidable (routeGuard L p i j) := by
  unfold routeGuard
  split <;> infer_instance

theorem route_exists (L : Ledger) (p : Candidate) (i j : ℕ)
    (h : routeGuard L p i j) : (route L i j).isSome := by
  unfold routeGuard at h
  split at h
  · contradiction
  · simp_all

def leafGuard (K : Catalog) {k : Fin 3} {i j : ℕ} (d : CheckedProposal k i j) : Prop :=
  let p := candidate K (i/(8/factor k)) (j/(8/factor k))
  max p.cell.lo d.proposal.lo ≤ min p.cell.hi d.proposal.hi

instance (K : Catalog) {k : Fin 3} {i j : ℕ} (d : CheckedProposal k i j) :
    Decidable (leafGuard K d) := by unfold leafGuard; infer_instance

/-- A finest lookup does not require repeating an interval comparison on
all its siblings. The exact quotient identities transport the single
overlap comparison stored on the chosen leaf. -/
theorem routeGuard_of_leaves (K : Catalog) (L : Ledger)
    (hC : ∀ i j, canonical i j → (route L i j).isSome)
    (hB : ∀ k i j (d : CheckedProposal k i j), L k i j = some d → leafGuard K d)
    (i j : ℕ) (h : canonical i j) :
    routeGuard L (candidate K (i/8) (j/8)) i j := by
  cases he : route L i j with
  | none =>
    have hc := hC i j h
    simp [he] at hc
  | some d =>
    have hb := hB _ _ _ _ (route_lookup he)
    simpa only [leafGuard,routeGuard,he,adaptive_parent_index] using hb

def selection (K : Catalog) (L : Ledger)
    (H : ∀ i j, canonical i j → routeGuard L (candidate K (i/8) (j/8)) i j)
    (i j : ℕ) (h : canonical i j) : Choice i j :=
  (route L i j).get (route_exists _ _ _ _ (H i j h))

private theorem selection_overlap (K : Catalog) (L : Ledger)
    (H : ∀ i j, canonical i j → routeGuard L (candidate K (i/8) (j/8)) i j)
    (i j : ℕ) (h : canonical i j) :
    let d := (selection K L H i j h).2.proposal
    let p := candidate K (i/8) (j/8)
    max p.cell.lo d.lo ≤ min p.cell.hi d.hi := by
  have hg := H i j h
  unfold routeGuard at hg
  split at hg
  · contradiction
  · rename_i d he
    have hsel : selection K L H i j h = d :=
      Option.get_of_eq_some (route_exists _ _ _ _ (H i j h)) he
    rw [hsel]
    exact hg

/-- Independent checked leaf blocks and an indexed guard ledger assemble
into the full real quarter-cover input. -/
noncomputable def quarterOfLedger (K : Catalog) (L : Ledger)
    (H : ∀ i j, canonical i j → routeGuard L (candidate K (i/8) (j/8)) i j) :
    QuarterCover K where
  level i j h := (selection K L H i j h).1
  leaf i j h := (selection K L H i j h).2.leaf
  overlap i j h := by
    have hE := (selection K L H i j h).2.leaf_endpoints
    simpa only [hE.1,hE.2] using selection_overlap K L H i j h

/-- The finite coverage check is split by source row. Deciding it only
traverses the directory and does not reduce the stored proof fields. -/
def coveredRow (L : Ledger) (i : ℕ) : Bool :=
  (List.range 1024).all fun j => if canonical i j then (route L i j).isSome else true

theorem coverage_of_rows (L : Ledger) (h : ∀ i < 512, coveredRow L i = true) :
    ∀ i j, canonical i j → (route L i j).isSome := by
  intro i j hij
  obtain ⟨hi,hj⟩ := canonical_indices hij
  have hj' := List.all_eq_true.mp (h i hi) j (List.mem_range.mpr hj)
  simpa only [ite_eq_left hij] using hj'

/-- Check the exact parent attachment for one finite canonical row, while
reusing the arithmetic certificates already stored by the directory. -/
def attachedRow (K : Catalog) (L : Ledger) (i : ℕ) : Bool :=
  (List.range 1024).all fun j =>
    if canonical i j then decide (routeGuard L (candidate K (i/8) (j/8)) i j) else true

theorem guards_of_rows (K : Catalog) (L : Ledger) (h : ∀ i < 512, attachedRow K L i = true) :
    ∀ i j, canonical i j → routeGuard L (candidate K (i/8) (j/8)) i j := by
  intro i j hij
  obtain ⟨hi,hj⟩ := canonical_indices hij
  have hj' := List.all_eq_true.mp (h i hi) j (List.mem_range.mpr hj)
  exact of_decide_eq_true (by simpa only [ite_eq_left hij] using hj')

/-- A directory of checked leaves, finite row coverage and one overlap
per leaf imply the unchanged strict real slope bound on the whole plane. -/
theorem slopeOfIndexedLedger (K : Catalog) (L : Ledger)
    (hRows : ∀ i < 512, coveredRow L i = true)
    (hB : ∀ k i j (d : CheckedProposal k i j), L k i j = some d → leafGuard K d)
    {T : Phase → ℝ} (hT : Continuous T) (hpos : ∀ q, 0 ≤ T q)
    (hz : ∀ q, G q (T q) = 0) (hper : ∀ q a b, T (phaseShift q a b) = T q)
    (hm : ∀ q, T (mirrorPhase q) = T q)
    (ht : FoldedHeight K T) (hV : ParentVertical K) :
    ∀ q, slopeSq q (T q) < (79/100 : ℝ)^2 :=
  slope_from_quarter K (quarterOfLedger K L (routeGuard_of_leaves K L (coverage_of_rows L hRows) hB))
    hT hpos hz hper hm ht hV

#print axioms coverage_of_rows
#print axioms guards_of_rows
#print axioms slopeOfIndexedLedger

#print axioms CheckedProposal.leaf
#print axioms quarterOfLedger

end ABG4.R42SlopeLedger

#print axioms ABG4.R42SlopeLedger.route_lookup
#print axioms ABG4.R42SlopeLedger.routeGuard_of_leaves
