module

public import SlopeAcceleration.R42FastQuarterSlope

@[expose] public section

namespace ABG4.R42QuarterTrace

open ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42Center ABG4.FixedR42RowCache
  ABG4.ModalPartialJet ABG4.RowReplay ABG4.R42AdaptiveSlopeReplay ABG4.R42CatalogAssembly
  ABG4.R42FastQuarterSlope ABG4.IntBilinearReplay

def traceKeys : List Index :=
  ((geometryKeys zero ++ geometryKeys eU ++ geometryKeys eV ++ geometryKeys eZ).eraseDups)

def jetAt (n : ℕ) (c : Candidate) (a : Index) : Fixed precision :=
  match c.jet.find? (fun t => decide (t.1 = a)) with
  | some t => t.2
  | none => jetWith (scaledCharacter n c.cell.i c.cell.j) c.cell.z (shellAt c.centerExp) a

def guard (n : ℕ) (c : Candidate) : Prop :=
  ExpGuard c.centerExp c.cell.z ∧ ExpGuard c.lowerExp c.cell.lo ∧
  ∀ t ∈ c.jet, Suggested c.cell.z t.1
      (fun m => momentFixed (scaledCharacter n c.cell.i c.cell.j) m (t.1.u,t.1.v))
      (fun m => heightFixed (shellAt c.centerExp) m t.1.z) t.2

instance (n : ℕ) (c : Candidate) : Decidable (guard n c) := by
  unfold guard
  infer_instance

theorem jetAt_sound (n : ℕ) (c : Candidate) (hz : 0 ≤ c.cell.z) (hc : guard n c) (a : Index) :
    (jetAt n c a).Has (raw a (leafCenter n c.cell.i c.cell.j) (q48 c.cell.z : ℝ)) := by
  have hM (a : Index) (m : ℕ) (hm : m ∈ shellList) :=
    momentFixed_sound hm (fun k _ => scaledCharacter_sound n c.cell.i c.cell.j k) (a.u,a.v)
  have hF (a : Index) (m : ℕ) (hm : m ∈ shellList) :=
    heightFixed_sound hm (expGuard_sound hz hc.1 m hm) a.z
  unfold jetAt
  split
  · rename_i t ht
    have hkey : t.1 = a := of_decide_eq_true
      (List.find?_some (p := fun r : Index × Fixed precision => decide (r.1=a)) ht)
    rw [← hkey]
    exact suggested_sound (hc.2.2 t (List.mem_of_find?_eq_some ht)) (hM t.1) (hF t.1)
  · exact suggested_sound (round_covers shellList _ _ _) (hM a) (hF a)

def accepted (n : ℕ) (c : Candidate) : Prop :=
  R42FastQuarterSlope.AcceptsWith n c.cell (jetAt n c) (shellAt c.lowerExp)

instance (n : ℕ) (c : Candidate) : Decidable (accepted n c) := by
  unfold accepted
  infer_instance

noncomputable def leaf (n : ℕ) (c : Candidate) (hn : 0 < n)
    (hc : guard n c) (h : accepted n c) : SlopeLeaf n c.cell.i c.cell.j :=
  leafWith n c.cell hn (jetAt n c) (shellAt c.lowerExp)
    (fun hz => jetAt_sound n c hz hc) (fun hl => expGuard_sound hl hc.2.1) h

def propose (n : ℕ) (d : Proposal) : Candidate :=
  let E := shellList.map (decay d.z)
  let L := shellList.map (decay d.lo)
  let jet := traceKeys.map fun a => (a, jetWith (scaledCharacter n d.i d.j) d.z (shellAt E) a)
  ⟨d,E,L,jet⟩

#print axioms ABG4.R42QuarterTrace.leaf

end ABG4.R42QuarterTrace
