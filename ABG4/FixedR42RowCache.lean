module

public import ABG4.FixedR42Center

@[expose] public section
namespace ABG4.FixedR42RowCache
open ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42Center ABG4.ModalPartialJet
  ABG4.MaterializedPhase256 ABG4.Periodic ABG4.RowReplay ABG4.FixedCharacterTable

structure Candidate where
  cell : Proposal
  centerExp : List (Fixed precision)
  lowerExp : List (Fixed precision)
  jet : List (Index × Fixed precision)

def slot : ℕ → ℕ
  | 1 => 0 | 3 => 1 | 4 => 2 | 7 => 3 | 9 => 4
  | 12 => 5 | 13 => 6 | 16 => 7 | 19 => 8 | 21 => 9
  | _ => 10

def shellAt (T : List (Fixed precision)) (m : ℕ) : Fixed precision := T.getD (slot m) zeroFixed

def FixedCovers (I J : Fixed precision) : Prop := I.lo ≤ J.lo ∧ J.hi ≤ I.hi

instance (I J : Fixed precision) : Decidable (FixedCovers I J) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem fixedCovers_sound {I J : Fixed precision} (h : FixedCovers I J) {x : ℝ} (hx : J.Has x) :
    I.Has x :=
  ⟨(by exact_mod_cast h.1 : (I.lo:ℝ) ≤ J.lo).trans hx.1,
    hx.2.trans (by exact_mod_cast h.2)⟩

def ExpGuard (T : List (Fixed precision)) (z : ℤ) : Prop :=
  ∀ m ∈ shellList, FixedCovers (shellAt T m) (decay z m)

instance (T : List (Fixed precision)) (z : ℤ) : Decidable (ExpGuard T z) := by
  unfold ExpGuard
  infer_instance

theorem expGuard_sound {T : List (Fixed precision)} {z : ℤ} (hz : 0 ≤ z) (hc : ExpGuard T z) :
    ∀ m ∈ shellList, (shellAt T m).Has (Real.exp (rate m*(q48 z : ℝ))) :=
  fun m hm => fixedCovers_sound (hc m hm) (decay_sound hz hm)

def fallback (c : Candidate) : Index → Fixed precision := centerFixed c.cell (shellAt c.centerExp)

def jetAt (c : Candidate) (a : Index) : Fixed precision :=
  match c.jet.find? (fun row => decide (row.1 = a)) with
  | some row => row.2
  | none => fallback c a

def JetGuard (c : Candidate) : Prop :=
  ∀ t ∈ c.jet, Suggested c.cell.z t.1
    (fun m => momentFixed (modesAt c.cell.i c.cell.j) m (t.1.u,t.1.v))
    (fun m => heightFixed (shellAt c.centerExp) m t.1.z) t.2

instance (c : Candidate) : Decidable (JetGuard c) := by
  unfold JetGuard
  infer_instance

theorem jetGuard_sound (c : Candidate) (hz : 0 ≤ c.cell.z)
    (hExp : ExpGuard c.centerExp c.cell.z) (hj : JetGuard c) (a : Index) :
    (jetAt c a).Has (raw a (center c.cell.i c.cell.j) (q48 c.cell.z : ℝ)) := by
  have hE := expGuard_sound hz hExp
  unfold jetAt
  split
  · rename_i t ht
    have hkey : t.1 = a := of_decide_eq_true
      (List.find?_some (p := fun r : Index × Fixed precision => decide (r.1=a)) ht)
    rw [← hkey]
    exact suggested_sound (hj t (List.mem_of_find?_eq_some ht))
      (fun m hm => gridMoment_sound c.cell.i c.cell.j m hm (t.1.u,t.1.v))
      (fun m hm => heightFixed_sound hm (hE m hm) t.1.z)
  · exact centerFixed_sound c.cell _ hE a

def geometryKeys (a : Index) : List Index :=
  [a,a.upU,a.upV,a.upZ,a.upU.upU,a.upV.upV,a.upZ.upZ,a.upU.upV,a.upU.upZ,a.upV.upZ]

def rootKeys : List Index := ((geometryKeys zero) ++ (geometryKeys eZ)).eraseDups

end ABG4.FixedR42RowCache
