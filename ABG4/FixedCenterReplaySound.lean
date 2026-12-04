module

public import ABG4.FixedCenterReplayPair
public import ABG4.RowReplayPair

@[expose] public section
namespace ABG4.FixedCenterReplayPair
open Finset
open ABG4.FixedCenterReplay ABG4.RowReplayPair ABG4.RowReplay ABG4.ModalPartialJet
  ABG4.DyadicInterval ABG4.RealInterval ABG4.Periodic ABG4.PeriodicInterval

/-- The benchmark evaluator still computes the actual R42 center jet. Only
the enclosure order and integer arithmetic used to compute its bounds change. -/
theorem fixedModel_sound (b : Bool) (a : Index) :
    (fixedModel b a).Has (raw a (gridCenter (proposal b).i (proposal b).j) (q48 (proposal b).z)) := by
  let d := proposal b
  unfold fixedModel
  apply Fixed.toBox_sound
  apply centerFixed_sound (point_sound (q48 d.z))
  · intro m hm
    exact fromBox_sound precision (covers_sound
      (cache_covers (centerData b) (expModel d.z) (center_exp_checks b) m)
      (expModel_sound d.z (center_exp_ok b) m hm))
  · intro m _
    exact fromBox_sound precision (Box.neg_sound (sqrtNatBox_sound precision m))
  · intro m _
    simpa only [weightQ_eq] using fixedPoint_sound precision (weightQ m)
  · intro m _ k _
    let n := PhaseTable.rawIndex d.i d.j k
    have H := PhaseTable.gridTrig_sound precision d.i d.j k
    exact ⟨fromBox_sound precision (covers_sound (cache_covers cosData cosModel cosine_cache_checks n)
        (Fixed.toBox_sound H.1)),
      fromBox_sound precision (covers_sound (cache_covers sinData sinModel sine_cache_checks n)
        (Fixed.toBox_sound H.2))⟩

theorem fixed_jet_entry_sound (b : Bool) (t : Index × Box) (ht : t ∈ jetData b) :
    (coverMargin t.2).Has
      (raw t.1 (gridCenter (proposal b).i (proposal b).j) (q48 (proposal b).z)) :=
  covers_sound (fixed_jet_cache_checks b t ht) (fixedModel_sound b t.1)

end ABG4.FixedCenterReplayPair
