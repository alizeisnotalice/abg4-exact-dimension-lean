module

public import ABG4.FixedCenterReplay
public import ABG4.RowReplayPairData

@[expose] public section
namespace ABG4.FixedCenterReplayPair
open ABG4.FixedCenterReplay ABG4.RowReplayPair ABG4.RowReplay ABG4.ModalPartialJet
  ABG4.DyadicInterval ABG4.RealInterval ABG4.PeriodicInterval

def fixedModel (b : Bool) (a : Index) : Box :=
  let d := proposal b
  let atCenter := point (q48 d.z)
  let E := fun m => fromBox precision (E₀ b m)
  let R := fun m => fromBox precision (sqrtNatBox precision m).neg
  let A := fun m => fixedPoint precision (weightQ m)
  let cos := fun k => fromBox precision (cosCache (PhaseTable.rawIndex d.i d.j k))
  let sin := fun k => fromBox precision (sinCache (PhaseTable.rawIndex d.i d.j k))
  (centerFixed atCenter E R A cos sin a).toBox

/-- If the reassociation rounds just outside the original endpoint, allow one
unit on each side at the declared reflection precision. -/
def coverMargin (d : Box) : Box := d.widen (q48 1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem fixed_jet_cache_checks (b : Bool) :
    ∀ t ∈ jetData b, covers (coverMargin t.2) (fixedModel b t.1) := by
  cases b <;> decide +kernel

end ABG4.FixedCenterReplayPair
