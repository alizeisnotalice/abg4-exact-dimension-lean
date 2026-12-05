module

public import ABG4.ShellMomentReplay
public import ABG4.QuantizedHeightExpPair

@[expose] public section

namespace ABG4.ShellMomentPairModel
open ABG4.RowReplayPair ABG4.RowReplay ABG4.RealInterval ABG4.DyadicInterval
  ABG4.PeriodicInterval ABG4.QuantizedHeightExpPair ABG4.ShellMomentReplay

abbrev MomentKey := ℕ × HorizontalOrder
abbrev FactorKey := ℕ × ℕ

def momentModel (b : Bool) (s : MomentKey) : Fixed precision :=
  let d := proposal b
  fixedMoment (fun k => fromBox precision (cosCache (PhaseTable.rawIndex d.i d.j k)))
    (fun k => fromBox precision (sinCache (PhaseTable.rawIndex d.i d.j k))) s.1 s.2

def factorModel (b : Bool) (s : FactorKey) : Fixed precision :=
  fixedHeightFactor (fun m => fixedPoint precision (weightQ m))
    (fun m => fromBox precision (E₀ b m)) rateInput s.1 s.2

def cache {α : Type} [DecidableEq α] (model : α → Fixed precision)
    (T : List (α × Fixed precision)) (key : α) : Fixed precision :=
  match T.find? (fun t => decide (t.1 = key)) with
  | some t => t.2
  | none => model key

theorem cache_eq {α : Type} [DecidableEq α] (model : α → Fixed precision)
    (T : List (α × Fixed precision)) (hT : ∀ t ∈ T, t.2 = model t.1) (key : α) :
    cache model T key = model key := by
  unfold cache
  split
  · rename_i t ht
    have h : t.1 = key := of_decide_eq_true
      (List.find?_some (p := fun r : α × Fixed precision => decide (r.1=key)) ht)
    simpa only [h] using hT t (List.mem_of_find?_eq_some ht)
  · rfl

end ABG4.ShellMomentPairModel
