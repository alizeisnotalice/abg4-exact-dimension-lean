module

public import ABG4.QuantizedHeightExp
public import ABG4.RowReplayPairData

@[expose] public section
namespace ABG4.QuantizedHeightExpPair
open ABG4.QuantizedHeightExp ABG4.RowReplayPair ABG4.RowReplay
  ABG4.RealInterval ABG4.DyadicInterval ABG4.ModalPartialJet ABG4.Periodic

def rateInput (m : ℕ) : Fixed precision := fromBox precision (sqrtNatBox precision m).neg

theorem rateInput_sound (m : ℕ) : (rateInput m).Has (rate m) :=
  fromBox_sound precision (Box.neg_sound (sqrtNatBox_sound precision m))

def quantizedModel (z : ℤ) (m : ℕ) : Box :=
  (quantizedExp (rateInput m) (q48 z)).toBox

theorem quantizedModel_sound {z : ℤ} (hz : 0 ≤ z) (m : ℕ) (hm : m ∈ shells) :
    (quantizedModel z m).Has (Real.exp (rate m*(q48 z:ℝ))) := by
  have hm' : m ≤ 64 := by simp [shells] at hm; omega
  have hp : 0 ≤ q48 z := by
    unfold q48
    positivity
  exact Fixed.toBox_sound (quantizedExp_sound (rateInput_sound m) (rate_abs_le_eight m hm') hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem center_exp_checks (b : Bool) : ∀ t ∈ centerData b,
    covers t.2 (quantizedModel (proposal b).z t.1) := by
  cases b <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem lower_exp_checks (b : Bool) : ∀ t ∈ lowerData b,
    covers t.2 (quantizedModel (proposal b).lo t.1) := by
  cases b <;> decide +kernel

end ABG4.QuantizedHeightExpPair
