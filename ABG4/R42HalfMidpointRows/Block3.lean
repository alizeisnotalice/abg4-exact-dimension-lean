module

public import ABG4.R42HalfMidpointBudget
public import ABG4.PointRows.Row48
public import ABG4.PointRows.Row49
public import ABG4.PointRows.Row50
public import ABG4.PointRows.Row51
public import ABG4.PointRows.Row52
public import ABG4.PointRows.Row53
public import ABG4.PointRows.Row54
public import ABG4.PointRows.Row55
public import ABG4.PointRows.Row56
public import ABG4.PointRows.Row57
public import ABG4.PointRows.Row58
public import ABG4.PointRows.Row59
public import ABG4.PointRows.Row60
public import ABG4.PointRows.Row61
public import ABG4.PointRows.Row62
public import ABG4.PointRows.Row63

@[expose] public section
namespace ABG4.R42HalfMidpointRows.Block3

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42PointRows ABG4.R42HalfMidpointBudget

def rows : ℕ → List Sample
  | 0 => Row48.samples
  | 1 => Row49.samples
  | 2 => Row50.samples
  | 3 => Row51.samples
  | 4 => Row52.samples
  | 5 => Row53.samples
  | 6 => Row54.samples
  | 7 => Row55.samples
  | 8 => Row56.samples
  | 9 => Row57.samples
  | 10 => Row58.samples
  | 11 => Row59.samples
  | 12 => Row60.samples
  | 13 => Row61.samples
  | 14 => Row62.samples
  | 15 => Row63.samples
  | _ => []

theorem checked (j : ℕ) (hj : j < 16) :
    CheckedRow (48+j) (rows j) (totals (48+j)) := by
  interval_cases j
  · have h : totals (48+0) = Row48.total := by decide +kernel
    rw [h]
    exact Row48.checked
  · have h : totals (48+1) = Row49.total := by decide +kernel
    rw [h]
    exact Row49.checked
  · have h : totals (48+2) = Row50.total := by decide +kernel
    rw [h]
    exact Row50.checked
  · have h : totals (48+3) = Row51.total := by decide +kernel
    rw [h]
    exact Row51.checked
  · have h : totals (48+4) = Row52.total := by decide +kernel
    rw [h]
    exact Row52.checked
  · have h : totals (48+5) = Row53.total := by decide +kernel
    rw [h]
    exact Row53.checked
  · have h : totals (48+6) = Row54.total := by decide +kernel
    rw [h]
    exact Row54.checked
  · have h : totals (48+7) = Row55.total := by decide +kernel
    rw [h]
    exact Row55.checked
  · have h : totals (48+8) = Row56.total := by decide +kernel
    rw [h]
    exact Row56.checked
  · have h : totals (48+9) = Row57.total := by decide +kernel
    rw [h]
    exact Row57.checked
  · have h : totals (48+10) = Row58.total := by decide +kernel
    rw [h]
    exact Row58.checked
  · have h : totals (48+11) = Row59.total := by decide +kernel
    rw [h]
    exact Row59.checked
  · have h : totals (48+12) = Row60.total := by decide +kernel
    rw [h]
    exact Row60.checked
  · have h : totals (48+13) = Row61.total := by decide +kernel
    rw [h]
    exact Row61.checked
  · have h : totals (48+14) = Row62.total := by decide +kernel
    rw [h]
    exact Row62.checked
  · have h : totals (48+15) = Row63.total := by decide +kernel
    rw [h]
    exact Row63.checked

end ABG4.R42HalfMidpointRows.Block3
