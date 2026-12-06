module

public import ABG4.R42HalfMidpointBudget
public import ABG4.PointRows.Row80
public import ABG4.PointRows.Row81
public import ABG4.PointRows.Row82
public import ABG4.PointRows.Row83
public import ABG4.PointRows.Row84
public import ABG4.PointRows.Row85
public import ABG4.PointRows.Row86
public import ABG4.PointRows.Row87
public import ABG4.PointRows.Row88
public import ABG4.PointRows.Row89
public import ABG4.PointRows.Row90
public import ABG4.PointRows.Row91
public import ABG4.PointRows.Row92
public import ABG4.PointRows.Row93
public import ABG4.PointRows.Row94
public import ABG4.PointRows.Row95

@[expose] public section
namespace ABG4.R42HalfMidpointRows.Block5

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42PointRows ABG4.R42HalfMidpointBudget

def rows : ℕ → List Sample
  | 0 => Row80.samples
  | 1 => Row81.samples
  | 2 => Row82.samples
  | 3 => Row83.samples
  | 4 => Row84.samples
  | 5 => Row85.samples
  | 6 => Row86.samples
  | 7 => Row87.samples
  | 8 => Row88.samples
  | 9 => Row89.samples
  | 10 => Row90.samples
  | 11 => Row91.samples
  | 12 => Row92.samples
  | 13 => Row93.samples
  | 14 => Row94.samples
  | 15 => Row95.samples
  | _ => []

theorem checked (j : ℕ) (hj : j < 16) :
    CheckedRow (80+j) (rows j) (totals (80+j)) := by
  interval_cases j
  · have h : totals (80+0) = Row80.total := by decide +kernel
    rw [h]
    exact Row80.checked
  · have h : totals (80+1) = Row81.total := by decide +kernel
    rw [h]
    exact Row81.checked
  · have h : totals (80+2) = Row82.total := by decide +kernel
    rw [h]
    exact Row82.checked
  · have h : totals (80+3) = Row83.total := by decide +kernel
    rw [h]
    exact Row83.checked
  · have h : totals (80+4) = Row84.total := by decide +kernel
    rw [h]
    exact Row84.checked
  · have h : totals (80+5) = Row85.total := by decide +kernel
    rw [h]
    exact Row85.checked
  · have h : totals (80+6) = Row86.total := by decide +kernel
    rw [h]
    exact Row86.checked
  · have h : totals (80+7) = Row87.total := by decide +kernel
    rw [h]
    exact Row87.checked
  · have h : totals (80+8) = Row88.total := by decide +kernel
    rw [h]
    exact Row88.checked
  · have h : totals (80+9) = Row89.total := by decide +kernel
    rw [h]
    exact Row89.checked
  · have h : totals (80+10) = Row90.total := by decide +kernel
    rw [h]
    exact Row90.checked
  · have h : totals (80+11) = Row91.total := by decide +kernel
    rw [h]
    exact Row91.checked
  · have h : totals (80+12) = Row92.total := by decide +kernel
    rw [h]
    exact Row92.checked
  · have h : totals (80+13) = Row93.total := by decide +kernel
    rw [h]
    exact Row93.checked
  · have h : totals (80+14) = Row94.total := by decide +kernel
    rw [h]
    exact Row94.checked
  · have h : totals (80+15) = Row95.total := by decide +kernel
    rw [h]
    exact Row95.checked

end ABG4.R42HalfMidpointRows.Block5
