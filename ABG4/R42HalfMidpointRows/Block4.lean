module

public import ABG4.R42HalfMidpointBudget
public import ABG4.PointRows.Row64
public import ABG4.PointRows.Row65
public import ABG4.PointRows.Row66
public import ABG4.PointRows.Row67
public import ABG4.PointRows.Row68
public import ABG4.PointRows.Row69
public import ABG4.PointRows.Row70
public import ABG4.PointRows.Row71
public import ABG4.PointRows.Row72
public import ABG4.PointRows.Row73
public import ABG4.PointRows.Row74
public import ABG4.PointRows.Row75
public import ABG4.PointRows.Row76
public import ABG4.PointRows.Row77
public import ABG4.PointRows.Row78
public import ABG4.PointRows.Row79

@[expose] public section
namespace ABG4.R42HalfMidpointRows.Block4

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42PointRows ABG4.R42HalfMidpointBudget

def rows : ℕ → List Sample
  | 0 => Row64.samples
  | 1 => Row65.samples
  | 2 => Row66.samples
  | 3 => Row67.samples
  | 4 => Row68.samples
  | 5 => Row69.samples
  | 6 => Row70.samples
  | 7 => Row71.samples
  | 8 => Row72.samples
  | 9 => Row73.samples
  | 10 => Row74.samples
  | 11 => Row75.samples
  | 12 => Row76.samples
  | 13 => Row77.samples
  | 14 => Row78.samples
  | 15 => Row79.samples
  | _ => []

theorem checked (j : ℕ) (hj : j < 16) :
    CheckedRow (64+j) (rows j) (totals (64+j)) := by
  interval_cases j
  · have h : totals (64+0) = Row64.total := by decide +kernel
    rw [h]
    exact Row64.checked
  · have h : totals (64+1) = Row65.total := by decide +kernel
    rw [h]
    exact Row65.checked
  · have h : totals (64+2) = Row66.total := by decide +kernel
    rw [h]
    exact Row66.checked
  · have h : totals (64+3) = Row67.total := by decide +kernel
    rw [h]
    exact Row67.checked
  · have h : totals (64+4) = Row68.total := by decide +kernel
    rw [h]
    exact Row68.checked
  · have h : totals (64+5) = Row69.total := by decide +kernel
    rw [h]
    exact Row69.checked
  · have h : totals (64+6) = Row70.total := by decide +kernel
    rw [h]
    exact Row70.checked
  · have h : totals (64+7) = Row71.total := by decide +kernel
    rw [h]
    exact Row71.checked
  · have h : totals (64+8) = Row72.total := by decide +kernel
    rw [h]
    exact Row72.checked
  · have h : totals (64+9) = Row73.total := by decide +kernel
    rw [h]
    exact Row73.checked
  · have h : totals (64+10) = Row74.total := by decide +kernel
    rw [h]
    exact Row74.checked
  · have h : totals (64+11) = Row75.total := by decide +kernel
    rw [h]
    exact Row75.checked
  · have h : totals (64+12) = Row76.total := by decide +kernel
    rw [h]
    exact Row76.checked
  · have h : totals (64+13) = Row77.total := by decide +kernel
    rw [h]
    exact Row77.checked
  · have h : totals (64+14) = Row78.total := by decide +kernel
    rw [h]
    exact Row78.checked
  · have h : totals (64+15) = Row79.total := by decide +kernel
    rw [h]
    exact Row79.checked

end ABG4.R42HalfMidpointRows.Block4
