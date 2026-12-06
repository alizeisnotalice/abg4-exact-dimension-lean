module

public import ABG4.R42HalfMidpointBudget
public import ABG4.PointRows.Row112
public import ABG4.PointRows.Row113
public import ABG4.PointRows.Row114
public import ABG4.PointRows.Row115
public import ABG4.PointRows.Row116
public import ABG4.PointRows.Row117
public import ABG4.PointRows.Row118
public import ABG4.PointRows.Row119
public import ABG4.PointRows.Row120
public import ABG4.PointRows.Row121
public import ABG4.PointRows.Row122
public import ABG4.PointRows.Row123
public import ABG4.PointRows.Row124
public import ABG4.PointRows.Row125
public import ABG4.PointRows.Row126
public import ABG4.PointRows.Row127

@[expose] public section
namespace ABG4.R42HalfMidpointRows.Block7

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42PointRows ABG4.R42HalfMidpointBudget

def rows : ℕ → List Sample
  | 0 => Row112.samples
  | 1 => Row113.samples
  | 2 => Row114.samples
  | 3 => Row115.samples
  | 4 => Row116.samples
  | 5 => Row117.samples
  | 6 => Row118.samples
  | 7 => Row119.samples
  | 8 => Row120.samples
  | 9 => Row121.samples
  | 10 => Row122.samples
  | 11 => Row123.samples
  | 12 => Row124.samples
  | 13 => Row125.samples
  | 14 => Row126.samples
  | 15 => Row127.samples
  | _ => []

theorem checked (j : ℕ) (hj : j < 16) :
    CheckedRow (112+j) (rows j) (totals (112+j)) := by
  interval_cases j
  · have h : totals (112+0) = Row112.total := by decide +kernel
    rw [h]
    exact Row112.checked
  · have h : totals (112+1) = Row113.total := by decide +kernel
    rw [h]
    exact Row113.checked
  · have h : totals (112+2) = Row114.total := by decide +kernel
    rw [h]
    exact Row114.checked
  · have h : totals (112+3) = Row115.total := by decide +kernel
    rw [h]
    exact Row115.checked
  · have h : totals (112+4) = Row116.total := by decide +kernel
    rw [h]
    exact Row116.checked
  · have h : totals (112+5) = Row117.total := by decide +kernel
    rw [h]
    exact Row117.checked
  · have h : totals (112+6) = Row118.total := by decide +kernel
    rw [h]
    exact Row118.checked
  · have h : totals (112+7) = Row119.total := by decide +kernel
    rw [h]
    exact Row119.checked
  · have h : totals (112+8) = Row120.total := by decide +kernel
    rw [h]
    exact Row120.checked
  · have h : totals (112+9) = Row121.total := by decide +kernel
    rw [h]
    exact Row121.checked
  · have h : totals (112+10) = Row122.total := by decide +kernel
    rw [h]
    exact Row122.checked
  · have h : totals (112+11) = Row123.total := by decide +kernel
    rw [h]
    exact Row123.checked
  · have h : totals (112+12) = Row124.total := by decide +kernel
    rw [h]
    exact Row124.checked
  · have h : totals (112+13) = Row125.total := by decide +kernel
    rw [h]
    exact Row125.checked
  · have h : totals (112+14) = Row126.total := by decide +kernel
    rw [h]
    exact Row126.checked
  · have h : totals (112+15) = Row127.total := by decide +kernel
    rw [h]
    exact Row127.checked

end ABG4.R42HalfMidpointRows.Block7
