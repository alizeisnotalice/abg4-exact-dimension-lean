module

public import ABG4.R42HalfMidpointBudget
public import ABG4.PointRows.Row0
public import ABG4.PointRows.Row1
public import ABG4.PointRows.Row2
public import ABG4.PointRows.Row3
public import ABG4.PointRows.Row4
public import ABG4.PointRows.Row5
public import ABG4.PointRows.Row6
public import ABG4.PointRows.Row7
public import ABG4.PointRows.Row8
public import ABG4.PointRows.Row9
public import ABG4.PointRows.Row10
public import ABG4.PointRows.Row11
public import ABG4.PointRows.Row12
public import ABG4.PointRows.Row13
public import ABG4.PointRows.Row14
public import ABG4.PointRows.Row15

@[expose] public section
namespace ABG4.R42HalfMidpointRows.Block0

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42PointRows ABG4.R42HalfMidpointBudget

def rows : ℕ → List Sample
  | 0 => Row0.samples
  | 1 => Row1.samples
  | 2 => Row2.samples
  | 3 => Row3.samples
  | 4 => Row4.samples
  | 5 => Row5.samples
  | 6 => Row6.samples
  | 7 => Row7.samples
  | 8 => Row8.samples
  | 9 => Row9.samples
  | 10 => Row10.samples
  | 11 => Row11.samples
  | 12 => Row12.samples
  | 13 => Row13.samples
  | 14 => Row14.samples
  | 15 => Row15.samples
  | _ => []

theorem checked (j : ℕ) (hj : j < 16) :
    CheckedRow (0+j) (rows j) (totals (0+j)) := by
  interval_cases j
  · have h : totals (0+0) = Row0.total := by decide +kernel
    rw [h]
    exact Row0.checked
  · have h : totals (0+1) = Row1.total := by decide +kernel
    rw [h]
    exact Row1.checked
  · have h : totals (0+2) = Row2.total := by decide +kernel
    rw [h]
    exact Row2.checked
  · have h : totals (0+3) = Row3.total := by decide +kernel
    rw [h]
    exact Row3.checked
  · have h : totals (0+4) = Row4.total := by decide +kernel
    rw [h]
    exact Row4.checked
  · have h : totals (0+5) = Row5.total := by decide +kernel
    rw [h]
    exact Row5.checked
  · have h : totals (0+6) = Row6.total := by decide +kernel
    rw [h]
    exact Row6.checked
  · have h : totals (0+7) = Row7.total := by decide +kernel
    rw [h]
    exact Row7.checked
  · have h : totals (0+8) = Row8.total := by decide +kernel
    rw [h]
    exact Row8.checked
  · have h : totals (0+9) = Row9.total := by decide +kernel
    rw [h]
    exact Row9.checked
  · have h : totals (0+10) = Row10.total := by decide +kernel
    rw [h]
    exact Row10.checked
  · have h : totals (0+11) = Row11.total := by decide +kernel
    rw [h]
    exact Row11.checked
  · have h : totals (0+12) = Row12.total := by decide +kernel
    rw [h]
    exact Row12.checked
  · have h : totals (0+13) = Row13.total := by decide +kernel
    rw [h]
    exact Row13.checked
  · have h : totals (0+14) = Row14.total := by decide +kernel
    rw [h]
    exact Row14.checked
  · have h : totals (0+15) = Row15.total := by decide +kernel
    rw [h]
    exact Row15.checked

end ABG4.R42HalfMidpointRows.Block0
