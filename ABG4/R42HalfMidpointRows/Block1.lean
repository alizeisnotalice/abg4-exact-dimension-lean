module

public import ABG4.R42HalfMidpointBudget
public import ABG4.PointRows.Row16
public import ABG4.PointRows.Row17
public import ABG4.PointRows.Row18
public import ABG4.PointRows.Row19
public import ABG4.PointRows.Row20
public import ABG4.PointRows.Row21
public import ABG4.PointRows.Row22
public import ABG4.PointRows.Row23
public import ABG4.PointRows.Row24
public import ABG4.PointRows.Row25
public import ABG4.PointRows.Row26
public import ABG4.PointRows.Row27
public import ABG4.PointRows.Row28
public import ABG4.PointRows.Row29
public import ABG4.PointRows.Row30
public import ABG4.PointRows.Row31

@[expose] public section
namespace ABG4.R42HalfMidpointRows.Block1

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42PointRows ABG4.R42HalfMidpointBudget

def rows : ℕ → List Sample
  | 0 => Row16.samples
  | 1 => Row17.samples
  | 2 => Row18.samples
  | 3 => Row19.samples
  | 4 => Row20.samples
  | 5 => Row21.samples
  | 6 => Row22.samples
  | 7 => Row23.samples
  | 8 => Row24.samples
  | 9 => Row25.samples
  | 10 => Row26.samples
  | 11 => Row27.samples
  | 12 => Row28.samples
  | 13 => Row29.samples
  | 14 => Row30.samples
  | 15 => Row31.samples
  | _ => []

theorem checked (j : ℕ) (hj : j < 16) :
    CheckedRow (16+j) (rows j) (totals (16+j)) := by
  interval_cases j
  · have h : totals (16+0) = Row16.total := by decide +kernel
    rw [h]
    exact Row16.checked
  · have h : totals (16+1) = Row17.total := by decide +kernel
    rw [h]
    exact Row17.checked
  · have h : totals (16+2) = Row18.total := by decide +kernel
    rw [h]
    exact Row18.checked
  · have h : totals (16+3) = Row19.total := by decide +kernel
    rw [h]
    exact Row19.checked
  · have h : totals (16+4) = Row20.total := by decide +kernel
    rw [h]
    exact Row20.checked
  · have h : totals (16+5) = Row21.total := by decide +kernel
    rw [h]
    exact Row21.checked
  · have h : totals (16+6) = Row22.total := by decide +kernel
    rw [h]
    exact Row22.checked
  · have h : totals (16+7) = Row23.total := by decide +kernel
    rw [h]
    exact Row23.checked
  · have h : totals (16+8) = Row24.total := by decide +kernel
    rw [h]
    exact Row24.checked
  · have h : totals (16+9) = Row25.total := by decide +kernel
    rw [h]
    exact Row25.checked
  · have h : totals (16+10) = Row26.total := by decide +kernel
    rw [h]
    exact Row26.checked
  · have h : totals (16+11) = Row27.total := by decide +kernel
    rw [h]
    exact Row27.checked
  · have h : totals (16+12) = Row28.total := by decide +kernel
    rw [h]
    exact Row28.checked
  · have h : totals (16+13) = Row29.total := by decide +kernel
    rw [h]
    exact Row29.checked
  · have h : totals (16+14) = Row30.total := by decide +kernel
    rw [h]
    exact Row30.checked
  · have h : totals (16+15) = Row31.total := by decide +kernel
    rw [h]
    exact Row31.checked

end ABG4.R42HalfMidpointRows.Block1
