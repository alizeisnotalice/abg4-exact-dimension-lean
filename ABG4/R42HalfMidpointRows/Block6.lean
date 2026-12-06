module

public import ABG4.R42HalfMidpointBudget
public import ABG4.PointRows.Row96
public import ABG4.PointRows.Row97
public import ABG4.PointRows.Row98
public import ABG4.PointRows.Row99
public import ABG4.PointRows.Row100
public import ABG4.PointRows.Row101
public import ABG4.PointRows.Row102
public import ABG4.PointRows.Row103
public import ABG4.PointRows.Row104
public import ABG4.PointRows.Row105
public import ABG4.PointRows.Row106
public import ABG4.PointRows.Row107
public import ABG4.PointRows.Row108
public import ABG4.PointRows.Row109
public import ABG4.PointRows.Row110
public import ABG4.PointRows.Row111

@[expose] public section
namespace ABG4.R42HalfMidpointRows.Block6

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42PointRows ABG4.R42HalfMidpointBudget

def rows : ℕ → List Sample
  | 0 => Row96.samples
  | 1 => Row97.samples
  | 2 => Row98.samples
  | 3 => Row99.samples
  | 4 => Row100.samples
  | 5 => Row101.samples
  | 6 => Row102.samples
  | 7 => Row103.samples
  | 8 => Row104.samples
  | 9 => Row105.samples
  | 10 => Row106.samples
  | 11 => Row107.samples
  | 12 => Row108.samples
  | 13 => Row109.samples
  | 14 => Row110.samples
  | 15 => Row111.samples
  | _ => []

theorem checked (j : ℕ) (hj : j < 16) :
    CheckedRow (96+j) (rows j) (totals (96+j)) := by
  interval_cases j
  · have h : totals (96+0) = Row96.total := by decide +kernel
    rw [h]
    exact Row96.checked
  · have h : totals (96+1) = Row97.total := by decide +kernel
    rw [h]
    exact Row97.checked
  · have h : totals (96+2) = Row98.total := by decide +kernel
    rw [h]
    exact Row98.checked
  · have h : totals (96+3) = Row99.total := by decide +kernel
    rw [h]
    exact Row99.checked
  · have h : totals (96+4) = Row100.total := by decide +kernel
    rw [h]
    exact Row100.checked
  · have h : totals (96+5) = Row101.total := by decide +kernel
    rw [h]
    exact Row101.checked
  · have h : totals (96+6) = Row102.total := by decide +kernel
    rw [h]
    exact Row102.checked
  · have h : totals (96+7) = Row103.total := by decide +kernel
    rw [h]
    exact Row103.checked
  · have h : totals (96+8) = Row104.total := by decide +kernel
    rw [h]
    exact Row104.checked
  · have h : totals (96+9) = Row105.total := by decide +kernel
    rw [h]
    exact Row105.checked
  · have h : totals (96+10) = Row106.total := by decide +kernel
    rw [h]
    exact Row106.checked
  · have h : totals (96+11) = Row107.total := by decide +kernel
    rw [h]
    exact Row107.checked
  · have h : totals (96+12) = Row108.total := by decide +kernel
    rw [h]
    exact Row108.checked
  · have h : totals (96+13) = Row109.total := by decide +kernel
    rw [h]
    exact Row109.checked
  · have h : totals (96+14) = Row110.total := by decide +kernel
    rw [h]
    exact Row110.checked
  · have h : totals (96+15) = Row111.total := by decide +kernel
    rw [h]
    exact Row111.checked

end ABG4.R42HalfMidpointRows.Block6
