module

public import ABG4.R42HalfMidpointBudget
public import ABG4.PointRows.Row32
public import ABG4.PointRows.Row33
public import ABG4.PointRows.Row34
public import ABG4.PointRows.Row35
public import ABG4.PointRows.Row36
public import ABG4.PointRows.Row37
public import ABG4.PointRows.Row38
public import ABG4.PointRows.Row39
public import ABG4.PointRows.Row40
public import ABG4.PointRows.Row41
public import ABG4.PointRows.Row42
public import ABG4.PointRows.Row43
public import ABG4.PointRows.Row44
public import ABG4.PointRows.Row45
public import ABG4.PointRows.Row46
public import ABG4.PointRows.Row47

@[expose] public section
namespace ABG4.R42HalfMidpointRows.Block2

set_option maxRecDepth 30000
set_option maxHeartbeats 0

open ABG4.R42PointRows ABG4.R42HalfMidpointBudget

def rows : ℕ → List Sample
  | 0 => Row32.samples
  | 1 => Row33.samples
  | 2 => Row34.samples
  | 3 => Row35.samples
  | 4 => Row36.samples
  | 5 => Row37.samples
  | 6 => Row38.samples
  | 7 => Row39.samples
  | 8 => Row40.samples
  | 9 => Row41.samples
  | 10 => Row42.samples
  | 11 => Row43.samples
  | 12 => Row44.samples
  | 13 => Row45.samples
  | 14 => Row46.samples
  | 15 => Row47.samples
  | _ => []

theorem checked (j : ℕ) (hj : j < 16) :
    CheckedRow (32+j) (rows j) (totals (32+j)) := by
  interval_cases j
  · have h : totals (32+0) = Row32.total := by decide +kernel
    rw [h]
    exact Row32.checked
  · have h : totals (32+1) = Row33.total := by decide +kernel
    rw [h]
    exact Row33.checked
  · have h : totals (32+2) = Row34.total := by decide +kernel
    rw [h]
    exact Row34.checked
  · have h : totals (32+3) = Row35.total := by decide +kernel
    rw [h]
    exact Row35.checked
  · have h : totals (32+4) = Row36.total := by decide +kernel
    rw [h]
    exact Row36.checked
  · have h : totals (32+5) = Row37.total := by decide +kernel
    rw [h]
    exact Row37.checked
  · have h : totals (32+6) = Row38.total := by decide +kernel
    rw [h]
    exact Row38.checked
  · have h : totals (32+7) = Row39.total := by decide +kernel
    rw [h]
    exact Row39.checked
  · have h : totals (32+8) = Row40.total := by decide +kernel
    rw [h]
    exact Row40.checked
  · have h : totals (32+9) = Row41.total := by decide +kernel
    rw [h]
    exact Row41.checked
  · have h : totals (32+10) = Row42.total := by decide +kernel
    rw [h]
    exact Row42.checked
  · have h : totals (32+11) = Row43.total := by decide +kernel
    rw [h]
    exact Row43.checked
  · have h : totals (32+12) = Row44.total := by decide +kernel
    rw [h]
    exact Row44.checked
  · have h : totals (32+13) = Row45.total := by decide +kernel
    rw [h]
    exact Row45.checked
  · have h : totals (32+14) = Row46.total := by decide +kernel
    rw [h]
    exact Row46.checked
  · have h : totals (32+15) = Row47.total := by decide +kernel
    rw [h]
    exact Row47.checked

end ABG4.R42HalfMidpointRows.Block2
