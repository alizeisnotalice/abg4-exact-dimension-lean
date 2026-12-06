module

public import ABG4.R42AdaptiveSlopeReplay

@[expose] public section
namespace ABG4.R42SlopeCorners

open ABG4.RealInterval ABG4.R42AdaptiveSlopeReplay

private def quadRe (u v : ℝ) : ℝ := u^2-u*v+v^2

private theorem quadRe_comm (u v : ℝ) : quadRe u v = quadRe v u := by unfold quadRe; ring

private theorem quadRe_max {x y a b : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    quadRe x y ≤ max (quadRe a y) (quadRe b y) := by
  by_cases h : 0 ≤ b+x-y
  · have hprod := mul_nonneg (sub_nonneg.mpr hb) h
    have hn : quadRe x y ≤ quadRe b y := by unfold quadRe; nlinarith only [hprod]
    exact hn.trans (le_max_right _ _)
  · have hprod := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ha)
      (show a+x-y ≤ 0 by linarith [ha.trans hb])
    have hn : quadRe x y ≤ quadRe a y := by unfold quadRe; nlinarith only [hprod]
    exact hn.trans (le_max_left _ _)

def quad (u v : ℚ) : ℚ := u^2-u*v+v^2

/-- The maximum over a phase-gradient rectangle is the maximum of its
four corners; the mixed term uses the same pair of coordinates. -/
def cornerUpper (U V : Box) : ℚ :=
  max (max (quad U.lo V.lo) (quad U.lo V.hi)) (max (quad U.hi V.lo) (quad U.hi V.hi))

theorem cornerUpper_sound {U V : Box} {u v : ℝ} (hU : U.Has u) (hV : V.Has v) :
    (u-v/2)^2+(3/4)*v^2 ≤ (cornerUpper U V : ℝ) := by
  have hq : (u-v/2)^2+(3/4)*v^2 = quadRe u v := by unfold quadRe; ring
  rw [hq]
  have h₁ := quadRe_max (y := v) hU.1 hU.2
  have rotate (x : ℝ) : quadRe x v ≤ max (quadRe x (V.lo:ℝ)) (quadRe x (V.hi:ℝ)) := by
    simpa only [quadRe_comm x] using quadRe_max (y := x) hV.1 hV.2
  have H := h₁.trans (max_le_max (rotate (U.lo:ℝ)) (rotate (U.hi:ℝ)))
  simpa only [cornerUpper,quad,quadRe,Rat.cast_max,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow] using H

def corners : HorizontalModel where
  upper := cornerUpper
  sound := cornerUpper_sound

#print axioms cornerUpper_sound

end ABG4.R42SlopeCorners
