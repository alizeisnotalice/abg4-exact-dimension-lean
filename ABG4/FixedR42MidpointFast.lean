module

public import ABG4.FixedR42Entropy

@[expose] public section
namespace ABG4.FixedR42Entropy

open ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42Center ABG4.FixedR42RowCache
  ABG4.FixedR42Cell ABG4.FixedR42Row ABG4.FixedCenteredRaw ABG4.ModalPartialJet

private theorem mul_zero_box (B : Fixed precision) : zeroFixed.mul B = zeroFixed := by
  simp [Fixed.mul, productLo, productHi, ceilQuot, zeroFixed]

private theorem add_zero_box (B : Fixed precision) : B.add zeroFixed = B := by
  cases B
  simp [Fixed.add, zeroFixed]

private theorem div_zero_box : divConst zeroFixed 2 = zeroFixed := by rfl

private theorem square_zero_box : ABG4.FixedHessianReplay.sq zeroFixed = zeroFixed := by rfl

/-- At the midpoint, the polynomial only needs three centered jet entries.
In particular, the zero horizontal factors do not evaluate their coefficients. -/
def midpointPoly (J : Index → Fixed precision) (a : Index) (Z : Fixed precision) :
    Fixed precision :=
  ((J a).add (Z.mul (J a.upZ))).add
    (divConst ((ABG4.FixedHessianReplay.sq Z).mul (J a.upZ.upZ)) 2)

theorem midpointPoly_eq (J : Index → Fixed precision) (a : Index) (Z : Fixed precision) :
    poly J a zeroFixed zeroFixed Z = midpointPoly J a Z := by
  simp only [poly, midpointPoly, mul_zero_box, add_zero_box, square_zero_box, div_zero_box]

def midpointRawFast (c : Candidate) (a : Index) : Fixed precision :=
  let Z := wholeDepth {c.cell with lo := c.cell.mlo, hi := c.cell.mhi}
  widenUnits (midpointPoly (jetAt c) a Z)
    (fixedTail (prepareTail rateInput weightInput (Lower c) zeroFixed zeroFixed Z) a)

theorem midpointRawFast_eq (c : Candidate) (a : Index) :
    midpointRawFast c a = midpointRaw c a := by
  simp only [midpointRawFast, midpointRaw, rawFixed, enclosure, midpointPoly_eq]

def midpointDensityFast (c : Candidate) : Option (Fixed precision) :=
  fixedDensity (midpointRawFast c eU) (midpointRawFast c eV) (midpointRawFast c eZ)

theorem midpointDensityFast_eq (c : Candidate) : midpointDensityFast c = midpointDensity c := by
  simp only [midpointDensityFast, midpointDensity, midpointRawFast_eq]

end ABG4.FixedR42Entropy
