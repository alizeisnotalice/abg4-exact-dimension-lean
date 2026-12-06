module

public import ABG4.R42QuarterParentMerge
public import ABG4.FoldedParent.Q62C62N04.Proof
import all ABG4.FoldedParent.Q62C62N04.Proof

@[expose] public section
namespace ABG4.QuarterParentLedger.Row62

open ABG4.R42QuarterParent ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42Parent
  ABG4.FixedR42RowCache ABG4.ModalPartialJet

set_option maxRecDepth 4096
set_option maxHeartbeats 0

def entry62_62 : MergeEntry where
  candidate := ABG4.FoldedParent.Q62C62N04.cell62_62
  boxes := ABG4.FoldedParent.Q62C62N04.fourth62_62
  checked := ABG4.FoldedParent.Q62C62N04.cell62_62Checked
  vertical := by
    rw [ABG4.FoldedParent.Q62C62N04.raw62_62Checked (eZ,⟨1514187661498517677762910,1517962984171606156440634⟩) (by decide +kernel)]
    decide +kernel

def entry62_63 : MergeEntry where
  candidate := ABG4.FoldedParent.Q62C62N04.cell62_63
  boxes := ABG4.FoldedParent.Q62C62N04.fourth62_63
  checked := ABG4.FoldedParent.Q62C62N04.cell62_63Checked
  vertical := by
    rw [ABG4.FoldedParent.Q62C62N04.raw62_63Checked (eZ,⟨1513733452713713284913728,1516666914126894870773660⟩) (by decide +kernel)]
    decide +kernel

def entry62_64 : MergeEntry where
  candidate := ABG4.FoldedParent.Q62C62N04.cell62_64
  boxes := ABG4.FoldedParent.Q62C62N04.fourth62_64
  checked := ABG4.FoldedParent.Q62C62N04.cell62_64Checked
  vertical := by
    rw [ABG4.FoldedParent.Q62C62N04.raw62_64Checked (eZ,⟨1511717115610392477368448,1516217144093662526013949⟩) (by decide +kernel)]
    decide +kernel

def entry62_65 : MergeEntry where
  candidate := ABG4.FoldedParent.Q62C62N04.cell62_65
  boxes := ABG4.FoldedParent.Q62C62N04.fourth62_65
  checked := ABG4.FoldedParent.Q62C62N04.cell62_65Checked
  vertical := by
    rw [ABG4.FoldedParent.Q62C62N04.raw62_65Checked (eZ,⟨1509252189839515883171859,1515493607009360271471018⟩) (by decide +kernel)]
    decide +kernel

def entries : Array MergeEntry := #[entry62_62,entry62_63,entry62_64,entry62_65]

#print axioms entries

end ABG4.QuarterParentLedger.Row62
