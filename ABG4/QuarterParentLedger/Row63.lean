module

public import ABG4.R42QuarterParentMerge
public import ABG4.FoldedParent.Q63C63N02.Proof
import all ABG4.FoldedParent.Q63C63N02.Proof

@[expose] public section
namespace ABG4.QuarterParentLedger.Row63

open ABG4.R42QuarterParent ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42Parent
  ABG4.FixedR42RowCache ABG4.ModalPartialJet

set_option maxRecDepth 4096
set_option maxHeartbeats 0

def entry63_63 : MergeEntry where
  candidate := ABG4.FoldedParent.Q63C63N02.cell63_63
  boxes := ABG4.FoldedParent.Q63C63N02.fourth63_63
  checked := ABG4.FoldedParent.Q63C63N02.cell63_63Checked
  vertical := by
    rw [ABG4.FoldedParent.Q63C63N02.raw63_63Checked (eZ,⟨1514192332045418568837453,1516109621864893058740344⟩) (by decide +kernel)]
    decide +kernel

def entry63_64 : MergeEntry where
  candidate := ABG4.FoldedParent.Q63C63N02.cell63_64
  boxes := ABG4.FoldedParent.Q63C63N02.fourth63_64
  checked := ABG4.FoldedParent.Q63C63N02.cell63_64Checked
  vertical := by
    rw [ABG4.FoldedParent.Q63C63N02.raw63_64Checked (eZ,⟨1513365060775881983059951,1516115586175861465036887⟩) (by decide +kernel)]
    decide +kernel

def entries : Array MergeEntry := #[entry63_63,entry63_64]

#print axioms entries

end ABG4.QuarterParentLedger.Row63
