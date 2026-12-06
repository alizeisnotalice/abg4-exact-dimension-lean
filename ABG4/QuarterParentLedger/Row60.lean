module

public import ABG4.R42QuarterParentMerge
public import ABG4.FoldedParent.Q60C60N08.Proof
import all ABG4.FoldedParent.Q60C60N08.Proof

@[expose] public section
namespace ABG4.QuarterParentLedger.Row60

open ABG4.R42QuarterParent ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42Parent
  ABG4.FixedR42RowCache ABG4.ModalPartialJet

set_option maxRecDepth 4096
set_option maxHeartbeats 0

def entry60_60 : MergeEntry where
  candidate := ABG4.FoldedParent.Q60C60N08.cell60_60
  boxes := ABG4.FoldedParent.Q60C60N08.fourth60_60
  checked := ABG4.FoldedParent.Q60C60N08.cell60_60Checked
  vertical := by
    rw [ABG4.FoldedParent.Q60C60N08.raw60_60Checked (eZ,⟨1517054108083298000181822,1524690090398923731941985⟩) (by decide +kernel)]
    decide +kernel

def entry60_61 : MergeEntry where
  candidate := ABG4.FoldedParent.Q60C60N08.cell60_61
  boxes := ABG4.FoldedParent.Q60C60N08.fourth60_61
  checked := ABG4.FoldedParent.Q60C60N08.cell60_61Checked
  vertical := by
    rw [ABG4.FoldedParent.Q60C60N08.raw60_61Checked (eZ,⟨1515664182730144480173235,1522310286543922171198228⟩) (by decide +kernel)]
    decide +kernel

def entry60_62 : MergeEntry where
  candidate := ABG4.FoldedParent.Q60C60N08.cell60_62
  boxes := ABG4.FoldedParent.Q60C60N08.fourth60_62
  checked := ABG4.FoldedParent.Q60C60N08.cell60_62Checked
  vertical := by
    rw [ABG4.FoldedParent.Q60C60N08.raw60_62Checked (eZ,⟨1513942339528880005614361,1519612906334785917998928⟩) (by decide +kernel)]
    decide +kernel

def entry60_63 : MergeEntry where
  candidate := ABG4.FoldedParent.Q60C60N08.cell60_63
  boxes := ABG4.FoldedParent.Q60C60N08.fourth60_63
  checked := ABG4.FoldedParent.Q60C60N08.cell60_63Checked
  vertical := by
    rw [ABG4.FoldedParent.Q60C60N08.raw60_63Checked (eZ,⟨1511080087682193398517888,1517384627431745661929537⟩) (by decide +kernel)]
    decide +kernel

def entry60_64 : MergeEntry where
  candidate := ABG4.FoldedParent.Q60C60N08.cell60_64
  boxes := ABG4.FoldedParent.Q60C60N08.fourth60_64
  checked := ABG4.FoldedParent.Q60C60N08.cell60_64Checked
  vertical := by
    rw [ABG4.FoldedParent.Q60C60N08.raw60_64Checked (eZ,⟨1507362349504325029038320,1515323065551884049675591⟩) (by decide +kernel)]
    decide +kernel

def entry60_65 : MergeEntry where
  candidate := ABG4.FoldedParent.Q60C60N08.cell60_65
  boxes := ABG4.FoldedParent.Q60C60N08.fourth60_65
  checked := ABG4.FoldedParent.Q60C60N08.cell60_65Checked
  vertical := by
    rw [ABG4.FoldedParent.Q60C60N08.raw60_65Checked (eZ,⟨1503264533378992943921290,1512938711088791148214079⟩) (by decide +kernel)]
    decide +kernel

def entry60_66 : MergeEntry where
  candidate := ABG4.FoldedParent.Q60C60N08.cell60_66
  boxes := ABG4.FoldedParent.Q60C60N08.fourth60_66
  checked := ABG4.FoldedParent.Q60C60N08.cell60_66Checked
  vertical := by
    rw [ABG4.FoldedParent.Q60C60N08.raw60_66Checked (eZ,⟨1498822010865825991094111,1510187015360350216801924⟩) (by decide +kernel)]
    decide +kernel

def entry60_67 : MergeEntry where
  candidate := ABG4.FoldedParent.Q60C60N08.cell60_67
  boxes := ABG4.FoldedParent.Q60C60N08.fourth60_67
  checked := ABG4.FoldedParent.Q60C60N08.cell60_67Checked
  vertical := by
    rw [ABG4.FoldedParent.Q60C60N08.raw60_67Checked (eZ,⟨1494035673066422576000635,1507063007312957479695727⟩) (by decide +kernel)]
    decide +kernel

def entries : Array MergeEntry := #[entry60_60,entry60_61,entry60_62,entry60_63,entry60_64,entry60_65,entry60_66,entry60_67]

#print axioms entries

end ABG4.QuarterParentLedger.Row60
