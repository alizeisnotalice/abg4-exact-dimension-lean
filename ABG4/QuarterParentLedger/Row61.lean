module

public import ABG4.R42QuarterParentMerge
public import ABG4.FoldedParent.Q61C61N06.Proof
import all ABG4.FoldedParent.Q61C61N06.Proof

@[expose] public section
namespace ABG4.QuarterParentLedger.Row61

open ABG4.R42QuarterParent ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42Parent
  ABG4.FixedR42RowCache ABG4.ModalPartialJet

set_option maxRecDepth 4096
set_option maxHeartbeats 0

def entry61_61 : MergeEntry where
  candidate := ABG4.FoldedParent.Q61C61N06.cell61_61
  boxes := ABG4.FoldedParent.Q61C61N06.fourth61_61
  checked := ABG4.FoldedParent.Q61C61N06.cell61_61Checked
  vertical := by
    rw [ABG4.FoldedParent.Q61C61N06.raw61_61Checked (eZ,⟨1515122418762494695281982,1520797942910273223302925⟩) (by decide +kernel)]
    decide +kernel

def entry61_62 : MergeEntry where
  candidate := ABG4.FoldedParent.Q61C61N06.cell61_62
  boxes := ABG4.FoldedParent.Q61C61N06.fourth61_62
  checked := ABG4.FoldedParent.Q61C61N06.cell61_62Checked
  vertical := by
    rw [ABG4.FoldedParent.Q61C61N06.raw61_62Checked (eZ,⟨1514239083470107992823630,1518957565331704903972470⟩) (by decide +kernel)]
    decide +kernel

def entry61_63 : MergeEntry where
  candidate := ABG4.FoldedParent.Q61C61N06.cell61_63
  boxes := ABG4.FoldedParent.Q61C61N06.fourth61_63
  checked := ABG4.FoldedParent.Q61C61N06.cell61_63Checked
  vertical := by
    rw [ABG4.FoldedParent.Q61C61N06.raw61_63Checked (eZ,⟨1512579231397389038713771,1517204309745756043690338⟩) (by decide +kernel)]
    decide +kernel

def entry61_64 : MergeEntry where
  candidate := ABG4.FoldedParent.Q61C61N06.cell61_64
  boxes := ABG4.FoldedParent.Q61C61N06.fourth61_64
  checked := ABG4.FoldedParent.Q61C61N06.cell61_64Checked
  vertical := by
    rw [ABG4.FoldedParent.Q61C61N06.raw61_64Checked (eZ,⟨1509713703991348482220867,1515952445783652170710617⟩) (by decide +kernel)]
    decide +kernel

def entry61_65 : MergeEntry where
  candidate := ABG4.FoldedParent.Q61C61N06.cell61_65
  boxes := ABG4.FoldedParent.Q61C61N06.fourth61_65
  checked := ABG4.FoldedParent.Q61C61N06.cell61_65Checked
  vertical := by
    rw [ABG4.FoldedParent.Q61C61N06.raw61_65Checked (eZ,⟨1506432896922923853270667,1514401002821164471036470⟩) (by decide +kernel)]
    decide +kernel

def entry61_66 : MergeEntry where
  candidate := ABG4.FoldedParent.Q61C61N06.cell61_66
  boxes := ABG4.FoldedParent.Q61C61N06.fourth61_66
  checked := ABG4.FoldedParent.Q61C61N06.cell61_66Checked
  vertical := by
    rw [ABG4.FoldedParent.Q61C61N06.raw61_66Checked (eZ,⟨1502801317151547028855853,1512480139996016465004999⟩) (by decide +kernel)]
    decide +kernel

def entries : Array MergeEntry := #[entry61_61,entry61_62,entry61_63,entry61_64,entry61_65,entry61_66]

#print axioms entries

end ABG4.QuarterParentLedger.Row61
