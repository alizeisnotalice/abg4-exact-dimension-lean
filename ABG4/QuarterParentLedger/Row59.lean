module

public import ABG4.R42QuarterParentMerge
public import ABG4.FoldedParent.Q59C59N10.Proof
import all ABG4.FoldedParent.Q59C59N10.Proof

@[expose] public section
namespace ABG4.QuarterParentLedger.Row59

open ABG4.R42QuarterParent ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42Parent
  ABG4.FixedR42RowCache ABG4.ModalPartialJet

set_option maxRecDepth 4096
set_option maxHeartbeats 0

def entry59_59 : MergeEntry where
  candidate := ABG4.FoldedParent.Q59C59N10.cell59_59
  boxes := ABG4.FoldedParent.Q59C59N10.fourth59_59
  checked := ABG4.FoldedParent.Q59C59N10.cell59_59Checked
  vertical := by
    rw [ABG4.FoldedParent.Q59C59N10.raw59_59Checked (eZ,⟨1520065782024648774187837,1529727990383789859612706⟩) (by decide +kernel)]
    decide +kernel

def entry59_60 : MergeEntry where
  candidate := ABG4.FoldedParent.Q59C59N10.cell59_60
  boxes := ABG4.FoldedParent.Q59C59N10.fourth59_60
  checked := ABG4.FoldedParent.Q59C59N10.cell59_60Checked
  vertical := by
    rw [ABG4.FoldedParent.Q59C59N10.raw59_60Checked (eZ,⟨1518126040107294372798799,1526763715370310269348108⟩) (by decide +kernel)]
    decide +kernel

def entry59_61 : MergeEntry where
  candidate := ABG4.FoldedParent.Q59C59N10.cell59_61
  boxes := ABG4.FoldedParent.Q59C59N10.fourth59_61
  checked := ABG4.FoldedParent.Q59C59N10.cell59_61Checked
  vertical := by
    rw [ABG4.FoldedParent.Q59C59N10.raw59_61Checked (eZ,⟨1515876953406128660210342,1523506093322717405597489⟩) (by decide +kernel)]
    decide +kernel

def entry59_62 : MergeEntry where
  candidate := ABG4.FoldedParent.Q59C59N10.cell59_62
  boxes := ABG4.FoldedParent.Q59C59N10.fourth59_62
  checked := ABG4.FoldedParent.Q59C59N10.cell59_62Checked
  vertical := by
    rw [ABG4.FoldedParent.Q59C59N10.raw59_62Checked (eZ,⟨1513243480503941212439374,1520004754553325883141465⟩) (by decide +kernel)]
    decide +kernel

def entry59_63 : MergeEntry where
  candidate := ABG4.FoldedParent.Q59C59N10.cell59_63
  boxes := ABG4.FoldedParent.Q59C59N10.fourth59_63
  checked := ABG4.FoldedParent.Q59C59N10.cell59_63Checked
  vertical := by
    rw [ABG4.FoldedParent.Q59C59N10.raw59_63Checked (eZ,⟨1509247935402230682137539,1517214603242290137961381⟩) (by decide +kernel)]
    decide +kernel

def entry59_64 : MergeEntry where
  candidate := ABG4.FoldedParent.Q59C59N10.cell59_64
  boxes := ABG4.FoldedParent.Q59C59N10.fourth59_64
  checked := ABG4.FoldedParent.Q59C59N10.cell59_64Checked
  vertical := by
    rw [ABG4.FoldedParent.Q59C59N10.raw59_64Checked (eZ,⟨1504673426335973172792395,1514333440077164715289128⟩) (by decide +kernel)]
    decide +kernel

def entry59_65 : MergeEntry where
  candidate := ABG4.FoldedParent.Q59C59N10.cell59_65
  boxes := ABG4.FoldedParent.Q59C59N10.fourth59_65
  checked := ABG4.FoldedParent.Q59C59N10.cell59_65Checked
  vertical := by
    rw [ABG4.FoldedParent.Q59C59N10.raw59_65Checked (eZ,⟨1499755295594837885061832,1511109031866860691204378⟩) (by decide +kernel)]
    decide +kernel

def entry59_66 : MergeEntry where
  candidate := ABG4.FoldedParent.Q59C59N10.cell59_66
  boxes := ABG4.FoldedParent.Q59C59N10.fourth59_66
  checked := ABG4.FoldedParent.Q59C59N10.cell59_66Checked
  vertical := by
    rw [ABG4.FoldedParent.Q59C59N10.raw59_66Checked (eZ,⟨1494500871948456848917630,1507521663936585251272504⟩) (by decide +kernel)]
    decide +kernel

def entry59_67 : MergeEntry where
  candidate := ABG4.FoldedParent.Q59C59N10.cell59_67
  boxes := ABG4.FoldedParent.Q59C59N10.fourth59_67
  checked := ABG4.FoldedParent.Q59C59N10.cell59_67Checked
  vertical := by
    rw [ABG4.FoldedParent.Q59C59N10.raw59_67Checked (eZ,⟨1488909104405671890290624,1503564447245678735258384⟩) (by decide +kernel)]
    decide +kernel

def entry59_68 : MergeEntry where
  candidate := ABG4.FoldedParent.Q59C59N10.cell59_68
  boxes := ABG4.FoldedParent.Q59C59N10.fourth59_68
  checked := ABG4.FoldedParent.Q59C59N10.cell59_68Checked
  vertical := by
    rw [ABG4.FoldedParent.Q59C59N10.raw59_68Checked (eZ,⟨1482981381406645748943285,1499232979428714742803033⟩) (by decide +kernel)]
    decide +kernel

def entries : Array MergeEntry := #[entry59_59,entry59_60,entry59_61,entry59_62,entry59_63,entry59_64,entry59_65,entry59_66,entry59_67,entry59_68]

#print axioms entries

end ABG4.QuarterParentLedger.Row59
