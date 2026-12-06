module

public import ABG4.R42QuarterParentMerge
public import ABG4.FoldedParent.Q16C16N16.Proof
public import ABG4.FoldedParent.Q16C32N16.Proof
public import ABG4.FoldedParent.Q16C48N16.Proof
public import ABG4.FoldedParent.Q16C64N16.Proof
public import ABG4.FoldedParent.Q16C80N16.Proof
public import ABG4.FoldedParent.Q16C96N16.Proof
import all ABG4.FoldedParent.Q16C16N16.Proof
import all ABG4.FoldedParent.Q16C32N16.Proof
import all ABG4.FoldedParent.Q16C48N16.Proof
import all ABG4.FoldedParent.Q16C64N16.Proof
import all ABG4.FoldedParent.Q16C80N16.Proof
import all ABG4.FoldedParent.Q16C96N16.Proof

@[expose] public section
namespace ABG4.QuarterParentLedger.Row16

open ABG4.R42QuarterParent ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42Parent
  ABG4.FixedR42RowCache ABG4.ModalPartialJet

set_option maxRecDepth 4096
set_option maxHeartbeats 0

def entry16_16 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C16N16.cell16_16
  boxes := ABG4.FoldedParent.Q16C16N16.fourth16_16
  checked := ABG4.FoldedParent.Q16C16N16.cell16_16Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C16N16.raw16_16Checked (eZ,⟨378893865332697002124392,459248622275712684013212⟩) (by decide +kernel)]
    decide +kernel

def entry16_17 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C16N16.cell16_17
  boxes := ABG4.FoldedParent.Q16C16N16.fourth16_17
  checked := ABG4.FoldedParent.Q16C16N16.cell16_17Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C16N16.raw16_17Checked (eZ,⟨391822164977795876090854,475665118540424150337781⟩) (by decide +kernel)]
    decide +kernel

def entry16_18 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C16N16.cell16_18
  boxes := ABG4.FoldedParent.Q16C16N16.fourth16_18
  checked := ABG4.FoldedParent.Q16C16N16.cell16_18Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C16N16.raw16_18Checked (eZ,⟨407255731438376862117411,493969341155106588583394⟩) (by decide +kernel)]
    decide +kernel

def entry16_19 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C16N16.cell16_19
  boxes := ABG4.FoldedParent.Q16C16N16.fourth16_19
  checked := ABG4.FoldedParent.Q16C16N16.cell16_19Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C16N16.raw16_19Checked (eZ,⟨426199166661372237636913,514537678177358596535118⟩) (by decide +kernel)]
    decide +kernel

def entry16_20 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C16N16.cell16_20
  boxes := ABG4.FoldedParent.Q16C16N16.fourth16_20
  checked := ABG4.FoldedParent.Q16C16N16.cell16_20Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C16N16.raw16_20Checked (eZ,⟨449254792354225707105390,537829421114764013816475⟩) (by decide +kernel)]
    decide +kernel

def entry16_21 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C16N16.cell16_21
  boxes := ABG4.FoldedParent.Q16C16N16.fourth16_21
  checked := ABG4.FoldedParent.Q16C16N16.cell16_21Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C16N16.raw16_21Checked (eZ,⟨477037055524049403267381,563826909077947161499729⟩) (by decide +kernel)]
    decide +kernel

def entry16_22 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C16N16.cell16_22
  boxes := ABG4.FoldedParent.Q16C16N16.fourth16_22
  checked := ABG4.FoldedParent.Q16C16N16.cell16_22Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C16N16.raw16_22Checked (eZ,⟨507399499567570080788914,594756513216849394886368⟩) (by decide +kernel)]
    decide +kernel

def entry16_23 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C16N16.cell16_23
  boxes := ABG4.FoldedParent.Q16C16N16.fourth16_23
  checked := ABG4.FoldedParent.Q16C16N16.cell16_23Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C16N16.raw16_23Checked (eZ,⟨540197172852313959702364,630369627625112616770953⟩) (by decide +kernel)]
    decide +kernel

def entry16_24 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C16N16.cell16_24
  boxes := ABG4.FoldedParent.Q16C16N16.fourth16_24
  checked := ABG4.FoldedParent.Q16C16N16.cell16_24Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C16N16.raw16_24Checked (eZ,⟨576023904460737526093722,669315509897447429115419⟩) (by decide +kernel)]
    decide +kernel

def entry16_25 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C16N16.cell16_25
  boxes := ABG4.FoldedParent.Q16C16N16.fourth16_25
  checked := ABG4.FoldedParent.Q16C16N16.cell16_25Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C16N16.raw16_25Checked (eZ,⟨615147444719023257162655,710341368696989535142557⟩) (by decide +kernel)]
    decide +kernel

def entry16_26 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C16N16.cell16_26
  boxes := ABG4.FoldedParent.Q16C16N16.fourth16_26
  checked := ABG4.FoldedParent.Q16C16N16.cell16_26Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C16N16.raw16_26Checked (eZ,⟨656987681702010891981180,752939457020461254855881⟩) (by decide +kernel)]
    decide +kernel

def entry16_27 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C16N16.cell16_27
  boxes := ABG4.FoldedParent.Q16C16N16.fourth16_27
  checked := ABG4.FoldedParent.Q16C16N16.cell16_27Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C16N16.raw16_27Checked (eZ,⟨700930490969990562558132,796629597479243268691959⟩) (by decide +kernel)]
    decide +kernel

def entry16_28 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C16N16.cell16_28
  boxes := ABG4.FoldedParent.Q16C16N16.fourth16_28
  checked := ABG4.FoldedParent.Q16C16N16.cell16_28Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C16N16.raw16_28Checked (eZ,⟨746377772332022489762445,840972420688550833084494⟩) (by decide +kernel)]
    decide +kernel

def entry16_29 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C16N16.cell16_29
  boxes := ABG4.FoldedParent.Q16C16N16.fourth16_29
  checked := ABG4.FoldedParent.Q16C16N16.cell16_29Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C16N16.raw16_29Checked (eZ,⟨792656785526177057662522,885694879408010025520215⟩) (by decide +kernel)]
    decide +kernel

def entry16_30 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C16N16.cell16_30
  boxes := ABG4.FoldedParent.Q16C16N16.fourth16_30
  checked := ABG4.FoldedParent.Q16C16N16.cell16_30Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C16N16.raw16_30Checked (eZ,⟨839255805338041760895047,930468805979541321770845⟩) (by decide +kernel)]
    decide +kernel

def entry16_31 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C16N16.cell16_31
  boxes := ABG4.FoldedParent.Q16C16N16.fourth16_31
  checked := ABG4.FoldedParent.Q16C16N16.cell16_31Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C16N16.raw16_31Checked (eZ,⟨888597021050878196607075,972290728844683518915234⟩) (by decide +kernel)]
    decide +kernel

def entry16_32 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C32N16.cell16_32
  boxes := ABG4.FoldedParent.Q16C32N16.fourth16_32
  checked := ABG4.FoldedParent.Q16C32N16.cell16_32Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C32N16.raw16_32Checked (eZ,⟨934441192752407900366995,1016443006458242491883343⟩) (by decide +kernel)]
    decide +kernel

def entry16_33 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C32N16.cell16_33
  boxes := ABG4.FoldedParent.Q16C32N16.fourth16_33
  checked := ABG4.FoldedParent.Q16C32N16.cell16_33Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C32N16.raw16_33Checked (eZ,⟨979717861144293452039130,1059627525592524210057782⟩) (by decide +kernel)]
    decide +kernel

def entry16_34 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C32N16.cell16_34
  boxes := ABG4.FoldedParent.Q16C32N16.fourth16_34
  checked := ABG4.FoldedParent.Q16C32N16.cell16_34Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C32N16.raw16_34Checked (eZ,⟨1024162472303630012244122,1101647132380052918448296⟩) (by decide +kernel)]
    decide +kernel

def entry16_35 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C32N16.cell16_35
  boxes := ABG4.FoldedParent.Q16C32N16.fourth16_35
  checked := ABG4.FoldedParent.Q16C32N16.cell16_35Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C32N16.raw16_35Checked (eZ,⟨1067549314943106829710385,1142334247531486396221595⟩) (by decide +kernel)]
    decide +kernel

def entry16_36 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C32N16.cell16_36
  boxes := ABG4.FoldedParent.Q16C32N16.fourth16_36
  checked := ABG4.FoldedParent.Q16C32N16.cell16_36Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C32N16.raw16_36Checked (eZ,⟨1109686144170104726729812,1181546317281442190707567⟩) (by decide +kernel)]
    decide +kernel

def entry16_37 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C32N16.cell16_37
  boxes := ABG4.FoldedParent.Q16C32N16.fourth16_37
  checked := ABG4.FoldedParent.Q16C32N16.cell16_37Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C32N16.raw16_37Checked (eZ,⟨1150408966037684130253120,1219162236884827869193507⟩) (by decide +kernel)]
    decide +kernel

def entry16_38 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C32N16.cell16_38
  boxes := ABG4.FoldedParent.Q16C32N16.fourth16_38
  checked := ABG4.FoldedParent.Q16C32N16.cell16_38Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C32N16.raw16_38Checked (eZ,⟨1189567561986329736034140,1255088729958397432107850⟩) (by decide +kernel)]
    decide +kernel

def entry16_39 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C32N16.cell16_39
  boxes := ABG4.FoldedParent.Q16C32N16.fourth16_39
  checked := ABG4.FoldedParent.Q16C32N16.cell16_39Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C32N16.raw16_39Checked (eZ,⟨1227061834591475971895187,1289219520215686510015289⟩) (by decide +kernel)]
    decide +kernel

def entry16_40 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C32N16.cell16_40
  boxes := ABG4.FoldedParent.Q16C32N16.fourth16_40
  checked := ABG4.FoldedParent.Q16C32N16.cell16_40Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C32N16.raw16_40Checked (eZ,⟨1262787776301218722629633,1321481392473062801410753⟩) (by decide +kernel)]
    decide +kernel

def entry16_41 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C32N16.cell16_41
  boxes := ABG4.FoldedParent.Q16C32N16.fourth16_41
  checked := ABG4.FoldedParent.Q16C32N16.cell16_41Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C32N16.raw16_41Checked (eZ,⟨1295654924597829219367118,1352813544806819571464455⟩) (by decide +kernel)]
    decide +kernel

def entry16_42 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C32N16.cell16_42
  boxes := ABG4.FoldedParent.Q16C32N16.fourth16_42
  checked := ABG4.FoldedParent.Q16C32N16.cell16_42Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C32N16.raw16_42Checked (eZ,⟨1325922670347359523752123,1382826948816212806143664⟩) (by decide +kernel)]
    decide +kernel

def entry16_43 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C32N16.cell16_43
  boxes := ABG4.FoldedParent.Q16C32N16.fourth16_43
  checked := ABG4.FoldedParent.Q16C32N16.cell16_43Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C32N16.raw16_43Checked (eZ,⟨1354502848639691668565691,1410498751360299918805376⟩) (by decide +kernel)]
    decide +kernel

def entry16_44 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C32N16.cell16_44
  boxes := ABG4.FoldedParent.Q16C32N16.fourth16_44
  checked := ABG4.FoldedParent.Q16C32N16.cell16_44Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C32N16.raw16_44Checked (eZ,⟨1381323829353984822215929,1435805532398408612856478⟩) (by decide +kernel)]
    decide +kernel

def entry16_45 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C32N16.cell16_45
  boxes := ABG4.FoldedParent.Q16C32N16.fourth16_45
  checked := ABG4.FoldedParent.Q16C32N16.cell16_45Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C32N16.raw16_45Checked (eZ,⟨1406331194953359070867289,1458720397547958516893891⟩) (by decide +kernel)]
    decide +kernel

def entry16_46 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C32N16.cell16_46
  boxes := ABG4.FoldedParent.Q16C32N16.fourth16_46
  checked := ABG4.FoldedParent.Q16C32N16.cell16_46Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C32N16.raw16_46Checked (eZ,⟨1429464487962945544750723,1479234373624821071477945⟩) (by decide +kernel)]
    decide +kernel

def entry16_47 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C32N16.cell16_47
  boxes := ABG4.FoldedParent.Q16C32N16.fourth16_47
  checked := ABG4.FoldedParent.Q16C32N16.cell16_47Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C32N16.raw16_47Checked (eZ,⟨1450667985817494185638696,1497344079645097465846774⟩) (by decide +kernel)]
    decide +kernel

def entry16_48 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C48N16.cell16_48
  boxes := ABG4.FoldedParent.Q16C48N16.fourth16_48
  checked := ABG4.FoldedParent.Q16C48N16.cell16_48Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C48N16.raw16_48Checked (eZ,⟨1469890160723398266319494,1513050960046960427345535⟩) (by decide +kernel)]
    decide +kernel

def entry16_49 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C48N16.cell16_49
  boxes := ABG4.FoldedParent.Q16C48N16.fourth16_49
  checked := ABG4.FoldedParent.Q16C48N16.cell16_49Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C48N16.raw16_49Checked (eZ,⟨1487078310787111969114593,1526365603482293503817778⟩) (by decide +kernel)]
    decide +kernel

def entry16_50 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C48N16.cell16_50
  boxes := ABG4.FoldedParent.Q16C48N16.fourth16_50
  checked := ABG4.FoldedParent.Q16C48N16.cell16_50Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C48N16.raw16_50Checked (eZ,⟨1502197113103242051308684,1537288299289890970315164⟩) (by decide +kernel)]
    decide +kernel

def entry16_51 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C48N16.cell16_51
  boxes := ABG4.FoldedParent.Q16C48N16.fourth16_51
  checked := ABG4.FoldedParent.Q16C48N16.cell16_51Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C48N16.raw16_51Checked (eZ,⟨1515206386166316957356631,1545830551984138201538132⟩) (by decide +kernel)]
    decide +kernel

def entry16_52 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C48N16.cell16_52
  boxes := ABG4.FoldedParent.Q16C48N16.fourth16_52
  checked := ABG4.FoldedParent.Q16C48N16.cell16_52Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C48N16.raw16_52Checked (eZ,⟨1526068973662632771033663,1552006614360929607454728⟩) (by decide +kernel)]
    decide +kernel

def entry16_53 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C48N16.cell16_53
  boxes := ABG4.FoldedParent.Q16C48N16.fourth16_53
  checked := ABG4.FoldedParent.Q16C48N16.cell16_53Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C48N16.raw16_53Checked (eZ,⟨1534750560330478754605973,1555833211866070937843133⟩) (by decide +kernel)]
    decide +kernel

def entry16_54 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C48N16.cell16_54
  boxes := ABG4.FoldedParent.Q16C48N16.fourth16_54
  checked := ABG4.FoldedParent.Q16C48N16.cell16_54Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C48N16.raw16_54Checked (eZ,⟨1541219532869680863167493,1557329332335060392584489⟩) (by decide +kernel)]
    decide +kernel

def entry16_55 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C48N16.cell16_55
  boxes := ABG4.FoldedParent.Q16C48N16.fourth16_55
  checked := ABG4.FoldedParent.Q16C48N16.cell16_55Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C48N16.raw16_55Checked (eZ,⟨1545446884235566392102417,1556516073104853915113526⟩) (by decide +kernel)]
    decide +kernel

def entry16_56 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C48N16.cell16_56
  boxes := ABG4.FoldedParent.Q16C48N16.fourth16_56
  checked := ABG4.FoldedParent.Q16C48N16.cell16_56Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C48N16.raw16_56Checked (eZ,⟨1544880778312768502046338,1555943253293447094569108⟩) (by decide +kernel)]
    decide +kernel

def entry16_57 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C48N16.cell16_57
  boxes := ABG4.FoldedParent.Q16C48N16.fourth16_57
  checked := ABG4.FoldedParent.Q16C48N16.cell16_57Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C48N16.raw16_57Checked (eZ,⟨1541210404659164112589225,1553921449815622979034303⟩) (by decide +kernel)]
    decide +kernel

def entry16_58 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C48N16.cell16_58
  boxes := ABG4.FoldedParent.Q16C48N16.fourth16_58
  checked := ABG4.FoldedParent.Q16C48N16.cell16_58Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C48N16.raw16_58Checked (eZ,⟨1535287234818245594371615,1549604329664983944615322⟩) (by decide +kernel)]
    decide +kernel

def entry16_59 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C48N16.cell16_59
  boxes := ABG4.FoldedParent.Q16C48N16.fourth16_59
  checked := ABG4.FoldedParent.Q16C48N16.cell16_59Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C48N16.raw16_59Checked (eZ,⟨1527121652803615355112008,1542991829313474620459651⟩) (by decide +kernel)]
    decide +kernel

def entry16_60 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C48N16.cell16_60
  boxes := ABG4.FoldedParent.Q16C48N16.fourth16_60
  checked := ABG4.FoldedParent.Q16C48N16.cell16_60Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C48N16.raw16_60Checked (eZ,⟨1516723483112771956551785,1534089317830019143006158⟩) (by decide +kernel)]
    decide +kernel

def entry16_61 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C48N16.cell16_61
  boxes := ABG4.FoldedParent.Q16C48N16.fourth16_61
  checked := ABG4.FoldedParent.Q16C48N16.cell16_61Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C48N16.raw16_61Checked (eZ,⟨1502878543043182293057371,1524131342895605141996734⟩) (by decide +kernel)]
    decide +kernel

def entry16_62 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C48N16.cell16_62
  boxes := ABG4.FoldedParent.Q16C48N16.fourth16_62
  checked := ABG4.FoldedParent.Q16C48N16.cell16_62Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C48N16.raw16_62Checked (eZ,⟨1486904626064786805546430,1511826050602604894115142⟩) (by decide +kernel)]
    decide +kernel

def entry16_63 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C48N16.cell16_63
  boxes := ABG4.FoldedParent.Q16C48N16.fourth16_63
  checked := ABG4.FoldedParent.Q16C48N16.cell16_63Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C48N16.raw16_63Checked (eZ,⟨1468682783906653401001613,1497325313584775432168746⟩) (by decide +kernel)]
    decide +kernel

def entry16_64 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C64N16.cell16_64
  boxes := ABG4.FoldedParent.Q16C64N16.fourth16_64
  checked := ABG4.FoldedParent.Q16C64N16.cell16_64Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C64N16.raw16_64Checked (eZ,⟨1448394270328300764041125,1480485768763609914603957⟩) (by decide +kernel)]
    decide +kernel

def entry16_65 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C64N16.cell16_65
  boxes := ABG4.FoldedParent.Q16C64N16.fourth16_65
  checked := ABG4.FoldedParent.Q16C64N16.cell16_65Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C64N16.raw16_65Checked (eZ,⟨1426121198348537877521379,1461271209637012216728805⟩) (by decide +kernel)]
    decide +kernel

def entry16_66 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C64N16.cell16_66
  boxes := ABG4.FoldedParent.Q16C64N16.fourth16_66
  checked := ABG4.FoldedParent.Q16C64N16.cell16_66Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C64N16.raw16_66Checked (eZ,⟨1401914712621821870311493,1439685096880991233120665⟩) (by decide +kernel)]
    decide +kernel

def entry16_67 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C64N16.cell16_67
  boxes := ABG4.FoldedParent.Q16C64N16.fourth16_67
  checked := ABG4.FoldedParent.Q16C64N16.cell16_67Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C64N16.raw16_67Checked (eZ,⟨1375826687516143778196253,1415739844025103473109695⟩) (by decide +kernel)]
    decide +kernel

def entry16_68 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C64N16.cell16_68
  boxes := ABG4.FoldedParent.Q16C64N16.fourth16_68
  checked := ABG4.FoldedParent.Q16C64N16.cell16_68Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C64N16.raw16_68Checked (eZ,⟨1347911548836328969393583,1389456409960178136082452⟩) (by decide +kernel)]
    decide +kernel

def entry16_69 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C64N16.cell16_69
  boxes := ABG4.FoldedParent.Q16C64N16.fourth16_69
  checked := ABG4.FoldedParent.Q16C64N16.cell16_69Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C64N16.raw16_69Checked (eZ,⟨1318228329063006405203932,1360863943160291679148679⟩) (by decide +kernel)]
    decide +kernel

def entry16_70 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C64N16.cell16_70
  boxes := ABG4.FoldedParent.Q16C64N16.fourth16_70
  checked := ABG4.FoldedParent.Q16C64N16.cell16_70Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C64N16.raw16_70Checked (eZ,⟨1286846339502689311861303,1329996144955805382904876⟩) (by decide +kernel)]
    decide +kernel

def entry16_71 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C64N16.cell16_71
  boxes := ABG4.FoldedParent.Q16C64N16.fourth16_71
  checked := ABG4.FoldedParent.Q16C64N16.cell16_71Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C64N16.raw16_71Checked (eZ,⟨1252465967095776804297422,1298272909076904117200430⟩) (by decide +kernel)]
    decide +kernel

def entry16_72 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C64N16.cell16_72
  boxes := ABG4.FoldedParent.Q16C64N16.fourth16_72
  checked := ABG4.FoldedParent.Q16C64N16.cell16_72Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C64N16.raw16_72Checked (eZ,⟨1216163304793899908829329,1264758510182652905768695⟩) (by decide +kernel)]
    decide +kernel

def entry16_73 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C64N16.cell16_73
  boxes := ABG4.FoldedParent.Q16C64N16.fourth16_73
  checked := ABG4.FoldedParent.Q16C64N16.cell16_73Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C64N16.raw16_73Checked (eZ,⟨1178155577902607630870940,1229399819830318752751939⟩) (by decide +kernel)]
    decide +kernel

def entry16_74 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C64N16.cell16_74
  boxes := ABG4.FoldedParent.Q16C64N16.fourth16_74
  checked := ABG4.FoldedParent.Q16C64N16.cell16_74Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C64N16.raw16_74Checked (eZ,⟨1138545953935509430352553,1192285445292564391023677⟩) (by decide +kernel)]
    decide +kernel

def entry16_75 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C64N16.cell16_75
  boxes := ABG4.FoldedParent.Q16C64N16.fourth16_75
  checked := ABG4.FoldedParent.Q16C64N16.cell16_75Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C64N16.raw16_75Checked (eZ,⟨1097451484195331036394932,1153522750579096486615400⟩) (by decide +kernel)]
    decide +kernel

def entry16_76 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C64N16.cell16_76
  boxes := ABG4.FoldedParent.Q16C64N16.fourth16_76
  checked := ABG4.FoldedParent.Q16C64N16.cell16_76Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C64N16.raw16_76Checked (eZ,⟨1055026536381576216297895,1113221031011273525196470⟩) (by decide +kernel)]
    decide +kernel

def entry16_77 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C64N16.cell16_77
  boxes := ABG4.FoldedParent.Q16C64N16.fourth16_77
  checked := ABG4.FoldedParent.Q16C64N16.cell16_77Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C64N16.raw16_77Checked (eZ,⟨1011443459802008335216903,1071516994554582779821987⟩) (by decide +kernel)]
    decide +kernel

def entry16_78 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C64N16.cell16_78
  boxes := ABG4.FoldedParent.Q16C64N16.fourth16_78
  checked := ABG4.FoldedParent.Q16C64N16.cell16_78Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C64N16.raw16_78Checked (eZ,⟨966904276403886663130211,1028571437375642485368814⟩) (by decide +kernel)]
    decide +kernel

def entry16_79 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C64N16.cell16_79
  boxes := ABG4.FoldedParent.Q16C64N16.fourth16_79
  checked := ABG4.FoldedParent.Q16C64N16.cell16_79Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C64N16.raw16_79Checked (eZ,⟨921645614327679622790264,984573588508868128722723⟩) (by decide +kernel)]
    decide +kernel

def entry16_80 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C80N16.cell16_80
  boxes := ABG4.FoldedParent.Q16C80N16.fourth16_80
  checked := ABG4.FoldedParent.Q16C80N16.cell16_80Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C80N16.raw16_80Checked (eZ,⟨875944052899370689285456,939746079281504664625296⟩) (by decide +kernel)]
    decide +kernel

def entry16_81 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C80N16.cell16_81
  boxes := ABG4.FoldedParent.Q16C80N16.fourth16_81
  checked := ABG4.FoldedParent.Q16C80N16.cell16_81Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C80N16.raw16_81Checked (eZ,⟨830121536344380795122461,894350450048122869197320⟩) (by decide +kernel)]
    decide +kernel

def entry16_82 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C80N16.cell16_82
  boxes := ABG4.FoldedParent.Q16C80N16.fourth16_82
  checked := ABG4.FoldedParent.Q16C80N16.cell16_82Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C80N16.raw16_82Checked (eZ,⟨784536450032161288426097,848706660533907122446733⟩) (by decide +kernel)]
    decide +kernel

def entry16_83 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C80N16.cell16_83
  boxes := ABG4.FoldedParent.Q16C80N16.fourth16_83
  checked := ABG4.FoldedParent.Q16C80N16.cell16_83Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C80N16.raw16_83Checked (eZ,⟨739458617165184536753859,803326579102480863867834⟩) (by decide +kernel)]
    decide +kernel

def entry16_84 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C80N16.cell16_84
  boxes := ABG4.FoldedParent.Q16C80N16.fourth16_84
  checked := ABG4.FoldedParent.Q16C80N16.cell16_84Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C80N16.raw16_84Checked (eZ,⟨695525458028163639104605,758461200225501674702905⟩) (by decide +kernel)]
    decide +kernel

def entry16_85 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C80N16.cell16_85
  boxes := ABG4.FoldedParent.Q16C80N16.fourth16_85
  checked := ABG4.FoldedParent.Q16C80N16.cell16_85Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C80N16.raw16_85Checked (eZ,⟨653269360156196841043986,714566859453043548895667⟩) (by decide +kernel)]
    decide +kernel

def entry16_86 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C80N16.cell16_86
  boxes := ABG4.FoldedParent.Q16C80N16.fourth16_86
  checked := ABG4.FoldedParent.Q16C80N16.cell16_86Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C80N16.raw16_86Checked (eZ,⟨613252431534749795902847,672147720874646212505695⟩) (by decide +kernel)]
    decide +kernel

def entry16_87 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C80N16.cell16_87
  boxes := ABG4.FoldedParent.Q16C80N16.fourth16_87
  checked := ABG4.FoldedParent.Q16C80N16.cell16_87Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C80N16.raw16_87Checked (eZ,⟨576033406017773361837169,631741921055849655656704⟩) (by decide +kernel)]
    decide +kernel

def entry16_88 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C80N16.cell16_88
  boxes := ABG4.FoldedParent.Q16C80N16.fourth16_88
  checked := ABG4.FoldedParent.Q16C80N16.cell16_88Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C80N16.raw16_88Checked (eZ,⟨542116609062483551381782,593894507192034633677430⟩) (by decide +kernel)]
    decide +kernel

def entry16_89 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C80N16.cell16_89
  boxes := ABG4.FoldedParent.Q16C80N16.fourth16_89
  checked := ABG4.FoldedParent.Q16C80N16.cell16_89Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C80N16.raw16_89Checked (eZ,⟨511884868604080941088580,559113754845558866013812⟩) (by decide +kernel)]
    decide +kernel

def entry16_90 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C80N16.cell16_90
  boxes := ABG4.FoldedParent.Q16C80N16.fourth16_90
  checked := ABG4.FoldedParent.Q16C80N16.cell16_90Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C80N16.raw16_90Checked (eZ,⟨483928097492205146497576,529409375162983248808499⟩) (by decide +kernel)]
    decide +kernel

def entry16_91 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C80N16.cell16_91
  boxes := ABG4.FoldedParent.Q16C80N16.fourth16_91
  checked := ABG4.FoldedParent.Q16C80N16.cell16_91Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C80N16.raw16_91Checked (eZ,⟨459498533033058794860592,503708377630508985673141⟩) (by decide +kernel)]
    decide +kernel

def entry16_92 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C80N16.cell16_92
  boxes := ABG4.FoldedParent.Q16C80N16.fourth16_92
  checked := ABG4.FoldedParent.Q16C80N16.cell16_92Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C80N16.raw16_92Checked (eZ,⟨439043359850210223555402,481238132606396062775898⟩) (by decide +kernel)]
    decide +kernel

def entry16_93 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C80N16.cell16_93
  boxes := ABG4.FoldedParent.Q16C80N16.fourth16_93
  checked := ABG4.FoldedParent.Q16C80N16.cell16_93Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C80N16.raw16_93Checked (eZ,⟨422065817666365318838124,461664459401129156242298⟩) (by decide +kernel)]
    decide +kernel

def entry16_94 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C80N16.cell16_94
  boxes := ABG4.FoldedParent.Q16C80N16.fourth16_94
  checked := ABG4.FoldedParent.Q16C80N16.cell16_94Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C80N16.raw16_94Checked (eZ,⟨407813946403902075362845,444501952766509317082842⟩) (by decide +kernel)]
    decide +kernel

def entry16_95 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C80N16.cell16_95
  boxes := ABG4.FoldedParent.Q16C80N16.fourth16_95
  checked := ABG4.FoldedParent.Q16C80N16.cell16_95Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C80N16.raw16_95Checked (eZ,⟨394873691337105110147939,429705236183494215157396⟩) (by decide +kernel)]
    decide +kernel

def entry16_96 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C96N16.cell16_96
  boxes := ABG4.FoldedParent.Q16C96N16.fourth16_96
  checked := ABG4.FoldedParent.Q16C96N16.cell16_96Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C96N16.raw16_96Checked (eZ,⟨382455072267672201073715,416591308198138511592560⟩) (by decide +kernel)]
    decide +kernel

def entry16_97 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C96N16.cell16_97
  boxes := ABG4.FoldedParent.Q16C96N16.fourth16_97
  checked := ABG4.FoldedParent.Q16C96N16.cell16_97Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C96N16.raw16_97Checked (eZ,⟨370317763104347548905193,404119241767025026427874⟩) (by decide +kernel)]
    decide +kernel

def entry16_98 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C96N16.cell16_98
  boxes := ABG4.FoldedParent.Q16C96N16.fourth16_98
  checked := ABG4.FoldedParent.Q16C96N16.cell16_98Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C96N16.raw16_98Checked (eZ,⟨357783270404847243453835,392053819044069212772109⟩) (by decide +kernel)]
    decide +kernel

def entry16_99 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C96N16.cell16_99
  boxes := ABG4.FoldedParent.Q16C96N16.fourth16_99
  checked := ABG4.FoldedParent.Q16C96N16.cell16_99Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C96N16.raw16_99Checked (eZ,⟨342518079732283848618259,382288368018706160512021⟩) (by decide +kernel)]
    decide +kernel

def entry16_100 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C96N16.cell16_100
  boxes := ABG4.FoldedParent.Q16C96N16.fourth16_100
  checked := ABG4.FoldedParent.Q16C96N16.cell16_100Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C96N16.raw16_100Checked (eZ,⟨328910373293990981169401,370547810575153256635418⟩) (by decide +kernel)]
    decide +kernel

def entry16_101 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C96N16.cell16_101
  boxes := ABG4.FoldedParent.Q16C96N16.fourth16_101
  checked := ABG4.FoldedParent.Q16C96N16.cell16_101Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C96N16.raw16_101Checked (eZ,⟨315215014925066926175495,359274865057500336165255⟩) (by decide +kernel)]
    decide +kernel

def entry16_102 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C96N16.cell16_102
  boxes := ABG4.FoldedParent.Q16C96N16.fourth16_102
  checked := ABG4.FoldedParent.Q16C96N16.cell16_102Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C96N16.raw16_102Checked (eZ,⟨302086540672609801644893,349053358957059982460280⟩) (by decide +kernel)]
    decide +kernel

def entry16_103 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C96N16.cell16_103
  boxes := ABG4.FoldedParent.Q16C96N16.fourth16_103
  checked := ABG4.FoldedParent.Q16C96N16.cell16_103Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C96N16.raw16_103Checked (eZ,⟨290712829696640261291522,340360566562082828243064⟩) (by decide +kernel)]
    decide +kernel

def entry16_104 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C96N16.cell16_104
  boxes := ABG4.FoldedParent.Q16C96N16.fourth16_104
  checked := ABG4.FoldedParent.Q16C96N16.cell16_104Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C96N16.raw16_104Checked (eZ,⟨282189497534363512422330,333942709721119159088996⟩) (by decide +kernel)]
    decide +kernel

def entry16_105 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C96N16.cell16_105
  boxes := ABG4.FoldedParent.Q16C96N16.fourth16_105
  checked := ABG4.FoldedParent.Q16C96N16.cell16_105Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C96N16.raw16_105Checked (eZ,⟨277574153153827061926354,330375428255595805463689⟩) (by decide +kernel)]
    decide +kernel

def entry16_106 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C96N16.cell16_106
  boxes := ABG4.FoldedParent.Q16C96N16.fourth16_106
  checked := ABG4.FoldedParent.Q16C96N16.cell16_106Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C96N16.raw16_106Checked (eZ,⟨277507712078443631330132,330012817235098411320001⟩) (by decide +kernel)]
    decide +kernel

def entry16_107 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C96N16.cell16_107
  boxes := ABG4.FoldedParent.Q16C96N16.fourth16_107
  checked := ABG4.FoldedParent.Q16C96N16.cell16_107Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C96N16.raw16_107Checked (eZ,⟨281875294918723060396266,333015542187663258355755⟩) (by decide +kernel)]
    decide +kernel

def entry16_108 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C96N16.cell16_108
  boxes := ABG4.FoldedParent.Q16C96N16.fourth16_108
  checked := ABG4.FoldedParent.Q16C96N16.cell16_108Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C96N16.raw16_108Checked (eZ,⟨289985128929247788379877,339156991012916261866286⟩) (by decide +kernel)]
    decide +kernel

def entry16_109 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C96N16.cell16_109
  boxes := ABG4.FoldedParent.Q16C96N16.fourth16_109
  checked := ABG4.FoldedParent.Q16C96N16.cell16_109Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C96N16.raw16_109Checked (eZ,⟨300819451401358078161911,347843101073483255140637⟩) (by decide +kernel)]
    decide +kernel

def entry16_110 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C96N16.cell16_110
  boxes := ABG4.FoldedParent.Q16C96N16.fourth16_110
  checked := ABG4.FoldedParent.Q16C96N16.cell16_110Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C96N16.raw16_110Checked (eZ,⟨313251710371384493811477,358293052704685396785509⟩) (by decide +kernel)]
    decide +kernel

def entry16_111 : MergeEntry where
  candidate := ABG4.FoldedParent.Q16C96N16.cell16_111
  boxes := ABG4.FoldedParent.Q16C96N16.fourth16_111
  checked := ABG4.FoldedParent.Q16C96N16.cell16_111Checked
  vertical := by
    rw [ABG4.FoldedParent.Q16C96N16.raw16_111Checked (eZ,⟨326342072230691073336455,369589852831249301712447⟩) (by decide +kernel)]
    decide +kernel

def entries : Array MergeEntry := #[entry16_16,entry16_17,entry16_18,entry16_19,entry16_20,entry16_21,entry16_22,entry16_23,entry16_24,entry16_25,entry16_26,entry16_27,entry16_28,entry16_29,entry16_30,entry16_31,entry16_32,entry16_33,entry16_34,entry16_35,entry16_36,entry16_37,entry16_38,entry16_39,entry16_40,entry16_41,entry16_42,entry16_43,entry16_44,entry16_45,entry16_46,entry16_47,entry16_48,entry16_49,entry16_50,entry16_51,entry16_52,entry16_53,entry16_54,entry16_55,entry16_56,entry16_57,entry16_58,entry16_59,entry16_60,entry16_61,entry16_62,entry16_63,entry16_64,entry16_65,entry16_66,entry16_67,entry16_68,entry16_69,entry16_70,entry16_71,entry16_72,entry16_73,entry16_74,entry16_75,entry16_76,entry16_77,entry16_78,entry16_79,entry16_80,entry16_81,entry16_82,entry16_83,entry16_84,entry16_85,entry16_86,entry16_87,entry16_88,entry16_89,entry16_90,entry16_91,entry16_92,entry16_93,entry16_94,entry16_95,entry16_96,entry16_97,entry16_98,entry16_99,entry16_100,entry16_101,entry16_102,entry16_103,entry16_104,entry16_105,entry16_106,entry16_107,entry16_108,entry16_109,entry16_110,entry16_111]

#print axioms entries

end ABG4.QuarterParentLedger.Row16
