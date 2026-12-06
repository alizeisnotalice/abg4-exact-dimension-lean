module

public import ABG4.R42QuarterParentMerge
public import ABG4.FoldedParent.Q32C32N16.Proof
public import ABG4.FoldedParent.Q32C48N16.Proof
public import ABG4.FoldedParent.Q32C64N16.Proof
public import ABG4.FoldedParent.Q32C80N16.Proof
import all ABG4.FoldedParent.Q32C32N16.Proof
import all ABG4.FoldedParent.Q32C48N16.Proof
import all ABG4.FoldedParent.Q32C64N16.Proof
import all ABG4.FoldedParent.Q32C80N16.Proof

@[expose] public section
namespace ABG4.QuarterParentLedger.Row32

open ABG4.R42QuarterParent ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42Parent
  ABG4.FixedR42RowCache ABG4.ModalPartialJet

set_option maxRecDepth 4096
set_option maxHeartbeats 0

def entry32_32 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C32N16.cell32_32
  boxes := ABG4.FoldedParent.Q32C32N16.fourth32_32
  checked := ABG4.FoldedParent.Q32C32N16.cell32_32Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C32N16.raw32_32Checked (eZ,⟨1428317333205420579442245,1489670777658058654926960⟩) (by decide +kernel)]
    decide +kernel

def entry32_33 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C32N16.cell32_33
  boxes := ABG4.FoldedParent.Q32C32N16.fourth32_33
  checked := ABG4.FoldedParent.Q32C32N16.cell32_33Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C32N16.raw32_33Checked (eZ,⟨1452372728537719102752121,1512375307694800691145030⟩) (by decide +kernel)]
    decide +kernel

def entry32_34 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C32N16.cell32_34
  boxes := ABG4.FoldedParent.Q32C32N16.fourth32_34
  checked := ABG4.FoldedParent.Q32C32N16.cell32_34Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C32N16.raw32_34Checked (eZ,⟨1475295433081936519762058,1533544546890857234559451⟩) (by decide +kernel)]
    decide +kernel

def entry32_35 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C32N16.cell32_35
  boxes := ABG4.FoldedParent.Q32C32N16.fourth32_35
  checked := ABG4.FoldedParent.Q32C32N16.cell32_35Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C32N16.raw32_35Checked (eZ,⟨1497015575211508587340124,1553134699450386004452505⟩) (by decide +kernel)]
    decide +kernel

def entry32_36 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C32N16.cell32_36
  boxes := ABG4.FoldedParent.Q32C32N16.fourth32_36
  checked := ABG4.FoldedParent.Q32C32N16.cell32_36Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C32N16.raw32_36Checked (eZ,⟨1517467844206915789874345,1571108562712607506439231⟩) (by decide +kernel)]
    decide +kernel

def entry32_37 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C32N16.cell32_37
  boxes := ABG4.FoldedParent.Q32C32N16.fourth32_37
  checked := ABG4.FoldedParent.Q32C32N16.cell32_37Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C32N16.raw32_37Checked (eZ,⟨1536591359512546420089153,1587435026606400617254248⟩) (by decide +kernel)]
    decide +kernel

def entry32_38 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C32N16.cell32_38
  boxes := ABG4.FoldedParent.Q32C32N16.fourth32_38
  checked := ABG4.FoldedParent.Q32C32N16.cell32_38Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C32N16.raw32_38Checked (eZ,⟨1554329536691017751485288,1602088610684884755417879⟩) (by decide +kernel)]
    decide +kernel

def entry32_39 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C32N16.cell32_39
  boxes := ABG4.FoldedParent.Q32C32N16.fourth32_39
  checked := ABG4.FoldedParent.Q32C32N16.cell32_39Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C32N16.raw32_39Checked (eZ,⟨1570629955789338779950759,1615049040431112771267362⟩) (by decide +kernel)]
    decide +kernel

def entry32_40 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C32N16.cell32_40
  boxes := ABG4.FoldedParent.Q32C32N16.fourth32_40
  checked := ABG4.FoldedParent.Q32C32N16.cell32_40Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C32N16.raw32_40Checked (eZ,⟨1585444236717999249393312,1626300863243201183908345⟩) (by decide +kernel)]
    decide +kernel

def entry32_41 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C32N16.cell32_41
  boxes := ABG4.FoldedParent.Q32C32N16.fourth32_41
  checked := ABG4.FoldedParent.Q32C32N16.cell32_41Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C32N16.raw32_41Checked (eZ,⟨1598727925346865952764543,1635833103616433421970185⟩) (by decide +kernel)]
    decide +kernel

def entry32_42 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C32N16.cell32_42
  boxes := ABG4.FoldedParent.Q32C32N16.fourth32_42
  checked := ABG4.FoldedParent.Q32C32N16.cell32_42Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C32N16.raw32_42Checked (eZ,⟨1610440393310987258405348,1643638956448595864600216⟩) (by decide +kernel)]
    decide +kernel

def entry32_43 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C32N16.cell32_43
  boxes := ABG4.FoldedParent.Q32C32N16.fourth32_43
  checked := ABG4.FoldedParent.Q32C32N16.cell32_43Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C32N16.raw32_43Checked (eZ,⟨1620544753966734595839882,1649715517028702119056902⟩) (by decide +kernel)]
    decide +kernel

def entry32_44 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C32N16.cell32_44
  boxes := ABG4.FoldedParent.Q32C32N16.fourth32_44
  checked := ABG4.FoldedParent.Q32C32N16.cell32_44Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C32N16.raw32_44Checked (eZ,⟨1629007796518520532286760,1654063546070032126862435⟩) (by decide +kernel)]
    decide +kernel

def entry32_45 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C32N16.cell32_45
  boxes := ABG4.FoldedParent.Q32C32N16.fourth32_45
  checked := ABG4.FoldedParent.Q32C32N16.cell32_45Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C32N16.raw32_45Checked (eZ,⟨1635799940025713310032912,1656687268070349661761295⟩) (by decide +kernel)]
    decide +kernel

def entry32_46 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C32N16.cell32_46
  boxes := ABG4.FoldedParent.Q32C32N16.fourth32_46
  checked := ABG4.FoldedParent.Q32C32N16.cell32_46Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C32N16.raw32_46Checked (eZ,⟨1640895208778169373154944,1657594201290042383773284⟩) (by decide +kernel)]
    decide +kernel

def entry32_47 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C32N16.cell32_47
  boxes := ABG4.FoldedParent.Q32C32N16.fourth32_47
  checked := ABG4.FoldedParent.Q32C32N16.cell32_47Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C32N16.raw32_47Checked (eZ,⟨1644271230379207961263041,1656795017705946068250911⟩) (by decide +kernel)]
    decide +kernel

def entry32_48 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C48N16.cell32_48
  boxes := ABG4.FoldedParent.Q32C48N16.fourth32_48
  checked := ABG4.FoldedParent.Q32C48N16.cell32_48Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C48N16.raw32_48Checked (eZ,⟨1643856842723769305824649,1656356937536320978665358⟩) (by decide +kernel)]
    decide +kernel

def entry32_49 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C48N16.cell32_49
  boxes := ABG4.FoldedParent.Q32C48N16.fourth32_49
  checked := ABG4.FoldedParent.Q32C48N16.cell32_49Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C48N16.raw32_49Checked (eZ,⟨1641023817435042100561219,1654908748377150563173382⟩) (by decide +kernel)]
    decide +kernel

def entry32_50 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C48N16.cell32_50
  boxes := ABG4.FoldedParent.Q32C48N16.fourth32_50
  checked := ABG4.FoldedParent.Q32C48N16.cell32_50Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C48N16.raw32_50Checked (eZ,⟨1636466666395434796894945,1651763777437394205958099⟩) (by decide +kernel)]
    decide +kernel

def entry32_51 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C48N16.cell32_51
  boxes := ABG4.FoldedParent.Q32C48N16.fourth32_51
  checked := ABG4.FoldedParent.Q32C48N16.cell32_51Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C48N16.raw32_51Checked (eZ,⟨1630198487723709351846825,1646923900267915788284435⟩) (by decide +kernel)]
    decide +kernel

def entry32_52 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C48N16.cell32_52
  boxes := ABG4.FoldedParent.Q32C48N16.fourth32_52
  checked := ABG4.FoldedParent.Q32C48N16.cell32_52Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C48N16.raw32_52Checked (eZ,⟨1622236056775097371584481,1640394159007636489981353⟩) (by decide +kernel)]
    decide +kernel

def entry32_53 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C48N16.cell32_53
  boxes := ABG4.FoldedParent.Q32C48N16.fourth32_53
  checked := ABG4.FoldedParent.Q32C48N16.cell32_53Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C48N16.raw32_53Checked (eZ,⟨1612599892813492498991584,1632182864639832579254884⟩) (by decide +kernel)]
    decide +kernel

def entry32_54 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C48N16.cell32_54
  boxes := ABG4.FoldedParent.Q32C48N16.fourth32_54
  checked := ABG4.FoldedParent.Q32C48N16.cell32_54Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C48N16.raw32_54Checked (eZ,⟨1601314351232497909233582,1622301726217730234652154⟩) (by decide +kernel)]
    decide +kernel

def entry32_55 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C48N16.cell32_55
  boxes := ABG4.FoldedParent.Q32C48N16.fourth32_55
  checked := ABG4.FoldedParent.Q32C48N16.cell32_55Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C48N16.raw32_55Checked (eZ,⟨1588407740801949285456618,1610766007836297328583478⟩) (by decide +kernel)]
    decide +kernel

def entry32_56 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C48N16.cell32_56
  boxes := ABG4.FoldedParent.Q32C48N16.fourth32_56
  checked := ABG4.FoldedParent.Q32C48N16.cell32_56Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C48N16.raw32_56Checked (eZ,⟨1573912465245995870184641,1597594714146865004179017⟩) (by decide +kernel)]
    decide +kernel

def entry32_57 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C48N16.cell32_57
  boxes := ABG4.FoldedParent.Q32C48N16.fourth32_57
  checked := ABG4.FoldedParent.Q32C48N16.cell32_57Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C48N16.raw32_57Checked (eZ,⟨1557862674288505982524613,1582813319078968998633965⟩) (by decide +kernel)]
    decide +kernel

def entry32_58 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C48N16.cell32_58
  boxes := ABG4.FoldedParent.Q32C48N16.fourth32_58
  checked := ABG4.FoldedParent.Q32C48N16.cell32_58Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C48N16.raw32_58Checked (eZ,⟨1540302571186927257057209,1566445890044333593970967⟩) (by decide +kernel)]
    decide +kernel

def entry32_59 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C48N16.cell32_59
  boxes := ABG4.FoldedParent.Q32C48N16.fourth32_59
  checked := ABG4.FoldedParent.Q32C48N16.cell32_59Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C48N16.raw32_59Checked (eZ,⟨1521266697159441196358701,1548535285747590506375458⟩) (by decide +kernel)]
    decide +kernel

def entry32_60 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C48N16.cell32_60
  boxes := ABG4.FoldedParent.Q32C48N16.fourth32_60
  checked := ABG4.FoldedParent.Q32C48N16.cell32_60Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C48N16.raw32_60Checked (eZ,⟨1500700656155970010607491,1529222961578132291272844⟩) (by decide +kernel)]
    decide +kernel

def entry32_61 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C48N16.cell32_61
  boxes := ABG4.FoldedParent.Q32C48N16.fourth32_61
  checked := ABG4.FoldedParent.Q32C48N16.cell32_61Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C48N16.raw32_61Checked (eZ,⟨1478855146960015493540091,1508355511486760569326201⟩) (by decide +kernel)]
    decide +kernel

def entry32_62 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C48N16.cell32_62
  boxes := ABG4.FoldedParent.Q32C48N16.fourth32_62
  checked := ABG4.FoldedParent.Q32C48N16.cell32_62Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C48N16.raw32_62Checked (eZ,⟨1455780649255376518183357,1485990596577906703470125⟩) (by decide +kernel)]
    decide +kernel

def entry32_63 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C48N16.cell32_63
  boxes := ABG4.FoldedParent.Q32C48N16.fourth32_63
  checked := ABG4.FoldedParent.Q32C48N16.cell32_63Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C48N16.raw32_63Checked (eZ,⟨1431472045473610888416362,1462252951723121093509503⟩) (by decide +kernel)]
    decide +kernel

def entry32_64 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C64N16.cell32_64
  boxes := ABG4.FoldedParent.Q32C64N16.fourth32_64
  checked := ABG4.FoldedParent.Q32C64N16.cell32_64Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C64N16.raw32_64Checked (eZ,⟨1405932999078651049877176,1437270651157126081342701⟩) (by decide +kernel)]
    decide +kernel

def entry32_65 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C64N16.cell32_65
  boxes := ABG4.FoldedParent.Q32C64N16.fourth32_65
  checked := ABG4.FoldedParent.Q32C64N16.cell32_65Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C64N16.raw32_65Checked (eZ,⟨1379295952555250709615935,1411055804088377659582971⟩) (by decide +kernel)]
    decide +kernel

def entry32_66 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C64N16.cell32_66
  boxes := ABG4.FoldedParent.Q32C64N16.fourth32_66
  checked := ABG4.FoldedParent.Q32C64N16.cell32_66Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C64N16.raw32_66Checked (eZ,⟨1351668698763591348458231,1383658587249244977576919⟩) (by decide +kernel)]
    decide +kernel

def entry32_67 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C64N16.cell32_67
  boxes := ABG4.FoldedParent.Q32C64N16.fourth32_67
  checked := ABG4.FoldedParent.Q32C64N16.cell32_67Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C64N16.raw32_67Checked (eZ,⟨1323146395153921378362712,1355155811451196805852652⟩) (by decide +kernel)]
    decide +kernel

def entry32_68 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C64N16.cell32_68
  boxes := ABG4.FoldedParent.Q32C64N16.fourth32_68
  checked := ABG4.FoldedParent.Q32C64N16.cell32_68Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C64N16.raw32_68Checked (eZ,⟨1292986109503950970359686,1326476884018495966843415⟩) (by decide +kernel)]
    decide +kernel

def entry32_69 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C64N16.cell32_69
  boxes := ABG4.FoldedParent.Q32C64N16.fourth32_69
  checked := ABG4.FoldedParent.Q32C64N16.cell32_69Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C64N16.raw32_69Checked (eZ,⟨1261944190837779927233709,1297066759246197561459074⟩) (by decide +kernel)]
    decide +kernel

def entry32_70 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C64N16.cell32_70
  boxes := ABG4.FoldedParent.Q32C64N16.fourth32_70
  checked := ABG4.FoldedParent.Q32C64N16.cell32_70Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C64N16.raw32_70Checked (eZ,⟨1230213202781268382623629,1266949204369223043967697⟩) (by decide +kernel)]
    decide +kernel

def entry32_71 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C64N16.cell32_71
  boxes := ABG4.FoldedParent.Q32C64N16.fourth32_71
  checked := ABG4.FoldedParent.Q32C64N16.cell32_71Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C64N16.raw32_71Checked (eZ,⟨1197914388404841529685097,1236234152757145249684971⟩) (by decide +kernel)]
    decide +kernel

def entry32_72 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C64N16.cell32_72
  boxes := ABG4.FoldedParent.Q32C64N16.fourth32_72
  checked := ABG4.FoldedParent.Q32C64N16.cell32_72Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C64N16.raw32_72Checked (eZ,⟨1165176855272569712749374,1205038051437482413588189⟩) (by decide +kernel)]
    decide +kernel

def entry32_73 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C64N16.cell32_73
  boxes := ABG4.FoldedParent.Q32C64N16.fourth32_73
  checked := ABG4.FoldedParent.Q32C64N16.cell32_73Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C64N16.raw32_73Checked (eZ,⟨1132137105331930506638398,1173483388264903391850479⟩) (by decide +kernel)]
    decide +kernel

def entry32_74 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C64N16.cell32_74
  boxes := ABG4.FoldedParent.Q32C64N16.fourth32_74
  checked := ABG4.FoldedParent.Q32C64N16.cell32_74Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C64N16.raw32_74Checked (eZ,⟨1098938249566015042813592,1141697968326254951994137⟩) (by decide +kernel)]
    decide +kernel

def entry32_75 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C64N16.cell32_75
  boxes := ABG4.FoldedParent.Q32C64N16.fourth32_75
  checked := ABG4.FoldedParent.Q32C64N16.cell32_75Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C64N16.raw32_75Checked (eZ,⟨1065728840142819890507667,1109813893652700103172211⟩) (by decide +kernel)]
    decide +kernel

def entry32_76 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C64N16.cell32_76
  boxes := ABG4.FoldedParent.Q32C64N16.fourth32_76
  checked := ABG4.FoldedParent.Q32C64N16.cell32_76Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C64N16.raw32_76Checked (eZ,⟨1032661254103886108585677,1077966203084736706238299⟩) (by decide +kernel)]
    decide +kernel

def entry32_77 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C64N16.cell32_77
  boxes := ABG4.FoldedParent.Q32C64N16.fourth32_77
  checked := ABG4.FoldedParent.Q32C64N16.cell32_77Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C64N16.raw32_77Checked (eZ,⟨999889571782779991927627,1046291137359034080852302⟩) (by decide +kernel)]
    decide +kernel

def entry32_78 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C64N16.cell32_78
  boxes := ABG4.FoldedParent.Q32C64N16.fourth32_78
  checked := ABG4.FoldedParent.Q32C64N16.cell32_78Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C64N16.raw32_78Checked (eZ,⟨967566913283254858091021,1014924009960858982125460⟩) (by decide +kernel)]
    decide +kernel

def entry32_79 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C64N16.cell32_79
  boxes := ABG4.FoldedParent.Q32C64N16.fourth32_79
  checked := ABG4.FoldedParent.Q32C64N16.cell32_79Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C64N16.raw32_79Checked (eZ,⟨935842230513994409066410,983996688640567148984485⟩) (by decide +kernel)]
    decide +kernel

def entry32_80 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C80N16.cell32_80
  boxes := ABG4.FoldedParent.Q32C80N16.fourth32_80
  checked := ABG4.FoldedParent.Q32C80N16.cell32_80Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C80N16.raw32_80Checked (eZ,⟨904856602547621378910011,953634726708138446554082⟩) (by decide +kernel)]
    decide +kernel

def entry32_81 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C80N16.cell32_81
  boxes := ABG4.FoldedParent.Q32C80N16.fourth32_81
  checked := ABG4.FoldedParent.Q32C80N16.cell32_81Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C80N16.raw32_81Checked (eZ,⟨874672013194467337302359,924021362159321763970881⟩) (by decide +kernel)]
    decide +kernel

def entry32_82 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C80N16.cell32_82
  boxes := ABG4.FoldedParent.Q32C80N16.fourth32_82
  checked := ABG4.FoldedParent.Q32C80N16.cell32_82Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C80N16.raw32_82Checked (eZ,⟨845416464292310259833532,895244857776799100205875⟩) (by decide +kernel)]
    decide +kernel

def entry32_83 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C80N16.cell32_83
  boxes := ABG4.FoldedParent.Q32C80N16.fourth32_83
  checked := ABG4.FoldedParent.Q32C80N16.cell32_83Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C80N16.raw32_83Checked (eZ,⟨817236130478496701145777,867338939166777998030945⟩) (by decide +kernel)]
    decide +kernel

def entry32_84 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C80N16.cell32_84
  boxes := ABG4.FoldedParent.Q32C80N16.fourth32_84
  checked := ABG4.FoldedParent.Q32C80N16.cell32_84Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C80N16.raw32_84Checked (eZ,⟨790202622064453904456229,840368848231306563075511⟩) (by decide +kernel)]
    decide +kernel

def entry32_85 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C80N16.cell32_85
  boxes := ABG4.FoldedParent.Q32C80N16.fourth32_85
  checked := ABG4.FoldedParent.Q32C80N16.cell32_85Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C80N16.raw32_85Checked (eZ,⟨764360377071303966967752,814378654801520851665081⟩) (by decide +kernel)]
    decide +kernel

def entry32_86 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C80N16.cell32_86
  boxes := ABG4.FoldedParent.Q32C80N16.fourth32_86
  checked := ABG4.FoldedParent.Q32C80N16.cell32_86Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C80N16.raw32_86Checked (eZ,⟨739724781421619545840031,789389901012633209577692⟩) (by decide +kernel)]
    decide +kernel

def entry32_87 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C80N16.cell32_87
  boxes := ABG4.FoldedParent.Q32C80N16.fourth32_87
  checked := ABG4.FoldedParent.Q32C80N16.cell32_87Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C80N16.raw32_87Checked (eZ,⟨716281853845488447417824,765401333666580946978431⟩) (by decide +kernel)]
    decide +kernel

def entry32_88 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C80N16.cell32_88
  boxes := ABG4.FoldedParent.Q32C80N16.fourth32_88
  checked := ABG4.FoldedParent.Q32C80N16.cell32_88Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C80N16.raw32_88Checked (eZ,⟨693989734258611512991788,742389897426223404800448⟩) (by decide +kernel)]
    decide +kernel

def entry32_89 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C80N16.cell32_89
  boxes := ABG4.FoldedParent.Q32C80N16.fourth32_89
  checked := ABG4.FoldedParent.Q32C80N16.cell32_89Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C80N16.raw32_89Checked (eZ,⟨672782046426737505740825,720313064998325868794823⟩) (by decide +kernel)]
    decide +kernel

def entry32_90 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C80N16.cell32_90
  boxes := ABG4.FoldedParent.Q32C80N16.fourth32_90
  checked := ABG4.FoldedParent.Q32C80N16.cell32_90Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C80N16.raw32_90Checked (eZ,⟨652573009990606263986901,699112462435351053154964⟩) (by decide +kernel)]
    decide +kernel

def entry32_91 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C80N16.cell32_91
  boxes := ABG4.FoldedParent.Q32C80N16.fourth32_91
  checked := ABG4.FoldedParent.Q32C80N16.cell32_91Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C80N16.raw32_91Checked (eZ,⟨633211850428570397376909,678770641414273985954986⟩) (by decide +kernel)]
    decide +kernel

def entry32_92 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C80N16.cell32_92
  boxes := ABG4.FoldedParent.Q32C80N16.fourth32_92
  checked := ABG4.FoldedParent.Q32C80N16.cell32_92Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C80N16.raw32_92Checked (eZ,⟨614619233753101964906247,659188066121618801148548⟩) (by decide +kernel)]
    decide +kernel

def entry32_93 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C80N16.cell32_93
  boxes := ABG4.FoldedParent.Q32C80N16.fourth32_93
  checked := ABG4.FoldedParent.Q32C80N16.cell32_93Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C80N16.raw32_93Checked (eZ,⟨596720315945388593609489,640264021447313490227639⟩) (by decide +kernel)]
    decide +kernel

def entry32_94 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C80N16.cell32_94
  boxes := ABG4.FoldedParent.Q32C80N16.fourth32_94
  checked := ABG4.FoldedParent.Q32C80N16.cell32_94Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C80N16.raw32_94Checked (eZ,⟨579427667584249841560790,621927397448791589860848⟩) (by decide +kernel)]
    decide +kernel

def entry32_95 : MergeEntry where
  candidate := ABG4.FoldedParent.Q32C80N16.cell32_95
  boxes := ABG4.FoldedParent.Q32C80N16.fourth32_95
  checked := ABG4.FoldedParent.Q32C80N16.cell32_95Checked
  vertical := by
    rw [ABG4.FoldedParent.Q32C80N16.raw32_95Checked (eZ,⟨562666734640125653705581,604124361158868306805114⟩) (by decide +kernel)]
    decide +kernel

def entries : Array MergeEntry := #[entry32_32,entry32_33,entry32_34,entry32_35,entry32_36,entry32_37,entry32_38,entry32_39,entry32_40,entry32_41,entry32_42,entry32_43,entry32_44,entry32_45,entry32_46,entry32_47,entry32_48,entry32_49,entry32_50,entry32_51,entry32_52,entry32_53,entry32_54,entry32_55,entry32_56,entry32_57,entry32_58,entry32_59,entry32_60,entry32_61,entry32_62,entry32_63,entry32_64,entry32_65,entry32_66,entry32_67,entry32_68,entry32_69,entry32_70,entry32_71,entry32_72,entry32_73,entry32_74,entry32_75,entry32_76,entry32_77,entry32_78,entry32_79,entry32_80,entry32_81,entry32_82,entry32_83,entry32_84,entry32_85,entry32_86,entry32_87,entry32_88,entry32_89,entry32_90,entry32_91,entry32_92,entry32_93,entry32_94,entry32_95]

#print axioms entries

end ABG4.QuarterParentLedger.Row32
