module

public import ABG4.R42QuarterParentMerge
public import ABG4.FoldedParent.R03C00.Proof
public import ABG4.FoldedParent.R03C01.Proof
public import ABG4.FoldedParent.R03C02.Proof
public import ABG4.FoldedParent.R03C03.Proof
public import ABG4.FoldedParent.R03C04.Proof
public import ABG4.FoldedParent.R03C05.Proof
public import ABG4.FoldedParent.R03C06.Proof
public import ABG4.FoldedParent.R03C07.Proof
import all ABG4.FoldedParent.R03C00.Proof
import all ABG4.FoldedParent.R03C01.Proof
import all ABG4.FoldedParent.R03C02.Proof
import all ABG4.FoldedParent.R03C03.Proof
import all ABG4.FoldedParent.R03C04.Proof
import all ABG4.FoldedParent.R03C05.Proof
import all ABG4.FoldedParent.R03C06.Proof
import all ABG4.FoldedParent.R03C07.Proof

@[expose] public section
namespace ABG4.QuarterParentLedger.Row03

open ABG4.R42QuarterParent ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42Parent
  ABG4.FixedR42RowCache ABG4.ModalPartialJet

set_option maxRecDepth 4096
set_option maxHeartbeats 0

def entry3_3 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C00.cell3_3
  boxes := ABG4.FoldedParent.R03C00.fourth3_3
  checked := ABG4.FoldedParent.R03C00.cell3_3Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C00.raw3_3Checked (eZ,⟨516693992823501317095722,527519127421923239694554⟩) (by decide +kernel)]
    decide +kernel

def entry3_4 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C00.cell3_4
  boxes := ABG4.FoldedParent.R03C00.fourth3_4
  checked := ABG4.FoldedParent.R03C00.cell3_4Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C00.raw3_4Checked (eZ,⟨512896924615396051762279,527644021668844213138026⟩) (by decide +kernel)]
    decide +kernel

def entry3_5 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C00.cell3_5
  boxes := ABG4.FoldedParent.R03C00.fourth3_5
  checked := ABG4.FoldedParent.R03C00.cell3_5Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C00.raw3_5Checked (eZ,⟨506500473294121800982573,525893119067537684994071⟩) (by decide +kernel)]
    decide +kernel

def entry3_6 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C00.cell3_6
  boxes := ABG4.FoldedParent.R03C00.fourth3_6
  checked := ABG4.FoldedParent.R03C00.cell3_6Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C00.raw3_6Checked (eZ,⟨496907305541868362907496,521818073566020760927725⟩) (by decide +kernel)]
    decide +kernel

def entry3_7 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C00.cell3_7
  boxes := ABG4.FoldedParent.R03C00.fourth3_7
  checked := ABG4.FoldedParent.R03C00.cell3_7Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C00.raw3_7Checked (eZ,⟨483833026299668401795042,514883751677342490108257⟩) (by decide +kernel)]
    decide +kernel

def entry3_8 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C00.cell3_8
  boxes := ABG4.FoldedParent.R03C00.fourth3_8
  checked := ABG4.FoldedParent.R03C00.cell3_8Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C00.raw3_8Checked (eZ,⟨467340588924318572688757,504494535234562191552819⟩) (by decide +kernel)]
    decide +kernel

def entry3_9 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C00.cell3_9
  boxes := ABG4.FoldedParent.R03C00.fourth3_9
  checked := ABG4.FoldedParent.R03C00.cell3_9Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C00.raw3_9Checked (eZ,⟨447590022775820909566268,490313973373968132563142⟩) (by decide +kernel)]
    decide +kernel

def entry3_10 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C00.cell3_10
  boxes := ABG4.FoldedParent.R03C00.fourth3_10
  checked := ABG4.FoldedParent.R03C00.cell3_10Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C00.raw3_10Checked (eZ,⟨424560762339373602355830,472634543865025663158925⟩) (by decide +kernel)]
    decide +kernel

def entry3_11 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C00.cell3_11
  boxes := ABG4.FoldedParent.R03C00.fourth3_11
  checked := ABG4.FoldedParent.R03C00.cell3_11Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C00.raw3_11Checked (eZ,⟨399058255925782072015134,451485696272927520752702⟩) (by decide +kernel)]
    decide +kernel

def entry3_12 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C00.cell3_12
  boxes := ABG4.FoldedParent.R03C00.fourth3_12
  checked := ABG4.FoldedParent.R03C00.cell3_12Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C00.raw3_12Checked (eZ,⟨372425037478516689905555,427129273825041999630632⟩) (by decide +kernel)]
    decide +kernel

def entry3_13 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C00.cell3_13
  boxes := ABG4.FoldedParent.R03C00.fourth3_13
  checked := ABG4.FoldedParent.R03C00.cell3_13Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C00.raw3_13Checked (eZ,⟨344260661744672620890916,402573217492214933258558⟩) (by decide +kernel)]
    decide +kernel

def entry3_14 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C00.cell3_14
  boxes := ABG4.FoldedParent.R03C00.fourth3_14
  checked := ABG4.FoldedParent.R03C00.cell3_14Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C00.raw3_14Checked (eZ,⟨316312515132487863441971,379871401604987906317934⟩) (by decide +kernel)]
    decide +kernel

def entry3_15 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C00.cell3_15
  boxes := ABG4.FoldedParent.R03C00.fourth3_15
  checked := ABG4.FoldedParent.R03C00.cell3_15Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C00.raw3_15Checked (eZ,⟨291225862377538462842968,361375069969200595451620⟩) (by decide +kernel)]
    decide +kernel

def entry3_16 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C01.cell3_16
  boxes := ABG4.FoldedParent.R03C01.fourth3_16
  checked := ABG4.FoldedParent.R03C01.cell3_16Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C01.raw3_16Checked (eZ,⟨271844707217431316102929,349765613570346976244358⟩) (by decide +kernel)]
    decide +kernel

def entry3_17 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C01.cell3_17
  boxes := ABG4.FoldedParent.R03C01.fourth3_17
  checked := ABG4.FoldedParent.R03C01.cell3_17Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C01.raw3_17Checked (eZ,⟨261313813372214142468659,346342309026174273776998⟩) (by decide +kernel)]
    decide +kernel

def entry3_18 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C01.cell3_18
  boxes := ABG4.FoldedParent.R03C01.fourth3_18
  checked := ABG4.FoldedParent.R03C01.cell3_18Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C01.raw3_18Checked (eZ,⟨261750953534363220143155,350394643192876447782221⟩) (by decide +kernel)]
    decide +kernel

def entry3_19 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C01.cell3_19
  boxes := ABG4.FoldedParent.R03C01.fourth3_19
  checked := ABG4.FoldedParent.R03C01.cell3_19Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C01.raw3_19Checked (eZ,⟨272759717886695606975968,360006021004169334232677⟩) (by decide +kernel)]
    decide +kernel

def entry3_20 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C01.cell3_20
  boxes := ABG4.FoldedParent.R03C01.fourth3_20
  checked := ABG4.FoldedParent.R03C01.cell3_20Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C01.raw3_20Checked (eZ,⟨291345394743406821429501,373517263591608249675824⟩) (by decide +kernel)]
    decide +kernel

def entry3_21 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C01.cell3_21
  boxes := ABG4.FoldedParent.R03C01.fourth3_21
  checked := ABG4.FoldedParent.R03C01.cell3_21Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C01.raw3_21Checked (eZ,⟨313593934253735381245862,390020038107652416341878⟩) (by decide +kernel)]
    decide +kernel

def entry3_22 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C01.cell3_22
  boxes := ABG4.FoldedParent.R03C01.fourth3_22
  checked := ABG4.FoldedParent.R03C01.cell3_22Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C01.raw3_22Checked (eZ,⟨337439222566366853496554,407996412339428842365476⟩) (by decide +kernel)]
    decide +kernel

def entry3_23 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C01.cell3_23
  boxes := ABG4.FoldedParent.R03C01.fourth3_23
  checked := ABG4.FoldedParent.R03C01.cell3_23Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C01.raw3_23Checked (eZ,⟨360976961164499958102553,427366745831770978473572⟩) (by decide +kernel)]
    decide +kernel

def entry3_24 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C01.cell3_24
  boxes := ABG4.FoldedParent.R03C01.fourth3_24
  checked := ABG4.FoldedParent.R03C01.cell3_24Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C01.raw3_24Checked (eZ,⟨384114895637298684713801,447623205746746781456300⟩) (by decide +kernel)]
    decide +kernel

def entry3_25 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C01.cell3_25
  boxes := ABG4.FoldedParent.R03C01.fourth3_25
  checked := ABG4.FoldedParent.R03C01.cell3_25Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C01.raw3_25Checked (eZ,⟨406818292440191296243338,469192784303985933168861⟩) (by decide +kernel)]
    decide +kernel

def entry3_26 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C01.cell3_26
  boxes := ABG4.FoldedParent.R03C01.fourth3_26
  checked := ABG4.FoldedParent.R03C01.cell3_26Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C01.raw3_26Checked (eZ,⟨429734521487333568829988,492415554085871781352599⟩) (by decide +kernel)]
    decide +kernel

def entry3_27 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C01.cell3_27
  boxes := ABG4.FoldedParent.R03C01.fourth3_27
  checked := ABG4.FoldedParent.R03C01.cell3_27Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C01.raw3_27Checked (eZ,⟨453856418591070718111718,517524532553498534819824⟩) (by decide +kernel)]
    decide +kernel

def entry3_28 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C01.cell3_28
  boxes := ABG4.FoldedParent.R03C01.fourth3_28
  checked := ABG4.FoldedParent.R03C01.cell3_28Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C01.raw3_28Checked (eZ,⟨479963442467676218413029,544904629015101680096841⟩) (by decide +kernel)]
    decide +kernel

def entry3_29 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C01.cell3_29
  boxes := ABG4.FoldedParent.R03C01.fourth3_29
  checked := ABG4.FoldedParent.R03C01.cell3_29Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C01.raw3_29Checked (eZ,⟨507937717943621109346846,575553228600363171008651⟩) (by decide +kernel)]
    decide +kernel

def entry3_30 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C01.cell3_30
  boxes := ABG4.FoldedParent.R03C01.fourth3_30
  checked := ABG4.FoldedParent.R03C01.cell3_30Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C01.raw3_30Checked (eZ,⟨538351763699679677017605,609364340223095169563833⟩) (by decide +kernel)]
    decide +kernel

def entry3_31 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C01.cell3_31
  boxes := ABG4.FoldedParent.R03C01.fourth3_31
  checked := ABG4.FoldedParent.R03C01.cell3_31Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C01.raw3_31Checked (eZ,⟨571726306741028747212801,645841357484211695815355⟩) (by decide +kernel)]
    decide +kernel

def entry3_32 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C02.cell3_32
  boxes := ABG4.FoldedParent.R03C02.fourth3_32
  checked := ABG4.FoldedParent.R03C02.cell3_32Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C02.raw3_32Checked (eZ,⟨608021511070610026044515,684656851925469960541904⟩) (by decide +kernel)]
    decide +kernel

def entry3_33 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C02.cell3_33
  boxes := ABG4.FoldedParent.R03C02.fourth3_33
  checked := ABG4.FoldedParent.R03C02.cell3_33Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C02.raw3_33Checked (eZ,⟨646972001276395408253435,725415948913293679225372⟩) (by decide +kernel)]
    decide +kernel

def entry3_34 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C02.cell3_34
  boxes := ABG4.FoldedParent.R03C02.fourth3_34
  checked := ABG4.FoldedParent.R03C02.cell3_34Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C02.raw3_34Checked (eZ,⟨688206553370230303738109,767648155020395890572956⟩) (by decide +kernel)]
    decide +kernel

def entry3_35 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C02.cell3_35
  boxes := ABG4.FoldedParent.R03C02.fourth3_35
  checked := ABG4.FoldedParent.R03C02.cell3_35Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C02.raw3_35Checked (eZ,⟨734392452914112345606875,807876419995811608065985⟩) (by decide +kernel)]
    decide +kernel

def entry3_36 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C02.cell3_36
  boxes := ABG4.FoldedParent.R03C02.fourth3_36
  checked := ABG4.FoldedParent.R03C02.cell3_36Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C02.raw3_36Checked (eZ,⟨778343105210530027034432,852128830379961304997663⟩) (by decide +kernel)]
    decide +kernel

def entry3_37 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C02.cell3_37
  boxes := ABG4.FoldedParent.R03C02.fourth3_37
  checked := ABG4.FoldedParent.R03C02.cell3_37Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C02.raw3_37Checked (eZ,⟨822994032967530131611782,896697410699006015410472⟩) (by decide +kernel)]
    decide +kernel

def entry3_38 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C02.cell3_38
  boxes := ABG4.FoldedParent.R03C02.fourth3_38
  checked := ABG4.FoldedParent.R03C02.cell3_38Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C02.raw3_38Checked (eZ,⟨867930486635690937695166,941188798078171583670354⟩) (by decide +kernel)]
    decide +kernel

def entry3_39 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C02.cell3_39
  boxes := ABG4.FoldedParent.R03C02.fourth3_39
  checked := ABG4.FoldedParent.R03C02.cell3_39Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C02.raw3_39Checked (eZ,⟨912875643080949051316561,985157246329579233263086⟩) (by decide +kernel)]
    decide +kernel

def entry3_40 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C02.cell3_40
  boxes := ABG4.FoldedParent.R03C02.fourth3_40
  checked := ABG4.FoldedParent.R03C02.cell3_40Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C02.raw3_40Checked (eZ,⟨957478794542330712257169,1028319201621764228677464⟩) (by decide +kernel)]
    decide +kernel

def entry3_41 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C02.cell3_41
  boxes := ABG4.FoldedParent.R03C02.fourth3_41
  checked := ABG4.FoldedParent.R03C02.cell3_41Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C02.raw3_41Checked (eZ,⟨1001432654193449505213851,1070431843979061501286581⟩) (by decide +kernel)]
    decide +kernel

def entry3_42 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C02.cell3_42
  boxes := ABG4.FoldedParent.R03C02.fourth3_42
  checked := ABG4.FoldedParent.R03C02.cell3_42Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C02.raw3_42Checked (eZ,⟨1044470903546364027341129,1111288204792453902430371⟩) (by decide +kernel)]
    decide +kernel

def entry3_43 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C02.cell3_43
  boxes := ABG4.FoldedParent.R03C02.fourth3_43
  checked := ABG4.FoldedParent.R03C02.cell3_43Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C02.raw3_43Checked (eZ,⟨1086364420687027724478047,1150712351436987337123617⟩) (by decide +kernel)]
    decide +kernel

def entry3_44 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C02.cell3_44
  boxes := ABG4.FoldedParent.R03C02.fourth3_44
  checked := ABG4.FoldedParent.R03C02.cell3_44Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C02.raw3_44Checked (eZ,⟨1126915869540540112605708,1188556061881054653670664⟩) (by decide +kernel)]
    decide +kernel

def entry3_45 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C02.cell3_45
  boxes := ABG4.FoldedParent.R03C02.fourth3_45
  checked := ABG4.FoldedParent.R03C02.cell3_45Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C02.raw3_45Checked (eZ,⟨1165950179374189671324431,1224699979959428844653968⟩) (by decide +kernel)]
    decide +kernel

def entry3_46 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C02.cell3_46
  boxes := ABG4.FoldedParent.R03C02.fourth3_46
  checked := ABG4.FoldedParent.R03C02.cell3_46Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C02.raw3_46Checked (eZ,⟨1203340283655771406406435,1259021551834128413626302⟩) (by decide +kernel)]
    decide +kernel

def entry3_47 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C02.cell3_47
  boxes := ABG4.FoldedParent.R03C02.fourth3_47
  checked := ABG4.FoldedParent.R03C02.cell3_47Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C02.raw3_47Checked (eZ,⟨1238963852026940979444298,1291430374027091571134563⟩) (by decide +kernel)]
    decide +kernel

def entry3_48 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C03.cell3_48
  boxes := ABG4.FoldedParent.R03C03.fourth3_48
  checked := ABG4.FoldedParent.R03C03.cell3_48Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C03.raw3_48Checked (eZ,⟨1271167766586371467091105,1323398846493658069188364⟩) (by decide +kernel)]
    decide +kernel

def entry3_49 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C03.cell3_49
  boxes := ABG4.FoldedParent.R03C03.fourth3_49
  checked := ABG4.FoldedParent.R03C03.cell3_49Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C03.raw3_49Checked (eZ,⟨1301546754738547408054381,1353178556870260323569262⟩) (by decide +kernel)]
    decide +kernel

def entry3_50 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C03.cell3_50
  boxes := ABG4.FoldedParent.R03C03.fourth3_50
  checked := ABG4.FoldedParent.R03C03.cell3_50Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C03.raw3_50Checked (eZ,⟨1330178179925405800500208,1380561576429683112490161⟩) (by decide +kernel)]
    decide +kernel

def entry3_51 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C03.cell3_51
  boxes := ABG4.FoldedParent.R03C03.fourth3_51
  checked := ABG4.FoldedParent.R03C03.cell3_51Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C03.raw3_51Checked (eZ,⟨1356989437830397681973712,1405509665967885865925991⟩) (by decide +kernel)]
    decide +kernel

def entry3_52 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C03.cell3_52
  boxes := ABG4.FoldedParent.R03C03.fourth3_52
  checked := ABG4.FoldedParent.R03C03.cell3_52Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C03.raw3_52Checked (eZ,⟨1381907856807860970920662,1428001524606685222757978⟩) (by decide +kernel)]
    decide +kernel

def entry3_53 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C03.cell3_53
  boxes := ABG4.FoldedParent.R03C03.fourth3_53
  checked := ABG4.FoldedParent.R03C03.cell3_53Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C03.raw3_53Checked (eZ,⟨1404865678067873654280321,1448025425620658913240851⟩) (by decide +kernel)]
    decide +kernel

def entry3_54 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C03.cell3_54
  boxes := ABG4.FoldedParent.R03C03.fourth3_54
  checked := ABG4.FoldedParent.R03C03.cell3_54Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C03.raw3_54Checked (eZ,⟨1425810255008625318630533,1465567029828124374347453⟩) (by decide +kernel)]
    decide +kernel

def entry3_55 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C03.cell3_55
  boxes := ABG4.FoldedParent.R03C03.fourth3_55
  checked := ABG4.FoldedParent.R03C03.cell3_55Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C03.raw3_55Checked (eZ,⟨1444687556798279574411126,1480624233117807449171783⟩) (by decide +kernel)]
    decide +kernel

def entry3_56 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C03.cell3_56
  boxes := ABG4.FoldedParent.R03C03.fourth3_56
  checked := ABG4.FoldedParent.R03C03.cell3_56Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C03.raw3_56Checked (eZ,⟨1461447444570502227564986,1493200529491428544407535⟩) (by decide +kernel)]
    decide +kernel

def entry3_57 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C03.cell3_57
  boxes := ABG4.FoldedParent.R03C03.fourth3_57
  checked := ABG4.FoldedParent.R03C03.cell3_57Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C03.raw3_57Checked (eZ,⟨1476045055013234054516808,1503302490525316222879106⟩) (by decide +kernel)]
    decide +kernel

def entry3_58 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C03.cell3_58
  boxes := ABG4.FoldedParent.R03C03.fourth3_58
  checked := ABG4.FoldedParent.R03C03.cell3_58Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C03.raw3_58Checked (eZ,⟨1488438365746112487522853,1510941317913359944723489⟩) (by decide +kernel)]
    decide +kernel

def entry3_59 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C03.cell3_59
  boxes := ABG4.FoldedParent.R03C03.fourth3_59
  checked := ABG4.FoldedParent.R03C03.cell3_59Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C03.raw3_59Checked (eZ,⟨1498588638175577706074934,1516131669919338357465354⟩) (by decide +kernel)]
    decide +kernel

def entry3_60 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C03.cell3_60
  boxes := ABG4.FoldedParent.R03C03.fourth3_60
  checked := ABG4.FoldedParent.R03C03.cell3_60Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C03.raw3_60Checked (eZ,⟨1506460198204381965767867,1518891321578446713251446⟩) (by decide +kernel)]
    decide +kernel

def entry3_61 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C03.cell3_61
  boxes := ABG4.FoldedParent.R03C03.fourth3_61
  checked := ABG4.FoldedParent.R03C03.cell3_61Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C03.raw3_61Checked (eZ,⟨1512020276334412656204359,1519240911881001436727432⟩) (by decide +kernel)]
    decide +kernel

def entry3_62 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C03.cell3_62
  boxes := ABG4.FoldedParent.R03C03.fourth3_62
  checked := ABG4.FoldedParent.R03C03.cell3_62Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C03.raw3_62Checked (eZ,⟨1514361968160571864920193,1518080896525003304054177⟩) (by decide +kernel)]
    decide +kernel

def entry3_63 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C03.cell3_63
  boxes := ABG4.FoldedParent.R03C03.fourth3_63
  checked := ABG4.FoldedParent.R03C03.cell3_63Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C03.raw3_63Checked (eZ,⟨1511102925189261587249488,1517792280766273936104840⟩) (by decide +kernel)]
    decide +kernel

def entry3_64 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C04.cell3_64
  boxes := ABG4.FoldedParent.R03C04.fourth3_64
  checked := ABG4.FoldedParent.R03C04.cell3_64Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C04.raw3_64Checked (eZ,⟨1504426912476031836395821,1516195231385858495664982⟩) (by decide +kernel)]
    decide +kernel

def entry3_65 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C04.cell3_65
  boxes := ABG4.FoldedParent.R03C04.fourth3_65
  checked := ABG4.FoldedParent.R03C04.cell3_65Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C04.raw3_65Checked (eZ,⟨1495399115420859968651192,1512233930243222846942377⟩) (by decide +kernel)]
    decide +kernel

def entry3_66 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C04.cell3_66
  boxes := ABG4.FoldedParent.R03C04.fourth3_66
  checked := ABG4.FoldedParent.R03C04.cell3_66Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C04.raw3_66Checked (eZ,⟨1484104047420856898117221,1505838749836996282952940⟩) (by decide +kernel)]
    decide +kernel

def entry3_67 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C04.cell3_67
  boxes := ABG4.FoldedParent.R03C04.fourth3_67
  checked := ABG4.FoldedParent.R03C04.cell3_67Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C04.raw3_67Checked (eZ,⟨1470578418922171135145417,1496993928530141309474559⟩) (by decide +kernel)]
    decide +kernel

def entry3_68 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C04.cell3_68
  boxes := ABG4.FoldedParent.R03C04.fourth3_68
  checked := ABG4.FoldedParent.R03C04.cell3_68Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C04.raw3_68Checked (eZ,⟨1454861997957264670221799,1485687091391732530485593⟩) (by decide +kernel)]
    decide +kernel

def entry3_69 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C04.cell3_69
  boxes := ABG4.FoldedParent.R03C04.fourth3_69
  checked := ABG4.FoldedParent.R03C04.cell3_69Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C04.raw3_69Checked (eZ,⟨1436997697390848647693502,1471909803350387176485161⟩) (by decide +kernel)]
    decide +kernel

def entry3_70 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C04.cell3_70
  boxes := ABG4.FoldedParent.R03C04.fourth3_70
  checked := ABG4.FoldedParent.R03C04.cell3_70Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C04.raw3_70Checked (eZ,⟨1417031737218506070731191,1455658220847618427745262⟩) (by decide +kernel)]
    decide +kernel

def entry3_71 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C04.cell3_71
  boxes := ABG4.FoldedParent.R03C04.fourth3_71
  checked := ABG4.FoldedParent.R03C04.cell3_71Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C04.raw3_71Checked (eZ,⟨1395015554382980440732409,1436932173508543401424771⟩) (by decide +kernel)]
    decide +kernel

def entry3_72 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C04.cell3_72
  boxes := ABG4.FoldedParent.R03C04.fourth3_72
  checked := ABG4.FoldedParent.R03C04.cell3_72Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C04.raw3_72Checked (eZ,⟨1371004423841773797379163,1415737798021944300836499⟩) (by decide +kernel)]
    decide +kernel

def entry3_73 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C04.cell3_73
  boxes := ABG4.FoldedParent.R03C04.fourth3_73
  checked := ABG4.FoldedParent.R03C04.cell3_73Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C04.raw3_73Checked (eZ,⟨1345056819734239838830045,1392089672141165425692428⟩) (by decide +kernel)]
    decide +kernel

def entry3_74 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C04.cell3_74
  boxes := ABG4.FoldedParent.R03C04.fourth3_74
  checked := ABG4.FoldedParent.R03C04.cell3_74Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C04.raw3_74Checked (eZ,⟨1317234556161248629750008,1366012485637373975205957⟩) (by decide +kernel)]
    decide +kernel

def entry3_75 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C04.cell3_75
  boxes := ABG4.FoldedParent.R03C04.fourth3_75
  checked := ABG4.FoldedParent.R03C04.cell3_75Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C04.raw3_75Checked (eZ,⟨1287616065105224585684127,1337529939351160208920894⟩) (by decide +kernel)]
    decide +kernel

def entry3_76 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C04.cell3_76
  boxes := ABG4.FoldedParent.R03C04.fourth3_76
  checked := ABG4.FoldedParent.R03C04.cell3_76Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C04.raw3_76Checked (eZ,⟨1256271823454153962501462,1306691925113756174471461⟩) (by decide +kernel)]
    decide +kernel

def entry3_77 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C04.cell3_77
  boxes := ABG4.FoldedParent.R03C04.fourth3_77
  checked := ABG4.FoldedParent.R03C04.cell3_77Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C04.raw3_77Checked (eZ,⟨1222289413338053676998290,1274552577486516527236186⟩) (by decide +kernel)]
    decide +kernel

def entry3_78 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C04.cell3_78
  boxes := ABG4.FoldedParent.R03C04.fourth3_78
  checked := ABG4.FoldedParent.R03C04.cell3_78Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C04.raw3_78Checked (eZ,⟨1185761455792730574049084,1241186018836966749649278⟩) (by decide +kernel)]
    decide +kernel

def entry3_79 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C04.cell3_79
  boxes := ABG4.FoldedParent.R03C04.fourth3_79
  checked := ABG4.FoldedParent.R03C04.cell3_79Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C04.raw3_79Checked (eZ,⟨1147518345394460822459552,1205957923164060507477354⟩) (by decide +kernel)]
    decide +kernel

def entry3_80 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C05.cell3_80
  boxes := ABG4.FoldedParent.R03C05.fourth3_80
  checked := ABG4.FoldedParent.R03C05.cell3_80Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C05.raw3_80Checked (eZ,⟨1107688996454116089763580,1168970068387288714302233⟩) (by decide +kernel)]
    decide +kernel

def entry3_81 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C05.cell3_81
  boxes := ABG4.FoldedParent.R03C05.fourth3_81
  checked := ABG4.FoldedParent.R03C05.cell3_81Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C05.raw3_81Checked (eZ,⟨1066413397289933254066482,1130353349905182712726449⟩) (by decide +kernel)]
    decide +kernel

def entry3_82 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C05.cell3_82
  boxes := ABG4.FoldedParent.R03C05.fourth3_82
  checked := ABG4.FoldedParent.R03C05.cell3_82Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C05.raw3_82Checked (eZ,⟨1023880322969062520721704,1090238163264166464214691⟩) (by decide +kernel)]
    decide +kernel

def entry3_83 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C05.cell3_83
  boxes := ABG4.FoldedParent.R03C05.fourth3_83
  checked := ABG4.FoldedParent.R03C05.cell3_83Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C05.raw3_83Checked (eZ,⟨980300017471652932860683,1048788453878419830078279⟩) (by decide +kernel)]
    decide +kernel

def entry3_84 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C05.cell3_84
  boxes := ABG4.FoldedParent.R03C05.fourth3_84
  checked := ABG4.FoldedParent.R03C05.cell3_84Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C05.raw3_84Checked (eZ,⟨935917763576440442090735,1006196934948702739604365⟩) (by decide +kernel)]
    decide +kernel

def entry3_85 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C05.cell3_85
  boxes := ABG4.FoldedParent.R03C05.fourth3_85
  checked := ABG4.FoldedParent.R03C05.cell3_85Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C05.raw3_85Checked (eZ,⟨891018105303007253244763,962689600949817004955470⟩) (by decide +kernel)]
    decide +kernel

def entry3_86 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C05.cell3_86
  boxes := ABG4.FoldedParent.R03C05.fourth3_86
  checked := ABG4.FoldedParent.R03C05.cell3_86Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C05.raw3_86Checked (eZ,⟨845928313379270732847679,918530402349703115652729⟩) (by decide +kernel)]
    decide +kernel

def entry3_87 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C05.cell3_87
  boxes := ABG4.FoldedParent.R03C05.fourth3_87
  checked := ABG4.FoldedParent.R03C05.cell3_87Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C05.raw3_87Checked (eZ,⟨801020050991091757073671,874025626068593624975852⟩) (by decide +kernel)]
    decide +kernel

def entry3_88 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C05.cell3_88
  boxes := ABG4.FoldedParent.R03C05.fourth3_88
  checked := ABG4.FoldedParent.R03C05.cell3_88Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C05.raw3_88Checked (eZ,⟨756707628481338756776392,829527165358021079157810⟩) (by decide +kernel)]
    decide +kernel

def entry3_89 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C05.cell3_89
  boxes := ABG4.FoldedParent.R03C05.fourth3_89
  checked := ABG4.FoldedParent.R03C05.cell3_89Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C05.raw3_89Checked (eZ,⟨710156373365306356374461,788616024090957757887443⟩) (by decide +kernel)]
    decide +kernel

def entry3_90 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C05.cell3_90
  boxes := ABG4.FoldedParent.R03C05.fourth3_90
  checked := ABG4.FoldedParent.R03C05.cell3_90Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C05.raw3_90Checked (eZ,⟨667954984425579820410210,745820498151410471817209⟩) (by decide +kernel)]
    decide +kernel

def entry3_91 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C05.cell3_91
  boxes := ABG4.FoldedParent.R03C05.fourth3_91
  checked := ABG4.FoldedParent.R03C05.cell3_91Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C05.raw3_91Checked (eZ,⟨627702251215862999680368,704374900792898543984413⟩) (by decide +kernel)]
    decide +kernel

def entry3_92 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C05.cell3_92
  boxes := ABG4.FoldedParent.R03C05.fourth3_92
  checked := ABG4.FoldedParent.R03C05.cell3_92Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C05.raw3_92Checked (eZ,⟨589925006407832640950206,664646054234394099137189⟩) (by decide +kernel)]
    decide +kernel

def entry3_93 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C05.cell3_93
  boxes := ABG4.FoldedParent.R03C05.fourth3_93
  checked := ABG4.FoldedParent.R03C05.cell3_93Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C05.raw3_93Checked (eZ,⟨554970454910999648079048,627051638484432583927270⟩) (by decide +kernel)]
    decide +kernel

def entry3_94 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C05.cell3_94
  boxes := ABG4.FoldedParent.R03C05.fourth3_94
  checked := ABG4.FoldedParent.R03C05.cell3_94Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C05.raw3_94Checked (eZ,⟨523005304564709679384626,591953033220713763343583⟩) (by decide +kernel)]
    decide +kernel

def entry3_95 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C05.cell3_95
  boxes := ABG4.FoldedParent.R03C05.fourth3_95
  checked := ABG4.FoldedParent.R03C05.cell3_95Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C05.raw3_95Checked (eZ,⟨493958854970629535747307,559603265330191803754071⟩) (by decide +kernel)]
    decide +kernel

def entry3_96 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C06.cell3_96
  boxes := ABG4.FoldedParent.R03C06.fourth3_96
  checked := ABG4.FoldedParent.R03C06.cell3_96Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C06.raw3_96Checked (eZ,⟨467458953172616035389513,530131622928147782627146⟩) (by decide +kernel)]
    decide +kernel

def entry3_97 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C06.cell3_97
  boxes := ABG4.FoldedParent.R03C06.fourth3_97
  checked := ABG4.FoldedParent.R03C06.cell3_97Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C06.raw3_97Checked (eZ,⟨443023259353674018523210,503337989420794383513315⟩) (by decide +kernel)]
    decide +kernel

def entry3_98 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C06.cell3_98
  boxes := ABG4.FoldedParent.R03C06.fourth3_98
  checked := ABG4.FoldedParent.R03C06.cell3_98Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C06.raw3_98Checked (eZ,⟨419972717708633920639092,478857294595794991186954⟩) (by decide +kernel)]
    decide +kernel

def entry3_99 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C06.cell3_99
  boxes := ABG4.FoldedParent.R03C06.fourth3_99
  checked := ABG4.FoldedParent.R03C06.cell3_99Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C06.raw3_99Checked (eZ,⟨397549357538795965879916,456219400057422595214265⟩) (by decide +kernel)]
    decide +kernel

def entry3_100 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C06.cell3_100
  boxes := ABG4.FoldedParent.R03C06.fourth3_100
  checked := ABG4.FoldedParent.R03C06.cell3_100Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C06.raw3_100Checked (eZ,⟨374935609391130629057583,435094334761062755074451⟩) (by decide +kernel)]
    decide +kernel

def entry3_101 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C06.cell3_101
  boxes := ABG4.FoldedParent.R03C06.fourth3_101
  checked := ABG4.FoldedParent.R03C06.cell3_101Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C06.raw3_101Checked (eZ,⟨352217720967594224498211,414659039850861013242424⟩) (by decide +kernel)]
    decide +kernel

def entry3_102 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C06.cell3_102
  boxes := ABG4.FoldedParent.R03C06.fourth3_102
  checked := ABG4.FoldedParent.R03C06.cell3_102Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C06.raw3_102Checked (eZ,⟨329352555813056631753541,395008944175802760773548⟩) (by decide +kernel)]
    decide +kernel

def entry3_103 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C06.cell3_103
  boxes := ABG4.FoldedParent.R03C06.fourth3_103
  checked := ABG4.FoldedParent.R03C06.cell3_103Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C06.raw3_103Checked (eZ,⟨306855614059254416662535,376872674491599322392642⟩) (by decide +kernel)]
    decide +kernel

def entry3_104 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C06.cell3_104
  boxes := ABG4.FoldedParent.R03C06.fourth3_104
  checked := ABG4.FoldedParent.R03C06.cell3_104Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C06.raw3_104Checked (eZ,⟨286539538702349460473539,361209725047135395217559⟩) (by decide +kernel)]
    decide +kernel

def entry3_105 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C06.cell3_105
  boxes := ABG4.FoldedParent.R03C06.fourth3_105
  checked := ABG4.FoldedParent.R03C06.cell3_105Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C06.raw3_105Checked (eZ,⟨271780907785990053479101,348938723234143665734307⟩) (by decide +kernel)]
    decide +kernel

def entry3_106 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C06.cell3_106
  boxes := ABG4.FoldedParent.R03C06.fourth3_106
  checked := ABG4.FoldedParent.R03C06.cell3_106Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C06.raw3_106Checked (eZ,⟨266046930655514812148288,341575636597851665465773⟩) (by decide +kernel)]
    decide +kernel

def entry3_107 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C06.cell3_107
  boxes := ABG4.FoldedParent.R03C06.fourth3_107
  checked := ABG4.FoldedParent.R03C06.cell3_107Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C06.raw3_107Checked (eZ,⟨271037808969802150444832,341191110266285570691494⟩) (by decide +kernel)]
    decide +kernel

def entry3_108 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C06.cell3_108
  boxes := ABG4.FoldedParent.R03C06.fourth3_108
  checked := ABG4.FoldedParent.R03C06.cell3_108Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C06.raw3_108Checked (eZ,⟨285975197536499813871798,349095249483294178696581⟩) (by decide +kernel)]
    decide +kernel

def entry3_109 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C06.cell3_109
  boxes := ABG4.FoldedParent.R03C06.fourth3_109
  checked := ABG4.FoldedParent.R03C06.cell3_109Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C06.raw3_109Checked (eZ,⟨308258982956111100471542,364767917145933298969899⟩) (by decide +kernel)]
    decide +kernel

def entry3_110 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C06.cell3_110
  boxes := ABG4.FoldedParent.R03C06.fourth3_110
  checked := ABG4.FoldedParent.R03C06.cell3_110Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C06.raw3_110Checked (eZ,⟨334824174218228870028270,386028575589524202482591⟩) (by decide +kernel)]
    decide +kernel

def entry3_111 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C06.cell3_111
  boxes := ABG4.FoldedParent.R03C06.fourth3_111
  checked := ABG4.FoldedParent.R03C06.cell3_111Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C06.raw3_111Checked (eZ,⟨363008046631441993763648,410124718283429306930880⟩) (by decide +kernel)]
    decide +kernel

def entry3_112 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C07.cell3_112
  boxes := ABG4.FoldedParent.R03C07.fourth3_112
  checked := ABG4.FoldedParent.R03C07.cell3_112Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C07.raw3_112Checked (eZ,⟨390535386349207377720303,434893270729302509379965⟩) (by decide +kernel)]
    decide +kernel

def entry3_113 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C07.cell3_113
  boxes := ABG4.FoldedParent.R03C07.fourth3_113
  checked := ABG4.FoldedParent.R03C07.cell3_113Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C07.raw3_113Checked (eZ,⟨417091070292668922016813,457456579021899285637970⟩) (by decide +kernel)]
    decide +kernel

def entry3_114 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C07.cell3_114
  boxes := ABG4.FoldedParent.R03C07.fourth3_114
  checked := ABG4.FoldedParent.R03C07.cell3_114Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C07.raw3_114Checked (eZ,⟨441348193550484461430283,477071664817661113968445⟩) (by decide +kernel)]
    decide +kernel

def entry3_115 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C07.cell3_115
  boxes := ABG4.FoldedParent.R03C07.fourth3_115
  checked := ABG4.FoldedParent.R03C07.cell3_115Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C07.raw3_115Checked (eZ,⟨462365669311534581128284,493481324797769003027775⟩) (by decide +kernel)]
    decide +kernel

def entry3_116 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C07.cell3_116
  boxes := ABG4.FoldedParent.R03C07.fourth3_116
  checked := ABG4.FoldedParent.R03C07.cell3_116Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C07.raw3_116Checked (eZ,⟨480104452539907172540357,506186009266547299477152⟩) (by decide +kernel)]
    decide +kernel

def entry3_117 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C07.cell3_117
  boxes := ABG4.FoldedParent.R03C07.fourth3_117
  checked := ABG4.FoldedParent.R03C07.cell3_117Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C07.raw3_117Checked (eZ,⟨494335995043454942784960,515380016823444656757535⟩) (by decide +kernel)]
    decide +kernel

def entry3_118 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C07.cell3_118
  boxes := ABG4.FoldedParent.R03C07.fourth3_118
  checked := ABG4.FoldedParent.R03C07.cell3_118Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C07.raw3_118Checked (eZ,⟨505024418188058700304518,521461241170573041649520⟩) (by decide +kernel)]
    decide +kernel

def entry3_119 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C07.cell3_119
  boxes := ABG4.FoldedParent.R03C07.fourth3_119
  checked := ABG4.FoldedParent.R03C07.cell3_119Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C07.raw3_119Checked (eZ,⟨512259378177777400113441,525023478390548843124086⟩) (by decide +kernel)]
    decide +kernel

def entry3_120 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C07.cell3_120
  boxes := ABG4.FoldedParent.R03C07.fourth3_120
  checked := ABG4.FoldedParent.R03C07.cell3_120Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C07.raw3_120Checked (eZ,⟨516591723449155616711604,526455181656442211721852⟩) (by decide +kernel)]
    decide +kernel

def entry3_121 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C07.cell3_121
  boxes := ABG4.FoldedParent.R03C07.fourth3_121
  checked := ABG4.FoldedParent.R03C07.cell3_121Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C07.raw3_121Checked (eZ,⟨518504570589546665910644,526409412867282248112386⟩) (by decide +kernel)]
    decide +kernel

def entry3_122 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C07.cell3_122
  boxes := ABG4.FoldedParent.R03C07.fourth3_122
  checked := ABG4.FoldedParent.R03C07.cell3_122Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C07.raw3_122Checked (eZ,⟨517538025957155347145458,526599474088702364912962⟩) (by decide +kernel)]
    decide +kernel

def entry3_123 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C07.cell3_123
  boxes := ABG4.FoldedParent.R03C07.fourth3_123
  checked := ABG4.FoldedParent.R03C07.cell3_123Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C07.raw3_123Checked (eZ,⟨515965009296040962071059,526022148147351485345968⟩) (by decide +kernel)]
    decide +kernel

def entry3_124 : MergeEntry where
  candidate := ABG4.FoldedParent.R03C07.cell3_124
  boxes := ABG4.FoldedParent.R03C07.fourth3_124
  checked := ABG4.FoldedParent.R03C07.cell3_124Checked
  vertical := by
    rw [ABG4.FoldedParent.R03C07.raw3_124Checked (eZ,⟨514500339229554767056188,525125716783377612635281⟩) (by decide +kernel)]
    decide +kernel

def entries : Array MergeEntry := #[entry3_3,entry3_4,entry3_5,entry3_6,entry3_7,entry3_8,entry3_9,entry3_10,entry3_11,entry3_12,entry3_13,entry3_14,entry3_15,entry3_16,entry3_17,entry3_18,entry3_19,entry3_20,entry3_21,entry3_22,entry3_23,entry3_24,entry3_25,entry3_26,entry3_27,entry3_28,entry3_29,entry3_30,entry3_31,entry3_32,entry3_33,entry3_34,entry3_35,entry3_36,entry3_37,entry3_38,entry3_39,entry3_40,entry3_41,entry3_42,entry3_43,entry3_44,entry3_45,entry3_46,entry3_47,entry3_48,entry3_49,entry3_50,entry3_51,entry3_52,entry3_53,entry3_54,entry3_55,entry3_56,entry3_57,entry3_58,entry3_59,entry3_60,entry3_61,entry3_62,entry3_63,entry3_64,entry3_65,entry3_66,entry3_67,entry3_68,entry3_69,entry3_70,entry3_71,entry3_72,entry3_73,entry3_74,entry3_75,entry3_76,entry3_77,entry3_78,entry3_79,entry3_80,entry3_81,entry3_82,entry3_83,entry3_84,entry3_85,entry3_86,entry3_87,entry3_88,entry3_89,entry3_90,entry3_91,entry3_92,entry3_93,entry3_94,entry3_95,entry3_96,entry3_97,entry3_98,entry3_99,entry3_100,entry3_101,entry3_102,entry3_103,entry3_104,entry3_105,entry3_106,entry3_107,entry3_108,entry3_109,entry3_110,entry3_111,entry3_112,entry3_113,entry3_114,entry3_115,entry3_116,entry3_117,entry3_118,entry3_119,entry3_120,entry3_121,entry3_122,entry3_123,entry3_124]

#print axioms entries

end ABG4.QuarterParentLedger.Row03
