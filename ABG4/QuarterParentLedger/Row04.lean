module

public import ABG4.R42QuarterParentMerge
public import ABG4.FoldedParent.R04C00.Proof
public import ABG4.FoldedParent.R04C01.Proof
public import ABG4.FoldedParent.R04C02.Proof
public import ABG4.FoldedParent.R04C03.Proof
public import ABG4.FoldedParent.R04C04.Proof
public import ABG4.FoldedParent.R04C05.Proof
public import ABG4.FoldedParent.R04C06.Proof
public import ABG4.FoldedParent.R04C07.Proof
import all ABG4.FoldedParent.R04C00.Proof
import all ABG4.FoldedParent.R04C01.Proof
import all ABG4.FoldedParent.R04C02.Proof
import all ABG4.FoldedParent.R04C03.Proof
import all ABG4.FoldedParent.R04C04.Proof
import all ABG4.FoldedParent.R04C05.Proof
import all ABG4.FoldedParent.R04C06.Proof
import all ABG4.FoldedParent.R04C07.Proof

@[expose] public section
namespace ABG4.QuarterParentLedger.Row04

open ABG4.R42QuarterParent ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42Parent
  ABG4.FixedR42RowCache ABG4.ModalPartialJet

set_option maxRecDepth 4096
set_option maxHeartbeats 0

def entry4_4 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C00.cell4_4
  boxes := ABG4.FoldedParent.R04C00.fourth4_4
  checked := ABG4.FoldedParent.R04C00.cell4_4Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C00.raw4_4Checked (eZ,⟨506996726776146334006635,526141280488558261427421⟩) (by decide +kernel)]
    decide +kernel

def entry4_5 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C00.cell4_5
  boxes := ABG4.FoldedParent.R04C00.fourth4_5
  checked := ABG4.FoldedParent.R04C00.cell4_5Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C00.raw4_5Checked (eZ,⟨498185278859753406597031,522574853501226467212020⟩) (by decide +kernel)]
    decide +kernel

def entry4_6 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C00.cell4_6
  boxes := ABG4.FoldedParent.R04C00.fourth4_6
  checked := ABG4.FoldedParent.R04C00.cell4_6Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C00.raw4_6Checked (eZ,⟨486090140303297331000448,516444679623827844050213⟩) (by decide +kernel)]
    decide +kernel

def entry4_7 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C00.cell4_7
  boxes := ABG4.FoldedParent.R04C00.fourth4_7
  checked := ABG4.FoldedParent.R04C00.cell4_7Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C00.raw4_7Checked (eZ,⟨470710401930306362565617,507127236648790519932280⟩) (by decide +kernel)]
    decide +kernel

def entry4_8 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C00.cell4_8
  boxes := ABG4.FoldedParent.R04C00.fourth4_8
  checked := ABG4.FoldedParent.R04C00.cell4_8Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C00.raw4_8Checked (eZ,⟨452137021219797377901176,494225347016980904413983⟩) (by decide +kernel)]
    decide +kernel

def entry4_9 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C00.cell4_9
  boxes := ABG4.FoldedParent.R04C00.fourth4_9
  checked := ABG4.FoldedParent.R04C00.cell4_9Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C00.raw4_9Checked (eZ,⟨430411076803287997534497,477794080763038795034517⟩) (by decide +kernel)]
    decide +kernel

def entry4_10 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C00.cell4_10
  boxes := ABG4.FoldedParent.R04C00.fourth4_10
  checked := ABG4.FoldedParent.R04C00.cell4_10Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C00.raw4_10Checked (eZ,⟨405940733193163388014798,458023731282221595253363⟩) (by decide +kernel)]
    decide +kernel

def entry4_11 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C00.cell4_11
  boxes := ABG4.FoldedParent.R04C00.fourth4_11
  checked := ABG4.FoldedParent.R04C00.cell4_11Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C00.raw4_11Checked (eZ,⟨379958192222348046037493,434962687931812038526902⟩) (by decide +kernel)]
    decide +kernel

def entry4_12 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C00.cell4_12
  boxes := ABG4.FoldedParent.R04C00.fourth4_12
  checked := ABG4.FoldedParent.R04C00.cell4_12Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C00.raw4_12Checked (eZ,⟨352805977865059934398413,410440723533830026755334⟩) (by decide +kernel)]
    decide +kernel

def entry4_13 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C00.cell4_13
  boxes := ABG4.FoldedParent.R04C00.fourth4_13
  checked := ABG4.FoldedParent.R04C00.cell4_13Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C00.raw4_13Checked (eZ,⟨324882830151867879972842,387335661206933017835549⟩) (by decide +kernel)]
    decide +kernel

def entry4_14 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C00.cell4_14
  boxes := ABG4.FoldedParent.R04C00.fourth4_14
  checked := ABG4.FoldedParent.R04C00.cell4_14Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C00.raw4_14Checked (eZ,⟨298912110016334175028093,367392693206658325078845⟩) (by decide +kernel)]
    decide +kernel

def entry4_15 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C00.cell4_15
  boxes := ABG4.FoldedParent.R04C00.fourth4_15
  checked := ABG4.FoldedParent.R04C00.cell4_15Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C00.raw4_15Checked (eZ,⟨277459553455324750684063,353338352873526404753231⟩) (by decide +kernel)]
    decide +kernel

def entry4_16 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C01.cell4_16
  boxes := ABG4.FoldedParent.R04C01.fourth4_16
  checked := ABG4.FoldedParent.R04C01.cell4_16Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C01.raw4_16Checked (eZ,⟨263583301265269847053131,347002965372560886721185⟩) (by decide +kernel)]
    decide +kernel

def entry4_17 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C01.cell4_17
  boxes := ABG4.FoldedParent.R04C01.fourth4_17
  checked := ABG4.FoldedParent.R04C01.cell4_17Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C01.raw4_17Checked (eZ,⟨259879960741976540867382,348388770015562824602756⟩) (by decide +kernel)]
    decide +kernel

def entry4_18 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C01.cell4_18
  boxes := ABG4.FoldedParent.R04C01.fourth4_18
  checked := ABG4.FoldedParent.R04C01.cell4_18Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C01.raw4_18Checked (eZ,⟨266976948977433937153662,355909027725886703455775⟩) (by decide +kernel)]
    decide +kernel

def entry4_19 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C01.cell4_19
  boxes := ABG4.FoldedParent.R04C01.fourth4_19
  checked := ABG4.FoldedParent.R04C01.cell4_19Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C01.raw4_19Checked (eZ,⟨282812471452817720441152,367735846603249764599149⟩) (by decide +kernel)]
    decide +kernel

def entry4_20 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C01.cell4_20
  boxes := ABG4.FoldedParent.R04C01.fourth4_20
  checked := ABG4.FoldedParent.R04C01.cell4_20Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C01.raw4_20Checked (eZ,⟨303476084031810290247362,382953688618324235470886⟩) (by decide +kernel)]
    decide +kernel

def entry4_21 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C01.cell4_21
  boxes := ABG4.FoldedParent.R04C01.fourth4_21
  checked := ABG4.FoldedParent.R04C01.cell4_21Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C01.raw4_21Checked (eZ,⟨326459479132097909796854,400038462963274687853194⟩) (by decide +kernel)]
    decide +kernel

def entry4_22 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C01.cell4_22
  boxes := ABG4.FoldedParent.R04C01.fourth4_22
  checked := ABG4.FoldedParent.R04C01.cell4_22Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C01.raw4_22Checked (eZ,⟨349892599940001480981359,418330829407552929462793⟩) (by decide +kernel)]
    decide +kernel

def entry4_23 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C01.cell4_23
  boxes := ABG4.FoldedParent.R04C01.fourth4_23
  checked := ABG4.FoldedParent.R04C01.cell4_23Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C01.raw4_23Checked (eZ,⟨372739253480096424240401,437803644878060269615753⟩) (by decide +kernel)]
    decide +kernel

def entry4_24 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C01.cell4_24
  boxes := ABG4.FoldedParent.R04C01.fourth4_24
  checked := ABG4.FoldedParent.R04C01.cell4_24Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C01.raw4_24Checked (eZ,⟨395106117991645953732351,458418995217686495897943⟩) (by decide +kernel)]
    decide +kernel

def entry4_25 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C01.cell4_25
  boxes := ABG4.FoldedParent.R04C01.fourth4_25
  checked := ABG4.FoldedParent.R04C01.cell4_25Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C01.raw4_25Checked (eZ,⟨417283486029716748453473,480697487953850666241585⟩) (by decide +kernel)]
    decide +kernel

def entry4_26 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C01.cell4_26
  boxes := ABG4.FoldedParent.R04C01.fourth4_26
  checked := ABG4.FoldedParent.R04C01.cell4_26Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C01.raw4_26Checked (eZ,⟨440379204684347209199863,504716613505869150150399⟩) (by decide +kernel)]
    decide +kernel

def entry4_27 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C01.cell4_27
  boxes := ABG4.FoldedParent.R04C01.fourth4_27
  checked := ABG4.FoldedParent.R04C01.cell4_27Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C01.raw4_27Checked (eZ,⟨465211366561401179832396,530895179006194738030449⟩) (by decide +kernel)]
    decide +kernel

def entry4_28 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C01.cell4_28
  boxes := ABG4.FoldedParent.R04C01.fourth4_28
  checked := ABG4.FoldedParent.R04C01.cell4_28Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C01.raw4_28Checked (eZ,⟨492451376129263974444610,559591761812670608144232⟩) (by decide +kernel)]
    decide +kernel

def entry4_29 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C01.cell4_29
  boxes := ABG4.FoldedParent.R04C01.fourth4_29
  checked := ABG4.FoldedParent.R04C01.cell4_29Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C01.raw4_29Checked (eZ,⟨521893881144811702810696,591663807645070589944164⟩) (by decide +kernel)]
    decide +kernel

def entry4_30 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C01.cell4_30
  boxes := ABG4.FoldedParent.R04C01.fourth4_30
  checked := ABG4.FoldedParent.R04C01.cell4_30Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C01.raw4_30Checked (eZ,⟨553845601705277755344785,627008448529327560003500⟩) (by decide +kernel)]
    decide +kernel

def entry4_31 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C01.cell4_31
  boxes := ABG4.FoldedParent.R04C01.fourth4_31
  checked := ABG4.FoldedParent.R04C01.cell4_31Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C01.raw4_31Checked (eZ,⟨588823505986517388003365,664885990900489206000846⟩) (by decide +kernel)]
    decide +kernel

def entry4_32 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C02.cell4_32
  boxes := ABG4.FoldedParent.R04C02.fourth4_32
  checked := ABG4.FoldedParent.R04C02.cell4_32Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C02.raw4_32Checked (eZ,⟨626642200741360351607652,704917502189585018029213⟩) (by decide +kernel)]
    decide +kernel

def entry4_33 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C02.cell4_33
  boxes := ABG4.FoldedParent.R04C02.fourth4_33
  checked := ABG4.FoldedParent.R04C02.cell4_33Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C02.raw4_33Checked (eZ,⟨666962779729419460284483,746648035534542682910003⟩) (by decide +kernel)]
    decide +kernel

def entry4_34 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C02.cell4_34
  boxes := ABG4.FoldedParent.R04C02.fourth4_34
  checked := ABG4.FoldedParent.R04C02.cell4_34Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C02.raw4_34Checked (eZ,⟨709340030778977366958988,789608302493398419224924⟩) (by decide +kernel)]
    decide +kernel

def entry4_35 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C02.cell4_35
  boxes := ABG4.FoldedParent.R04C02.fourth4_35
  checked := ABG4.FoldedParent.R04C02.cell4_35Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C02.raw4_35Checked (eZ,⟨756326946372016249864230,830415887127384349065390⟩) (by decide +kernel)]
    decide +kernel

def entry4_36 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C02.cell4_36
  boxes := ABG4.FoldedParent.R04C02.fourth4_36
  checked := ABG4.FoldedParent.R04C02.cell4_36Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C02.raw4_36Checked (eZ,⟨800766837343823454820994,875067987579679390790143⟩) (by decide +kernel)]
    decide +kernel

def entry4_37 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C02.cell4_37
  boxes := ABG4.FoldedParent.R04C02.fourth4_37
  checked := ABG4.FoldedParent.R04C02.cell4_37Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C02.raw4_37Checked (eZ,⟨845772442681220881889107,919720113560370124275377⟩) (by decide +kernel)]
    decide +kernel

def entry4_38 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C02.cell4_38
  boxes := ABG4.FoldedParent.R04C02.fourth4_38
  checked := ABG4.FoldedParent.R04C02.cell4_38Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C02.raw4_38Checked (eZ,⟨890863672063728794733323,964086296775118862589669⟩) (by decide +kernel)]
    decide +kernel

def entry4_39 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C02.cell4_39
  boxes := ABG4.FoldedParent.R04C02.fourth4_39
  checked := ABG4.FoldedParent.R04C02.cell4_39Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C02.raw4_39Checked (eZ,⟨935767070833673081591876,1007764027146425230525589⟩) (by decide +kernel)]
    decide +kernel

def entry4_40 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C02.cell4_40
  boxes := ABG4.FoldedParent.R04C02.fourth4_40
  checked := ABG4.FoldedParent.R04C02.cell4_40Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C02.raw4_40Checked (eZ,⟨980154849055215313511517,1050492876301954971809212⟩) (by decide +kernel)]
    decide +kernel

def entry4_41 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C02.cell4_41
  boxes := ABG4.FoldedParent.R04C02.fourth4_41
  checked := ABG4.FoldedParent.R04C02.cell4_41Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C02.raw4_41Checked (eZ,⟨1023742024697230491095870,1092050748238112392353935⟩) (by decide +kernel)]
    decide +kernel

def entry4_42 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C02.cell4_42
  boxes := ABG4.FoldedParent.R04C02.fourth4_42
  checked := ABG4.FoldedParent.R04C02.cell4_42Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C02.raw4_42Checked (eZ,⟨1066282949142661070538860,1132248853848840377961311⟩) (by decide +kernel)]
    decide +kernel

def entry4_43 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C02.cell4_43
  boxes := ABG4.FoldedParent.R04C02.fourth4_43
  checked := ABG4.FoldedParent.R04C02.cell4_43Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C02.raw4_43Checked (eZ,⟨1107567075550886011222345,1170926989483613013046841⟩) (by decide +kernel)]
    decide +kernel

def entry4_44 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C02.cell4_44
  boxes := ABG4.FoldedParent.R04C02.fourth4_44
  checked := ABG4.FoldedParent.R04C02.cell4_44Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C02.raw4_44Checked (eZ,⟨1147407591885948971018585,1207956045911921964134300⟩) (by decide +kernel)]
    decide +kernel

def entry4_45 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C02.cell4_45
  boxes := ABG4.FoldedParent.R04C02.fourth4_45
  checked := ABG4.FoldedParent.R04C02.cell4_45Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C02.raw4_45Checked (eZ,⟨1185658993797960739187889,1243213391276170193341008⟩) (by decide +kernel)]
    decide +kernel

def entry4_46 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C02.cell4_46
  boxes := ABG4.FoldedParent.R04C02.fourth4_46
  checked := ABG4.FoldedParent.R04C02.cell4_46Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C02.raw4_46Checked (eZ,⟨1222195693432430336213115,1276596641033582930861877⟩) (by decide +kernel)]
    decide +kernel

def entry4_47 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C02.cell4_47
  boxes := ABG4.FoldedParent.R04C02.fourth4_47
  checked := ABG4.FoldedParent.R04C02.cell4_47Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C02.raw4_47Checked (eZ,⟨1256194963454801838031617,1308734716876560013744473⟩) (by decide +kernel)]
    decide +kernel

def entry4_48 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C03.cell4_48
  boxes := ABG4.FoldedParent.R04C03.fourth4_48
  checked := ABG4.FoldedParent.R04C03.cell4_48Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C03.raw4_48Checked (eZ,⟨1287419165762080389264772,1339700509818668837139919⟩) (by decide +kernel)]
    decide +kernel

def entry4_49 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C03.cell4_49
  boxes := ABG4.FoldedParent.R04C03.fourth4_49
  checked := ABG4.FoldedParent.R04C03.cell4_49Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C03.raw4_49Checked (eZ,⟨1316917834023902899977257,1368304481709827781658381⟩) (by decide +kernel)]
    decide +kernel

def entry4_50 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C03.cell4_50
  boxes := ABG4.FoldedParent.R04C03.fourth4_50
  checked := ABG4.FoldedParent.R04C03.cell4_50Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C03.raw4_50Checked (eZ,⟨1344633752686596764231599,1394484952313849438945398⟩) (by decide +kernel)]
    decide +kernel

def entry4_51 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C03.cell4_51
  boxes := ABG4.FoldedParent.R04C03.fourth4_51
  checked := ABG4.FoldedParent.R04C03.cell4_51Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C03.raw4_51Checked (eZ,⟨1370493453019838169916208,1418214518029216376540070⟩) (by decide +kernel)]
    decide +kernel

def entry4_52 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C03.cell4_52
  boxes := ABG4.FoldedParent.R04C03.fourth4_52
  checked := ABG4.FoldedParent.R04C03.cell4_52Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C03.raw4_52Checked (eZ,⟨1394426170025065632063264,1439478513249188507135769⟩) (by decide +kernel)]
    decide +kernel

def entry4_53 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C03.cell4_53
  boxes := ABG4.FoldedParent.R04C03.fourth4_53
  checked := ABG4.FoldedParent.R04C03.cell4_53Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C03.raw4_53Checked (eZ,⟨1416370405831804770147793,1458266292910952608420984⟩) (by decide +kernel)]
    decide +kernel

def entry4_54 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C03.cell4_54
  boxes := ABG4.FoldedParent.R04C03.fourth4_54
  checked := ABG4.FoldedParent.R04C03.cell4_54Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C03.raw4_54Checked (eZ,⟨1436274667167632367607555,1474568703646428574669349⟩) (by decide +kernel)]
    decide +kernel

def entry4_55 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C03.cell4_55
  boxes := ABG4.FoldedParent.R04C03.fourth4_55
  checked := ABG4.FoldedParent.R04C03.cell4_55Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C03.raw4_55Checked (eZ,⟨1454086917622437766494866,1488387153925549580629103⟩) (by decide +kernel)]
    decide +kernel

def entry4_56 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C03.cell4_56
  boxes := ABG4.FoldedParent.R04C03.fourth4_56
  checked := ABG4.FoldedParent.R04C03.cell4_56Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C03.raw4_56Checked (eZ,⟨1469760036211081602103086,1499726918282768894587345⟩) (by decide +kernel)]
    decide +kernel

def entry4_57 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C03.cell4_57
  boxes := ABG4.FoldedParent.R04C03.fourth4_57
  checked := ABG4.FoldedParent.R04C03.cell4_57Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C03.raw4_57Checked (eZ,⟨1483250697865313414074246,1508597271713108610624744⟩) (by decide +kernel)]
    decide +kernel

def entry4_58 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C03.cell4_58
  boxes := ABG4.FoldedParent.R04C03.fourth4_58
  checked := ABG4.FoldedParent.R04C03.cell4_58Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C03.raw4_58Checked (eZ,⟨1494518661016786080764749,1515011405123987224256138⟩) (by decide +kernel)]
    decide +kernel

def entry4_59 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C03.cell4_59
  boxes := ABG4.FoldedParent.R04C03.fourth4_59
  checked := ABG4.FoldedParent.R04C03.cell4_59Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C03.raw4_59Checked (eZ,⟨1503526832530742981256021,1518985726744984774790279⟩) (by decide +kernel)]
    decide +kernel

def entry4_60 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C03.cell4_60
  boxes := ABG4.FoldedParent.R04C03.fourth4_60
  checked := ABG4.FoldedParent.R04C03.cell4_60Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C03.raw4_60Checked (eZ,⟨1510241080414079636071851,1520539571570291326745396⟩) (by decide +kernel)]
    decide +kernel

def entry4_61 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C03.cell4_61
  boxes := ABG4.FoldedParent.R04C03.fourth4_61
  checked := ABG4.FoldedParent.R04C03.cell4_61Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C03.raw4_61Checked (eZ,⟨1514630104062892849710056,1519694991311764548790619⟩) (by decide +kernel)]
    decide +kernel

def entry4_62 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C03.cell4_62
  boxes := ABG4.FoldedParent.R04C03.fourth4_62
  checked := ABG4.FoldedParent.R04C03.cell4_62Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C03.raw4_62Checked (eZ,⟨1514039546652812588442739,1519102974617289101951106⟩) (by decide +kernel)]
    decide +kernel

def entry4_63 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C03.cell4_63
  boxes := ABG4.FoldedParent.R04C03.fourth4_63
  checked := ABG4.FoldedParent.R04C03.cell4_63Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C03.raw4_63Checked (eZ,⟨1509242217813148054054555,1517991092674185436527963⟩) (by decide +kernel)]
    decide +kernel

def entry4_64 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C04.cell4_64
  boxes := ABG4.FoldedParent.R04C04.fourth4_64
  checked := ABG4.FoldedParent.R04C04.cell4_64Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C04.raw4_64Checked (eZ,⟨1501388716700640766298412,1515216063900226466717198⟩) (by decide +kernel)]
    decide +kernel

def entry4_65 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C04.cell4_65
  boxes := ABG4.FoldedParent.R04C04.fourth4_65
  checked := ABG4.FoldedParent.R04C04.cell4_65Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C04.raw4_65Checked (eZ,⟨1491226932120426183809128,1510041726140412005755251⟩) (by decide +kernel)]
    decide +kernel

def entry4_66 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C04.cell4_66
  boxes := ABG4.FoldedParent.R04C04.fourth4_66
  checked := ABG4.FoldedParent.R04C04.cell4_66Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C04.raw4_66Checked (eZ,⟨1478815681947203377455302,1502426913949236188489529⟩) (by decide +kernel)]
    decide +kernel

def entry4_67 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C04.cell4_67
  boxes := ABG4.FoldedParent.R04C04.fourth4_67
  checked := ABG4.FoldedParent.R04C04.cell4_67Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C04.raw4_67Checked (eZ,⟨1464192928375778749087515,1492357490455238002826445⟩) (by decide +kernel)]
    decide +kernel

def entry4_68 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C04.cell4_68
  boxes := ABG4.FoldedParent.R04C04.fourth4_68
  checked := ABG4.FoldedParent.R04C04.cell4_68Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C04.raw4_68Checked (eZ,⟨1447399758133679855667517,1479822858800281850574113⟩) (by decide +kernel)]
    decide +kernel

def entry4_69 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C04.cell4_69
  boxes := ABG4.FoldedParent.R04C04.fourth4_69
  checked := ABG4.FoldedParent.R04C04.cell4_69Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C04.raw4_69Checked (eZ,⟨1428480093607609811192043,1464816970357979213659167⟩) (by decide +kernel)]
    decide +kernel

def entry4_70 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C04.cell4_70
  boxes := ABG4.FoldedParent.R04C04.fourth4_70
  checked := ABG4.FoldedParent.R04C04.cell4_70Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C04.raw4_70Checked (eZ,⟨1407482533072075196537466,1447337365472712397325567⟩) (by decide +kernel)]
    decide +kernel

def entry4_71 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C04.cell4_71
  boxes := ABG4.FoldedParent.R04C04.fourth4_71
  checked := ABG4.FoldedParent.R04C04.cell4_71Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C04.raw4_71Checked (eZ,⟨1384459824308923983111936,1427386811818469257739530⟩) (by decide +kernel)]
    decide +kernel

def entry4_72 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C04.cell4_72
  boxes := ABG4.FoldedParent.R04C04.fourth4_72
  checked := ABG4.FoldedParent.R04C04.cell4_72Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C04.raw4_72Checked (eZ,⟨1359469155754629086455259,1404974363769342387517794⟩) (by decide +kernel)]
    decide +kernel

def entry4_73 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C04.cell4_73
  boxes := ABG4.FoldedParent.R04C04.fourth4_73
  checked := ABG4.FoldedParent.R04C04.cell4_73Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C04.raw4_73Checked (eZ,⟨1332566542751313355467595,1380122604840581210575276⟩) (by decide +kernel)]
    decide +kernel

def entry4_74 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C04.cell4_74
  boxes := ABG4.FoldedParent.R04C04.fourth4_74
  checked := ABG4.FoldedParent.R04C04.cell4_74Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C04.raw4_74Checked (eZ,⟨1303825364245046103438463,1352851075795994260313933⟩) (by decide +kernel)]
    decide +kernel

def entry4_75 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C04.cell4_75
  boxes := ABG4.FoldedParent.R04C04.fourth4_75
  checked := ABG4.FoldedParent.R04C04.cell4_75Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C04.raw4_75Checked (eZ,⟨1273317810396978232229076,1323197185175097587553965⟩) (by decide +kernel)]
    decide +kernel

def entry4_76 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C04.cell4_76
  boxes := ABG4.FoldedParent.R04C04.fourth4_76
  checked := ABG4.FoldedParent.R04C04.cell4_76Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C04.raw4_76Checked (eZ,⟨1240990829776690201093146,1291343083799043274333855⟩) (by decide +kernel)]
    decide +kernel

def entry4_77 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C04.cell4_77
  boxes := ABG4.FoldedParent.R04C04.fourth4_77
  checked := ABG4.FoldedParent.R04C04.cell4_77Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C04.raw4_77Checked (eZ,⟨1205353598189523863809998,1258931562183697987483440⟩) (by decide +kernel)]
    decide +kernel

def entry4_78 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C04.cell4_78
  boxes := ABG4.FoldedParent.R04C04.fourth4_78
  checked := ABG4.FoldedParent.R04C04.cell4_78Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C04.raw4_78Checked (eZ,⟨1167934918427226008539336,1224612552122724700100771⟩) (by decide +kernel)]
    decide +kernel

def entry4_79 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C04.cell4_79
  boxes := ABG4.FoldedParent.R04C04.fourth4_79
  checked := ABG4.FoldedParent.R04C04.cell4_79Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C04.raw4_79Checked (eZ,⟨1128856737873411258220529,1188474500694834813538379⟩) (by decide +kernel)]
    decide +kernel

def entry4_80 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C05.cell4_80
  boxes := ABG4.FoldedParent.R04C05.fourth4_80
  checked := ABG4.FoldedParent.R04C05.cell4_80Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C05.raw4_80Checked (eZ,⟨1088247307716821138277000,1150636305852345001261282⟩) (by decide +kernel)]
    decide +kernel

def entry4_81 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C05.cell4_81
  boxes := ABG4.FoldedParent.R04C05.fourth4_81
  checked := ABG4.FoldedParent.R04C05.cell4_81Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C05.raw4_81Checked (eZ,⟨1046271260658095564192391,1111224491409828668771757⟩) (by decide +kernel)]
    decide +kernel

def entry4_82 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C05.cell4_82
  boxes := ABG4.FoldedParent.R04C05.fourth4_82
  checked := ABG4.FoldedParent.R04C05.cell4_82Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C05.raw4_82Checked (eZ,⟨1003125100560808337025966,1070384853102155448732138⟩) (by decide +kernel)]
    decide +kernel

def entry4_83 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C05.cell4_83
  boxes := ABG4.FoldedParent.R04C05.fourth4_83
  checked := ABG4.FoldedParent.R04C05.cell4_83Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C05.raw4_83Checked (eZ,⟨959033931301723940203542,1028293706171415107928889⟩) (by decide +kernel)]
    decide +kernel

def entry4_84 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C05.cell4_84
  boxes := ABG4.FoldedParent.R04C05.fourth4_84
  checked := ABG4.FoldedParent.R04C05.cell4_84Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C05.raw4_84Checked (eZ,⟨914260092415020339547611,985158224323298890101342⟩) (by decide +kernel)]
    decide +kernel

def entry4_85 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C05.cell4_85
  boxes := ABG4.FoldedParent.R04C05.fourth4_85
  checked := ABG4.FoldedParent.R04C05.cell4_85Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C05.raw4_85Checked (eZ,⟨869107319623796011558996,941221128071553313227242⟩) (by decide +kernel)]
    decide +kernel

def entry4_86 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C05.cell4_86
  boxes := ABG4.FoldedParent.R04C05.fourth4_86
  checked := ABG4.FoldedParent.R04C05.cell4_86Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C05.raw4_86Checked (eZ,⟨823923814590412833825509,896765392437782784331502⟩) (by decide +kernel)]
    decide +kernel

def entry4_87 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C05.cell4_87
  boxes := ABG4.FoldedParent.R04C05.fourth4_87
  checked := ABG4.FoldedParent.R04C05.cell4_87Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C05.raw4_87Checked (eZ,⟨779102956539016902998193,852118382938368879502348⟩) (by decide +kernel)]
    decide +kernel

def entry4_88 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C05.cell4_88
  boxes := ABG4.FoldedParent.R04C05.fourth4_88
  checked := ABG4.FoldedParent.R04C05.cell4_88Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C05.raw4_88Checked (eZ,⟨734979522161347879487742,807754619164406062734639⟩) (by decide +kernel)]
    decide +kernel

def entry4_89 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C05.cell4_89
  boxes := ABG4.FoldedParent.R04C05.fourth4_89
  checked := ABG4.FoldedParent.R04C05.cell4_89Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C05.raw4_89Checked (eZ,⟨688808466987728351464720,767204963690057515638968⟩) (by decide +kernel)]
    decide +kernel

def entry4_90 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C05.cell4_90
  boxes := ABG4.FoldedParent.R04C05.fourth4_90
  checked := ABG4.FoldedParent.R04C05.cell4_90Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C05.raw4_90Checked (eZ,⟨647364169133974550111731,724840839249119170334284⟩) (by decide +kernel)]
    decide +kernel

def entry4_91 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C05.cell4_91
  boxes := ABG4.FoldedParent.R04C05.fourth4_91
  checked := ABG4.FoldedParent.R04C05.cell4_91Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C05.raw4_91Checked (eZ,⟨608121119838856603964894,684025637183392760111577⟩) (by decide +kernel)]
    decide +kernel

def entry4_92 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C05.cell4_92
  boxes := ABG4.FoldedParent.R04C05.fourth4_92
  checked := ABG4.FoldedParent.R04C05.cell4_92Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C05.raw4_92Checked (eZ,⟨571550461859507219398436,645155075063049452311265⟩) (by decide +kernel)]
    decide +kernel

def entry4_93 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C05.cell4_93
  boxes := ABG4.FoldedParent.R04C05.fourth4_93
  checked := ABG4.FoldedParent.R04C05.cell4_93Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C05.raw4_93Checked (eZ,⟨537955984322482429576928,608619322835003721843616⟩) (by decide +kernel)]
    decide +kernel

def entry4_94 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C05.cell4_94
  boxes := ABG4.FoldedParent.R04C05.fourth4_94
  checked := ABG4.FoldedParent.R04C05.cell4_94Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C05.raw4_94Checked (eZ,⟨507421798464250866224331,574741682797452297805133⟩) (by decide +kernel)]
    decide +kernel

def entry4_95 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C05.cell4_95
  boxes := ABG4.FoldedParent.R04C05.fourth4_95
  checked := ABG4.FoldedParent.R04C05.cell4_95Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C05.raw4_95Checked (eZ,⟨479766370668746509932425,543721388922300830530118⟩) (by decide +kernel)]
    decide +kernel

def entry4_96 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C06.cell4_96
  boxes := ABG4.FoldedParent.R04C06.fourth4_96
  checked := ABG4.FoldedParent.R04C06.cell4_96Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C06.raw4_96Checked (eZ,⟨454524060646230276544407,515594103108281489496347⟩) (by decide +kernel)]
    decide +kernel

def entry4_97 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C06.cell4_97
  boxes := ABG4.FoldedParent.R04C06.fourth4_97
  checked := ABG4.FoldedParent.R04C06.cell4_97Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C06.raw4_97Checked (eZ,⟨431156108548240461328339,490042673947154934192073⟩) (by decide +kernel)]
    decide +kernel

def entry4_98 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C06.cell4_98
  boxes := ABG4.FoldedParent.R04C06.fourth4_98
  checked := ABG4.FoldedParent.R04C06.cell4_98Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C06.raw4_98Checked (eZ,⟨408928981079384214316868,466640069154642306947927⟩) (by decide +kernel)]
    decide +kernel

def entry4_99 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C06.cell4_99
  boxes := ABG4.FoldedParent.R04C06.fourth4_99
  checked := ABG4.FoldedParent.R04C06.cell4_99Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C06.raw4_99Checked (eZ,⟨387003633894140855066034,444977803986552095561188⟩) (by decide +kernel)]
    decide +kernel

def entry4_100 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C06.cell4_100
  boxes := ABG4.FoldedParent.R04C06.fourth4_100
  checked := ABG4.FoldedParent.R04C06.cell4_100Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C06.raw4_100Checked (eZ,⟨364918983854018890039977,424476093339805752496775⟩) (by decide +kernel)]
    decide +kernel

def entry4_101 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C06.cell4_101
  boxes := ABG4.FoldedParent.R04C06.fourth4_101
  checked := ABG4.FoldedParent.R04C06.cell4_101Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C06.raw4_101Checked (eZ,⟨342579020044500219359564,404743408812555055040485⟩) (by decide +kernel)]
    decide +kernel

def entry4_102 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C06.cell4_102
  boxes := ABG4.FoldedParent.R04C06.fourth4_102
  checked := ABG4.FoldedParent.R04C06.cell4_102Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C06.raw4_102Checked (eZ,⟨320468487075388762312817,385742075955740574343770⟩) (by decide +kernel)]
    decide +kernel

def entry4_103 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C06.cell4_103
  boxes := ABG4.FoldedParent.R04C06.fourth4_103
  checked := ABG4.FoldedParent.R04C06.cell4_103Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C06.raw4_103Checked (eZ,⟨299093169038198303564807,368724181464366345992566⟩) (by decide +kernel)]
    decide +kernel

def entry4_104 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C06.cell4_104
  boxes := ABG4.FoldedParent.R04C06.fourth4_104
  checked := ABG4.FoldedParent.R04C06.cell4_104Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C06.raw4_104Checked (eZ,⟨281020502937563468802716,354420328606008900964047⟩) (by decide +kernel)]
    decide +kernel

def entry4_105 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C06.cell4_105
  boxes := ABG4.FoldedParent.R04C06.fourth4_105
  checked := ABG4.FoldedParent.R04C06.cell4_105Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C06.raw4_105Checked (eZ,⟨269715836217521079855607,343937030334067093358230⟩) (by decide +kernel)]
    decide +kernel

def entry4_106 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C06.cell4_106
  boxes := ABG4.FoldedParent.R04C06.fourth4_106
  checked := ABG4.FoldedParent.R04C06.cell4_106Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C06.raw4_106Checked (eZ,⟨267984336268959777043427,339101432175923305399497⟩) (by decide +kernel)]
    decide +kernel

def entry4_107 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C06.cell4_107
  boxes := ABG4.FoldedParent.R04C06.fourth4_107
  checked := ABG4.FoldedParent.R04C06.cell4_107Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C06.raw4_107Checked (eZ,⟨276649886551827209354607,341745823032187347521915⟩) (by decide +kernel)]
    decide +kernel

def entry4_108 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C06.cell4_108
  boxes := ABG4.FoldedParent.R04C06.fourth4_108
  checked := ABG4.FoldedParent.R04C06.cell4_108Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C06.raw4_108Checked (eZ,⟨294206631032426947756938,352531997008941719503250⟩) (by decide +kernel)]
    decide +kernel

def entry4_109 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C06.cell4_109
  boxes := ABG4.FoldedParent.R04C06.fourth4_109
  checked := ABG4.FoldedParent.R04C06.cell4_109Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C06.raw4_109Checked (eZ,⟨317897495674714451430722,370239499373740314606572⟩) (by decide +kernel)]
    decide +kernel

def entry4_110 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C06.cell4_110
  boxes := ABG4.FoldedParent.R04C06.fourth4_110
  checked := ABG4.FoldedParent.R04C06.cell4_110Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C06.raw4_110Checked (eZ,⟨344751980218603261790008,392523275256930916033287⟩) (by decide +kernel)]
    decide +kernel

def entry4_111 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C06.cell4_111
  boxes := ABG4.FoldedParent.R04C06.fourth4_111
  checked := ABG4.FoldedParent.R04C06.cell4_111Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C06.raw4_111Checked (eZ,⟨372615587860200698762635,416547197996415115001821⟩) (by decide +kernel)]
    decide +kernel

def entry4_112 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C07.cell4_112
  boxes := ABG4.FoldedParent.R04C07.fourth4_112
  checked := ABG4.FoldedParent.R04C07.cell4_112Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C07.raw4_112Checked (eZ,⟨399292498497487502900917,440621419286938892504417⟩) (by decide +kernel)]
    decide +kernel

def entry4_113 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C07.cell4_113
  boxes := ABG4.FoldedParent.R04C07.fourth4_113
  checked := ABG4.FoldedParent.R04C07.cell4_113Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C07.raw4_113Checked (eZ,⟨424904480095771012947219,461913886329725288436251⟩) (by decide +kernel)]
    decide +kernel

def entry4_114 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C07.cell4_114
  boxes := ABG4.FoldedParent.R04C07.fourth4_114
  checked := ABG4.FoldedParent.R04C07.cell4_114Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C07.raw4_114Checked (eZ,⟨447825389266363440681487,480359059521626038622900⟩) (by decide +kernel)]
    decide +kernel

def entry4_115 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C07.cell4_115
  boxes := ABG4.FoldedParent.R04C07.fourth4_115
  checked := ABG4.FoldedParent.R04C07.cell4_115Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C07.raw4_115Checked (eZ,⟨467541552487701921956888,495547885813230507896902⟩) (by decide +kernel)]
    decide +kernel

def entry4_116 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C07.cell4_116
  boxes := ABG4.FoldedParent.R04C07.fourth4_116
  checked := ABG4.FoldedParent.R04C07.cell4_116Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C07.raw4_116Checked (eZ,⟨483969378565361281187656,507229096188101070524788⟩) (by decide +kernel)]
    decide +kernel

def entry4_117 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C07.cell4_117
  boxes := ABG4.FoldedParent.R04C07.fourth4_117
  checked := ABG4.FoldedParent.R04C07.cell4_117Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C07.raw4_117Checked (eZ,⟨496973672425552447312354,515654591442196176358666⟩) (by decide +kernel)]
    decide +kernel

def entry4_118 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C07.cell4_118
  boxes := ABG4.FoldedParent.R04C07.fourth4_118
  checked := ABG4.FoldedParent.R04C07.cell4_118Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C07.raw4_118Checked (eZ,⟨506600617579281053093346,521250365206929349506733⟩) (by decide +kernel)]
    decide +kernel

def entry4_119 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C07.cell4_119
  boxes := ABG4.FoldedParent.R04C07.fourth4_119
  checked := ABG4.FoldedParent.R04C07.cell4_119Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C07.raw4_119Checked (eZ,⟨512872172810660087179659,524750755599440510476277⟩) (by decide +kernel)]
    decide +kernel

def entry4_120 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C07.cell4_120
  boxes := ABG4.FoldedParent.R04C07.fourth4_120
  checked := ABG4.FoldedParent.R04C07.cell4_120Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C07.raw4_120Checked (eZ,⟨516549124676637505070974,526367154977599287692046⟩) (by decide +kernel)]
    decide +kernel

def entry4_121 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C07.cell4_121
  boxes := ABG4.FoldedParent.R04C07.fourth4_121
  checked := ABG4.FoldedParent.R04C07.cell4_121Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C07.raw4_121Checked (eZ,⟨518284359096281077026507,526567792814704103639846⟩) (by decide +kernel)]
    decide +kernel

def entry4_122 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C07.cell4_122
  boxes := ABG4.FoldedParent.R04C07.fourth4_122
  checked := ABG4.FoldedParent.R04C07.cell4_122Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C07.raw4_122Checked (eZ,⟨517922958709293712978049,526689382376422217794358⟩) (by decide +kernel)]
    decide +kernel

def entry4_123 : MergeEntry where
  candidate := ABG4.FoldedParent.R04C07.cell4_123
  boxes := ABG4.FoldedParent.R04C07.fourth4_123
  checked := ABG4.FoldedParent.R04C07.cell4_123Checked
  vertical := by
    rw [ABG4.FoldedParent.R04C07.raw4_123Checked (eZ,⟨516852997089439005049337,526480402623113619999912⟩) (by decide +kernel)]
    decide +kernel

def entries : Array MergeEntry := #[entry4_4,entry4_5,entry4_6,entry4_7,entry4_8,entry4_9,entry4_10,entry4_11,entry4_12,entry4_13,entry4_14,entry4_15,entry4_16,entry4_17,entry4_18,entry4_19,entry4_20,entry4_21,entry4_22,entry4_23,entry4_24,entry4_25,entry4_26,entry4_27,entry4_28,entry4_29,entry4_30,entry4_31,entry4_32,entry4_33,entry4_34,entry4_35,entry4_36,entry4_37,entry4_38,entry4_39,entry4_40,entry4_41,entry4_42,entry4_43,entry4_44,entry4_45,entry4_46,entry4_47,entry4_48,entry4_49,entry4_50,entry4_51,entry4_52,entry4_53,entry4_54,entry4_55,entry4_56,entry4_57,entry4_58,entry4_59,entry4_60,entry4_61,entry4_62,entry4_63,entry4_64,entry4_65,entry4_66,entry4_67,entry4_68,entry4_69,entry4_70,entry4_71,entry4_72,entry4_73,entry4_74,entry4_75,entry4_76,entry4_77,entry4_78,entry4_79,entry4_80,entry4_81,entry4_82,entry4_83,entry4_84,entry4_85,entry4_86,entry4_87,entry4_88,entry4_89,entry4_90,entry4_91,entry4_92,entry4_93,entry4_94,entry4_95,entry4_96,entry4_97,entry4_98,entry4_99,entry4_100,entry4_101,entry4_102,entry4_103,entry4_104,entry4_105,entry4_106,entry4_107,entry4_108,entry4_109,entry4_110,entry4_111,entry4_112,entry4_113,entry4_114,entry4_115,entry4_116,entry4_117,entry4_118,entry4_119,entry4_120,entry4_121,entry4_122,entry4_123]

#print axioms entries

end ABG4.QuarterParentLedger.Row04
