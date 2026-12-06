module

public import ABG4.R42QuarterParentMerge
public import ABG4.FoldedParent.R01C00.Proof
public import ABG4.FoldedParent.R01C01.Proof
public import ABG4.FoldedParent.R01C02.Proof
public import ABG4.FoldedParent.R01C03.Proof
public import ABG4.FoldedParent.R01C04.Proof
public import ABG4.FoldedParent.R01C05.Proof
public import ABG4.FoldedParent.R01C06.Proof
public import ABG4.FoldedParent.R01C07.Proof
import all ABG4.FoldedParent.R01C00.Proof
import all ABG4.FoldedParent.R01C01.Proof
import all ABG4.FoldedParent.R01C02.Proof
import all ABG4.FoldedParent.R01C03.Proof
import all ABG4.FoldedParent.R01C04.Proof
import all ABG4.FoldedParent.R01C05.Proof
import all ABG4.FoldedParent.R01C06.Proof
import all ABG4.FoldedParent.R01C07.Proof

@[expose] public section
namespace ABG4.QuarterParentLedger.Row01

open ABG4.R42QuarterParent ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42Parent
  ABG4.FixedR42RowCache ABG4.ModalPartialJet

set_option maxRecDepth 4096
set_option maxHeartbeats 0

def entry1_1 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C00.cell1_1
  boxes := ABG4.FoldedParent.R01C00.fourth1_1
  checked := ABG4.FoldedParent.R01C00.cell1_1Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C00.raw1_1Checked (eZ,⟨511618996405594295212513,524005229106226353893594⟩) (by decide +kernel)]
    decide +kernel

def entry1_2 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C00.cell1_2
  boxes := ABG4.FoldedParent.R01C00.fourth1_2
  checked := ABG4.FoldedParent.R01C00.cell1_2Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C00.raw1_2Checked (eZ,⟨513623314442108701379575,525902375557413686429983⟩) (by decide +kernel)]
    decide +kernel

def entry1_3 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C00.cell1_3
  boxes := ABG4.FoldedParent.R01C00.fourth1_3
  checked := ABG4.FoldedParent.R01C00.cell1_3Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C00.raw1_3Checked (eZ,⟨515862374094676467368312,527161958760379687142927⟩) (by decide +kernel)]
    decide +kernel

def entry1_4 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C00.cell1_4
  boxes := ABG4.FoldedParent.R01C00.fourth1_4
  checked := ABG4.FoldedParent.R01C00.cell1_4Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C00.raw1_4Checked (eZ,⟨517777736424325431929432,526974571591830684801576⟩) (by decide +kernel)]
    decide +kernel

def entry1_5 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C00.cell1_5
  boxes := ABG4.FoldedParent.R01C00.fourth1_5
  checked := ABG4.FoldedParent.R01C00.cell1_5Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C00.raw1_5Checked (eZ,⟨515712495610143542952769,527592319261054180134263⟩) (by decide +kernel)]
    decide +kernel

def entry1_6 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C00.cell1_6
  boxes := ABG4.FoldedParent.R01C00.fourth1_6
  checked := ABG4.FoldedParent.R01C00.cell1_6Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C00.raw1_6Checked (eZ,⟨510549395673228446448088,526812804904024018328967⟩) (by decide +kernel)]
    decide +kernel

def entry1_7 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C00.cell1_7
  boxes := ABG4.FoldedParent.R01C00.fourth1_7
  checked := ABG4.FoldedParent.R01C00.cell1_7Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C00.raw1_7Checked (eZ,⟨502222773166487943831155,523558976607047305790739⟩) (by decide +kernel)]
    decide +kernel

def entry1_8 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C00.cell1_8
  boxes := ABG4.FoldedParent.R01C00.fourth1_8
  checked := ABG4.FoldedParent.R01C00.cell1_8Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C00.raw1_8Checked (eZ,⟨490160619976546438872242,517505654200854395230208⟩) (by decide +kernel)]
    decide +kernel

def entry1_9 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C00.cell1_9
  boxes := ABG4.FoldedParent.R01C00.fourth1_9
  checked := ABG4.FoldedParent.R01C00.cell1_9Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C00.raw1_9Checked (eZ,⟨474445385779838804821461,507966532882192223369019⟩) (by decide +kernel)]
    decide +kernel

def entry1_10 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C00.cell1_10
  boxes := ABG4.FoldedParent.R01C00.fourth1_10
  checked := ABG4.FoldedParent.R01C00.cell1_10Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C00.raw1_10Checked (eZ,⟨455230294483855303521107,494543409224244616495980⟩) (by decide +kernel)]
    decide +kernel

def entry1_11 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C00.cell1_11
  boxes := ABG4.FoldedParent.R01C00.fourth1_11
  checked := ABG4.FoldedParent.R01C00.cell1_11Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C00.raw1_11Checked (eZ,⟨432622633876803690701005,477325672997571187913491⟩) (by decide +kernel)]
    decide +kernel

def entry1_12 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C00.cell1_12
  boxes := ABG4.FoldedParent.R01C00.fourth1_12
  checked := ABG4.FoldedParent.R01C00.cell1_12Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C00.raw1_12Checked (eZ,⟨407077401896257598176073,456604828971600619019738⟩) (by decide +kernel)]
    decide +kernel

def entry1_13 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C00.cell1_13
  boxes := ABG4.FoldedParent.R01C00.fourth1_13
  checked := ABG4.FoldedParent.R01C00.cell1_13Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C00.raw1_13Checked (eZ,⟨379960747389251789195045,432508944707784141465439⟩) (by decide +kernel)]
    decide +kernel

def entry1_14 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C00.cell1_14
  boxes := ABG4.FoldedParent.R01C00.fourth1_14
  checked := ABG4.FoldedParent.R01C00.cell1_14Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C00.raw1_14Checked (eZ,⟨351695792164192823024427,407095616065449670200460⟩) (by decide +kernel)]
    decide +kernel

def entry1_15 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C00.cell1_15
  boxes := ABG4.FoldedParent.R01C00.fourth1_15
  checked := ABG4.FoldedParent.R01C00.cell1_15Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C00.raw1_15Checked (eZ,⟨322938433019774459632754,383410593059178118125206⟩) (by decide +kernel)]
    decide +kernel

def entry1_16 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C01.cell1_16
  boxes := ABG4.FoldedParent.R01C01.fourth1_16
  checked := ABG4.FoldedParent.R01C01.cell1_16Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C01.raw1_16Checked (eZ,⟨296682618864045789311470,363453782094342297964016⟩) (by decide +kernel)]
    decide +kernel

def entry1_17 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C01.cell1_17
  boxes := ABG4.FoldedParent.R01C01.fourth1_17
  checked := ABG4.FoldedParent.R01C01.cell1_17Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C01.raw1_17Checked (eZ,⟨275734561488593028003916,350183176734419150721558⟩) (by decide +kernel)]
    decide +kernel

def entry1_18 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C01.cell1_18
  boxes := ABG4.FoldedParent.R01C01.fourth1_18
  checked := ABG4.FoldedParent.R01C01.cell1_18Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C01.raw1_18Checked (eZ,⟨263364922872952458799103,345326060160875321761570⟩) (by decide +kernel)]
    decide +kernel

def entry1_19 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C01.cell1_19
  boxes := ABG4.FoldedParent.R01C01.fourth1_19
  checked := ABG4.FoldedParent.R01C01.cell1_19Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C01.raw1_19Checked (eZ,⟨262060232123005453604672,348496951707315655139727⟩) (by decide +kernel)]
    decide +kernel

def entry1_20 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C01.cell1_20
  boxes := ABG4.FoldedParent.R01C01.fourth1_20
  checked := ABG4.FoldedParent.R01C01.cell1_20Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C01.raw1_20Checked (eZ,⟨271864456111768639044009,357791591967750371787018⟩) (by decide +kernel)]
    decide +kernel

def entry1_21 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C01.cell1_21
  boxes := ABG4.FoldedParent.R01C01.fourth1_21
  checked := ABG4.FoldedParent.R01C01.cell1_21Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C01.raw1_21Checked (eZ,⟨290099344049534049887691,371244541926104789689951⟩) (by decide +kernel)]
    decide +kernel

def entry1_22 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C01.cell1_22
  boxes := ABG4.FoldedParent.R01C01.fourth1_22
  checked := ABG4.FoldedParent.R01C01.cell1_22Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C01.raw1_22Checked (eZ,⟨312547304183988217528938,387961254347080989826332⟩) (by decide +kernel)]
    decide +kernel

def entry1_23 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C01.cell1_23
  boxes := ABG4.FoldedParent.R01C01.fourth1_23
  checked := ABG4.FoldedParent.R01C01.cell1_23Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C01.raw1_23Checked (eZ,⟨336896114839674946969514,406317051072104771903674⟩) (by decide +kernel)]
    decide +kernel

def entry1_24 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C01.cell1_24
  boxes := ABG4.FoldedParent.R01C01.fourth1_24
  checked := ABG4.FoldedParent.R01C01.cell1_24Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C01.raw1_24Checked (eZ,⟨360829579982258195407060,426355726393542640590007⟩) (by decide +kernel)]
    decide +kernel

def entry1_25 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C01.cell1_25
  boxes := ABG4.FoldedParent.R01C01.fourth1_25
  checked := ABG4.FoldedParent.R01C01.cell1_25Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C01.raw1_25Checked (eZ,⟨384670805058991334053678,446954077128323448095626⟩) (by decide +kernel)]
    decide +kernel

def entry1_26 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C01.cell1_26
  boxes := ABG4.FoldedParent.R01C01.fourth1_26
  checked := ABG4.FoldedParent.R01C01.cell1_26Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C01.raw1_26Checked (eZ,⟨408123758939941358559606,468673469679945593191207⟩) (by decide +kernel)]
    decide +kernel

def entry1_27 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C01.cell1_27
  boxes := ABG4.FoldedParent.R01C01.fourth1_27
  checked := ABG4.FoldedParent.R01C01.cell1_27Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C01.raw1_27Checked (eZ,⟨431554228334418437298960,492062923834111070366145⟩) (by decide +kernel)]
    decide +kernel

def entry1_28 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C01.cell1_28
  boxes := ABG4.FoldedParent.R01C01.fourth1_28
  checked := ABG4.FoldedParent.R01C01.cell1_28Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C01.raw1_28Checked (eZ,⟨455710163148468784801658,517569133561206209806217⟩) (by decide +kernel)]
    decide +kernel

def entry1_29 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C01.cell1_29
  boxes := ABG4.FoldedParent.R01C01.fourth1_29
  checked := ABG4.FoldedParent.R01C01.cell1_29Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C01.raw1_29Checked (eZ,⟨481367780332153411629019,545582040046220819585195⟩) (by decide +kernel)]
    decide +kernel

def entry1_30 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C01.cell1_30
  boxes := ABG4.FoldedParent.R01C01.fourth1_30
  checked := ABG4.FoldedParent.R01C01.cell1_30Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C01.raw1_30Checked (eZ,⟨509151965527756976959227,576383514937834918044863⟩) (by decide +kernel)]
    decide +kernel

def entry1_31 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C01.cell1_31
  boxes := ABG4.FoldedParent.R01C01.fourth1_31
  checked := ABG4.FoldedParent.R01C01.cell1_31Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C01.raw1_31Checked (eZ,⟨539544969072342125804073,610001872181561860651906⟩) (by decide +kernel)]
    decide +kernel

def entry1_32 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C02.cell1_32
  boxes := ABG4.FoldedParent.R01C02.fourth1_32
  checked := ABG4.FoldedParent.R01C02.cell1_32Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C02.raw1_32Checked (eZ,⟨572815533863596233949257,646243848259073722231244⟩) (by decide +kernel)]
    decide +kernel

def entry1_33 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C02.cell1_33
  boxes := ABG4.FoldedParent.R01C02.fourth1_33
  checked := ABG4.FoldedParent.R01C02.cell1_33Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C02.raw1_33Checked (eZ,⟨608947167047421295495151,684808823094894452786078⟩) (by decide +kernel)]
    decide +kernel

def entry1_34 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C02.cell1_34
  boxes := ABG4.FoldedParent.R01C02.fourth1_34
  checked := ABG4.FoldedParent.R01C02.cell1_34Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C02.raw1_34Checked (eZ,⟨647703317023440447459021,725316074767348224477812⟩) (by decide +kernel)]
    decide +kernel

def entry1_35 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C02.cell1_35
  boxes := ABG4.FoldedParent.R01C02.fourth1_35
  checked := ABG4.FoldedParent.R01C02.cell1_35Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C02.raw1_35Checked (eZ,⟨688728553357275151895520,767312263621944393248150⟩) (by decide +kernel)]
    decide +kernel

def entry1_36 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C02.cell1_36
  boxes := ABG4.FoldedParent.R01C02.fourth1_36
  checked := ABG4.FoldedParent.R01C02.cell1_36Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C02.raw1_36Checked (eZ,⟨734631471419014135172260,807395362574985188000714⟩) (by decide +kernel)]
    decide +kernel

def entry1_37 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C02.cell1_37
  boxes := ABG4.FoldedParent.R01C02.fourth1_37
  checked := ABG4.FoldedParent.R01C02.cell1_37Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C02.raw1_37Checked (eZ,⟨778370748446334893412812,851474433501831147266013⟩) (by decide +kernel)]
    decide +kernel

def entry1_38 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C02.cell1_38
  boxes := ABG4.FoldedParent.R01C02.fourth1_38
  checked := ABG4.FoldedParent.R01C02.cell1_38Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C02.raw1_38Checked (eZ,⟨822771659704033835919740,895953261844525038054623⟩) (by decide +kernel)]
    decide +kernel

def entry1_39 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C02.cell1_39
  boxes := ABG4.FoldedParent.R01C02.fourth1_39
  checked := ABG4.FoldedParent.R01C02.cell1_39Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C02.raw1_39Checked (eZ,⟨867574518706404882360040,940284574532140613198990⟩) (by decide +kernel)]
    decide +kernel

def entry1_40 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C02.cell1_40
  boxes := ABG4.FoldedParent.R01C02.fourth1_40
  checked := ABG4.FoldedParent.R01C02.cell1_40Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C02.raw1_40Checked (eZ,⟨912404040528461258002026,984119801315690757868261⟩) (by decide +kernel)]
    decide +kernel

def entry1_41 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C02.cell1_41
  boxes := ABG4.FoldedParent.R01C02.fourth1_41
  checked := ABG4.FoldedParent.R01C02.cell1_41Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C02.raw1_41Checked (eZ,⟨956908929195176016966266,1027172818686447559217171⟩) (by decide +kernel)]
    decide +kernel

def entry1_42 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C02.cell1_42
  boxes := ABG4.FoldedParent.R01C02.fourth1_42
  checked := ABG4.FoldedParent.R01C02.cell1_42Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C02.raw1_42Checked (eZ,⟨1000780625099344266272867,1069197962525912983067436⟩) (by decide +kernel)]
    decide +kernel

def entry1_43 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C02.cell1_43
  boxes := ABG4.FoldedParent.R01C02.fourth1_43
  checked := ABG4.FoldedParent.R01C02.cell1_43Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C02.raw1_43Checked (eZ,⟨1043751194819376544689612,1109985407422329959799373⟩) (by decide +kernel)]
    decide +kernel

def entry1_44 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C02.cell1_44
  boxes := ABG4.FoldedParent.R01C02.fourth1_44
  checked := ABG4.FoldedParent.R01C02.cell1_44Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C02.raw1_44Checked (eZ,⟨1085589783012759499431544,1149356503856650920983472⟩) (by decide +kernel)]
    decide +kernel

def entry1_45 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C02.cell1_45
  boxes := ABG4.FoldedParent.R01C02.fourth1_45
  checked := ABG4.FoldedParent.R01C02.cell1_45Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C02.raw1_45Checked (eZ,⟨1126096790187138787272460,1187161064255021943286752⟩) (by decide +kernel)]
    decide +kernel

def entry1_46 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C02.cell1_46
  boxes := ABG4.FoldedParent.R01C02.fourth1_46
  checked := ABG4.FoldedParent.R01C02.cell1_46Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C02.raw1_46Checked (eZ,⟨1165096918453146459301207,1223276160028412809735740⟩) (by decide +kernel)]
    decide +kernel

def entry1_47 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C02.cell1_47
  boxes := ABG4.FoldedParent.R01C02.fourth1_47
  checked := ABG4.FoldedParent.R01C02.cell1_47Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C02.raw1_47Checked (eZ,⟨1202460617577409063391226,1257578205128883885782152⟩) (by decide +kernel)]
    decide +kernel

def entry1_48 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C03.cell1_48
  boxes := ABG4.FoldedParent.R01C03.fourth1_48
  checked := ABG4.FoldedParent.R01C03.cell1_48Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C03.raw1_48Checked (eZ,⟨1238064545252611580964878,1289974762595229020176097⟩) (by decide +kernel)]
    decide +kernel

def entry1_49 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C03.cell1_49
  boxes := ABG4.FoldedParent.R01C03.fourth1_49
  checked := ABG4.FoldedParent.R01C03.cell1_49Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C03.raw1_49Checked (eZ,⟨1270232502126582627671431,1321958630656070818407227⟩) (by decide +kernel)]
    decide +kernel

def entry1_50 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C03.cell1_50
  boxes := ABG4.FoldedParent.R01C03.fourth1_50
  checked := ABG4.FoldedParent.R01C03.cell1_50Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C03.raw1_50Checked (eZ,⟨1300637838197876842848649,1351700459411301384204018⟩) (by decide +kernel)]
    decide +kernel

def entry1_51 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C03.cell1_51
  boxes := ABG4.FoldedParent.R01C03.fourth1_51
  checked := ABG4.FoldedParent.R01C03.cell1_51Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C03.raw1_51Checked (eZ,⟨1329296164639228938579379,1379052078603706257236629⟩) (by decide +kernel)]
    decide +kernel

def entry1_52 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C03.cell1_52
  boxes := ABG4.FoldedParent.R01C03.fourth1_52
  checked := ABG4.FoldedParent.R01C03.cell1_52Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C03.raw1_52Checked (eZ,⟨1356133349909263687157049,1403975068262531062128442⟩) (by decide +kernel)]
    decide +kernel

def entry1_53 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C03.cell1_53
  boxes := ABG4.FoldedParent.R01C03.fourth1_53
  checked := ABG4.FoldedParent.R01C03.cell1_53Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C03.raw1_53Checked (eZ,⟨1381072290798078164411553,1426451103105704091197294⟩) (by decide +kernel)]
    decide +kernel

def entry1_54 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C03.cell1_54
  boxes := ABG4.FoldedParent.R01C03.fourth1_54
  checked := ABG4.FoldedParent.R01C03.cell1_54Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C03.raw1_54Checked (eZ,⟨1404053594256019494039744,1446458855727908392276214⟩) (by decide +kernel)]
    decide +kernel

def entry1_55 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C03.cell1_55
  boxes := ABG4.FoldedParent.R01C03.fourth1_55
  checked := ABG4.FoldedParent.R01C03.cell1_55Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C03.raw1_55Checked (eZ,⟨1425019891928377269960131,1463987667136356848105487⟩) (by decide +kernel)]
    decide +kernel

def entry1_56 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C03.cell1_56
  boxes := ABG4.FoldedParent.R01C03.fourth1_56
  checked := ABG4.FoldedParent.R01C03.cell1_56Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C03.raw1_56Checked (eZ,⟨1443916952930228706087642,1479034761302560616934950⟩) (by decide +kernel)]
    decide +kernel

def entry1_57 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C03.cell1_57
  boxes := ABG4.FoldedParent.R01C03.fourth1_57
  checked := ABG4.FoldedParent.R01C03.cell1_57Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C03.raw1_57Checked (eZ,⟨1460694598230245387791423,1491602947295883301281996⟩) (by decide +kernel)]
    decide +kernel

def entry1_58 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C03.cell1_58
  boxes := ABG4.FoldedParent.R01C03.fourth1_58
  checked := ABG4.FoldedParent.R01C03.cell1_58Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C03.raw1_58Checked (eZ,⟨1475307806319619895211979,1501698362769716372266330⟩) (by decide +kernel)]
    decide +kernel

def entry1_59 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C03.cell1_59
  boxes := ABG4.FoldedParent.R01C03.fourth1_59
  checked := ABG4.FoldedParent.R01C03.cell1_59Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C03.raw1_59Checked (eZ,⟨1487714467647319780794032,1509331820044373232253882⟩) (by decide +kernel)]
    decide +kernel

def entry1_60 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C03.cell1_60
  boxes := ABG4.FoldedParent.R01C03.fourth1_60
  checked := ABG4.FoldedParent.R01C03.cell1_60Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C03.raw1_60Checked (eZ,⟨1497875771319532621709252,1514517677694196927078223⟩) (by decide +kernel)]
    decide +kernel

def entry1_61 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C03.cell1_61
  boxes := ABG4.FoldedParent.R01C03.fourth1_61
  checked := ABG4.FoldedParent.R01C03.cell1_61Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C03.raw1_61Checked (eZ,⟨1505755982603266443236793,1517273494662061007258067⟩) (by decide +kernel)]
    decide +kernel

def entry1_62 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C03.cell1_62
  boxes := ABG4.FoldedParent.R01C03.fourth1_62
  checked := ABG4.FoldedParent.R01C03.cell1_62Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C03.raw1_62Checked (eZ,⟨1511322280901162303076797,1517619772603957062315741⟩) (by decide +kernel)]
    decide +kernel

def entry1_63 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C03.cell1_63
  boxes := ABG4.FoldedParent.R01C03.fourth1_63
  checked := ABG4.FoldedParent.R01C03.cell1_63Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C03.raw1_63Checked (eZ,⟨1513666772474563285894792,1516457785247174422105497⟩) (by decide +kernel)]
    decide +kernel

def entry1_64 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C04.cell1_64
  boxes := ABG4.FoldedParent.R01C04.fourth1_64
  checked := ABG4.FoldedParent.R01C04.cell1_64Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C04.raw1_64Checked (eZ,⟨1509521057604972872751574,1517054818136126855623856⟩) (by decide +kernel)]
    decide +kernel

def entry1_65 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C04.cell1_65
  boxes := ABG4.FoldedParent.R01C04.fourth1_65
  checked := ABG4.FoldedParent.R01C04.cell1_65Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C04.raw1_65Checked (eZ,⟨1502790708296805717141158,1515509085388872470156297⟩) (by decide +kernel)]
    decide +kernel

def entry1_66 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C04.cell1_66
  boxes := ABG4.FoldedParent.R01C04.fourth1_66
  checked := ABG4.FoldedParent.R01C04.cell1_66Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C04.raw1_66Checked (eZ,⟨1493759993241664790251452,1511545731718472365439906⟩) (by decide +kernel)]
    decide +kernel

def entry1_67 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C04.cell1_67
  boxes := ABG4.FoldedParent.R01C04.fourth1_67
  checked := ABG4.FoldedParent.R01C04.cell1_67Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C04.raw1_67Checked (eZ,⟨1482463018204316704855791,1505145862653537331738027⟩) (by decide +kernel)]
    decide +kernel

def entry1_68 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C04.cell1_68
  boxes := ABG4.FoldedParent.R01C04.fourth1_68
  checked := ABG4.FoldedParent.R01C04.cell1_68Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C04.raw1_68Checked (eZ,⟨1468936829806810247035891,1496293692720809166052972⟩) (by decide +kernel)]
    decide +kernel

def entry1_69 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C04.cell1_69
  boxes := ABG4.FoldedParent.R01C04.fourth1_69
  checked := ABG4.FoldedParent.R01C04.cell1_69Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C04.raw1_69Checked (eZ,⟨1453221607929161900786776,1484976845532524694681843⟩) (by decide +kernel)]
    decide +kernel

def entry1_70 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C04.cell1_70
  boxes := ABG4.FoldedParent.R01C04.fourth1_70
  checked := ABG4.FoldedParent.R01C04.cell1_70Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C04.raw1_70Checked (eZ,⟨1435360731812176931208636,1471186938637192322341552⟩) (by decide +kernel)]
    decide +kernel

def entry1_71 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C04.cell1_71
  boxes := ABG4.FoldedParent.R01C04.fourth1_71
  checked := ABG4.FoldedParent.R01C04.cell1_71Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C04.raw1_71Checked (eZ,⟨1415401040721776617509264,1454920148775740973841582⟩) (by decide +kernel)]
    decide +kernel

def entry1_72 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C04.cell1_72
  boxes := ABG4.FoldedParent.R01C04.fourth1_72
  checked := ABG4.FoldedParent.R01C04.cell1_72Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C04.raw1_72Checked (eZ,⟨1393394606119059576394804,1436176447602767359975014⟩) (by decide +kernel)]
    decide +kernel

def entry1_73 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C04.cell1_73
  boxes := ABG4.FoldedParent.R01C04.fourth1_73
  checked := ABG4.FoldedParent.R01C04.cell1_73Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C04.raw1_73Checked (eZ,⟨1369397450648809432740514,1414962156661177183215478⟩) (by decide +kernel)]
    decide +kernel

def entry1_74 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C04.cell1_74
  boxes := ABG4.FoldedParent.R01C04.fourth1_74
  checked := ABG4.FoldedParent.R01C04.cell1_74Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C04.raw1_74Checked (eZ,⟨1343468821598030142990669,1391292191372274852978586⟩) (by decide +kernel)]
    decide +kernel

def entry1_75 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C04.cell1_75
  boxes := ABG4.FoldedParent.R01C04.fourth1_75
  checked := ABG4.FoldedParent.R01C04.cell1_75Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C04.raw1_75Checked (eZ,⟨1315671549191237542893598,1365191540490624136259920⟩) (by decide +kernel)]
    decide +kernel

def entry1_76 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C04.cell1_76
  boxes := ABG4.FoldedParent.R01C04.fourth1_76
  checked := ABG4.FoldedParent.R01C04.cell1_76Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C04.raw1_76Checked (eZ,⟨1286085117545570145352054,1336684401788708946380360⟩) (by decide +kernel)]
    decide +kernel

def entry1_77 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C04.cell1_77
  boxes := ABG4.FoldedParent.R01C04.fourth1_77
  checked := ABG4.FoldedParent.R01C04.cell1_77Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C04.raw1_77Checked (eZ,⟨1254781627143981462643343,1305820859588848952225346⟩) (by decide +kernel)]
    decide +kernel

def entry1_78 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C04.cell1_78
  boxes := ABG4.FoldedParent.R01C04.fourth1_78
  checked := ABG4.FoldedParent.R01C04.cell1_78Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C04.raw1_78Checked (eZ,⟨1220863449963313358477596,1273642377388691515642287⟩) (by decide +kernel)]
    decide +kernel

def entry1_79 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C04.cell1_79
  boxes := ABG4.FoldedParent.R01C04.fourth1_79
  checked := ABG4.FoldedParent.R01C04.cell1_79Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C04.raw1_79Checked (eZ,⟨1184361062890585670257254,1240287679267361302602470⟩) (by decide +kernel)]
    decide +kernel

def entry1_80 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C05.cell1_80
  boxes := ABG4.FoldedParent.R01C05.fourth1_80
  checked := ABG4.FoldedParent.R01C05.cell1_80Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C05.raw1_80Checked (eZ,⟨1146154153288399481631173,1205075980042189654452708⟩) (by decide +kernel)]
    decide +kernel

def entry1_81 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C05.cell1_81
  boxes := ABG4.FoldedParent.R01C05.fourth1_81
  checked := ABG4.FoldedParent.R01C05.cell1_81Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C05.raw1_81Checked (eZ,⟨1106372785832137786236436,1168111104489878553700156⟩) (by decide +kernel)]
    decide +kernel

def entry1_82 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C05.cell1_82
  boxes := ABG4.FoldedParent.R01C05.fourth1_82
  checked := ABG4.FoldedParent.R01C05.cell1_82Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C05.raw1_82Checked (eZ,⟨1065161107157131726788343,1129523491042624190922408⟩) (by decide +kernel)]
    decide +kernel

def entry1_83 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C05.cell1_83
  boxes := ABG4.FoldedParent.R01C05.fourth1_83
  checked := ABG4.FoldedParent.R01C05.cell1_83Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C05.raw1_83Checked (eZ,⟨1022709766799011265884286,1089445678201123627162290⟩) (by decide +kernel)]
    decide +kernel

def entry1_84 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C05.cell1_84
  boxes := ABG4.FoldedParent.R01C05.fourth1_84
  checked := ABG4.FoldedParent.R01C05.cell1_84Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C05.raw1_84Checked (eZ,⟨979231806597604865277953,1048043180812497865387321⟩) (by decide +kernel)]
    decide +kernel

def entry1_85 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C05.cell1_85
  boxes := ABG4.FoldedParent.R01C05.fourth1_85
  checked := ABG4.FoldedParent.R01C05.cell1_85Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C05.raw1_85Checked (eZ,⟨934975309830156123334629,1005510450737214496113739⟩) (by decide +kernel)]
    decide +kernel

def entry1_86 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C05.cell1_86
  boxes := ABG4.FoldedParent.R01C05.fourth1_86
  checked := ABG4.FoldedParent.R01C05.cell1_86Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C05.raw1_86Checked (eZ,⟨890227376320434111625415,962075354228980472064082⟩) (by decide +kernel)]
    decide +kernel

def entry1_87 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C05.cell1_87
  boxes := ABG4.FoldedParent.R01C05.fourth1_87
  checked := ABG4.FoldedParent.R01C05.cell1_87Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C05.raw1_87Checked (eZ,⟨845317191186434473814119,918003767014541659276223⟩) (by decide +kernel)]
    decide +kernel

def entry1_88 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C05.cell1_88
  boxes := ABG4.FoldedParent.R01C05.fourth1_88
  checked := ABG4.FoldedParent.R01C05.cell1_88Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C05.raw1_88Checked (eZ,⟨800617091331678822455291,873603806240513754328449⟩) (by decide +kernel)]
    decide +kernel

def entry1_89 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C05.cell1_89
  boxes := ABG4.FoldedParent.R01C05.fourth1_89
  checked := ABG4.FoldedParent.R01C05.cell1_89Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C05.raw1_89Checked (eZ,⟨756539968905478311972616,829228848486710499069173⟩) (by decide +kernel)]
    decide +kernel

def entry1_90 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C05.cell1_90
  boxes := ABG4.FoldedParent.R01C05.fourth1_90
  checked := ABG4.FoldedParent.R01C05.cell1_90Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C05.raw1_90Checked (eZ,⟨710214875255489130267848,788492113999368705557952⟩) (by decide +kernel)]
    decide +kernel

def entry1_91 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C05.cell1_91
  boxes := ABG4.FoldedParent.R01C05.fourth1_91
  checked := ABG4.FoldedParent.R01C05.cell1_91Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C05.raw1_91Checked (eZ,⟨668178049850996141680620,745965544688546578099933⟩) (by decide +kernel)]
    decide +kernel

def entry1_92 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C05.cell1_92
  boxes := ABG4.FoldedParent.R01C05.fourth1_92
  checked := ABG4.FoldedParent.R01C05.cell1_92Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C05.raw1_92Checked (eZ,⟨628182362140452271759124,704710893290983133606326⟩) (by decide +kernel)]
    decide +kernel

def entry1_93 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C05.cell1_93
  boxes := ABG4.FoldedParent.R01C05.fourth1_93
  checked := ABG4.FoldedParent.R01C05.cell1_93Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C05.raw1_93Checked (eZ,⟨590652424043772987838993,665169512917053758724103⟩) (by decide +kernel)]
    decide +kernel

def entry1_94 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C05.cell1_94
  boxes := ABG4.FoldedParent.R01C05.fourth1_94
  checked := ABG4.FoldedParent.R01C05.cell1_94Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C05.raw1_94Checked (eZ,⟨555893401962996573921741,627762846985223537327208⟩) (by decide +kernel)]
    decide +kernel

def entry1_95 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C05.cell1_95
  boxes := ABG4.FoldedParent.R01C05.fourth1_95
  checked := ABG4.FoldedParent.R01C05.cell1_95Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C05.raw1_95Checked (eZ,⟨524035644600065938712117,592841235402981520286044⟩) (by decide +kernel)]
    decide +kernel

def entry1_96 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C06.cell1_96
  boxes := ABG4.FoldedParent.R01C06.fourth1_96
  checked := ABG4.FoldedParent.R01C06.cell1_96Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C06.raw1_96Checked (eZ,⟨494989728104779540111701,560624390696718240215070⟩) (by decide +kernel)]
    decide +kernel

def entry1_97 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C06.cell1_97
  boxes := ABG4.FoldedParent.R01C06.fourth1_97
  checked := ABG4.FoldedParent.R01C06.cell1_97Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C06.raw1_97Checked (eZ,⟨468336428304694657378892,531239502643117444311432⟩) (by decide +kernel)]
    decide +kernel

def entry1_98 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C06.cell1_98
  boxes := ABG4.FoldedParent.R01C06.fourth1_98
  checked := ABG4.FoldedParent.R01C06.cell1_98Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C06.raw1_98Checked (eZ,⟨443588541939294573276895,504454331220901552004234⟩) (by decide +kernel)]
    decide +kernel

def entry1_99 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C06.cell1_99
  boxes := ABG4.FoldedParent.R01C06.fourth1_99
  checked := ABG4.FoldedParent.R01C06.cell1_99Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C06.raw1_99Checked (eZ,⟨420050705443189248659211,479904509101471939726108⟩) (by decide +kernel)]
    decide +kernel

def entry1_100 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C06.cell1_100
  boxes := ABG4.FoldedParent.R01C06.fourth1_100
  checked := ABG4.FoldedParent.R01C06.cell1_100Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C06.raw1_100Checked (eZ,⟨396910753967907084102183,457187744523013803630843⟩) (by decide +kernel)]
    decide +kernel

def entry1_101 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C06.cell1_101
  boxes := ABG4.FoldedParent.R01C06.fourth1_101
  checked := ABG4.FoldedParent.R01C06.cell1_101Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C06.raw1_101Checked (eZ,⟨373483562656827987109197,435892010277284344851613⟩) (by decide +kernel)]
    decide +kernel

def entry1_102 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C06.cell1_102
  boxes := ABG4.FoldedParent.R01C06.fourth1_102
  checked := ABG4.FoldedParent.R01C06.cell1_102Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C06.raw1_102Checked (eZ,⟨349939921870309729070092,415207134602961368041271⟩) (by decide +kernel)]
    decide +kernel

def entry1_103 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C06.cell1_103
  boxes := ABG4.FoldedParent.R01C06.fourth1_103
  checked := ABG4.FoldedParent.R01C06.cell1_103Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C06.raw1_103Checked (eZ,⟨326422947054703624944244,395203351508838841429354⟩) (by decide +kernel)]
    decide +kernel

def entry1_104 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C06.cell1_104
  boxes := ABG4.FoldedParent.R01C06.fourth1_104
  checked := ABG4.FoldedParent.R01C06.cell1_104Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C06.raw1_104Checked (eZ,⟨302994430482825296808324,377308293379697096579293⟩) (by decide +kernel)]
    decide +kernel

def entry1_105 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C06.cell1_105
  boxes := ABG4.FoldedParent.R01C06.fourth1_105
  checked := ABG4.FoldedParent.R01C06.cell1_105Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C06.raw1_105Checked (eZ,⟨282386491597489705828611,361895039063652614579671⟩) (by decide +kernel)]
    decide +kernel

def entry1_106 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C06.cell1_106
  boxes := ABG4.FoldedParent.R01C06.fourth1_106
  checked := ABG4.FoldedParent.R01C06.cell1_106Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C06.raw1_106Checked (eZ,⟨268135974771489590885115,350073955938762041909444⟩) (by decide +kernel)]
    decide +kernel

def entry1_107 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C06.cell1_107
  boxes := ABG4.FoldedParent.R01C06.fourth1_107
  checked := ABG4.FoldedParent.R01C06.cell1_107Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C06.raw1_107Checked (eZ,⟨263771335253891936702021,343472766757565034464804⟩) (by decide +kernel)]
    decide +kernel

def entry1_108 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C06.cell1_108
  boxes := ABG4.FoldedParent.R01C06.fourth1_108
  checked := ABG4.FoldedParent.R01C06.cell1_108Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C06.raw1_108Checked (eZ,⟨270710311875723259075032,344202894708268736491854⟩) (by decide +kernel)]
    decide +kernel

def entry1_109 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C06.cell1_109
  boxes := ABG4.FoldedParent.R01C06.fourth1_109
  checked := ABG4.FoldedParent.R01C06.cell1_109Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C06.raw1_109Checked (eZ,⟨287574935797676790533295,353538767740091489293410⟩) (by decide +kernel)]
    decide +kernel

def entry1_110 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C06.cell1_110
  boxes := ABG4.FoldedParent.R01C06.fourth1_110
  checked := ABG4.FoldedParent.R01C06.cell1_110Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C06.raw1_110Checked (eZ,⟨311435481050741551777256,370616759177538052619934⟩) (by decide +kernel)]
    decide +kernel

def entry1_111 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C06.cell1_111
  boxes := ABG4.FoldedParent.R01C06.fourth1_111
  checked := ABG4.FoldedParent.R01C06.cell1_111Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C06.raw1_111Checked (eZ,⟨339199964231301263157276,392888054462717259145193⟩) (by decide +kernel)]
    decide +kernel

def entry1_112 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C07.cell1_112
  boxes := ABG4.FoldedParent.R01C07.fourth1_112
  checked := ABG4.FoldedParent.R01C07.cell1_112Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C07.raw1_112Checked (eZ,⟨368014436851494273047037,417696997354897539959629⟩) (by decide +kernel)]
    decide +kernel

def entry1_113 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C07.cell1_113
  boxes := ABG4.FoldedParent.R01C07.fourth1_113
  checked := ABG4.FoldedParent.R01C07.cell1_113Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C07.raw1_113Checked (eZ,⟨395660581999837448318669,442898461048758487206497⟩) (by decide +kernel)]
    decide +kernel

def entry1_114 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C07.cell1_114
  boxes := ABG4.FoldedParent.R01C07.fourth1_114
  checked := ABG4.FoldedParent.R01C07.cell1_114Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C07.raw1_114Checked (eZ,⟨422197404113142778031110,465362391529907179427539⟩) (by decide +kernel)]
    decide +kernel

def entry1_115 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C07.cell1_115
  boxes := ABG4.FoldedParent.R01C07.fourth1_115
  checked := ABG4.FoldedParent.R01C07.cell1_115Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C07.raw1_115Checked (eZ,⟨446401389575578069049918,484357118314378123165567⟩) (by decide +kernel)]
    decide +kernel

def entry1_116 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C07.cell1_116
  boxes := ABG4.FoldedParent.R01C07.fourth1_116
  checked := ABG4.FoldedParent.R01C07.cell1_116Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C07.raw1_116Checked (eZ,⟨467126540709938757974778,499938649654718393952913⟩) (by decide +kernel)]
    decide +kernel

def entry1_117 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C07.cell1_117
  boxes := ABG4.FoldedParent.R01C07.fourth1_117
  checked := ABG4.FoldedParent.R01C07.cell1_117Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C07.raw1_117Checked (eZ,⟨484413717777003752015511,511607088275360080562374⟩) (by decide +kernel)]
    decide +kernel

def entry1_118 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C07.cell1_118
  boxes := ABG4.FoldedParent.R01C07.fourth1_118
  checked := ABG4.FoldedParent.R01C07.cell1_118Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C07.raw1_118Checked (eZ,⟨498040183408134783921391,519622558023523102556767⟩) (by decide +kernel)]
    decide +kernel

def entry1_119 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C07.cell1_119
  boxes := ABG4.FoldedParent.R01C07.fourth1_119
  checked := ABG4.FoldedParent.R01C07.cell1_119Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C07.raw1_119Checked (eZ,⟨507915438247157633144977,524507486007704841455749⟩) (by decide +kernel)]
    decide +kernel

def entry1_120 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C07.cell1_120
  boxes := ABG4.FoldedParent.R01C07.fourth1_120
  checked := ABG4.FoldedParent.R01C07.cell1_120Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C07.raw1_120Checked (eZ,⟨514286788798710199072612,526771588047291766012201⟩) (by decide +kernel)]
    decide +kernel

def entry1_121 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C07.cell1_121
  boxes := ABG4.FoldedParent.R01C07.fourth1_121
  checked := ABG4.FoldedParent.R01C07.cell1_121Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C07.raw1_121Checked (eZ,⟨517726414853759971341927,526869651749873964245032⟩) (by decide +kernel)]
    decide +kernel

def entry1_122 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C07.cell1_122
  boxes := ABG4.FoldedParent.R01C07.fourth1_122
  checked := ABG4.FoldedParent.R01C07.cell1_122Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C07.raw1_122Checked (eZ,⟨517470361367614071233091,526806612813855876782830⟩) (by decide +kernel)]
    decide +kernel

def entry1_123 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C07.cell1_123
  boxes := ABG4.FoldedParent.R01C07.fourth1_123
  checked := ABG4.FoldedParent.R01C07.cell1_123Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C07.raw1_123Checked (eZ,⟨515545172820529741575744,525931575114765522208976⟩) (by decide +kernel)]
    decide +kernel

def entry1_124 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C07.cell1_124
  boxes := ABG4.FoldedParent.R01C07.fourth1_124
  checked := ABG4.FoldedParent.R01C07.cell1_124Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C07.raw1_124Checked (eZ,⟨513483705417526203719928,524115524735001235800934⟩) (by decide +kernel)]
    decide +kernel

def entry1_125 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C07.cell1_125
  boxes := ABG4.FoldedParent.R01C07.fourth1_125
  checked := ABG4.FoldedParent.R01C07.cell1_125Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C07.raw1_125Checked (eZ,⟨511716449061003323809424,522223656219591362372907⟩) (by decide +kernel)]
    decide +kernel

def entry1_126 : MergeEntry where
  candidate := ABG4.FoldedParent.R01C07.cell1_126
  boxes := ABG4.FoldedParent.R01C07.fourth1_126
  checked := ABG4.FoldedParent.R01C07.cell1_126Checked
  vertical := by
    rw [ABG4.FoldedParent.R01C07.raw1_126Checked (eZ,⟨510602269191376585892036,520931434787615695641558⟩) (by decide +kernel)]
    decide +kernel

def entries : Array MergeEntry := #[entry1_1,entry1_2,entry1_3,entry1_4,entry1_5,entry1_6,entry1_7,entry1_8,entry1_9,entry1_10,entry1_11,entry1_12,entry1_13,entry1_14,entry1_15,entry1_16,entry1_17,entry1_18,entry1_19,entry1_20,entry1_21,entry1_22,entry1_23,entry1_24,entry1_25,entry1_26,entry1_27,entry1_28,entry1_29,entry1_30,entry1_31,entry1_32,entry1_33,entry1_34,entry1_35,entry1_36,entry1_37,entry1_38,entry1_39,entry1_40,entry1_41,entry1_42,entry1_43,entry1_44,entry1_45,entry1_46,entry1_47,entry1_48,entry1_49,entry1_50,entry1_51,entry1_52,entry1_53,entry1_54,entry1_55,entry1_56,entry1_57,entry1_58,entry1_59,entry1_60,entry1_61,entry1_62,entry1_63,entry1_64,entry1_65,entry1_66,entry1_67,entry1_68,entry1_69,entry1_70,entry1_71,entry1_72,entry1_73,entry1_74,entry1_75,entry1_76,entry1_77,entry1_78,entry1_79,entry1_80,entry1_81,entry1_82,entry1_83,entry1_84,entry1_85,entry1_86,entry1_87,entry1_88,entry1_89,entry1_90,entry1_91,entry1_92,entry1_93,entry1_94,entry1_95,entry1_96,entry1_97,entry1_98,entry1_99,entry1_100,entry1_101,entry1_102,entry1_103,entry1_104,entry1_105,entry1_106,entry1_107,entry1_108,entry1_109,entry1_110,entry1_111,entry1_112,entry1_113,entry1_114,entry1_115,entry1_116,entry1_117,entry1_118,entry1_119,entry1_120,entry1_121,entry1_122,entry1_123,entry1_124,entry1_125,entry1_126]

#print axioms entries

end ABG4.QuarterParentLedger.Row01
