module

public import ABG4.R42QuarterParentMerge
public import ABG4.FoldedParent.R02C00.Proof
public import ABG4.FoldedParent.R02C01.Proof
public import ABG4.FoldedParent.R02C02.Proof
public import ABG4.FoldedParent.R02C03.Proof
public import ABG4.FoldedParent.R02C04.Proof
public import ABG4.FoldedParent.R02C05.Proof
public import ABG4.FoldedParent.R02C06.Proof
public import ABG4.FoldedParent.R02C07.Proof
import all ABG4.FoldedParent.R02C00.Proof
import all ABG4.FoldedParent.R02C01.Proof
import all ABG4.FoldedParent.R02C02.Proof
import all ABG4.FoldedParent.R02C03.Proof
import all ABG4.FoldedParent.R02C04.Proof
import all ABG4.FoldedParent.R02C05.Proof
import all ABG4.FoldedParent.R02C06.Proof
import all ABG4.FoldedParent.R02C07.Proof

@[expose] public section
namespace ABG4.QuarterParentLedger.Row02

open ABG4.R42QuarterParent ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42Parent
  ABG4.FixedR42RowCache ABG4.ModalPartialJet

set_option maxRecDepth 4096
set_option maxHeartbeats 0

def entry2_2 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C00.cell2_2
  boxes := ABG4.FoldedParent.R02C00.fourth2_2
  checked := ABG4.FoldedParent.R02C00.cell2_2Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C00.raw2_2Checked (eZ,⟨515532904294809955225929,527134065026229552787721⟩) (by decide +kernel)]
    decide +kernel

def entry2_3 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C00.cell2_3
  boxes := ABG4.FoldedParent.R02C00.fourth2_3
  checked := ABG4.FoldedParent.R02C00.cell2_3Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C00.raw2_3Checked (eZ,⟨517400956700863049719216,527214897910730623096714⟩) (by decide +kernel)]
    decide +kernel

def entry2_4 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C00.cell2_4
  boxes := ABG4.FoldedParent.R02C00.fourth2_4
  checked := ABG4.FoldedParent.R02C00.cell2_4Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C00.raw2_4Checked (eZ,⟨516465300041291906831844,527559410709503636867793⟩) (by decide +kernel)]
    decide +kernel

def entry2_5 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C00.cell2_5
  boxes := ABG4.FoldedParent.R02C00.fourth2_5
  checked := ABG4.FoldedParent.R02C00.cell2_5Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C00.raw2_5Checked (eZ,⟨512151375418414282836645,527417010655189898179718⟩) (by decide +kernel)]
    decide +kernel

def entry2_6 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C00.cell2_6
  boxes := ABG4.FoldedParent.R02C00.fourth2_6
  checked := ABG4.FoldedParent.R02C00.cell2_6Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C00.raw2_6Checked (eZ,⟨504965161687673765273647,525083439938240247863345⟩) (by decide +kernel)]
    decide +kernel

def entry2_7 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C00.cell2_7
  boxes := ABG4.FoldedParent.R02C00.fourth2_7
  checked := ABG4.FoldedParent.R02C00.cell2_7Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C00.raw2_7Checked (eZ,⟨494282512073561496624773,520191840974774134863538⟩) (by decide +kernel)]
    decide +kernel

def entry2_8 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C00.cell2_8
  boxes := ABG4.FoldedParent.R02C00.fourth2_8
  checked := ABG4.FoldedParent.R02C00.cell2_8Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C00.raw2_8Checked (eZ,⟨479988223467215216681946,512128471440181928027785⟩) (by decide +kernel)]
    decide +kernel

def entry2_9 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C00.cell2_9
  boxes := ABG4.FoldedParent.R02C00.fourth2_9
  checked := ABG4.FoldedParent.R02C00.cell2_9Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C00.raw2_9Checked (eZ,⟨462206731099674693185525,500363428755766384560611⟩) (by decide +kernel)]
    decide +kernel

def entry2_10 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C00.cell2_10
  boxes := ABG4.FoldedParent.R02C00.fourth2_10
  checked := ABG4.FoldedParent.R02C00.cell2_10Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C00.raw2_10Checked (eZ,⟨441008242714551065419710,484819240933527488906947⟩) (by decide +kernel)]
    decide +kernel

def entry2_11 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C00.cell2_11
  boxes := ABG4.FoldedParent.R02C00.fourth2_11
  checked := ABG4.FoldedParent.R02C00.cell2_11Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C00.raw2_11Checked (eZ,⟨416767429232501951141064,465602046715800046153515⟩) (by decide +kernel)]
    decide +kernel

def entry2_12 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C00.cell2_12
  boxes := ABG4.FoldedParent.R02C00.fourth2_12
  checked := ABG4.FoldedParent.R02C00.cell2_12Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C00.raw2_12Checked (eZ,⟨390345529075440040466196,442986774860759872072932⟩) (by decide +kernel)]
    decide +kernel

def entry2_13 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C00.cell2_13
  boxes := ABG4.FoldedParent.R02C00.fourth2_13
  checked := ABG4.FoldedParent.R02C00.cell2_13Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C00.raw2_13Checked (eZ,⟨362955678598854731960137,417759683268607866951337⟩) (by decide +kernel)]
    decide +kernel

def entry2_14 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C00.cell2_14
  boxes := ABG4.FoldedParent.R02C00.fourth2_14
  checked := ABG4.FoldedParent.R02C00.cell2_14Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C00.raw2_14Checked (eZ,⟨334182960637024631863419,393453517036829267436411⟩) (by decide +kernel)]
    decide +kernel

def entry2_15 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C00.cell2_15
  boxes := ABG4.FoldedParent.R02C00.fourth2_15
  checked := ABG4.FoldedParent.R02C00.cell2_15Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C00.raw2_15Checked (eZ,⟨306750100704835235028364,371734218725857779637930⟩) (by decide +kernel)]
    decide +kernel

def entry2_16 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C01.cell2_16
  boxes := ABG4.FoldedParent.R02C01.fourth2_16
  checked := ABG4.FoldedParent.R02C01.cell2_16Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C01.raw2_16Checked (eZ,⟨283278688154896294773555,355448266360216732832175⟩) (by decide +kernel)]
    decide +kernel

def entry2_17 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C01.cell2_17
  boxes := ABG4.FoldedParent.R02C01.fourth2_17
  checked := ABG4.FoldedParent.R02C01.cell2_17Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C01.raw2_17Checked (eZ,⟨266896487432659339170368,346949876737140746691124⟩) (by decide +kernel)]
    decide +kernel

def entry2_18 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C01.cell2_18
  boxes := ABG4.FoldedParent.R02C01.fourth2_18
  checked := ABG4.FoldedParent.R02C01.cell2_18Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C01.raw2_18Checked (eZ,⟨260603997005922729608495,346770000425477486284292⟩) (by decide +kernel)]
    decide +kernel

def entry2_19 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C01.cell2_19
  boxes := ABG4.FoldedParent.R02C01.fourth2_19
  checked := ABG4.FoldedParent.R02C01.cell2_19Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C01.raw2_19Checked (eZ,⟨265660674789205176689153,353510750464043970042939⟩) (by decide +kernel)]
    decide +kernel

def entry2_20 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C01.cell2_20
  boxes := ABG4.FoldedParent.R02C01.fourth2_20
  checked := ABG4.FoldedParent.R02C01.cell2_20Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C01.raw2_20Checked (eZ,⟨280496088385688035529560,365122211274750707767379⟩) (by decide +kernel)]
    decide +kernel

def entry2_21 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C01.cell2_21
  boxes := ABG4.FoldedParent.R02C01.fourth2_21
  checked := ABG4.FoldedParent.R02C01.cell2_21Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C01.raw2_21Checked (eZ,⟨301282116648716371505628,380341225385694935222480⟩) (by decide +kernel)]
    decide +kernel

def entry2_22 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C01.cell2_22
  boxes := ABG4.FoldedParent.R02C01.fourth2_22
  checked := ABG4.FoldedParent.R02C01.cell2_22Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C01.raw2_22Checked (eZ,⟨324827793125289955963587,397845408322786643988957⟩) (by decide +kernel)]
    decide +kernel

def entry2_23 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C01.cell2_23
  boxes := ABG4.FoldedParent.R02C01.fourth2_23
  checked := ABG4.FoldedParent.R02C01.cell2_23Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C01.raw2_23Checked (eZ,⟨348910473635388083552245,416881372736362762000834⟩) (by decide +kernel)]
    decide +kernel

def entry2_24 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C01.cell2_24
  boxes := ABG4.FoldedParent.R02C01.fourth2_24
  checked := ABG4.FoldedParent.R02C01.cell2_24Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C01.raw2_24Checked (eZ,⟨372623975029054485753138,436963218689217002890030⟩) (by decide +kernel)]
    decide +kernel

def entry2_25 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C01.cell2_25
  boxes := ABG4.FoldedParent.R02C01.fourth2_25
  checked := ABG4.FoldedParent.R02C01.cell2_25Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C01.raw2_25Checked (eZ,⟨396012222684858014355738,457898980554902830616941⟩) (by decide +kernel)]
    decide +kernel

def entry2_26 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C01.cell2_26
  boxes := ABG4.FoldedParent.R02C01.fourth2_26
  checked := ABG4.FoldedParent.R02C01.cell2_26Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C01.raw2_26Checked (eZ,⟨419009602301452574223994,480433828061552026896238⟩) (by decide +kernel)]
    decide +kernel

def entry2_27 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C01.cell2_27
  boxes := ABG4.FoldedParent.R02C01.fourth2_27
  checked := ABG4.FoldedParent.R02C01.cell2_27Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C01.raw2_27Checked (eZ,⟨442684354684111752468884,504617743433036624347656⟩) (by decide +kernel)]
    decide +kernel

def entry2_28 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C01.cell2_28
  boxes := ABG4.FoldedParent.R02C01.fourth2_28
  checked := ABG4.FoldedParent.R02C01.cell2_28Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C01.raw2_28Checked (eZ,⟨467866285883697697145007,530841395820381228804567⟩) (by decide +kernel)]
    decide +kernel

def entry2_29 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C01.cell2_29
  boxes := ABG4.FoldedParent.R02C01.fourth2_29
  checked := ABG4.FoldedParent.R02C01.cell2_29Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C01.raw2_29Checked (eZ,⟨494485964749869018276629,560228063800442641695989⟩) (by decide +kernel)]
    decide +kernel

def entry2_30 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C01.cell2_30
  boxes := ABG4.FoldedParent.R02C01.fourth2_30
  checked := ABG4.FoldedParent.R02C01.cell2_30Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C01.raw2_30Checked (eZ,⟨523497829785017420232859,592528279772283627130643⟩) (by decide +kernel)]
    decide +kernel

def entry2_31 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C01.cell2_31
  boxes := ABG4.FoldedParent.R02C01.fourth2_31
  checked := ABG4.FoldedParent.R02C01.cell2_31Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C01.raw2_31Checked (eZ,⟨555338653915042120106374,627577976380677446331212⟩) (by decide +kernel)]
    decide +kernel

def entry2_32 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C02.cell2_32
  boxes := ABG4.FoldedParent.R02C02.fourth2_32
  checked := ABG4.FoldedParent.R02C02.cell2_32Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C02.raw2_32Checked (eZ,⟨590107457568485045777462,665127328352708141946022⟩) (by decide +kernel)]
    decide +kernel

def entry2_33 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C02.cell2_33
  boxes := ABG4.FoldedParent.R02C02.fourth2_33
  checked := ABG4.FoldedParent.R02C02.cell2_33Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C02.raw2_33Checked (eZ,⟨627658837967714312734954,704822255219560604343298⟩) (by decide +kernel)]
    decide +kernel

def entry2_34 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C02.cell2_34
  boxes := ABG4.FoldedParent.R02C02.fourth2_34
  checked := ABG4.FoldedParent.R02C02.cell2_34Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C02.raw2_34Checked (eZ,⟨667680856048493262265042,746232748475020667363023⟩) (by decide +kernel)]
    decide +kernel

def entry2_35 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C02.cell2_35
  boxes := ABG4.FoldedParent.R02C02.fourth2_35
  checked := ABG4.FoldedParent.R02C02.cell2_35Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C02.raw2_35Checked (eZ,⟨709754121735615614002086,788900941628125530905591⟩) (by decide +kernel)]
    decide +kernel

def entry2_36 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C02.cell2_36
  boxes := ABG4.FoldedParent.R02C02.fourth2_36
  checked := ABG4.FoldedParent.R02C02.cell2_36Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C02.raw2_36Checked (eZ,⟨756341562384692401994457,829550025345983276603176⟩) (by decide +kernel)]
    decide +kernel

def entry2_37 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C02.cell2_37
  boxes := ABG4.FoldedParent.R02C02.fourth2_37
  checked := ABG4.FoldedParent.R02C02.cell2_37Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C02.raw2_37Checked (eZ,⟨800532108704344882561309,873961718396027025436856⟩) (by decide +kernel)]
    decide +kernel

def entry2_38 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C02.cell2_38
  boxes := ABG4.FoldedParent.R02C02.fourth2_38
  checked := ABG4.FoldedParent.R02C02.cell2_38Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C02.raw2_38Checked (eZ,⟨845241262610966477343854,918484685186258568813312⟩) (by decide +kernel)]
    decide +kernel

def entry2_39 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C02.cell2_39
  boxes := ABG4.FoldedParent.R02C02.fourth2_39
  checked := ABG4.FoldedParent.R02C02.cell2_39Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C02.raw2_39Checked (eZ,⟨890151502984734533992803,962669919856358063409043⟩) (by decide +kernel)]
    decide +kernel

def entry2_40 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C02.cell2_40
  boxes := ABG4.FoldedParent.R02C02.fourth2_40
  checked := ABG4.FoldedParent.R02C02.cell2_40Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C02.raw2_40Checked (eZ,⟨934900776522740189166995,1006199799402673115233066⟩) (by decide +kernel)]
    decide +kernel

def entry2_41 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C02.cell2_41
  boxes := ABG4.FoldedParent.R02C02.fourth2_41
  checked := ABG4.FoldedParent.R02C02.cell2_41Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C02.raw2_41Checked (eZ,⟨979159615112789684358407,1048810105271419443385075⟩) (by decide +kernel)]
    decide +kernel

def entry2_42 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C02.cell2_42
  boxes := ABG4.FoldedParent.R02C02.fourth2_42
  checked := ABG4.FoldedParent.R02C02.cell2_42Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C02.raw2_42Checked (eZ,⟨1022640680378870865542729,1090274875657081581635515⟩) (by decide +kernel)]
    decide +kernel

def entry2_43 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C02.cell2_43
  boxes := ABG4.FoldedParent.R02C02.fourth2_43
  checked := ABG4.FoldedParent.R02C02.cell2_43Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C02.raw2_43Checked (eZ,⟨1065095690072499489796493,1130401615581094196063095⟩) (by decide +kernel)]
    decide +kernel

def entry2_44 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C02.cell2_44
  boxes := ABG4.FoldedParent.R02C02.fourth2_44
  checked := ABG4.FoldedParent.R02C02.cell2_44Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C02.raw2_44Checked (eZ,⟨1106311437833425924683231,1169026701130654497212348⟩) (by decide +kernel)]
    decide +kernel

def entry2_45 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C02.cell2_45
  boxes := ABG4.FoldedParent.R02C02.fourth2_45
  checked := ABG4.FoldedParent.R02C02.cell2_45Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C02.raw2_45Checked (eZ,⟨1146098282723311505836099,1206018235240372643992567⟩) (by decide +kernel)]
    decide +kernel

def entry2_46 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C02.cell2_46
  boxes := ABG4.FoldedParent.R02C02.fourth2_46
  checked := ABG4.FoldedParent.R02C02.cell2_46Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C02.raw2_46Checked (eZ,⟨1184309224273446594446690,1241250039169181696126832⟩) (by decide +kernel)]
    decide +kernel

def entry2_47 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C02.cell2_47
  boxes := ABG4.FoldedParent.R02C02.fourth2_47
  checked := ABG4.FoldedParent.R02C02.cell2_47Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C02.raw2_47Checked (eZ,⟨1220815906480254673006644,1274617979411596082557066⟩) (by decide +kernel)]
    decide +kernel

def entry2_48 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C03.cell2_48
  boxes := ABG4.FoldedParent.R02C03.fourth2_48
  checked := ABG4.FoldedParent.R02C03.cell2_48Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C03.raw2_48Checked (eZ,⟨1254748099081675575642701,1306794555938146874996826⟩) (by decide +kernel)]
    decide +kernel

def entry2_49 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C03.cell2_49
  boxes := ABG4.FoldedParent.R02C03.fourth2_49
  checked := ABG4.FoldedParent.R02C03.cell2_49Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C03.raw2_49Checked (eZ,⟨1285986534583804129338772,1337730873140301889489320⟩) (by decide +kernel)]
    decide +kernel

def entry2_50 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C03.cell2_50
  boxes := ABG4.FoldedParent.R02C03.fourth2_50
  checked := ABG4.FoldedParent.R02C03.cell2_50Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C03.raw2_50Checked (eZ,⟨1315513000292073096089015,1366302201990059025638017⟩) (by decide +kernel)]
    decide +kernel

def entry2_51 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C03.cell2_51
  boxes := ABG4.FoldedParent.R02C03.fourth2_51
  checked := ABG4.FoldedParent.R02C03.cell2_51Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C03.raw2_51Checked (eZ,⟨1343256983603036184987800,1392457641601505863304683⟩) (by decide +kernel)]
    decide +kernel

def entry2_52 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C03.cell2_52
  boxes := ABG4.FoldedParent.R02C03.fourth2_52
  checked := ABG4.FoldedParent.R02C03.cell2_52Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C03.raw2_52Checked (eZ,⟨1369143962170453303670628,1416168694377105659079194⟩) (by decide +kernel)]
    decide +kernel

def entry2_53 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C03.cell2_53
  boxes := ABG4.FoldedParent.R02C03.fourth2_53
  checked := ABG4.FoldedParent.R02C03.cell2_53Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C03.raw2_53Checked (eZ,⟨1393099432202150021037437,1437422610191478606697779⟩) (by decide +kernel)]
    decide +kernel

def entry2_54 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C03.cell2_54
  boxes := ABG4.FoldedParent.R02C03.fourth2_54
  checked := ABG4.FoldedParent.R02C03.cell2_54Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C03.raw2_54Checked (eZ,⟨1415069673989007397054372,1456199425703759042139015⟩) (by decide +kernel)]
    decide +kernel

def entry2_55 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C03.cell2_55
  boxes := ABG4.FoldedParent.R02C03.fourth2_55
  checked := ABG4.FoldedParent.R02C03.cell2_55Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C03.raw2_55Checked (eZ,⟨1434998291425443996208172,1472493597368833850912316⟩) (by decide +kernel)]
    decide +kernel

def entry2_56 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C03.cell2_56
  boxes := ABG4.FoldedParent.R02C03.fourth2_56
  checked := ABG4.FoldedParent.R02C03.cell2_56Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C03.raw2_56Checked (eZ,⟨1452832939898013834648504,1486305764860576905280124⟩) (by decide +kernel)]
    decide +kernel

def entry2_57 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C03.cell2_57
  boxes := ABG4.FoldedParent.R02C03.fourth2_57
  checked := ABG4.FoldedParent.R02C03.cell2_57Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C03.raw2_57Checked (eZ,⟨1468526302441617586562646,1497640510715493269194817⟩) (by decide +kernel)]
    decide +kernel

def entry2_58 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C03.cell2_58
  boxes := ABG4.FoldedParent.R02C03.fourth2_58
  checked := ABG4.FoldedParent.R02C03.cell2_58Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C03.raw2_58Checked (eZ,⟨1482034817100337634440662,1506506627274642352120649⟩) (by decide +kernel)]
    decide +kernel

def entry2_59 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C03.cell2_59
  boxes := ABG4.FoldedParent.R02C03.fourth2_59
  checked := ABG4.FoldedParent.R02C03.cell2_59Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C03.raw2_59Checked (eZ,⟨1493318071423071806938540,1512916905709564637864185⟩) (by decide +kernel)]
    decide +kernel

def entry2_60 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C03.cell2_60
  boxes := ABG4.FoldedParent.R02C03.fourth2_60
  checked := ABG4.FoldedParent.R02C03.cell2_60Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C03.raw2_60Checked (eZ,⟨1502338830184684282151349,1516887460638339319124103⟩) (by decide +kernel)]
    decide +kernel

def entry2_61 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C03.cell2_61
  boxes := ABG4.FoldedParent.R02C03.fourth2_61
  checked := ABG4.FoldedParent.R02C03.cell2_61Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C03.raw2_61Checked (eZ,⟨1509062844559299438633709,1518437432004632286530755⟩) (by decide +kernel)]
    decide +kernel

def entry2_62 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C03.cell2_62
  boxes := ABG4.FoldedParent.R02C03.fourth2_62
  checked := ABG4.FoldedParent.R02C03.cell2_62Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C03.raw2_62Checked (eZ,⟨1513458720189080452921280,1517588769212368281582389⟩) (by decide +kernel)]
    decide +kernel

def entry2_63 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C03.cell2_63
  boxes := ABG4.FoldedParent.R02C03.fourth2_63
  checked := ABG4.FoldedParent.R02C03.cell2_63Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C03.raw2_63Checked (eZ,⟨1512631005981626923559823,1517233274528907320656675⟩) (by decide +kernel)]
    decide +kernel

def entry2_64 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C04.cell2_64
  boxes := ABG4.FoldedParent.R02C04.fourth2_64
  checked := ABG4.FoldedParent.R02C04.cell2_64Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C04.raw2_64Checked (eZ,⟨1507142241294303126815932,1516809497657526495929172⟩) (by decide +kernel)]
    decide +kernel

def entry2_65 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C04.cell2_65
  boxes := ABG4.FoldedParent.R02C04.fourth2_65
  checked := ABG4.FoldedParent.R02C04.cell2_65Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C04.raw2_65Checked (eZ,⟨1499258566876437800638646,1514058027781938755194722⟩) (by decide +kernel)]
    decide +kernel

def entry2_66 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C04.cell2_66
  boxes := ABG4.FoldedParent.R02C04.fourth2_66
  checked := ABG4.FoldedParent.R02C04.cell2_66Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C04.raw2_66Checked (eZ,⟨1489090665129338450922523,1508880319697412211209564⟩) (by decide +kernel)]
    decide +kernel

def entry2_67 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C04.cell2_67
  boxes := ABG4.FoldedParent.R02C04.fourth2_67
  checked := ABG4.FoldedParent.R02C04.cell2_67Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C04.raw2_67Checked (eZ,⟨1476673959870839260367019,1501259025606654918886758⟩) (by decide +kernel)]
    decide +kernel

def entry2_68 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C04.cell2_68
  boxes := ABG4.FoldedParent.R02C04.fourth2_68
  checked := ABG4.FoldedParent.R02C04.cell2_68Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C04.raw2_68Checked (eZ,⟨1462046871257610810162018,1491180040842857953496203⟩) (by decide +kernel)]
    decide +kernel

def entry2_69 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C04.cell2_69
  boxes := ABG4.FoldedParent.R02C04.fourth2_69
  checked := ABG4.FoldedParent.R02C04.cell2_69Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C04.raw2_69Checked (eZ,⟨1445251037968169442337429,1478632846713043237422551⟩) (by decide +kernel)]
    decide +kernel

def entry2_70 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C04.cell2_70
  boxes := ABG4.FoldedParent.R02C04.fourth2_70
  checked := ABG4.FoldedParent.R02C04.cell2_70Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C04.raw2_70Checked (eZ,⟨1426331017665829860538772,1463611545801457703512278⟩) (by decide +kernel)]
    decide +kernel

def entry2_71 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C04.cell2_71
  boxes := ABG4.FoldedParent.R02C04.fourth2_71
  checked := ABG4.FoldedParent.R02C04.cell2_71Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C04.raw2_71Checked (eZ,⟨1405336196051889227477862,1446113852124968238314368⟩) (by decide +kernel)]
    decide +kernel

def entry2_72 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C04.cell2_72
  boxes := ABG4.FoldedParent.R02C04.fourth2_72
  checked := ABG4.FoldedParent.R02C04.cell2_72Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C04.raw2_72Checked (eZ,⟨1382320168291709323211188,1426142847236956953600422⟩) (by decide +kernel)]
    decide +kernel

def entry2_73 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C04.cell2_73
  boxes := ABG4.FoldedParent.R02C04.fourth2_73
  checked := ABG4.FoldedParent.R02C04.cell2_73Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C04.raw2_73Checked (eZ,⟨1357341105670504326691634,1403707992145096494538827⟩) (by decide +kernel)]
    decide +kernel

def entry2_74 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C04.cell2_74
  boxes := ABG4.FoldedParent.R02C04.fourth2_74
  checked := ABG4.FoldedParent.R02C04.cell2_74Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C04.raw2_74Checked (eZ,⟨1330457013282472764555723,1378831531937158719189957⟩) (by decide +kernel)]
    decide +kernel

def entry2_75 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C04.cell2_75
  boxes := ABG4.FoldedParent.R02C04.fourth2_75
  checked := ABG4.FoldedParent.R02C04.cell2_75Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C04.raw2_75Checked (eZ,⟨1301740767838851610817485,1351535461555496146999364⟩) (by decide +kernel)]
    decide +kernel

def entry2_76 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C04.cell2_76
  boxes := ABG4.FoldedParent.R02C04.fourth2_76
  checked := ABG4.FoldedParent.R02C04.cell2_76Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C04.raw2_76Checked (eZ,⟨1271267728374686892918632,1321856317142089997114871⟩) (by decide +kernel)]
    decide +kernel

def entry2_77 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C04.cell2_77
  boxes := ABG4.FoldedParent.R02C04.fourth2_77
  checked := ABG4.FoldedParent.R02C04.cell2_77Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C04.raw2_77Checked (eZ,⟨1239031596939660661303807,1289932185541888548330811⟩) (by decide +kernel)]
    decide +kernel

def entry2_78 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C04.cell2_78
  boxes := ABG4.FoldedParent.R02C04.fourth2_78
  checked := ABG4.FoldedParent.R02C04.cell2_78Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C04.raw2_78Checked (eZ,⟨1203414286885881599670845,1257536253900324588278800⟩) (by decide +kernel)]
    decide +kernel

def entry2_79 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C04.cell2_79
  boxes := ABG4.FoldedParent.R02C04.fourth2_79
  checked := ABG4.FoldedParent.R02C04.cell2_79Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C04.raw2_79Checked (eZ,⟨1166030658220254368889235,1223236029270158084918359⟩) (by decide +kernel)]
    decide +kernel

def entry2_80 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C05.cell2_80
  boxes := ABG4.FoldedParent.R02C05.fourth2_80
  checked := ABG4.FoldedParent.R02C05.cell2_80Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C05.raw2_80Checked (eZ,⟨1127002312752442624724205,1187124477384528984746273⟩) (by decide +kernel)]
    decide +kernel

def entry2_81 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C05.cell2_81
  boxes := ABG4.FoldedParent.R02C05.fourth2_81
  checked := ABG4.FoldedParent.R02C05.cell2_81Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C05.raw2_81Checked (eZ,⟨1086459381126740179991553,1149323327748638154703453⟩) (by decide +kernel)]
    decide +kernel

def entry2_82 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C05.cell2_82
  boxes := ABG4.FoldedParent.R02C05.fourth2_82
  checked := ABG4.FoldedParent.R02C05.cell2_82Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C05.raw2_82Checked (eZ,⟨1044571838294206612187930,1109959162798275786099973⟩) (by decide +kernel)]
    decide +kernel

def entry2_83 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C05.cell2_83
  boxes := ABG4.FoldedParent.R02C05.fourth2_83
  checked := ABG4.FoldedParent.R02C05.cell2_83Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C05.raw2_83Checked (eZ,⟨1001538888969136782749091,1069180916320839159618896⟩) (by decide +kernel)]
    decide +kernel

def entry2_84 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C05.cell2_84
  boxes := ABG4.FoldedParent.R02C05.fourth2_84
  checked := ABG4.FoldedParent.R02C05.cell2_84Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C05.raw2_84Checked (eZ,⟨957589392570060938681596,1027167419017554394682235⟩) (by decide +kernel)]
    decide +kernel

def entry2_85 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C05.cell2_85
  boxes := ABG4.FoldedParent.R02C05.fourth2_85
  checked := ABG4.FoldedParent.R02C05.cell2_85Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C05.raw2_85Checked (eZ,⟨912989351631890192922090,984128579974554255815097⟩) (by decide +kernel)]
    decide +kernel

def entry2_86 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C05.cell2_86
  boxes := ABG4.FoldedParent.R02C05.fourth2_86
  checked := ABG4.FoldedParent.R02C05.cell2_86Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C05.raw2_86Checked (eZ,⟨868045676167851003122275,940309982959819615513803⟩) (by decide +kernel)]
    decide +kernel

def entry2_87 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C05.cell2_87
  boxes := ABG4.FoldedParent.R02C05.fourth2_87
  checked := ABG4.FoldedParent.R02C05.cell2_87Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C05.raw2_87Checked (eZ,⟨823108630040629891839759,895997416594694595227601⟩) (by decide +kernel)]
    decide +kernel

def entry2_88 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C05.cell2_88
  boxes := ABG4.FoldedParent.R02C05.fourth2_88
  checked := ABG4.FoldedParent.R02C05.cell2_88Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C05.raw2_88Checked (eZ,⟨778571619169821867013732,851520702777556093854815⟩) (by decide +kernel)]
    decide +kernel

def entry2_89 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C05.cell2_89
  boxes := ABG4.FoldedParent.R02C05.fourth2_89
  checked := ABG4.FoldedParent.R02C05.cell2_89Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C05.raw2_89Checked (eZ,⟨734773036643681061678210,807349060320350851191632⟩) (by decide +kernel)]
    decide +kernel

def entry2_90 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C05.cell2_90
  boxes := ABG4.FoldedParent.R02C05.fourth2_90
  checked := ABG4.FoldedParent.R02C05.cell2_90Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C05.raw2_90Checked (eZ,⟨688927590018582885484178,767046557363805097421864⟩) (by decide +kernel)]
    decide +kernel

def entry2_91 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C05.cell2_91
  boxes := ABG4.FoldedParent.R02C05.fourth2_91
  checked := ABG4.FoldedParent.R02C05.cell2_91Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C05.raw2_91Checked (eZ,⟨647742819366985566654935,725032264831670657931246⟩) (by decide +kernel)]
    decide +kernel

def entry2_92 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C05.cell2_92
  boxes := ABG4.FoldedParent.R02C05.fourth2_92
  checked := ABG4.FoldedParent.R02C05.cell2_92Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C05.raw2_92Checked (eZ,⟨608824532996318099613541,684508641584041249767589⟩) (by decide +kernel)]
    decide +kernel

def entry2_93 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C05.cell2_93
  boxes := ABG4.FoldedParent.R02C05.fourth2_93
  checked := ABG4.FoldedParent.R02C05.cell2_93Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C05.raw2_93Checked (eZ,⟨572558686362372360517873,645912002701010205854393⟩) (by decide +kernel)]
    decide +kernel

def entry2_94 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C05.cell2_94
  boxes := ABG4.FoldedParent.R02C05.fourth2_94
  checked := ABG4.FoldedParent.R02C05.cell2_94Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C05.raw2_94Checked (eZ,⟨539184919023884758055327,609637630962217218526229⟩) (by decide +kernel)]
    decide +kernel

def entry2_95 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C05.cell2_95
  boxes := ABG4.FoldedParent.R02C05.fourth2_95
  checked := ABG4.FoldedParent.R02C05.cell2_95Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C05.raw2_95Checked (eZ,⟨508735013282087536853988,575991391550761320298148⟩) (by decide +kernel)]
    decide +kernel

def entry2_96 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C06.cell2_96
  boxes := ABG4.FoldedParent.R02C06.fourth2_96
  checked := ABG4.FoldedParent.R02C06.cell2_96Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C06.raw2_96Checked (eZ,⟨480979914148637510620452,545147729788000599166227⟩) (by decide +kernel)]
    decide +kernel

def entry2_97 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C06.cell2_97
  boxes := ABG4.FoldedParent.R02C06.fourth2_97
  checked := ABG4.FoldedParent.R02C06.cell2_97Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C06.raw2_97Checked (eZ,⟨455451997161208865169051,517081379662054673171725⟩) (by decide +kernel)]
    decide +kernel

def entry2_98 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C06.cell2_98
  boxes := ABG4.FoldedParent.R02C06.fourth2_98
  checked := ABG4.FoldedParent.R02C06.cell2_98Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C06.raw2_98Checked (eZ,⟨431570528174480390768341,491477024532044111838560⟩) (by decide +kernel)]
    decide +kernel

def entry2_99 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C06.cell2_99
  boxes := ABG4.FoldedParent.R02C06.fourth2_99
  checked := ABG4.FoldedParent.R02C06.cell2_99Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C06.raw2_99Checked (eZ,⟨408606547170636830420922,467897898159850487863621⟩) (by decide +kernel)]
    decide +kernel

def entry2_100 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C06.cell2_100
  boxes := ABG4.FoldedParent.R02C06.fourth2_100
  checked := ABG4.FoldedParent.R02C06.cell2_100Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C06.raw2_100Checked (eZ,⟨385658699610906699852508,446038026122202349014629⟩) (by decide +kernel)]
    decide +kernel

def entry2_101 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C06.cell2_101
  boxes := ABG4.FoldedParent.R02C06.fourth2_101
  checked := ABG4.FoldedParent.R02C06.cell2_101Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C06.raw2_101Checked (eZ,⟨362494306566598661599213,425186039745004856539385⟩) (by decide +kernel)]
    decide +kernel

def entry2_102 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C06.cell2_102
  boxes := ABG4.FoldedParent.R02C06.fourth2_102
  checked := ABG4.FoldedParent.R02C06.cell2_102Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C06.raw2_102Checked (eZ,⟨339379633803145101571369,404758764871184217741101⟩) (by decide +kernel)]
    decide +kernel

def entry2_103 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C06.cell2_103
  boxes := ABG4.FoldedParent.R02C06.fourth2_103
  checked := ABG4.FoldedParent.R02C06.cell2_103Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C06.raw2_103Checked (eZ,⟨316037154996662021891892,385751002343647545884045⟩) (by decide +kernel)]
    decide +kernel

def entry2_104 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C06.cell2_104
  boxes := ABG4.FoldedParent.R02C06.fourth2_104
  checked := ABG4.FoldedParent.R02C06.cell2_104Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C06.raw2_104Checked (eZ,⟨293965549372254553506364,368814653945918844514056⟩) (by decide +kernel)]
    decide +kernel

def entry2_105 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C06.cell2_105
  boxes := ABG4.FoldedParent.R02C06.fourth2_105
  checked := ABG4.FoldedParent.R02C06.cell2_105Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C06.raw2_105Checked (eZ,⟨275962305359558463328649,354938869919973304749265⟩) (by decide +kernel)]
    decide +kernel

def entry2_106 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C06.cell2_106
  boxes := ABG4.FoldedParent.R02C06.fourth2_106
  checked := ABG4.FoldedParent.R02C06.cell2_106Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C06.raw2_106Checked (eZ,⟨265927358702982923118371,345216199750591036883421⟩) (by decide +kernel)]
    decide +kernel

def entry2_107 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C06.cell2_107
  boxes := ABG4.FoldedParent.R02C06.fourth2_107
  checked := ABG4.FoldedParent.R02C06.cell2_107Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C06.raw2_107Checked (eZ,⟨266522210111305719522376,341646690386414331469506⟩) (by decide +kernel)]
    decide +kernel

def entry2_108 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C06.cell2_108
  boxes := ABG4.FoldedParent.R02C06.fourth2_108
  checked := ABG4.FoldedParent.R02C06.cell2_108Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C06.raw2_108Checked (eZ,⟨277911545519131282569129,346134856750602137994720⟩) (by decide +kernel)]
    decide +kernel

def entry2_109 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C06.cell2_109
  boxes := ABG4.FoldedParent.R02C06.fourth2_109
  checked := ABG4.FoldedParent.R02C06.cell2_109Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C06.raw2_109Checked (eZ,⟨297965391334731567421229,359004600897441468352291⟩) (by decide +kernel)]
    decide +kernel

def entry2_110 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C06.cell2_110
  boxes := ABG4.FoldedParent.R02C06.fourth2_110
  checked := ABG4.FoldedParent.R02C06.cell2_110Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C06.raw2_110Checked (eZ,⟨323597718158218300297467,378560773091515269873828⟩) (by decide +kernel)]
    decide +kernel

def entry2_111 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C06.cell2_111
  boxes := ABG4.FoldedParent.R02C06.fourth2_111
  checked := ABG4.FoldedParent.R02C06.cell2_111Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C06.raw2_111Checked (eZ,⟨351800782731934011307414,402128074145130157926495⟩) (by decide +kernel)]
    decide +kernel

def entry2_112 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C07.cell2_112
  boxes := ABG4.FoldedParent.R02C07.fourth2_112
  checked := ABG4.FoldedParent.R02C07.cell2_112Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C07.raw2_112Checked (eZ,⟨380097657781545582875866,427176911124992496699932⟩) (by decide +kernel)]
    decide +kernel

def entry2_113 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C07.cell2_113
  boxes := ABG4.FoldedParent.R02C07.fourth2_113
  checked := ABG4.FoldedParent.R02C07.cell2_113Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C07.raw2_113Checked (eZ,⟨407188871182338760763398,451259514810840996445199⟩) (by decide +kernel)]
    decide +kernel

def entry2_114 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C07.cell2_114
  boxes := ABG4.FoldedParent.R02C07.fourth2_114
  checked := ABG4.FoldedParent.R02C07.cell2_114Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C07.raw2_114Checked (eZ,⟨432860388571894077692097,472055090984332917925955⟩) (by decide +kernel)]
    decide +kernel

def entry2_115 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C07.cell2_115
  boxes := ABG4.FoldedParent.R02C07.fourth2_115
  checked := ABG4.FoldedParent.R02C07.cell2_115Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C07.raw2_115Checked (eZ,⟨455343282958362007741631,489801600938280054076112⟩) (by decide +kernel)]
    decide +kernel

def entry2_116 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C07.cell2_116
  boxes := ABG4.FoldedParent.R02C07.fourth2_116
  checked := ABG4.FoldedParent.R02C07.cell2_116Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C07.raw2_116Checked (eZ,⟨474534162816028968324949,503810540988557774448749⟩) (by decide +kernel)]
    decide +kernel

def entry2_117 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C07.cell2_117
  boxes := ABG4.FoldedParent.R02C07.fourth2_117
  checked := ABG4.FoldedParent.R02C07.cell2_117Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C07.raw2_117Checked (eZ,⟨490208355516962967523423,514082457820475423479032⟩) (by decide +kernel)]
    decide +kernel

def entry2_118 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C07.cell2_118
  boxes := ABG4.FoldedParent.R02C07.fourth2_118
  checked := ABG4.FoldedParent.R02C07.cell2_118Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C07.raw2_118Checked (eZ,⟨502238004014388454460569,520962205664372126141375⟩) (by decide +kernel)]
    decide +kernel

def entry2_119 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C07.cell2_119
  boxes := ABG4.FoldedParent.R02C07.fourth2_119
  checked := ABG4.FoldedParent.R02C07.cell2_119Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C07.raw2_119Checked (eZ,⟨510620751737064167690666,525026482123188068321280⟩) (by decide +kernel)]
    decide +kernel

def entry2_120 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C07.cell2_120
  boxes := ABG4.FoldedParent.R02C07.fourth2_120
  checked := ABG4.FoldedParent.R02C07.cell2_120Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C07.raw2_120Checked (eZ,⟨515802093395748507057725,526695757785440081378422⟩) (by decide +kernel)]
    decide +kernel

def entry2_121 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C07.cell2_121
  boxes := ABG4.FoldedParent.R02C07.fourth2_121
  checked := ABG4.FoldedParent.R02C07.cell2_121Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C07.raw2_121Checked (eZ,⟨518322096635410496655552,526533484160237858977062⟩) (by decide +kernel)]
    decide +kernel

def entry2_122 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C07.cell2_122
  boxes := ABG4.FoldedParent.R02C07.fourth2_122
  checked := ABG4.FoldedParent.R02C07.cell2_122Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C07.raw2_122Checked (eZ,⟨517465443166787373809329,526528067699134201138814⟩) (by decide +kernel)]
    decide +kernel

def entry2_123 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C07.cell2_123
  boxes := ABG4.FoldedParent.R02C07.fourth2_123
  checked := ABG4.FoldedParent.R02C07.cell2_123Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C07.raw2_123Checked (eZ,⟨515642015574109069421479,525621221400180622970015⟩) (by decide +kernel)]
    decide +kernel

def entry2_124 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C07.cell2_124
  boxes := ABG4.FoldedParent.R02C07.fourth2_124
  checked := ABG4.FoldedParent.R02C07.cell2_124Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C07.raw2_124Checked (eZ,⟨513662216245816736519238,524314454545184138340580⟩) (by decide +kernel)]
    decide +kernel

def entry2_125 : MergeEntry where
  candidate := ABG4.FoldedParent.R02C07.cell2_125
  boxes := ABG4.FoldedParent.R02C07.fourth2_125
  checked := ABG4.FoldedParent.R02C07.cell2_125Checked
  vertical := by
    rw [ABG4.FoldedParent.R02C07.raw2_125Checked (eZ,⟨512218271473592017734221,523047638946877600197009⟩) (by decide +kernel)]
    decide +kernel

def entries : Array MergeEntry := #[entry2_2,entry2_3,entry2_4,entry2_5,entry2_6,entry2_7,entry2_8,entry2_9,entry2_10,entry2_11,entry2_12,entry2_13,entry2_14,entry2_15,entry2_16,entry2_17,entry2_18,entry2_19,entry2_20,entry2_21,entry2_22,entry2_23,entry2_24,entry2_25,entry2_26,entry2_27,entry2_28,entry2_29,entry2_30,entry2_31,entry2_32,entry2_33,entry2_34,entry2_35,entry2_36,entry2_37,entry2_38,entry2_39,entry2_40,entry2_41,entry2_42,entry2_43,entry2_44,entry2_45,entry2_46,entry2_47,entry2_48,entry2_49,entry2_50,entry2_51,entry2_52,entry2_53,entry2_54,entry2_55,entry2_56,entry2_57,entry2_58,entry2_59,entry2_60,entry2_61,entry2_62,entry2_63,entry2_64,entry2_65,entry2_66,entry2_67,entry2_68,entry2_69,entry2_70,entry2_71,entry2_72,entry2_73,entry2_74,entry2_75,entry2_76,entry2_77,entry2_78,entry2_79,entry2_80,entry2_81,entry2_82,entry2_83,entry2_84,entry2_85,entry2_86,entry2_87,entry2_88,entry2_89,entry2_90,entry2_91,entry2_92,entry2_93,entry2_94,entry2_95,entry2_96,entry2_97,entry2_98,entry2_99,entry2_100,entry2_101,entry2_102,entry2_103,entry2_104,entry2_105,entry2_106,entry2_107,entry2_108,entry2_109,entry2_110,entry2_111,entry2_112,entry2_113,entry2_114,entry2_115,entry2_116,entry2_117,entry2_118,entry2_119,entry2_120,entry2_121,entry2_122,entry2_123,entry2_124,entry2_125]

#print axioms entries

end ABG4.QuarterParentLedger.Row02
