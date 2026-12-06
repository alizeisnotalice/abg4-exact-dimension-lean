module

public import ABG4.R42QuarterParentMerge
public import ABG4.FoldedParent.Q42C42N16.Proof
public import ABG4.FoldedParent.Q42C58N16.Proof
public import ABG4.FoldedParent.Q42C74N12.Proof
import all ABG4.FoldedParent.Q42C42N16.Proof
import all ABG4.FoldedParent.Q42C58N16.Proof
import all ABG4.FoldedParent.Q42C74N12.Proof

@[expose] public section
namespace ABG4.QuarterParentLedger.Row42

open ABG4.R42QuarterParent ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedR42Parent
  ABG4.FixedR42RowCache ABG4.ModalPartialJet

set_option maxRecDepth 4096
set_option maxHeartbeats 0

def entry42_42 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C42N16.cell42_42
  boxes := ABG4.FoldedParent.Q42C42N16.fourth42_42
  checked := ABG4.FoldedParent.Q42C42N16.cell42_42Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C42N16.raw42_42Checked (eZ,⟨1684515688082238808869770,1686727659717202543391316⟩) (by decide +kernel)]
    decide +kernel

def entry42_43 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C42N16.cell42_43
  boxes := ABG4.FoldedParent.Q42C42N16.fourth42_43
  checked := ABG4.FoldedParent.Q42C42N16.cell42_43Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C42N16.raw42_43Checked (eZ,⟨1683796964187166703693156,1686884298969092139494900⟩) (by decide +kernel)]
    decide +kernel

def entry42_44 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C42N16.cell42_44
  boxes := ABG4.FoldedParent.Q42C42N16.fourth42_44
  checked := ABG4.FoldedParent.Q42C42N16.cell42_44Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C42N16.raw42_44Checked (eZ,⟨1681027672554886425309249,1686805932999936625694894⟩) (by decide +kernel)]
    decide +kernel

def entry42_45 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C42N16.cell42_45
  boxes := ABG4.FoldedParent.Q42C42N16.fourth42_45
  checked := ABG4.FoldedParent.Q42C42N16.cell42_45Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C42N16.raw42_45Checked (eZ,⟨1677184074747214261781322,1685524367953502431825251⟩) (by decide +kernel)]
    decide +kernel

def entry42_46 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C42N16.cell42_46
  boxes := ABG4.FoldedParent.Q42C42N16.fourth42_46
  checked := ABG4.FoldedParent.Q42C42N16.cell42_46Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C42N16.raw42_46Checked (eZ,⟨1672281532334454876303933,1683038991801219166278698⟩) (by decide +kernel)]
    decide +kernel

def entry42_47 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C42N16.cell42_47
  boxes := ABG4.FoldedParent.Q42C42N16.fourth42_47
  checked := ABG4.FoldedParent.Q42C42N16.cell42_47Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C42N16.raw42_47Checked (eZ,⟨1666338166197162742641115,1679353035880481172250791⟩) (by decide +kernel)]
    decide +kernel

def entry42_48 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C42N16.cell42_48
  boxes := ABG4.FoldedParent.Q42C42N16.fourth42_48
  checked := ABG4.FoldedParent.Q42C42N16.cell42_48Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C42N16.raw42_48Checked (eZ,⟨1659374788924164928692213,1674473638224485803926854⟩) (by decide +kernel)]
    decide +kernel

def entry42_49 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C42N16.cell42_49
  boxes := ABG4.FoldedParent.Q42C42N16.fourth42_49
  checked := ABG4.FoldedParent.Q42C42N16.cell42_49Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C42N16.raw42_49Checked (eZ,⟨1651414834631292530284630,1668411903217780539865657⟩) (by decide +kernel)]
    decide +kernel

def entry42_50 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C42N16.cell42_50
  boxes := ABG4.FoldedParent.Q42C42N16.fourth42_50
  checked := ABG4.FoldedParent.Q42C42N16.cell42_50Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C42N16.raw42_50Checked (eZ,⟨1642484284679275530912727,1661182955450601426380332⟩) (by decide +kernel)]
    decide +kernel

def entry42_51 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C42N16.cell42_51
  boxes := ABG4.FoldedParent.Q42C42N16.fourth42_51
  checked := ABG4.FoldedParent.Q42C42N16.cell42_51Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C42N16.raw42_51Checked (eZ,⟨1632589662838974720526403,1652827909654573106808407⟩) (by decide +kernel)]
    decide +kernel

def entry42_52 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C42N16.cell42_52
  boxes := ABG4.FoldedParent.Q42C42N16.fourth42_52
  checked := ABG4.FoldedParent.Q42C42N16.cell42_52Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C42N16.raw42_52Checked (eZ,⟨1621757469195872931590414,1643374388336981519577853⟩) (by decide +kernel)]
    decide +kernel

def entry42_53 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C42N16.cell42_53
  boxes := ABG4.FoldedParent.Q42C42N16.fourth42_53
  checked := ABG4.FoldedParent.Q42C42N16.cell42_53Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C42N16.raw42_53Checked (eZ,⟨1610040070972011550000751,1632830578393779738123407⟩) (by decide +kernel)]
    decide +kernel

def entry42_54 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C42N16.cell42_54
  boxes := ABG4.FoldedParent.Q42C42N16.fourth42_54
  checked := ABG4.FoldedParent.Q42C42N16.cell42_54Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C42N16.raw42_54Checked (eZ,⟨1597482355689813888247322,1621218337525323596368680⟩) (by decide +kernel)]
    decide +kernel

def entry42_55 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C42N16.cell42_55
  boxes := ABG4.FoldedParent.Q42C42N16.fourth42_55
  checked := ABG4.FoldedParent.Q42C42N16.cell42_55Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C42N16.raw42_55Checked (eZ,⟨1584122211805408590705532,1608572691325992677993607⟩) (by decide +kernel)]
    decide +kernel

def entry42_56 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C42N16.cell42_56
  boxes := ABG4.FoldedParent.Q42C42N16.fourth42_56
  checked := ABG4.FoldedParent.Q42C42N16.cell42_56Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C42N16.raw42_56Checked (eZ,⟨1569999393046971948283087,1594932714723774358907651⟩) (by decide +kernel)]
    decide +kernel

def entry42_57 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C42N16.cell42_57
  boxes := ABG4.FoldedParent.Q42C42N16.fourth42_57
  checked := ABG4.FoldedParent.Q42C42N16.cell42_57Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C42N16.raw42_57Checked (eZ,⟨1555149841449753383506833,1580346938539805466735667⟩) (by decide +kernel)]
    decide +kernel

def entry42_58 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C58N16.cell42_58
  boxes := ABG4.FoldedParent.Q42C58N16.fourth42_58
  checked := ABG4.FoldedParent.Q42C58N16.cell42_58Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C58N16.raw42_58Checked (eZ,⟨1539619801457150327757404,1564858893048797337646689⟩) (by decide +kernel)]
    decide +kernel

def entry42_59 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C58N16.cell42_59
  boxes := ABG4.FoldedParent.Q42C58N16.fourth42_59
  checked := ABG4.FoldedParent.Q42C58N16.cell42_59Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C58N16.raw42_59Checked (eZ,⟨1523454606702273975242829,1548517896253886937214914⟩) (by decide +kernel)]
    decide +kernel

def entry42_60 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C58N16.cell42_60
  boxes := ABG4.FoldedParent.Q42C58N16.fourth42_60
  checked := ABG4.FoldedParent.Q42C58N16.cell42_60Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C58N16.raw42_60Checked (eZ,⟨1506064063331680673642373,1532013152557832603056069⟩) (by decide +kernel)]
    decide +kernel

def entry42_61 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C58N16.cell42_61
  boxes := ABG4.FoldedParent.Q42C58N16.fourth42_61
  checked := ABG4.FoldedParent.Q42C58N16.cell42_61Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C58N16.raw42_61Checked (eZ,⟨1487956942119948984203462,1514938639893713830878029⟩) (by decide +kernel)]
    decide +kernel

def entry42_62 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C58N16.cell42_62
  boxes := ABG4.FoldedParent.Q42C58N16.fourth42_62
  checked := ABG4.FoldedParent.Q42C58N16.cell42_62Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C58N16.raw42_62Checked (eZ,⟨1469282747663213712184563,1497250672237938928676244⟩) (by decide +kernel)]
    decide +kernel

def entry42_63 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C58N16.cell42_63
  boxes := ABG4.FoldedParent.Q42C58N16.fourth42_63
  checked := ABG4.FoldedParent.Q42C58N16.cell42_63Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C58N16.raw42_63Checked (eZ,⟨1450008635280174324082586,1479090335674020924057255⟩) (by decide +kernel)]
    decide +kernel

def entry42_64 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C58N16.cell42_64
  boxes := ABG4.FoldedParent.Q42C58N16.fourth42_64
  checked := ABG4.FoldedParent.Q42C58N16.cell42_64Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C58N16.raw42_64Checked (eZ,⟨1430304513928305519815435,1460396238735362719685590⟩) (by decide +kernel)]
    decide +kernel

def entry42_65 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C58N16.cell42_65
  boxes := ABG4.FoldedParent.Q42C58N16.fourth42_65
  checked := ABG4.FoldedParent.Q42C58N16.cell42_65Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C58N16.raw42_65Checked (eZ,⟨1410227073943563934879550,1441220838992673412106018⟩) (by decide +kernel)]
    decide +kernel

def entry42_66 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C58N16.cell42_66
  boxes := ABG4.FoldedParent.Q42C58N16.fourth42_66
  checked := ABG4.FoldedParent.Q42C58N16.cell42_66Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C58N16.raw42_66Checked (eZ,⟨1389835275170384164862455,1421613219413010428842311⟩) (by decide +kernel)]
    decide +kernel

def entry42_67 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C58N16.cell42_67
  boxes := ABG4.FoldedParent.Q42C58N16.fourth42_67
  checked := ABG4.FoldedParent.Q42C58N16.cell42_67Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C58N16.raw42_67Checked (eZ,⟨1369185310304219306277397,1401622855106808222114430⟩) (by decide +kernel)]
    decide +kernel

def entry42_68 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C58N16.cell42_68
  boxes := ABG4.FoldedParent.Q42C58N16.fourth42_68
  checked := ABG4.FoldedParent.Q42C58N16.cell42_68Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C58N16.raw42_68Checked (eZ,⟨1348329583665824590310797,1381299268362631087980451⟩) (by decide +kernel)]
    decide +kernel

def entry42_69 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C58N16.cell42_69
  boxes := ABG4.FoldedParent.Q42C58N16.fourth42_69
  checked := ABG4.FoldedParent.Q42C58N16.cell42_69Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C58N16.raw42_69Checked (eZ,⟨1327319353100632955723931,1360687973446668909266859⟩) (by decide +kernel)]
    decide +kernel

def entry42_70 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C58N16.cell42_70
  boxes := ABG4.FoldedParent.Q42C58N16.fourth42_70
  checked := ABG4.FoldedParent.Q42C58N16.cell42_70Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C58N16.raw42_70Checked (eZ,⟨1306200955946406099486229,1339832834172267797627488⟩) (by decide +kernel)]
    decide +kernel

def entry42_71 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C58N16.cell42_71
  boxes := ABG4.FoldedParent.Q42C58N16.fourth42_71
  checked := ABG4.FoldedParent.Q42C58N16.cell42_71Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C58N16.raw42_71Checked (eZ,⟨1285016272560304580838291,1318774226578015232940244⟩) (by decide +kernel)]
    decide +kernel

def entry42_72 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C58N16.cell42_72
  boxes := ABG4.FoldedParent.Q42C58N16.fourth42_72
  checked := ABG4.FoldedParent.Q42C58N16.cell42_72Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C58N16.raw42_72Checked (eZ,⟨1263338926227925313922514,1298011563289661685605024⟩) (by decide +kernel)]
    decide +kernel

def entry42_73 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C58N16.cell42_73
  boxes := ABG4.FoldedParent.Q42C58N16.fourth42_73
  checked := ABG4.FoldedParent.Q42C58N16.cell42_73Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C58N16.raw42_73Checked (eZ,⟨1241484678283860098303435,1277291783316679026495704⟩) (by decide +kernel)]
    decide +kernel

def entry42_74 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C74N12.cell42_74
  boxes := ABG4.FoldedParent.Q42C74N12.fourth42_74
  checked := ABG4.FoldedParent.Q42C74N12.cell42_74Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C74N12.raw42_74Checked (eZ,⟨1219614526287290595523999,1256505366295773536644776⟩) (by decide +kernel)]
    decide +kernel

def entry42_75 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C74N12.cell42_75
  boxes := ABG4.FoldedParent.Q42C74N12.fourth42_75
  checked := ABG4.FoldedParent.Q42C74N12.cell42_75Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C74N12.raw42_75Checked (eZ,⟨1197749365585465654697969,1235671078930059744959799⟩) (by decide +kernel)]
    decide +kernel

def entry42_76 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C74N12.cell42_76
  boxes := ABG4.FoldedParent.Q42C74N12.fourth42_76
  checked := ABG4.FoldedParent.Q42C74N12.cell42_76Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C74N12.raw42_76Checked (eZ,⟨1175903643304754992128276,1214802090255720004418804⟩) (by decide +kernel)]
    decide +kernel

def entry42_77 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C74N12.cell42_77
  boxes := ABG4.FoldedParent.Q42C74N12.fourth42_77
  checked := ABG4.FoldedParent.Q42C74N12.cell42_77Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C74N12.raw42_77Checked (eZ,⟨1154085440943446582867375,1193906078857024506174545⟩) (by decide +kernel)]
    decide +kernel

def entry42_78 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C74N12.cell42_78
  boxes := ABG4.FoldedParent.Q42C74N12.fourth42_78
  checked := ABG4.FoldedParent.Q42C74N12.cell42_78Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C74N12.raw42_78Checked (eZ,⟨1132296809757676088071183,1172985556797233669374784⟩) (by decide +kernel)]
    decide +kernel

def entry42_79 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C74N12.cell42_79
  boxes := ABG4.FoldedParent.Q42C74N12.fourth42_79
  checked := ABG4.FoldedParent.Q42C74N12.cell42_79Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C74N12.raw42_79Checked (eZ,⟨1110489156713790888297484,1152083647543941657255058⟩) (by decide +kernel)]
    decide +kernel

def entry42_80 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C74N12.cell42_80
  boxes := ABG4.FoldedParent.Q42C74N12.fourth42_80
  checked := ABG4.FoldedParent.Q42C74N12.cell42_80Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C74N12.raw42_80Checked (eZ,⟨1088700608042888218060264,1131148409186740139216834⟩) (by decide +kernel)]
    decide +kernel

def entry42_81 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C74N12.cell42_81
  boxes := ABG4.FoldedParent.Q42C74N12.fourth42_81
  checked := ABG4.FoldedParent.Q42C74N12.cell42_81Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C74N12.raw42_81Checked (eZ,⟨1066921041368109438426606,1110170011838746270758365⟩) (by decide +kernel)]
    decide +kernel

def entry42_82 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C74N12.cell42_82
  boxes := ABG4.FoldedParent.Q42C74N12.fourth42_82
  checked := ABG4.FoldedParent.Q42C74N12.cell42_82Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C74N12.raw42_82Checked (eZ,⟨1045137985521717266568868,1089137550965756050040929⟩) (by decide +kernel)]
    decide +kernel

def entry42_83 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C74N12.cell42_83
  boxes := ABG4.FoldedParent.Q42C74N12.fourth42_83
  checked := ABG4.FoldedParent.Q42C74N12.cell42_83Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C74N12.raw42_83Checked (eZ,⟨1023338702726347799668691,1068040144510152012446657⟩) (by decide +kernel)]
    decide +kernel

def entry42_84 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C74N12.cell42_84
  boxes := ABG4.FoldedParent.Q42C74N12.fourth42_84
  checked := ABG4.FoldedParent.Q42C74N12.cell42_84Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C74N12.raw42_84Checked (eZ,⟨1001512085136557153834829,1046868627723663335105407⟩) (by decide +kernel)]
    decide +kernel

def entry42_85 : MergeEntry where
  candidate := ABG4.FoldedParent.Q42C74N12.cell42_85
  boxes := ABG4.FoldedParent.Q42C74N12.fourth42_85
  checked := ABG4.FoldedParent.Q42C74N12.cell42_85Checked
  vertical := by
    rw [ABG4.FoldedParent.Q42C74N12.raw42_85Checked (eZ,⟨979650733316789479028440,1025617409714277233913521⟩) (by decide +kernel)]
    decide +kernel

def entries : Array MergeEntry := #[entry42_42,entry42_43,entry42_44,entry42_45,entry42_46,entry42_47,entry42_48,entry42_49,entry42_50,entry42_51,entry42_52,entry42_53,entry42_54,entry42_55,entry42_56,entry42_57,entry42_58,entry42_59,entry42_60,entry42_61,entry42_62,entry42_63,entry42_64,entry42_65,entry42_66,entry42_67,entry42_68,entry42_69,entry42_70,entry42_71,entry42_72,entry42_73,entry42_74,entry42_75,entry42_76,entry42_77,entry42_78,entry42_79,entry42_80,entry42_81,entry42_82,entry42_83,entry42_84,entry42_85]

#print axioms entries

end ABG4.QuarterParentLedger.Row42
