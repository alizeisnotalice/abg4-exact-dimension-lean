module

public import ABG4.FixedR42ParentPilotData
public import ABG4.FixedExprCheckpoint
public import ABG4.FixedR42ParentReplay

@[expose] public section
namespace ABG4.FixedR42ParentPilot
open ABG4.DyadicInterval ABG4.FixedR42Inputs ABG4.FixedExprCertificate ABG4.FixedR42Parent

private def fourthTrace : Trie (Fixed precision) :=
  (.node (some ⟨0,0⟩)
    (.node none
      (.node none
        (.node none
          (.node none
            (.node none
              (.node none
                (.node none
                  .empty
                  (.node (some ⟨1208925819614629174706176,1208925819614629174706176⟩)
                    .empty
                    .empty))
                .empty)
              (.node (some ⟨-255066917328707377706434,67561331993116963472336⟩)
                (.node none
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-3879962914940071701592290,333340805929747469033803⟩)
                          .empty
                          .empty))
                      .empty)
                    .empty)
                  (.node (some ⟨-22025630612067765837494,83909810678302696702850⟩)
                    .empty
                    (.node none
                      .empty
                      (.node (some ⟨224931749683108692863833,521460520762065435770299⟩)
                        .empty
                        .empty))))
                (.node none
                  (.node none
                    (.node none
                      .empty
                      (.node (some ⟨32786376863017709830424814,74434755399584612954500331⟩)
                        .empty
                        .empty))
                    (.node none
                      .empty
                      (.node (some ⟨269608932208257812039789,531383832529268998176893⟩)
                        .empty
                        .empty)))
                  (.node (some ⟨-241438986831683935880784,3225684499810283736110735⟩)
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-23444723271101293242603179,-14082179062135230965155250⟩)
                          .empty
                          .empty))
                      .empty)
                    .empty))))
            (.node (some ⟨278501583145555196560049,528765911185243912231902⟩)
              (.node none
                (.node none
                  .empty
                  (.node (some ⟨35258225330787465810530340,38250866559382832483538883⟩)
                    .empty
                    .empty))
                (.node none
                  .empty
                  (.node (some ⟨-3030336165950294712363853,172592472370947774228452⟩)
                    (.node none
                      .empty
                      (.node (some ⟨0,0⟩)
                        .empty
                        .empty))
                    (.node none
                      .empty
                      (.node (some ⟨166774258112153755352107,274926712931313176847592⟩)
                        .empty
                        .empty)))))
              (.node none
                (.node none
                  .empty
                  (.node none
                    .empty
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-28506572089313774172863,5235913517866697822289⟩)
                          .empty
                          .empty))
                      .empty)))
                (.node none
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-3374098070238377989048847,253827726964464563162770⟩)
                          .empty
                          .empty))
                      .empty)
                    .empty)
                  .empty))))
          (.node (some ⟨2809408241325441228600502,2867213675705610954039237⟩)
            (.node none
              (.node none
                (.node none
                  (.node none
                    .empty
                    (.node (some ⟨-6302027461653103585784298,416237856873975654862400⟩)
                      .empty
                      .empty))
                  (.node (some ⟨-33499038665459878053691,117410698142015230743986⟩)
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-42089973894012754130187169,-34286700910213122926850052⟩)
                          .empty
                          .empty))
                      .empty)
                    .empty))
                (.node (some ⟨87544876191038828586305,289277352267579076655782⟩)
                  .empty
                  (.node (some ⟨330768152569431639474062,2050897457137436955108120⟩)
                    .empty
                    .empty)))
              (.node (some ⟨-10102521234084027276092,2974096942931740251153⟩)
                (.node none
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-1701213188276104074965186,224253901778580792277273⟩)
                          .empty
                          .empty))
                      (.node (some ⟨-17908402317324252807148657,835252420528032523642751⟩)
                        .empty
                        .empty))
                    .empty)
                  (.node (some ⟨276306388739765473228499,572905457106687603464174⟩)
                    .empty
                    .empty))
                (.node none
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨0,0⟩)
                          .empty
                          .empty))
                      .empty)
                    .empty)
                  (.node (some ⟨0,0⟩)
                    .empty
                    (.node (some ⟨-545942396767407437346463,101474748096693173229975⟩)
                      .empty
                      (.node (some ⟨-269754373579673475874878,340321503357116363317486⟩)
                        .empty
                        .empty))))))
            (.node (some ⟨-115429923520374978497644,-73495426535207983584143⟩)
              (.node none
                (.node none
                  (.node none
                    .empty
                    (.node (some ⟨2133044107677744632679435,3135344052600145450910978⟩)
                      .empty
                      .empty))
                  (.node (some ⟨1788994684674436588737962,4714518738122984975897167⟩)
                    (.node none
                      .empty
                      (.node (some ⟨111307413265844411676893,262993223342041599003868⟩)
                        .empty
                        .empty))
                    (.node (some ⟨-49687654603153001243955599,-34998243335368242159082277⟩)
                      (.node none
                        .empty
                        (.node (some ⟨-11320283557266728635590,40970513402737797158228⟩)
                          .empty
                          .empty))
                      (.node (some ⟨-231349432617529928562704,-145327810883080496357120⟩)
                        .empty
                        .empty))))
                (.node (some ⟨0,0⟩)
                  (.node none
                    .empty
                    (.node none
                      .empty
                      (.node (some ⟨-7053676320989170937003,23960185622229166433636⟩)
                        .empty
                        .empty)))
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-16566944751958851198714962,-10304922974937520265092922⟩)
                          .empty
                          .empty))
                      (.node (some ⟨-66998077330919756107382,234821396284030461487972⟩)
                        .empty
                        .empty))
                    (.node none
                      .empty
                      (.node (some ⟨116501232643491341541446,248926501441862890099035⟩)
                        .empty
                        .empty)))))
              (.node none
                (.node none
                  (.node none
                    .empty
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-18271444637106821564867824,1497629072350372128125429⟩)
                          .empty
                          .empty))
                      (.node (some ⟨-13877525935240440053509,3734505216292970112378⟩)
                        .empty
                        .empty)))
                  (.node none
                    .empty
                    (.node none
                      .empty
                      (.node (some ⟨1334995153096517420093147,3499457086734290963774364⟩)
                        .empty
                        .empty))))
                (.node none
                  (.node none
                    (.node none
                      .empty
                      (.node (some ⟨64069041867305677518338689,75641985678767457384811293⟩)
                        .empty
                        .empty))
                    .empty)
                  (.node none
                    .empty
                    (.node none
                      .empty
                      (.node (some ⟨-5691945021060384360192,21489020824430553604336⟩)
                        .empty
                        .empty))))))))
        (.node (some ⟨-11012815306033882918747,41954905339151348351425⟩)
          (.node none
            (.node none
              (.node none
                (.node none
                  (.node none
                    .empty
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-23655321930743445430752203,-13837717320776058015142129⟩)
                          .empty
                          .empty))
                      .empty))
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-164790046423262951528088,620281502823543155386725⟩)
                          .empty
                          .empty))
                      .empty)
                    (.node none
                      .empty
                      (.node (some ⟨-40025489282308234020935,444398766191084305412562⟩)
                        .empty
                        .empty))))
                (.node none
                  .empty
                  (.node (some ⟨-1952960692803347390118,3972489874360445846216⟩)
                    .empty
                    (.node none
                      .empty
                      (.node (some ⟨-897368283569987567302840,88621729752435424542954⟩)
                        .empty
                        .empty)))))
              (.node none
                (.node none
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-51641818176598774700250,58047208154562821401118⟩)
                          .empty
                          .empty))
                      .empty)
                    (.node none
                      .empty
                      (.node (some ⟨0,0⟩)
                        .empty
                        .empty)))
                  .empty)
                (.node none
                  (.node none
                    (.node none
                      .empty
                      (.node (some ⟨0,0⟩)
                        .empty
                        .empty))
                    (.node none
                      .empty
                      (.node (some ⟨-115429923520374978527869,-73495426535207983554644⟩)
                        .empty
                        .empty)))
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-151775754255762385494479,191556281825662402223934⟩)
                          .empty
                          .empty))
                      .empty)
                    .empty))))
            (.node (some ⟨-778489453561915634393893,-452948577047792379367972⟩)
              (.node none
                (.node none
                  (.node none
                    (.node none
                      .empty
                      (.node (some ⟨-13159424127771066383427817,772257065585911959494442⟩)
                        .empty
                        .empty))
                    (.node (some ⟨4532109895023656124094787,6535797881419202087712699⟩)
                      .empty
                      (.node (some ⟨-193474806901316222247444,-181146637730174259848513⟩)
                        .empty
                        .empty)))
                  (.node none
                    (.node none
                      .empty
                      (.node (some ⟨-46614646356802133578971,-21610315557825803580151⟩)
                        .empty
                        .empty))
                    (.node (some ⟨-1667467984066227392364,139117067071103126428377⟩)
                      .empty
                      (.node (some ⟨224333921738938188450653,503105552818629548270963⟩)
                        .empty
                        .empty))))
                (.node none
                  .empty
                  (.node (some ⟨0,0⟩)
                    .empty
                    (.node (some ⟨-2241664495509121212803873,160984054303276834557610⟩)
                      .empty
                      .empty))))
              (.node none
                (.node none
                  (.node none
                    .empty
                    (.node none
                      .empty
                      (.node (some ⟨15172084401685178643455784,16128013268802367375195221⟩)
                        .empty
                        .empty)))
                  (.node none
                    .empty
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨83701234922143816140178,449855682295089214286035⟩)
                          .empty
                          .empty))
                      .empty)))
                (.node none
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-6302525523200789034548139,-4634793982152312740765987⟩)
                          .empty
                          .empty))
                      (.node (some ⟨859683975984247362881200,896122753663116614740656⟩)
                        .empty
                        .empty))
                    (.node (some ⟨-17908402317324252806211728,835252420528032522288239⟩)
                      .empty
                      (.node (some ⟨-57837358154382482140676,-36331952720770124089280⟩)
                        .empty
                        .empty)))
                  .empty))))
          (.node (some ⟨-24021901744620363408938,90690817448620491516594⟩)
            (.node none
              (.node none
                (.node none
                  (.node none
                    .empty
                    (.node none
                      .empty
                      (.node (some ⟨0,0⟩)
                        .empty
                        .empty)))
                  (.node none
                    .empty
                    (.node none
                      .empty
                      (.node (some ⟨0,0⟩)
                        .empty
                        .empty))))
                (.node (some ⟨-32135351677428323363785,315919337376551992162668⟩)
                  .empty
                  (.node (some ⟨-104015664034823488955826,371207870655861076601554⟩)
                    .empty
                    (.node (some ⟨4532893857457992787617458,6536525372668082288103797⟩)
                      .empty
                      .empty))))
              (.node (some ⟨-11589569705549897395848,8025357559973753878339⟩)
                (.node none
                  .empty
                  (.node (some ⟨-101267839270214428530016,-41587474537005492489619⟩)
                    .empty
                    .empty))
                (.node (some ⟨6523667126436259131830596,6800180895113872001259292⟩)
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨126298827920024341228872,543178786857970450892913⟩)
                          .empty
                          .empty))
                      .empty)
                    (.node none
                      .empty
                      (.node (some ⟨166731285390350500794531,274973631036265667270254⟩)
                        .empty
                        .empty)))
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-2241664495509121212983256,160984054303276834729285⟩)
                          .empty
                          .empty))
                      .empty)
                    .empty))))
            (.node (some ⟨168862780066547455019880,274346137002502578714461⟩)
              (.node none
                (.node none
                  (.node none
                    (.node none
                      .empty
                      (.node none
                        .empty
                        (.node (some ⟨-41282537595050516342723,31129842968417221458705⟩)
                          .empty
                          .empty)))
                    (.node (some ⟨-2076616204895265649210814,132360578470054396083747⟩)
                      .empty
                      (.node (some ⟨-649734000745318070405624,172099521926632908582368⟩)
                        .empty
                        .empty)))
                  (.node none
                    (.node none
                      .empty
                      (.node (some ⟨-19844976073200710135245,5662070248378699829262⟩)
                        .empty
                        .empty))
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-648161208740290693615151,179089009738172604770172⟩)
                          .empty
                          .empty))
                      .empty)))
                (.node (some ⟨0,0⟩)
                  .empty
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-53570308081954129887985230,-35696749315890099731198518⟩)
                          .empty
                          .empty))
                      .empty)
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-1259300094543182858345035,3496809506143833379879184⟩)
                          .empty
                          .empty))
                      .empty))))
              (.node none
                (.node none
                  (.node none
                    (.node none
                      .empty
                      (.node (some ⟨-18271444637106821562324018,1497629072350372125785330⟩)
                        .empty
                        .empty))
                    (.node none
                      .empty
                      (.node (some ⟨-25189768578310442364822,6672187579527690827882⟩)
                        .empty
                        .empty)))
                  (.node (some ⟨-32295896595704857530732,315883229175656348662760⟩)
                    .empty
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-1686810616090744860309816,207397819935707447380004⟩)
                          .empty
                          .empty))
                      (.node (some ⟨-1234780444280287916811994,327064804829708197646947⟩)
                        .empty
                        .empty))))
                (.node (some ⟨-66998077330919756107381,234821396284030461487971⟩)
                  .empty
                  (.node (some ⟨-1686677523481582187435698,207915306628673661880746⟩)
                    .empty
                    (.node none
                      .empty
                      (.node (some ⟨-3151013730826551793256771,208118928436987827900105⟩)
                        .empty
                        .empty)))))))))
      (.node (some ⟨0,0⟩)
        (.node none
          (.node none
            (.node none
              (.node none
                (.node none
                  (.node none
                    .empty
                    (.node (some ⟨-41134932174538010720447,17324494310605211805146⟩)
                      .empty
                      .empty))
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-3880269975463885923236473,332129799006635474124280⟩)
                          .empty
                          .empty))
                      (.node (some ⟨-7576890925563020457069,2230572707198805188365⟩)
                        .empty
                        .empty))
                    .empty))
                (.node (some ⟨-26270057589430283428541,294961852242439493954558⟩)
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨4591165179335227183389934,6125502253856892050690142⟩)
                          .empty
                          .empty))
                      .empty)
                    (.node (some ⟨-848690727038836504932912,2381392062080657573758697⟩)
                      .empty
                      .empty))
                  (.node none
                    .empty
                    (.node none
                      .empty
                      (.node (some ⟨1806393888672266894686245,4682590552419245364664950⟩)
                        .empty
                        .empty)))))
              (.node (some ⟨166731285390350500867369,274973631036265667193580⟩)
                (.node none
                  .empty
                  (.node none
                    (.node none
                      .empty
                      (.node (some ⟨81985776443307942983540,457698458592835270912806⟩)
                        .empty
                        .empty))
                    (.node none
                      .empty
                      (.node (some ⟨-10336944566524176958285,39025467784585225141378⟩)
                        .empty
                        .empty))))
                (.node none
                  (.node none
                    (.node none
                      .empty
                      (.node (some ⟨3261833563218129565915298,3400090447556936000629646⟩)
                        .empty
                        .empty))
                    (.node none
                      .empty
                      (.node (some ⟨-464113336454884458006636,48853089498800364991942⟩)
                        .empty
                        .empty)))
                  (.node (some ⟨-14107352641978341822494,47920371244458332839660⟩)
                    .empty
                    (.node (some ⟨2848750046861387874482733,5514934506185169492557239⟩)
                      .empty
                      .empty)))))
            (.node none
              (.node none
                (.node none
                  (.node none
                    .empty
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-13159424127771066384377652,772257065585911960681167⟩)
                          .empty
                          .empty))
                      .empty))
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-43688008793770906377827018,-34210559011456829215588458⟩)
                          .empty
                          .empty))
                      .empty)
                    .empty))
                (.node none
                  .empty
                  (.node none
                    .empty
                    (.node none
                      .empty
                      (.node (some ⟨276306388739765473109550,572905457106687603595581⟩)
                        .empty
                        .empty)))))
              (.node (some ⟨-31076430904534755719314,-14406877038550535720101⟩)
                (.node none
                  (.node none
                    .empty
                    (.node (some ⟨2848155821574877448659890,5514602231996345028757812⟩)
                      .empty
                      .empty))
                  .empty)
                (.node none
                  .empty
                  (.node none
                    (.node none
                      .empty
                      (.node (some ⟨429841987992123681440600,447712531891691184241644⟩)
                        .empty
                        .empty))
                    .empty)))))
          (.node none
            (.node none
              (.node none
                (.node none
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-3208757656867980395876,10899625326800413827973⟩)
                          .empty
                          .empty))
                      .empty)
                    .empty)
                  (.node none
                    (.node none
                      .empty
                      (.node (some ⟨-23821632629827317163392,83492381554055538396964⟩)
                        .empty
                        .empty))
                    (.node none
                      .empty
                      (.node (some ⟨-48716003444643495077320,474953062168832880144647⟩)
                        .empty
                        .empty))))
                (.node none
                  (.node none
                    (.node none
                      .empty
                      (.node (some ⟨0,0⟩)
                        .empty
                        .empty))
                    .empty)
                  (.node none
                    .empty
                    (.node none
                      .empty
                      (.node (some ⟨-22025630612067765904366,83909810678302696742614⟩)
                        .empty
                        .empty)))))
              (.node none
                .empty
                (.node none
                  (.node none
                    (.node none
                      .empty
                      (.node (some ⟨-660432570330762895568097,188431348757326653908900⟩)
                        .empty
                        .empty))
                    (.node (some ⟨-42194099278187440258038525,-33933003998237222073716118⟩)
                      .empty
                      (.node (some ⟨-255066917328707377829261,67561331993116963680910⟩)
                        .empty
                        .empty)))
                  (.node (some ⟨539217864416515624289876,1062767665058537996132550⟩)
                    .empty
                    .empty))))
            (.node (some ⟨-115674716308764964250117,-72663905441540248208933⟩)
              (.node none
                (.node none
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-496589083783862692337151,54957711329807547290968⟩)
                          .empty
                          .empty))
                      .empty)
                    (.node (some ⟨-3160616005269489938800396,-2109488843060487947099794⟩)
                      .empty
                      .empty))
                  (.node (some ⟨-897368283569987567162992,88621729752435424326128⟩)
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-1306334851443134315423545,20205325364295858291728303⟩)
                          .empty
                          .empty))
                      (.node (some ⟨222614826531688823353786,525986446684083198007736⟩)
                        .empty
                        .empty))
                    (.node (some ⟨-52526576276471443016366,461538758884874392157920⟩)
                      (.node none
                        .empty
                        (.node (some ⟨-9556687673951238137314,0⟩)
                          .empty
                          .empty))
                      .empty)))
                (.node (some ⟨-305806416409795897060,1038774416093406964841⟩)
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨0,0⟩)
                          .empty
                          .empty))
                      .empty)
                    (.node none
                      .empty
                      (.node (some ⟨-12010950872310181741549,45345408724310245780133⟩)
                        .empty
                        .empty)))
                  .empty))
              (.node (some ⟨-23179139411099794791696,16050715119947507756678⟩)
                (.node none
                  .empty
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-1485809410629073078400854,-177842347329339458488850⟩)
                          .empty
                          .empty))
                      .empty)
                    .empty))
                (.node none
                  (.node none
                    .empty
                    (.node (some ⟨-1306334851443134312282722,20205325364295858289402217⟩)
                      .empty
                      (.node (some ⟨-1239804510971849332502,1393583592917734782273⟩)
                        .empty
                        .empty)))
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨4532893857457992787101949,6536525372668082288790467⟩)
                          .empty
                          .empty))
                      .empty)
                    (.node none
                      .empty
                      (.node (some ⟨-6088860342207715911518183,-4696633762169736837871059⟩)
                        .empty
                        .empty))))))))
        (.node (some ⟨-10102521234084027270271,2974096942931740240293⟩)
          (.node none
            (.node none
              (.node none
                (.node none
                  (.node none
                    (.node none
                      .empty
                      (.node none
                        .empty
                        (.node (some ⟨-15834509834631883705615204,-6302051782310847826600504⟩)
                          .empty
                          .empty)))
                    (.node (some ⟨0,0⟩)
                      (.node none
                        .empty
                        (.node (some ⟨-29421696529302764759439,26453030029957872677665⟩)
                          .empty
                          .empty))
                      .empty))
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-145532919686675135090651,38548307267178727865468⟩)
                          .empty
                          .empty))
                      (.node (some ⟨0,1441564417035559096051⟩)
                        .empty
                        .empty))
                    (.node none
                      .empty
                      (.node (some ⟨-43110660867329516062508,454878589830506783666676⟩)
                        .empty
                        .empty))))
                (.node (some ⟨-448684141784993783651420,44310864876217712271477⟩)
                  (.node none
                    .empty
                    (.node (some ⟨0,0⟩)
                      .empty
                      .empty))
                  .empty))
              (.node none
                (.node none
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-269611882761844763457924,340277339098873739734116⟩)
                          .empty
                          .empty))
                      .empty)
                    .empty)
                  (.node (some ⟨166774258112153755424898,274926712931313176771117⟩)
                    .empty
                    .empty))
                (.node none
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-788394285468187795038034,2327806533910044456567242⟩)
                          .empty
                          .empty))
                      .empty)
                    (.node (some ⟨-82382569601465670951704,310091884563710042061148⟩)
                      .empty
                      (.node (some ⟨-115674716308764964281352,-72663905441540248178560⟩)
                        .empty
                        .empty)))
                  .empty)))
            (.node (some ⟨-464113336454884457927822,48853089498800364866944⟩)
              (.node none
                (.node none
                  (.node none
                    (.node none
                      .empty
                      (.node (some ⟨0,0⟩)
                        .empty
                        .empty))
                    (.node (some ⟨-2013974688816979200775086,113919445098268639534459⟩)
                      (.node none
                        .empty
                        (.node (some ⟨-638251302884097073307688,12295121109077526900248876⟩)
                          .empty
                          .empty))
                      .empty))
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨34176386261596631049486422,42092315772169885112324189⟩)
                          .empty
                          .empty))
                      .empty)
                    .empty))
                (.node (some ⟨225544720184106773946462,520027578627034629426476⟩)
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-1225507641863886926464178,1101853199385729289328813⟩)
                          .empty
                          .empty))
                      .empty)
                    (.node (some ⟨-230476184924979370958218,47884895427834876714205⟩)
                      .empty
                      (.node (some ⟨-23833724604642473294754442,55545250167340197739685818⟩)
                        .empty
                        .empty)))
                  (.node none
                    .empty
                    (.node none
                      .empty
                      (.node (some ⟨-25820909088299387350125,29023604077281410700559⟩)
                        .empty
                        .empty)))))
              (.node (some ⟨-101267839270214428530016,-41587474537005492489619⟩)
                (.node none
                  (.node none
                    .empty
                    (.node (some ⟨0,0⟩)
                      .empty
                      .empty))
                  (.node (some ⟨192875054256672426005604,573318861847107981642002⟩)
                    .empty
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨0,0⟩)
                          .empty
                          .empty))
                      (.node (some ⟨-31838171839995904358307,115229114137506088218732⟩)
                        .empty
                        .empty))))
                (.node (some ⟨35203345057276930959665817,38250866559382832483538883⟩)
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-105563904142635381714155,11111774758112909031805⟩)
                          .empty
                          .empty))
                      .empty)
                    (.node (some ⟨34176386261596631050969884,42092315772169885110651017⟩)
                      .empty
                      .empty))
                  (.node (some ⟨-1202219541094902955899489,136821610776436623779259⟩)
                    (.node none
                      .empty
                      (.node (some ⟨1028303336157433553849054327,1210271770860279318157544441⟩)
                        .empty
                        .empty))
                    (.node none
                      .empty
                      (.node (some ⟨0,0⟩)
                        .empty
                        .empty)))))))
          (.node (some ⟨-901033740260642175892,3401707630051629119819⟩)
            (.node none
              (.node none
                (.node none
                  (.node none
                    .empty
                    (.node none
                      .empty
                      (.node (some ⟨-353832951473219064059498,95823693572289604631232⟩)
                        .empty
                        .empty)))
                  (.node (some ⟨-39025467784585225122585,10336944566524176926373⟩)
                    .empty
                    .empty))
                (.node (some ⟨0,0⟩)
                  .empty
                  (.node (some ⟨-11385810786552300579027,42985293109817753700978⟩)
                    .empty
                    .empty)))
              (.node (some ⟨-61908069020679525686038,-29645275170768806815806⟩)
                (.node none
                  .empty
                  (.node (some ⟨117931856433888506632464,256712591807460118746981⟩)
                    .empty
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-9765828247143050614579,35344609087249412650638⟩)
                          .empty
                          .empty))
                      (.node (some ⟨-63676343679991808716614,230458228275012176437464⟩)
                        .empty
                        .empty))))
                (.node (some ⟨-10336944566524176926373,39025467784585225122585⟩)
                  .empty
                  .empty)))
            (.node (some ⟨214920993996061840720300,223856265945845592120822⟩)
              (.node none
                (.node none
                  (.node none
                    (.node none
                      .empty
                      (.node none
                        .empty
                        (.node (some ⟨-265065768157874756648919,175680713225993504703899⟩)
                          .empty
                          .empty)))
                    (.node (some ⟨-4153232409790531298421628,264721156940108792167494⟩)
                      (.node none
                        .empty
                        (.node (some ⟨-883179120173360015582234,260000475179093984940170⟩)
                          .empty
                          .empty))
                      .empty))
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-235782581143725516048824,800914892264255775198522⟩)
                          .empty
                          .empty))
                      (.node (some ⟨3261833563218129565915298,3400090447556936000629646⟩)
                        .empty
                        .empty))
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨0,0⟩)
                          .empty
                          .empty))
                      .empty)))
                (.node (some ⟨0,0⟩)
                  (.node none
                    .empty
                    (.node none
                      .empty
                      (.node (some ⟨278501583145555196461410,528765911185243912332553⟩)
                        .empty
                        .empty)))
                  (.node (some ⟨7255177178559997749885590,9045706181864929862985215⟩)
                    .empty
                    (.node (some ⟨1021590866482912795546558,1684143810596604913134725⟩)
                      .empty
                      (.node (some ⟨-32295896595704857552612,315883229175656348695307⟩)
                        .empty
                        .empty)))))
              (.node (some ⟨-3100446277227333443048,10531709272378214046372⟩)
                (.node none
                  (.node none
                    (.node none
                      .empty
                      (.node (some ⟨0,0⟩)
                        .empty
                        (.node (some ⟨-13874774960558661277689,3731932627985736417342⟩)
                          .empty
                          .empty)))
                    (.node (some ⟨-1920592753344499055985774,306410731788218283673318⟩)
                      .empty
                      (.node (some ⟨190410479581979106773575560,215160275161946426109251093⟩)
                        .empty
                        .empty)))
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨4567124045895827411062442,6264156678129576080486287⟩)
                          .empty
                          .empty))
                      .empty)
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-7267832397260943584409,8169297574953564985126⟩)
                          .empty
                          .empty))
                      (.node (some ⟨-3235392028356079870277758,-1445843072216400946713671⟩)
                        .empty
                        .empty))))
                (.node (some ⟨0,0⟩)
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-1202296364968544696191780,136428417683221236482475⟩)
                          .empty
                          .empty))
                      (.node (some ⟨-8397508714903543946485485,-2973779689095402302555611⟩)
                        .empty
                        .empty))
                    (.node (some ⟨-235782581143725515160736,800914892264255774644826⟩)
                      .empty
                      .empty))
                  (.node none
                    (.node none
                      .empty
                      (.node (some ⟨30487206309821607118947413,80434238727098269000398325⟩)
                        .empty
                        .empty))
                    (.node (some ⟨-55570309710958521069987,24145192668255367835998⟩)
                      (.node none
                        .empty
                        (.node (some ⟨-2358113791270055780235943,824976918206897955937275⟩)
                          .empty
                          .empty))
                      .empty)))))))))
    (.node (some ⟨509728887565811652159832,520216896865578352287965⟩)
      (.node none
        (.node none
          (.node none
            (.node none
              (.node none
                (.node none
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-12213270173990163578647976,-9272511718398746114636142⟩)
                          .empty
                          .empty))
                      .empty)
                    (.node (some ⟨-1768939988834073574880592,242540423252110129038903⟩)
                      (.node none
                        .empty
                        (.node (some ⟨-1225080953368215553476532,1101840692464213432967914⟩)
                          .empty
                          .empty))
                      .empty))
                  (.node (some ⟨-2088077228722043076143326,-2037891630934835500227333⟩)
                    .empty
                    .empty))
                (.node (some ⟨-48716003444643494948296,474953062168832880039659⟩)
                  (.node none
                    .empty
                    (.node (some ⟨-1179458879608268144406974,330494604943220618650577⟩)
                      .empty
                      .empty))
                  (.node none
                    .empty
                    (.node (some ⟨-23444723271101293239169274,-14082179062135230968162592⟩)
                      .empty
                      .empty))))
              (.node none
                .empty
                (.node none
                  (.node none
                    .empty
                    (.node (some ⟨-3880269975463885922528544,332129799006635473241064⟩)
                      .empty
                      .empty))
                  (.node none
                    .empty
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨32347442860110547770326508,76778012867988992425752229⟩)
                          .empty
                          .empty))
                      .empty)))))
            (.node (some ⟨-448684141784993783581496,44310864876217712163064⟩)
              (.node none
                (.node none
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨539217864416515624079578,1062767665058537996353786⟩)
                          .empty
                          .empty))
                      .empty)
                    (.node none
                      .empty
                      (.node (some ⟨-42260200781777129974079,32044109791461716364258⟩)
                        .empty
                        .empty)))
                  (.node (some ⟨-1234780444280287916217376,327064804829708196637239⟩)
                    .empty
                    (.node none
                      .empty
                      (.node (some ⟨-269611882761844763457924,340277339098873739734116⟩)
                        .empty
                        .empty))))
                (.node none
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨4532109895023656123577618,6535797881419202088396239⟩)
                          .empty
                          .empty))
                      .empty)
                    .empty)
                  (.node (some ⟨-6088860342207715911166620,-4696633762169736838216070⟩)
                    .empty
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-3724793062899144935157944,532397235555968989902848⟩)
                          .empty
                          .empty))
                      .empty))))
              (.node (some ⟨-62152861809069511438627,-28813754077101071440202⟩)
                (.node none
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-4153232409790531298680182,264721156940108792418370⟩)
                          .empty
                          .empty))
                      .empty)
                    .empty)
                  .empty)
                (.node none
                  (.node none
                    .empty
                    (.node (some ⟨-43688008793770906375585938,-34210559011456829217350067⟩)
                      .empty
                      (.node (some ⟨232097977575706958515980,496542610348574080222199⟩)
                        .empty
                        .empty)))
                  (.node none
                    .empty
                    (.node none
                      .empty
                      (.node (some ⟨339299612675190365846157,2019485966569463402794799⟩)
                        .empty
                        .empty)))))))
          (.node (some ⟨-7053676320989170911247,23960185622229166419830⟩)
            (.node none
              (.node none
                (.node none
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-14107352641978341874006,47920371244458332867272⟩)
                          .empty
                          .empty))
                      (.node (some ⟨-30320619750174067419624591,2563663072069385903560179⟩)
                        .empty
                        .empty))
                    .empty)
                  (.node none
                    (.node none
                      .empty
                      (.node (some ⟨-660432570330762895568097,188431348757326653908900⟩)
                        .empty
                        .empty))
                    .empty))
                .empty)
              (.node (some ⟨604462909807314587353088,604462909807314587353088⟩)
                (.node none
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-7268775682017156728106,8170357859980821100725⟩)
                          .empty
                          .empty))
                      .empty)
                    .empty)
                  .empty)
                (.node none
                  (.node none
                    (.node none
                      .empty
                      (.node (some ⟨8800836264319232739916454,9562716639845708120884533⟩)
                        .empty
                        .empty))
                    (.node none
                      .empty
                      (.node (some ⟨-45345408724310245780133,12010950872310181741549⟩)
                        .empty
                        .empty)))
                  .empty)))
            (.node none
              (.node none
                (.node none
                  (.node none
                    (.node none
                      .empty
                      (.node (some ⟨-638251302884097072636223,12295121109077526899672380⟩)
                        .empty
                        (.node (some ⟨-348508139135235607680269,91132375640958204467366⟩)
                          .empty
                          .empty)))
                    (.node (some ⟨0,0⟩)
                      .empty
                      .empty))
                  (.node (some ⟨0,1700853815025814559910⟩)
                    .empty
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨0,1388491288091606401399⟩)
                          .empty
                          .empty))
                      .empty)))
                (.node (some ⟨-20205042468168054552184,5948193885863480502306⟩)
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-1719045064069288341676424,244172793758374803741567⟩)
                          .empty
                          .empty))
                      .empty)
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-30320619750174067425675541,2563663072069385910194061⟩)
                          .empty
                          .empty))
                      .empty))
                  (.node (some ⟨-12213270173990163577812094,-9272511718398746115405762⟩)
                    .empty
                    .empty)))
              (.node (some ⟨2861247580794330081731,16965764324112192194534⟩)
                (.node none
                  .empty
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-52526576276471443171434,461538758884874392354348⟩)
                          .empty
                          .empty))
                      .empty)
                    (.node (some ⟨-16566944751958851196132107,-10304922974937520266900422⟩)
                      .empty
                      .empty)))
                (.node (some ⟨1155673834474533788570304,2971675771671683679940652⟩)
                  .empty
                  (.node (some ⟨-3879962914940071700885775,333340805929747468149774⟩)
                    (.node none
                      .empty
                      (.node (some ⟨-15834509834631883701480636,-6302051782310847830069648⟩)
                        .empty
                        .empty))
                    (.node none
                      .empty
                      (.node (some ⟨-3030336165950294712651972,172592472370947774565583⟩)
                        .empty
                        .empty))))))))
        (.node (some ⟨115227433990287586487416,171069921929430005174977⟩)
          (.node none
            (.node none
              (.node none
                (.node none
                  (.node none
                    .empty
                    (.node (some ⟨4591165179335227183691715,6125502253856892050357668⟩)
                      .empty
                      .empty))
                  (.node (some ⟨577836917237266894285152,1485837885835841839970326⟩)
                    (.node none
                      .empty
                      (.node (some ⟨-11910816314913658581696,41746190777027769198482⟩)
                        .empty
                        .empty))
                    (.node (some ⟨-62493876537703017683658058,-52967756250559977119933117⟩)
                      .empty
                      .empty)))
                (.node none
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-6302027461653103586513542,416237856873975655800210⟩)
                          .empty
                          .empty))
                      .empty)
                    (.node (some ⟨-1647006175204759346946520,-1567674772898470128256253⟩)
                      .empty
                      .empty))
                  (.node none
                    .empty
                    (.node (some ⟨-167887953772484588262773,398868749830047209422137⟩)
                      .empty
                      .empty))))
              (.node (some ⟨276302292842081241497771,573002120458359164877794⟩)
                (.node none
                  (.node none
                    .empty
                    (.node (some ⟨-3178390750056855816541298,-2049110940090124166581596⟩)
                      .empty
                      .empty))
                  (.node (some ⟨71765186601622788775148,115919509097154950002589⟩)
                    .empty
                    .empty))
                (.node none
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-1127693898143378160884191,308320567340581053772443⟩)
                          .empty
                          .empty))
                      .empty)
                    (.node (some ⟨-145532919686675134994069,38548307267178727739443⟩)
                      .empty
                      .empty))
                  (.node none
                    .empty
                    (.node (some ⟨-24536547982773693075804996,-13879306324821330935210577⟩)
                      .empty
                      (.node (some ⟨-48876548362920029244358,474916953967937236644532⟩)
                        .empty
                        .empty))))))
            (.node none
              (.node none
                (.node none
                  .empty
                  (.node none
                    .empty
                    (.node none
                      .empty
                      (.node (some ⟨-569146286011263096802,1933296913334950686729⟩)
                        .empty
                        .empty))))
                (.node none
                  .empty
                  (.node (some ⟨-188660327904550280989999,3046404021483897219160191⟩)
                    .empty
                    .empty)))
              (.node none
                (.node none
                  (.node none
                    .empty
                    (.node none
                      .empty
                      (.node (some ⟨-2742118852026148344087630,768064578333508413210021⟩)
                        .empty
                        .empty)))
                  (.node none
                    .empty
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨0,0⟩)
                          .empty
                          .empty))
                      .empty)))
                (.node none
                  .empty
                  (.node none
                    .empty
                    (.node none
                      .empty
                      (.node (some ⟨-100076580264560333110369,366033800095912939775843⟩)
                        .empty
                        .empty)))))))
          (.node none
            (.node none
              (.node none
                (.node none
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-3604296077778383684012990,302869886218585278688098⟩)
                          .empty
                          .empty))
                      .empty)
                    .empty)
                  (.node none
                    .empty
                    (.node none
                      .empty
                      (.node (some ⟨-24358001722321747538660,237476531084416440072324⟩)
                        .empty
                        .empty))))
                (.node none
                  .empty
                  (.node (some ⟨0,0⟩)
                    .empty
                    .empty)))
              (.node (some ⟨0,0⟩)
                (.node none
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨2133044107677744632568755,3135344052600145451038027⟩)
                          .empty
                          .empty))
                      (.node none
                        .empty
                        (.node (some ⟨-20024281098124241833499725,53315661774503718121694304⟩)
                          .empty
                          .empty)))
                    (.node (some ⟨2042391298845714117909775,3367908146897557350869794⟩)
                      .empty
                      .empty))
                  (.node none
                    .empty
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨224931749683108692863830,521460520762065435770304⟩)
                          .empty
                          .empty))
                      .empty)))
                (.node none
                  .empty
                  (.node none
                    .empty
                    (.node none
                      .empty
                      (.node (some ⟨398853704922289280452,12236556465285325124935⟩)
                        .empty
                        .empty))))))
            (.node (some ⟨-45345408724310245758297,12010950872310181704469⟩)
              (.node none
                (.node none
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-1202219541094902956206991,136821610776436624159949⟩)
                          .empty
                          .empty))
                      (.node none
                        .empty
                        (.node (some ⟨-99909055051755625492342,132493418789313637849328⟩)
                          .empty
                          .empty)))
                    (.node none
                      .empty
                      (.node (some ⟨26220067239734838721360621,50178098249938954458020189⟩)
                        .empty
                        .empty)))
                  (.node (some ⟨0,474876527357717304822⟩)
                    (.node none
                      .empty
                      (.node (some ⟨-29858452134957630748795,5662070248378699829262⟩)
                        .empty
                        .empty))
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-22640567114533457271180,81941026805475594316456⟩)
                          .empty
                          .empty))
                      .empty)))
                (.node (some ⟨906694364710971881029632,906694364710971881029632⟩)
                  (.node none
                    .empty
                    (.node (some ⟨-1202296364968544695883954,136428417683221236102066⟩)
                      .empty
                      (.node (some ⟨-901033740260642179107,3401707630051629123096⟩)
                        .empty
                        .empty)))
                  (.node (some ⟨-3597182409650204184231534,299536525491941297636511⟩)
                    .empty
                    .empty)))
              (.node (some ⟨-43110660867329515953753,454878589830506783577132⟩)
                (.node none
                  (.node none
                    .empty
                    (.node none
                      .empty
                      (.node (some ⟨6792618368938516412614,7675531517695010585647⟩)
                        .empty
                        .empty)))
                  (.node none
                    .empty
                    (.node (some ⟨-53570308081954129881282348,-35696749315890099736246774⟩)
                      .empty
                      .empty)))
                (.node (some ⟨-66998077330919756107381,234821396284030461487971⟩)
                  (.node none
                    .empty
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨33638210816494710454457548,73275251283735661917946893⟩)
                          .empty
                          .empty))
                      (.node (some ⟨-27942619137282954932453,300643270460043933979289⟩)
                        .empty
                        .empty)))
                  (.node (some ⟨-202535678540428857060032,-83174949074010984979238⟩)
                    .empty
                    (.node (some ⟨-55057170072649344921883,16208365951965824959667⟩)
                      (.node none
                        .empty
                        (.node (some ⟨-7855424127018724047353,29034667899163276637904⟩)
                          .empty
                          .empty))
                      (.node (some ⟨0,0⟩)
                        .empty
                        .empty)))))))))
      (.node (some ⟨2417851639229258349412352,2417851639229258349412352⟩)
        (.node none
          (.node none
            (.node none
              (.node none
                (.node none
                  .empty
                  (.node (some ⟨0,0⟩)
                    .empty
                    (.node none
                      .empty
                      (.node (some ⟨-32135351677428323385600,315919337376551992195456⟩)
                        .empty
                        .empty))))
                (.node (some ⟨96437527128336213002802,286659430923553990821001⟩)
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨0,0⟩)
                          .empty
                          .empty))
                      .empty)
                    .empty)
                  (.node none
                    .empty
                    (.node none
                      .empty
                      (.node (some ⟨0,1700853815025814561548⟩)
                        .empty
                        .empty)))))
              (.node none
                (.node none
                  (.node none
                    .empty
                    (.node (some ⟨-188660327904550281362306,3046404021483897219412917⟩)
                      .empty
                      (.node (some ⟨-21063907649456846659009860,54648079436663448250255504⟩)
                        .empty
                        .empty)))
                  .empty)
                (.node none
                  (.node none
                    (.node none
                      .empty
                      (.node (some ⟨0,0⟩)
                        .empty
                        .empty))
                    (.node (some ⟨-164790046423262951226060,620281502823543154884719⟩)
                      .empty
                      .empty))
                  (.node (some ⟨-3208757656867980383265,10899625326800413818654⟩)
                    .empty
                    .empty))))
            (.node (some ⟨269608932208257812144938,531383832529268998066275⟩)
              (.node none
                (.node none
                  .empty
                  (.node (some ⟨-3235392028356079869492521,-1445843072216400947400677⟩)
                    .empty
                    .empty))
                (.node (some ⟨-206675672132919491029630,491020738007547041721552⟩)
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨0,0⟩)
                          .empty
                          .empty))
                      .empty)
                    (.node (some ⟨-6302525523200789034010023,-4634793982152312741221981⟩)
                      .empty
                      .empty))
                  (.node (some ⟨-3151013730826551792892149,208118928436987827431200⟩)
                    .empty
                    .empty)))
              (.node (some ⟨0,0⟩)
                (.node none
                  (.node none
                    .empty
                    (.node none
                      .empty
                      (.node (some ⟨90618826570411854660257,96328335556093562488020⟩)
                        .empty
                        .empty)))
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-1667467984066227472208,139117067071103126552958⟩)
                          .empty
                          .empty))
                      .empty)
                    (.node none
                      .empty
                      (.node (some ⟨584927893495837608659152,1472671255100209012503847⟩)
                        .empty
                        .empty))))
                (.node (some ⟨-11910816314913658581694,41746190777027769198479⟩)
                  (.node none
                    .empty
                    (.node none
                      .empty
                      (.node (some ⟨-62152861809069511439405,-28813754077101071440117⟩)
                        .empty
                        .empty)))
                  (.node (some ⟨-496589083783862692215331,54957711329807547139647⟩)
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨2043181732965825590918702,3368287621193209826518888⟩)
                          .empty
                          .empty))
                      .empty)
                    .empty)))))
          (.node (some ⟨-12010950872310181704469,45345408724310245758297⟩)
            (.node none
              (.node none
                (.node none
                  (.node none
                    (.node none
                      .empty
                      (.node none
                        .empty
                        (.node (some ⟨31478793532676473557968711,79148026538012304444718615⟩)
                          .empty
                          .empty)))
                    .empty)
                  (.node (some ⟨-439575704553706950718575,-414482905660103162760578⟩)
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-42194099278187440259406419,-33933003998237222072529320⟩)
                          .empty
                          .empty))
                      (.node (some ⟨0,0⟩)
                        .empty
                        .empty))
                    .empty))
                (.node none
                  (.node none
                    .empty
                    (.node (some ⟨126298827920024341337620,543178786857970450643004⟩)
                      .empty
                      (.node (some ⟨181237653140823709320514,192656671112187124976040⟩)
                        .empty
                        .empty)))
                  .empty))
              (.node none
                (.node none
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-2013974688816979200868269,113919445098268639592561⟩)
                          .empty
                          .empty))
                      .empty)
                    .empty)
                  (.node none
                    .empty
                    (.node none
                      .empty
                      (.node (some ⟨1169855786991675217318305,2945342510200418025007693⟩)
                        .empty
                        .empty))))
                (.node (some ⟨214920993996061840720300,224030688415779153685164⟩)
                  .empty
                  .empty)))
            (.node (some ⟨72663905441540248208933,115674716308764964250117⟩)
              (.node none
                (.node none
                  .empty
                  (.node none
                    (.node none
                      .empty
                      (.node (some ⟨-10364453879536331621193,36326348884506809491711⟩)
                        .empty
                        .empty))
                    (.node (some ⟨-1485809410629073077724721,-177842347329339459027251⟩)
                      .empty
                      .empty)))
                (.node (some ⟨0,0⟩)
                  (.node none
                    .empty
                    (.node none
                      .empty
                      (.node (some ⟨-24021901744620363483098,90690817448620491560266⟩)
                        .empty
                        .empty)))
                  (.node none
                    (.node none
                      .empty
                      (.node (some ⟨-879151409107413901437150,-828965811320206325521156⟩)
                        .empty
                        .empty))
                    (.node (some ⟨2043181732965825591093116,3368287621193209826269449⟩)
                      .empty
                      .empty))))
              (.node (some ⟨-40025489282308233924033,444398766191084305331052⟩)
                (.node none
                  (.node none
                    (.node none
                      .empty
                      (.node none
                        .empty
                        (.node (some ⟨-2740063936768660335518057,766153732563020978015377⟩)
                          .empty
                          .empty)))
                    (.node (some ⟨-76868233425945379950354,13250089960828261307194⟩)
                      .empty
                      (.node (some ⟨-6672187579527690827882,25189768578310442364822⟩)
                        .empty
                        .empty)))
                  (.node none
                    .empty
                    (.node none
                      .empty
                      (.node (some ⟨-39025467784585225141378,10336944566524176958285⟩)
                        .empty
                        .empty))))
                (.node none
                  (.node none
                    .empty
                    (.node none
                      .empty
                      (.node (some ⟨-26270057589430283444938,294961852242439493982449⟩)
                        .empty
                        .empty)))
                  (.node none
                    .empty
                    (.node (some ⟨-27759226542056538997003831,2189288434415660212668658⟩)
                      .empty
                      .empty)))))))
        (.node (some ⟨-2974096942931740240293,10102521234084027270271⟩)
          (.node none
            (.node none
              (.node none
                (.node none
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-241438986831683936445808,3225684499810283736466764⟩)
                          .empty
                          .empty))
                      .empty)
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-105349680664206301267581,122243601892673878119578⟩)
                          .empty
                          .empty))
                      .empty))
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-82382569601465671102659,310091884563710042311924⟩)
                          .empty
                          .empty))
                      .empty)
                    .empty))
                (.node none
                  (.node none
                    .empty
                    (.node (some ⟨0,0⟩)
                      .empty
                      .empty))
                  (.node none
                    .empty
                    (.node none
                      .empty
                      (.node (some ⟨0,474876527357717305369⟩)
                        .empty
                        .empty)))))
              (.node (some ⟨232097977575706958619505,496542610348574080105479⟩)
                (.node none
                  .empty
                  (.node none
                    .empty
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-86756037231573723211014,-54497929081155186133920⟩)
                          .empty
                          .empty))
                      (.node (some ⟨-11320283557266728635588,40970513402737797158227⟩)
                        .empty
                        .empty))))
                (.node (some ⟨222614826531688823353789,525986446684083198007733⟩)
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨0,0⟩)
                          .empty
                          .empty))
                      .empty)
                    (.node (some ⟨-42089973894012754129205646,-34286700910213122927812108⟩)
                      (.node none
                        .empty
                        (.node (some ⟨0,0⟩)
                          .empty
                          .empty))
                      (.node (some ⟨72663905441540248178560,115674716308764964281352⟩)
                        .empty
                        .empty)))
                  (.node none
                    .empty
                    (.node (some ⟨-461940545406656974925048,-97977564698656919718632⟩)
                      .empty
                      .empty)))))
            (.node (some ⟨-9198448333873739133202,2707945515342423457598⟩)
              (.node none
                (.node none
                  (.node none
                    (.node none
                      .empty
                      (.node (some ⟨15983647844951343303825471,21593012017283535338889856⟩)
                        .empty
                        .empty))
                    .empty)
                  (.node (some ⟨0,0⟩)
                    .empty
                    .empty))
                (.node (some ⟨0,84422826966879367289⟩)
                  (.node none
                    (.node none
                      .empty
                      (.node none
                        .empty
                        (.node (some ⟨-22792024057662290295518906,54210901255962639256861486⟩)
                          .empty
                          .empty)))
                    (.node none
                      .empty
                      (.node (some ⟨-2974096942931740251153,10102521234084027276092⟩)
                        .empty
                        .empty)))
                  (.node (some ⟨-6106635086995081788906047,-4636255859199373057702881⟩)
                    .empty
                    .empty)))
              (.node none
                (.node none
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-3178390750056855816604726,-2049110940090124166551815⟩)
                          .empty
                          .empty))
                      .empty)
                    .empty)
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-49687654603153001249461791,-34998243335368242154941129⟩)
                          .empty
                          .empty))
                      .empty)
                    (.node none
                      .empty
                      (.node (some ⟨-24311776994671601532348,6717421543034057194335⟩)
                        .empty
                        .empty))))
                (.node none
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-230476184924979371088221,47884895427834876883148⟩)
                          .empty
                          .empty))
                      .empty)
                    (.node none
                      .empty
                      (.node (some ⟨-25820909088299387350125,29023604077281410700559⟩)
                        .empty
                        .empty)))
                  (.node none
                    .empty
                    (.node none
                      .empty
                      (.node (some ⟨-11385810786552300616796,42985293109817753731566⟩)
                        .empty
                        .empty)))))))
          (.node (some ⟨1019457775131623304319664,1040433793731156704575930⟩)
            (.node none
              (.node none
                (.node none
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨0,0⟩)
                          .empty
                          .empty))
                      .empty)
                    .empty)
                  (.node (some ⟨38208327517547457539373,41451366982294493830821⟩)
                    .empty
                    .empty))
                (.node (some ⟨-16067675838714161681893,157959668688275996081334⟩)
                  (.node none
                    .empty
                    (.node (some ⟨-3374098070238377988561842,253827726964464562533856⟩)
                      .empty
                      (.node (some ⟨29990384973493825886040231921,38293452961838204226462701302⟩)
                        .empty
                        .empty)))
                  (.node (some ⟨-5691945021060384341314,21489020824430553589059⟩)
                    (.node none
                      .empty
                      (.node (some ⟨31391635762706455520088851,78032188968583217819118570⟩)
                        .empty
                        .empty))
                    (.node none
                      .empty
                      (.node (some ⟨71765186601622788743825,115919509097154950034834⟩)
                        .empty
                        .empty)))))
              (.node (some ⟨-11012815306033882952183,41954905339151348371307⟩)
                (.node none
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-2076616204895265649340091,132360578470054396209185⟩)
                          .empty
                          .empty))
                      .empty)
                    (.node (some ⟨0,0⟩)
                      .empty
                      (.node (some ⟨-386949613802632444494888,-362293275460348519697026⟩)
                        .empty
                        .empty)))
                  (.node (some ⟨557003166291110393120098,1057531822370487824463804⟩)
                    .empty
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-18949884415362536035549,5235913517866697822289⟩)
                          .empty
                          .empty))
                      .empty)))
                (.node none
                  (.node none
                    .empty
                    (.node none
                      .empty
                      (.node (some ⟨276302292842081241378818,573002120458359165009609⟩)
                        .empty
                        .empty)))
                  .empty)))
            (.node (some ⟨6528750183318359820101553,6800180895113872001259292⟩)
              (.node none
                (.node none
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-275666837161688017579300,30470919711162190345705⟩)
                          .empty
                          .empty))
                      (.node (some ⟨-44561342660532013158253308,-32220764356644132862532006⟩)
                        .empty
                        (.node (some ⟨5348836141601868621583189,8573317604469727982793790⟩)
                          .empty
                          .empty)))
                    (.node (some ⟨-82314578658400164338915,24232716870786038441065⟩)
                      (.node none
                        .empty
                        (.node (some ⟨-944664575549927664207097,60211583336971528282942⟩)
                          .empty
                          .empty))
                      (.node (some ⟨215826051445300099187824,1200916187412866411354716⟩)
                        .empty
                        .empty)))
                  (.node (some ⟨260410483874384073011736,534001753873294083900647⟩)
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-2777943188970467757293280,-1278835948841374518746369⟩)
                          .empty
                          .empty))
                      (.node (some ⟨0,0⟩)
                        .empty
                        .empty))
                    (.node (some ⟨4567124045895827411437818,6264156678129576080028125⟩)
                      (.node none
                        .empty
                        (.node (some ⟨-450516870130321089554,1700853815025814561548⟩)
                          .empty
                          .empty))
                      (.node (some ⟨597827944170504413180,18354967943435887499336⟩)
                        .empty
                        .empty))))
                (.node (some ⟨-124305723618139022877254,-57627508154202142880404⟩)
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-190949716274144242329077,30078187206460823639688⟩)
                          .empty
                          .empty))
                      (.node (some ⟨33635067590056546335357726,72053363337503955380741634⟩)
                        .empty
                        .empty))
                    (.node (some ⟨-275695720300528563008484,30417176614336033993003⟩)
                      (.node none
                        .empty
                        (.node (some ⟨-1281831536034692955097031,15160309875087033712837771⟩)
                          .empty
                          .empty))
                      (.node (some ⟨-8892650937297384421621,2617921344025085844340⟩)
                        .empty
                        .empty)))
                  (.node (some ⟨-52778658927133654890785,179280478326386516950544⟩)
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-23279933224678030291075091,-14702460564958774120541975⟩)
                          .empty
                          .empty))
                      (.node (some ⟨-30804420219599102446731,116297122536182732035019⟩)
                        .empty
                        .empty))
                    (.node (some ⟨0,0⟩)
                      (.node none
                        .empty
                        (.node (some ⟨-31467861840979825786005,5952078109497127926152⟩)
                          .empty
                          .empty))
                      (.node (some ⟨557003166291110392922820,1057531822370487824665106⟩)
                        .empty
                        .empty)))))
              (.node (some ⟨-2504896300086645551495,9542763065947882416155⟩)
                (.node none
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨2042391298845714117733942,3367908146897557351117622⟩)
                          .empty
                          .empty))
                      (.node (some ⟨-9135722318553410781162009,748814536175186062892665⟩)
                        .empty
                        (.node (some ⟨-4448125053018460565653,16793179052206961584635⟩)
                          .empty
                          .empty)))
                    (.node (some ⟨-3841185506688998111971548,612821463576436567346636⟩)
                      (.node none
                        .empty
                        (.node (some ⟨-22108925337948953359901962,1370786262355637540055472⟩)
                          .empty
                          .empty))
                      (.node (some ⟨-4483184535096384437051598,1187491980277933038064005⟩)
                        .empty
                        .empty)))
                  (.node (some ⟨-206818162950748203446598,491064902265789665305082⟩)
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨0,0⟩)
                          .empty
                          .empty))
                      (.node (some ⟨-3841458204965719932213348,611756049253023234225272⟩)
                        .empty
                        .empty))
                    (.node (some ⟨-23197550655076564616991510,-15012552449522484165108459⟩)
                      (.node none
                        .empty
                        (.node (some ⟨-14535664794521887168818,16338595149907129970252⟩)
                          .empty
                          .empty))
                      (.node (some ⟨495710512570421076125446,1176416044141920343696251⟩)
                        .empty
                        .empty))))
                (.node (some ⟨577836917237266894285152,1485837885835841839970326⟩)
                  (.node none
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨-170131816157893181385250,19305401856223125046557⟩)
                          .empty
                          .empty))
                      (.node (some ⟨-5168472283262088463187,19512733892292612561293⟩)
                        .empty
                        .empty))
                    (.node (some ⟨-2777943188970467756328551,-1278835948841374519411183⟩)
                      (.node none
                        .empty
                        (.node (some ⟨-22640567114533457271176,81941026805475594316454⟩)
                          .empty
                          .empty))
                      (.node (some ⟨87544876191038828582567,289277352267579076664933⟩)
                        .empty
                        .empty)))
                  (.node (some ⟨-206675672132919491029630,491020738007547041721552⟩)
                    (.node none
                      (.node none
                        .empty
                        (.node (some ⟨2266446928728996393550974,3268262686334041144395234⟩)
                          .empty
                          .empty))
                      (.node (some ⟨-908492733067411615136540,-375262803184693467595362⟩)
                        .empty
                        .empty))
                    (.node (some ⟨-51632301034269337969995,5099070150498067837735⟩)
                      (.node none
                        .empty
                        (.node (some ⟨-1117555492218140548769,308784147724269269246⟩)
                          .empty
                          .empty))
                      (.node (some ⟨-6106635086995081789323988,-4636255859199373057318071⟩)
                        .empty
                        .empty)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
set_option profiler true in
theorem fourth_from_literal_raw : fourthFixed precision
    (parentCache c0_0 raw0_0) =
    some fourth0_0 := by
  apply fourthProgram.evalWithCheckpoints_sound (W := fun i => fourthTrace.get i.bits)
  decide +kernel

end ABG4.FixedR42ParentPilot
