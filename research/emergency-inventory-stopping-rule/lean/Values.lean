import Data
import Flow
namespace Inventory
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
def p1 : Policy := ⟨0,1,7,13⟩
def w1 : Mass := [((false,0),6228100000000), ((false,1),622810000000), ((false,2),685091000000), ((false,3),753600100000), ((false,4),828960110000), ((false,5),911856121000), ((false,6),1003041733100), ((false,7),1103345906410), ((false,8),1213680497051), ((false,9),1274577906426), ((false,10),1347654797676), ((false,11),1435347067176), ((false,12),1540577790576), ((false,13),1666854658656), ((true,1),14001180000000), ((true,2),715027000000), ((true,3),718020600000), ((true,4),714462650000), ((true,5),703012904000), ((true,6),682128582300), ((true,7),650037267220), ((true,8),604706403301), ((true,9),543808993926), ((true,10),470732102676), ((true,11),383039833176), ((true,12),277809109776), ((true,13),151532241696)]
def v1 := ratio 386659808107165 20615497688071
theorem feas1 : Feasible 1 v1 := by
  apply attain (p:=p1) (w:=w1)
  · unfold legal p1; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem best1 : Best 1 v1 := by
  refine ⟨feas1, ?_⟩
  rintro c ⟨p,w,hp,hS,hw,rfl⟩
  have hs : p.s < 1 := hS ▸ hp.1
  have hcases : p.s = 0 := by omega
  have he := hcases
  · have hb := lower b1_0_checked (by decide +kernel) (by decide +kernel)
      hp hw he hS
    apply le_trans _ hb
    rw [v1,ratio_le (by decide +kernel) (by decide +kernel)]
    decide +kernel
def p2 : Policy := ⟨0,2,7,13⟩
def w2 : Mass := [((false,0),130790100000000), ((false,1),13079010000000), ((false,2),14386911000000), ((false,3),15825602100000), ((false,4),17408162310000), ((false,5),19148978541000), ((false,6),21063876395100), ((false,7),23170264034610), ((false,8),25487290438071), ((false,9),26766136034946), ((false,10),28300750751196), ((false,11),30142288410696), ((false,12),32352133602096), ((false,13),35003947831776), ((true,1),147784880000000), ((true,2),161255467000000), ((true,3),15078432600000), ((true,4),15003715650000), ((true,5),14763270984000), ((true,6),14324700228300), ((true,7),13650782611620), ((true,8),12698834469321), ((true,9),11419988872446), ((true,10),9885374156196), ((true,11),8043836496696), ((true,12),5833991305296), ((true,13),3182177075616)]
def v2 := ratio 7849312155250465 432925451449491
theorem feas2 : Feasible 2 v2 := by
  apply attain (p:=p2) (w:=w2)
  · unfold legal p2; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem best2 : Best 2 v2 := by
  refine ⟨feas2, ?_⟩
  rintro c ⟨p,w,hp,hS,hw,rfl⟩
  have hs : p.s < 2 := hS ▸ hp.1
  have hcases : p.s = 0 ∨ p.s = 1 := by omega
  rcases hcases with he | he
  · have hb := lower b2_0_checked (by decide +kernel) (by decide +kernel)
      hp hw he hS
    apply le_trans _ hb
    rw [v2,ratio_le (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · have hb := lower b2_1_checked (by decide +kernel) (by decide +kernel)
      hp hw he hS
    apply le_trans _ hb
    rw [v2,ratio_le (by decide +kernel) (by decide +kernel)]
    decide +kernel
def p3 : Policy := ⟨0,3,7,13⟩
def w3 : Mass := [((false,0),2061501100000000), ((false,1),206150110000000), ((false,2),226765121000000), ((false,3),249441633100000), ((false,4),274385796410000), ((false,5),301824376051000), ((false,6),332006813656100), ((false,7),365207495021710), ((false,8),401728244523881), ((false,9),421885287027006), ((false,10),446073738030756), ((false,11),475099879235256), ((false,12),509931248680656), ((false,13),551728892015136), ((true,1),1563352680000000), ((true,2),1699072937000000), ((true,3),1846303718600000), ((true,4),236487137150000), ((true,5),232697271224000), ((true,6),225784560741300), ((true,7),215162335449820), ((true,8),200157819492631), ((true,9),180000776989506), ((true,10),155812325985756), ((true,11),126786184781256), ((true,12),91954815335856), ((true,13),50157172001376)]
def v3 := ratio 122544272203471615 6823729734751501
theorem feas3 : Feasible 3 v3 := by
  apply attain (p:=p3) (w:=w3)
  · unfold legal p3; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem best3 : Best 3 v3 := by
  refine ⟨feas3, ?_⟩
  rintro c ⟨p,w,hp,hS,hw,rfl⟩
  have hs : p.s < 3 := hS ▸ hp.1
  have hcases : p.s = 0 ∨ p.s = 1 ∨ p.s = 2 := by omega
  rcases hcases with he | he | he
  · have hb := lower b3_0_checked (by decide +kernel) (by decide +kernel)
      hp hw he hS
    apply le_trans _ hb
    rw [v3,ratio_le (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · have hb := lower b3_1_checked (by decide +kernel) (by decide +kernel)
      hp hw he hS
    apply le_trans _ hb
    rw [v3,ratio_le (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · have hb := lower b3_2_checked (by decide +kernel) (by decide +kernel)
      hp hw he hS
    apply le_trans _ hb
    rw [v3,ratio_le (by decide +kernel) (by decide +kernel)]
    decide +kernel
def p4 : Policy := ⟨0,4,7,13⟩
def w4 : Mass := [((false,0),28904612100000000), ((false,1),2890461210000000), ((false,2),3179507331000000), ((false,3),3497458064100000), ((false,4),3847203870510000), ((false,5),4231924257561000), ((false,6),4655116683317100), ((false,7),5120628351648810), ((false,8),5632691186813691), ((false,9),5915316063723066), ((false,10),6254465916014316), ((false,11),6661445738763816), ((false,12),7149821526063216), ((false,13),7735872470822496), ((true,1),16574069480000000), ((true,2),17942430307000000), ((true,3),19418722604600000), ((true,4),21010849058650000), ((true,5),3262682887464000), ((true,6),3165758750454300), ((true,7),3016822957168020), ((true,8),2806442417719941), ((true,9),2523817540810566), ((true,10),2184667688519316), ((true,11),1777687865769816), ((true,12),1289312078470416), ((true,13),703261133711136)]
def v4 := ratio 1712659633380352765 95676524770337511
theorem feas4 : Feasible 4 v4 := by
  apply attain (p:=p4) (w:=w4)
  · unfold legal p4; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem best4 : Best 4 v4 := by
  refine ⟨feas4, ?_⟩
  rintro c ⟨p,w,hp,hS,hw,rfl⟩
  have hs : p.s < 4 := hS ▸ hp.1
  have hcases : p.s = 0 ∨ p.s = 1 ∨ p.s = 2 ∨ p.s = 3 := by omega
  rcases hcases with he | he | he | he
  · have hb := lower b4_0_checked (by decide +kernel) (by decide +kernel)
      hp hw he hS
    apply le_trans _ hb
    rw [v4,ratio_le (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · have hb := lower b4_1_checked (by decide +kernel) (by decide +kernel)
      hp hw he hS
    apply le_trans _ hb
    rw [v4,ratio_le (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · have hb := lower b4_2_checked (by decide +kernel) (by decide +kernel)
      hp hw he hS
    apply le_trans _ hb
    rw [v4,ratio_le (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · have hb := lower b4_3_checked (by decide +kernel) (by decide +kernel)
      hp hw he hS
    apply le_trans _ hb
    rw [v4,ratio_le (by decide +kernel) (by decide +kernel)]
    decide +kernel
def p5 : Policy := ⟨0,5,7,13⟩
def w5 : Mass := [((false,0),380231733100000000), ((false,1),38023173310000000), ((false,2),41825490641000000), ((false,3),46008039705100000), ((false,4),50608843675610000), ((false,5),55669728043171000), ((false,6),61236700847488100), ((false,7),67360370932236910), ((false,8),74096408025460601), ((false,9),77814255765213726), ((false,10),82275673052917476), ((false,11),87629373798161976), ((false,12),94053814692455376), ((false,13),101763143765607456), ((true,1),176086664280000000), ((true,2),189893013377000000), ((true,3),204699765650600000), ((true,4),220568938245150000), ((true,5),237564947702104000), ((true,6),41644632077997300), ((true,7),39685425201048220), ((true,8),36917930627929351), ((true,9),33200082888176226), ((true,10),28738665600472476), ((true,11),23384964855227976), ((true,12),16960523960934576), ((true,13),9251194887782496)]
def v5 := ratio 22515179154640530415 1258596749354422621
theorem feas5 : Feasible 5 v5 := by
  apply attain (p:=p5) (w:=w5)
  · unfold legal p5; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem best5 : Best 5 v5 := by
  refine ⟨feas5, ?_⟩
  rintro c ⟨p,w,hp,hS,hw,rfl⟩
  have hs : p.s < 5 := hS ▸ hp.1
  have hcases : p.s = 0 ∨ p.s = 1 ∨ p.s = 2 ∨ p.s = 3 ∨ p.s = 4 := by omega
  rcases hcases with he | he | he | he | he
  · have hb := lower b5_0_checked (by decide +kernel) (by decide +kernel)
      hp hw he hS
    apply le_trans _ hb
    rw [v5,ratio_le (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · have hb := lower b5_1_checked (by decide +kernel) (by decide +kernel)
      hp hw he hS
    apply le_trans _ hb
    rw [v5,ratio_le (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · have hb := lower b5_2_checked (by decide +kernel) (by decide +kernel)
      hp hw he hS
    apply le_trans _ hb
    rw [v5,ratio_le (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · have hb := lower b5_3_checked (by decide +kernel) (by decide +kernel)
      hp hw he hS
    apply le_trans _ hb
    rw [v5,ratio_le (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · have hb := lower b5_4_checked (by decide +kernel) (by decide +kernel)
      hp hw he hS
    apply le_trans _ hb
    rw [v5,ratio_le (by decide +kernel) (by decide +kernel)]
    decide +kernel
def p6 : Policy := ⟨0,6,7,13⟩
def w6 : Mass := [((false,0),4805359064100000000), ((false,1),480535906410000000), ((false,2),528589497051000000), ((false,3),581448446756100000), ((false,4),639593291431710000), ((false,5),703552620574881000), ((false,6),773907882632369100), ((false,7),851298670895606010), ((false,8),936428537985166611), ((false,9),983414604059950986), ((false,10),1039797883349692236), ((false,11),1107457818497381736), ((false,12),1188649740674609136), ((false,13),1286080047287282016), ((true,1),1874672307080000000), ((true,2),2014085947147000000), ((true,3),2162635592156600000), ((true,4),2320754306696650000), ((true,5),2488870408223144000), ((true,6),2667402186987970300), ((true,7),501543403933530420), ((true,8),466567877237322861), ((true,9),419581811162538486), ((true,10),363198531872797236), ((true,11),295538596725107736), ((true,12),214346674547880336), ((true,13),116916367935207456)]
def v6 := ratio 284747367331997334565 15906114011705748831
theorem feas6 : Feasible 6 v6 := by
  apply attain (p:=p6) (w:=w6)
  · unfold legal p6; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem best6 : Best 6 v6 := by
  refine ⟨feas6, ?_⟩
  rintro c ⟨p,w,hp,hS,hw,rfl⟩
  have hs : p.s < 6 := hS ▸ hp.1
  have hcases : p.s = 0 ∨ p.s = 1 ∨ p.s = 2 ∨ p.s = 3 ∨ p.s = 4 ∨ p.s = 5 := by omega
  rcases hcases with he | he | he | he | he | he
  · have hb := lower b6_0_checked (by decide +kernel) (by decide +kernel)
      hp hw he hS
    apply le_trans _ hb
    rw [v6,ratio_le (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · have hb := lower b6_1_checked (by decide +kernel) (by decide +kernel)
      hp hw he hS
    apply le_trans _ hb
    rw [v6,ratio_le (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · have hb := lower b6_2_checked (by decide +kernel) (by decide +kernel)
      hp hw he hS
    apply le_trans _ hb
    rw [v6,ratio_le (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · have hb := lower b6_3_checked (by decide +kernel) (by decide +kernel)
      hp hw he hS
    apply le_trans _ hb
    rw [v6,ratio_le (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · have hb := lower b6_4_checked (by decide +kernel) (by decide +kernel)
      hp hw he hS
    apply le_trans _ hb
    rw [v6,ratio_le (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · have hb := lower b6_5_checked (by decide +kernel) (by decide +kernel)
      hp hw he hS
    apply le_trans _ hb
    rw [v6,ratio_le (by decide +kernel) (by decide +kernel)]
    decide +kernel
def p11 : Policy := ⟨0,11,7,13⟩
def w11 : Mass := [((false,0),83243049705100000000), ((false,1),8324304970510000000), ((false,2),9156735467561000000), ((false,3),10072409014317100000), ((false,4),11079649915748810000), ((false,5),12187614907323691000), ((false,6),13406376398056060100), ((false,7),14747014037861666110), ((false,8),16221715441647832721), ((false,9),15449751540970460846), ((false,10),14523394860157614596), ((false,11),13411766843182199096), ((false,12),12077813222811700496), ((false,13),13067797913206102176), ((true,1),17582985377880000000), ((true,2),18508853418617000000), ((true,3),19444065213722600000), ((true,4),20381230833663150000), ((true,5),21311388925454584000), ((true,6),22223766327267673300), ((true,7),23105505320188834620), ((true,8),23941354448421551471), ((true,9),24713318349098923346), ((true,10),25639675029911769596), ((true,11),26751303046887185096), ((true,12),2177966318867683696), ((true,13),1187981628473282016)]
def v11 := ratio 4397184937947510680215 246969394238454237141
theorem feas11 : Feasible 11 v11 := by
  apply attain (p:=p11) (w:=w11)
  · unfold legal p11; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem lt2_1 : v2 < v1 := by
  apply ratio_lt <;> decide +kernel
theorem lt3_2 : v3 < v2 := by
  apply ratio_lt <;> decide +kernel
theorem lt4_3 : v4 < v3 := by
  apply ratio_lt <;> decide +kernel
theorem lt5_4 : v5 < v4 := by
  apply ratio_lt <;> decide +kernel
theorem lt5_6 : v5 < v6 := by
  apply ratio_lt <;> decide +kernel
theorem lt11_5 : v11 < v5 := by
  apply ratio_lt <;> decide +kernel
