import RiverIff5
namespace FourSquareRefinement.River
set_option maxRecDepth 2048 in
theorem witness_11479 : Good 11479 := by
  apply from_list (x:=49) (y:=46) (by decide) [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,false,false,false,true,true,false,false]
  unfold score
  decide

set_option maxRecDepth 2048 in
theorem witness_3521839 : Good 3521839 := by
  apply from_list (x:=203) (y:=127) (by decide) [true,false,false,false,true,false,false,false,true,false,true,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,false,true,true,false,true,false,true,true,false,false,false,false,false,false,false,true,true,false,false,false,false,true,false,false,false,true,false,false,false,false,false,false,false,false,false,true,false,true,true,true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,false,false,true,true,true,true,false]
  unfold score
  decide

set_option maxRecDepth 2048 in
theorem witness_4408879 : Good 4408879 := by
  apply from_list (x:=415) (y:=22) (by decide) [true,true,true,true,false,false,true,false,false,false,false,false,false,false,false,false,false,true,false,true,true,true,false,true,false,false,false,false,false,true,true,true,true,false,false,true,false,false,true,true,false,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,false,false,false,true,false]
  unfold score
  decide
end FourSquareRefinement.River
