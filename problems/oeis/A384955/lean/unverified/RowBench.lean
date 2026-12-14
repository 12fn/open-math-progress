import HalfCheck
open OMA.DecimalMultinomial
set_option maxHeartbeats 2000000
example : (List.range (359/22+1)).all (fun v =>
    if v < 2*0 then true else
    (List.range (359/12+1)).all fun h =>
      if h < v || h < 3*0 || 359 < 8*h+9*v+7*0 then true else
        exceedsCharge 12 (215580637218074028285172788*2^(359/12-h)*3^(359/22-v)*7^(359/74-0)) 359) = true := by
  decide +kernel
