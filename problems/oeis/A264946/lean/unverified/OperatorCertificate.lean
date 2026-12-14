namespace A264946Proof
noncomputable section
variable {K : Type*} [CommRing K]
def operatorCoeff0 (t : K) : K := t^3*(t*(t*(t*(91609265018880*t - 110417576951808) + 3090671603712) - 56806686720) - 4768243200)
def operatorCoeff1 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(294020940939264 - 239614227578880*t) - 236016065101824) - 4964684852736) + 714713112576) + 18099336960) - 47358259200) + 15423375744) - 12372030720
def operatorCoeff2 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(-11105143357440*t - 56555051433984) + 310339791856512) - 226752321478656) - 20610992490624) + 1071659481600) + 60505758648) + 9315148032) - 38191711056) - 1496502144
def operatorCoeff3 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(793383256064*t + 140218471612416) + 194185672589120) - 133233644595200) - 24880072882368) + 785409342976) - 153487063924) + 75644737248) + 10907119652) + 8150234544
def operatorCoeff4 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(18815186085888*t + 123192049978368) + 94169696894240) - 49862203009664) - 17292367099200) + 286481357056) - 69153523438) + 851243928) + 10566975632) + 85959184
def operatorCoeff5 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(3702545313792*t + 40435942049792) + 35419525771312) - 10486969158464) - 7927330239344) - 95623113760) + 37241142725) - 27950883436) - 4447818035) - 1884544112
def operatorCoeff6 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(-6444045878784*t - 299938790400) + 7897490746592) - 353422951520) - 2445797181048) - 130520683568) + 11561805236) + 1521533394) - 570212386) + 177627196
def operatorCoeff7 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(-4287864940032*t - 5015404354816) + 26746904416) + 435161849872) - 478199268536) - 56417448904) - 815734984) + 3295190849) + 470507686) + 177177049
def operatorCoeff8 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(-1245100703232*t - 1931849137344) - 554251831648) + 118112544640) - 45434995416) - 14502411356) - 392643832) - 547886742) - 27252250) - 33089426
def operatorCoeff9 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(-206804831744*t - 382100913472) - 169142325952) + 14591476080) + 4543576456) - 2326368332) + 408184578) - 181650259) - 16242856) - 5331485
def operatorCoeff10 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(-20854559232*t - 44686500480) - 25410134496) + 1222312224) + 2687735448) - 7870776) + 122289396) + 36898326) + 1565034) + 1739856
def operatorCoeff11 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(-1258222080*t - 3087427200) - 2114305440) + 101406960) + 452474520) + 60146160) + 369540) + 6454515) + 209910) - 53985
def operatorCoeff12 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(-41587200*t - 115704000) - 92289600) + 6350400) + 33607800) + 7560900) - 1942650) - 412650) - 10350) - 16650
def operatorCoeff13 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(-576000*t - 1800000) - 1638000) + 162000) + 909000) + 274500) - 111375) - 55125) - 1125) + 1125
end
end A264946Proof
namespace A264946Proof
noncomputable section
variable {K : Type*} [Field K] [Algebra ℝ K] [CharZero K]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
lemma operator_certificate (t f h g k : K)
    (ht : t≠0) (hm1 : t+1≠0) (h2 : 2*t-1≠0) (hp2 : 2*t+1≠0)
    (h4 : 4*t+1≠0) (h8 : 8*t-1≠0) (hA : 4*t^2+2*t+1≠0) :
  operatorCoeff0 t*certValue0 t f h g k +
    operatorCoeff1 t*certValue1 t f h g k +
    operatorCoeff2 t*certValue2 t f h g k +
    operatorCoeff3 t*certValue3 t f h g k +
    operatorCoeff4 t*certValue4 t f h g k +
    operatorCoeff5 t*certValue5 t f h g k +
    operatorCoeff6 t*certValue6 t f h g k +
    operatorCoeff7 t*certValue7 t f h g k +
    operatorCoeff8 t*certValue8 t f h g k +
    operatorCoeff9 t*certValue9 t f h g k +
    operatorCoeff10 t*certValue10 t f h g k +
    operatorCoeff11 t*certValue11 t f h g k +
    operatorCoeff12 t*certValue12 t f h g k +
    operatorCoeff13 t*certValue13 t f h g k =
  -96768*t*(1032930540*t^6+303677248*t^5+79068360*t^4+3445600*t^3-3224455*t^2+2918400*t+3570848) := by
  dsimp [operatorCoeff0, operatorCoeff1, operatorCoeff2, operatorCoeff3, operatorCoeff4, operatorCoeff5, operatorCoeff6, operatorCoeff7, operatorCoeff8, operatorCoeff9, operatorCoeff10, operatorCoeff11, operatorCoeff12, operatorCoeff13, certValue0, certValue1, certValue2, certValue3, certValue4, certValue5, certValue6, certValue7, certValue8, certValue9, certValue10, certValue11, certValue12, certValue13]
  have h2n : t*2-1≠0 := by simpa [mul_comm] using h2
  have hp2n : t*2+1≠0 := by simpa [mul_comm] using hp2
  have h4n : t*4+1≠0 := by simpa [mul_comm] using h4
  have h8n : t*8-1≠0 := by simpa [mul_comm] using h8
  have hAn : t*(t*4+2)+1≠0 := by convert hA using 1 <;> ring
  field_simp [ht,hm1,h2,hp2,h4,h8,hA,h2n,hp2n,h4n,h8n,hAn]
  ring
end
end A264946Proof
