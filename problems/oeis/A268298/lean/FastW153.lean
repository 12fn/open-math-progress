import BriefFactors
open Finset OMA.S_oeis_a268298
namespace A268298

def briefW153 : ℕ := 410555180440430163438262940577600

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 60000 in
lemma brief_factor_153 : checkWeights briefW153 76 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 60000 in
lemma brief_test_153 : 3^(3+1) ∣ sumWeights briefW153 76 + 2*(briefW153/153)*22 := by
  decide +kernel

lemma brief_residue_153 {p r k w : ℕ} (hp : p.Prime) (hp' : 5 ≤ p)
    (hc : p ≡ 2 [MOD 3]) (hv : 2 ≤ w) (hr : r=3^w*153) (hr' : 7 ≤ r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    (p^r+1).choose (3^(k+1)) ≡ 22 [MOD 27] := by
  have hd (i : ℕ) (hi : 0 < i) (hi' : i ≤ 76) : i ∣ briefW153 :=
    checkWeights_dvd brief_factor_153 i hi hi'
  have h := brief_top (j:=3) hp hp' hc (by decide) (by decide) hv hr hr' rfl
    (by decide +kernel) (by decide +kernel) hd (by decide +kernel) hl he
  exact brief_cancel (by decide) h brief_test_153 (by decide +kernel)
#print axioms brief_residue_153
