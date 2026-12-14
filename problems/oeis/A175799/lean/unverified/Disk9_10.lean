import Checked1800
import DiskCertificate

namespace PiPrefix.Disk9_10

open OMA.S_oeis_a175799 Polynomial Coeffs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def r : ℚ := 9/10
private def scale : ℕ := 17592186044416
private def digit (k : ℕ) := truncation1800 / 10^(1800-k) % 10
private def a : List ℤ := [22906289715, -6091591331, -17327047110, 7018283944, -1120280616, -11902122318, 17855244202, 9409170112, -5287386862, 260663118, 4145437347, -11794229557, -3980784352, 9994059372,
    -2300203336, -4799952502, 4022676617, -2915426377, -6064260440, -2213670715, -8384546127, 2772272482, 1521100196, -3205271259, -341063768, 5277062681, -5679730871, -5077909890,
    -673334092, 4013782839, -849174659, -1664538116, -2759036416, 1660400192, 4243510889, -4700841621, -4080186210, 5322305501, 290277796, -3856085746, 3362810698, -57112245,
    -1435804813, 471272621, -405552315, -1891302822, 859503497, 678209168, -1349775875, -1369032336, 2996780498, -1119734968, -3373778048, 1069743280, 2070477173, -674092722]
private def b : List ℤ := [-2600815468, 112378339, 2818950494, -2115772481, 40585053, 1668061434, -1810955751, -538212235, 936382323, 210299203, 48755914, 865968785, 868631077, -645641689,
    179853315, 723536268, -772705836, 339824230, 1015326674, -43031935, 265739023, 122672194, -51573191, 279510163, -131444995, -244564486, 229613625, 263739099,
    39788286, -316289019, 27158552, 69227748, -10684785, 4716542, -180246105, -2682128, 120772804, -117366289, -36213518, 175621351, -105595576, -1068411,
    590317, 2590490, 53824814, 17649165, 5282198, -11917682, -16686327, 51709123, -104280787, 67677612, 103637918, -29980539, -91932804, -23038961]
private def u := approxList r scale digit 1 0 141
private def v := approxList r scale digit 0 1 141
private def base : ℕ := 2 ^ 128
private def product := atInt base a * atInt base u + atInt base b * atInt base v
private def c := unpack base 196 product

theorem exclude_common_zero {j : ℕ} (hj : 1 ≤ j) {z : ℂ}
    (hz : (complexPrefix j).IsRoot z) (hdz : (complexPrefix j).derivative.IsRoot z) :
    (9/10 : ℝ) < ‖z‖ := by
  by_cases hm : j ≤ 140
  · exact (no_common_zero_of_separable (checked_1800 j hj (by omega)) hz hdz).elim
  have hd (k : ℕ) (hk : k < 141) : digit k = d k :=
    (decimal_from_floor (by omega) floor_pi_1800).symm
  have he (w : ℂ) := packed_identity (b := base) a b u v c
    (by decide +kernel) (by decide +kernel) w
  have h := disk_certificate (r := r) (by decide) (by decide) scale 141 digit hd
    a b u v c rfl rfl he (by decide +kernel) (by omega : 141 ≤ j+1) hz hdz
  simpa [r] using h

#print axioms exclude_common_zero
end PiPrefix.Disk9_10
