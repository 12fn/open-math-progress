import Mathlib
set_option maxHeartbeats 0
namespace A066023Investigation
lemma quadratic_base_divisor {n A B C m : ℤ} (hm : m=A*n^2+B*n+C)
    (hroot : n^7+1 ∣ m^7+1) : n+1 ∣ (A-B+C)^7+1 := by
  have hn : n+1 ∣ n^7+1 := ⟨n^6-n^5+n^4-n^3+n^2-n+1,by ring⟩
  have hd := hn.trans hroot
  have he : n+1 ∣ m-(A-B+C) := by
    refine ⟨A*n-A+B,?_⟩
    rw [hm]
    ring
  have hpow : n+1 ∣ m^7-(A-B+C)^7 := he.trans (sub_dvd_pow_sub_pow m (A-B+C) 7)
  have hh := dvd_sub hd hpow
  have hid : (m^7+1)-(m^7-(A-B+C)^7)=(A-B+C)^7+1 := by ring
  rwa [hid] at hh
end A066023Investigation
