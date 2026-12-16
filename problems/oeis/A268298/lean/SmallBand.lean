import EFour
open Finset OMA.S_oeis_a268298
namespace A268298


lemma small_band_impossible {p b m k z : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hb : 3 ≤ b)
    (hm : 0 < m) (hl : 2*p^b < 3*3^(k+1)) (hu : 2*3^(k+1)<3*p^b)
    (hz : z ≤ 3*p^(b-2)) (hr : 3^(k+1) ≡ z [MOD p^(b-1)])
    (he : a (3^k*p^(b+2*m))=1) : False := by
  have hp0 := hp.pos
  have h1 : p^(b-1)*p=p^b := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ b)]
  have h2 : p^(b-2)*p=p^(b-1) := by rw [← pow_succ,show b-2+1=b-1 by omega]
  have h3 := Nat.mul_le_mul_left (p^(b-2)) hp'
  have h4 := Nat.mul_le_mul_left (p^(b-1)) hp'
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' (by omega : z≤3^(k+1))).mp hr.symm
  have hj' : 3^(k+1)=z+p^(b-1)*j := by omega
  rcases pure_band hp hp' hb hm hl hu he with ⟨h,h'⟩|⟨h,h'⟩
  · have h5 : j+2<p := by
      apply (Nat.mul_lt_mul_left (by positivity : 0 < p^(b-1))).mp
      rw [mul_add,h1];omega
    have := Nat.mul_le_mul_left (p^(b-1)) h5
    rw [Nat.mul_succ,mul_add,h1] at this
    omega
  have h5 : p+2<j := by
    apply (Nat.mul_lt_mul_left (by positivity : 0 < p^(b-1))).mp
    rw [mul_add,h1];omega
  have := Nat.mul_le_mul_left (p^(b-1)) h5
  rw [Nat.mul_succ,mul_add,h1] at this
  omega

