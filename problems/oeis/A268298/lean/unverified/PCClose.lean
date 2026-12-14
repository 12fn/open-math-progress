import FCSemi
open Finset OMA.S_oeis_a268298
namespace A268298

def pcBand (t b p : ℕ) := p^b ≤ t+3*p^(b-1) ∧ t ≤ p^b+3*p^(b-1)

lemma pc_band {k p r : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hr : 0<r)
    (he : a (3^k*p^r)=1) :
    ∃ b, 0<b ∧ b≤r ∧ pcBand (3^(k+1)) b p := by
  have hp3 : p ≠ 3 := by omega
  have h3 : ¬3 ∣ p^r := fun h => hp3
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.prime_three.dvd_of_dvd_pow h)).symm
  have hr3 : 3 ≤ r := by
    by_contra! h
    interval_cases r
    · rw [pow_one] at he
      exact prime_cofactor hp hp3 k he
    exact cofactor_prime_square hp hp3 k he
  obtain ⟨_,b,m,hrb,h1,h2⟩ := pure_window hp (by omega) hr3 he
  have hb : 3 ≤ b := by
    by_contra! h
    have ht := lt_of_not_ge (fun h => cofactor_cubic hp hp3 hr h he)
    have hle := Nat.pow_le_pow_right hp.pos (by omega : b ≤ 2)
    nlinarith [Nat.mul_le_mul_right (p^2) hp']
  refine ⟨b,by omega,by omega,?_⟩
  by_cases hm : m=0
  · rw [show r=b by omega] at he h3
    have h0 := one_lt_pow₀ hp.one_lt (by omega : b≠0)
    have hf := Nat.minFac_prime h0.ne'
    have hd := hf.dvd_of_dvd_pow (Nat.minFac_dvd (p^b))
    have heq := (Nat.prime_dvd_prime_iff_eq hf hp).mp hd
    have hh := rough_top h0 h3 (by omega) h2 he
    have hd' : p^b/p=p^(b-1) := by
      have hh' : p^b=p^(b-1)*p := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1≤b)]
      rw [hh',Nat.mul_div_cancel _ hp.pos]
    rw [heq,hd'] at hh
    unfold pcBand;omega
  rw [hrb] at he
  have hh := pure_band hp hp' hb (by omega : 0 < m) h2 h1 he
  unfold pcBand;omega
