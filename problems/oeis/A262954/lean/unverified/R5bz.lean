import R5by
open OMA.S_oeis_a262954
namespace A262954
namespace LastPair
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate factors)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V s t L : ℕ} {S T d e : Finset ℕ}
variable {x y z u v : ℝ}
open Moments (seen)
open Rows5 (chain)
set_option exponentiation.threshold 4096

theorem red_prime (ha : a%4=3) : ∃ p, p.Prime ∧ p%4=3 ∧ p ∣ a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    have hp := Nat.minFac_prime (show a ≠ 1 by omega)
    have hv := Nat.minFac_dvd a
    by_cases ht : a.minFac%4=3
    · exact ⟨_,hp,ht,hv⟩
    obtain ⟨b,hb⟩ := hv
    have h₁ : b%4=3 := by
      have hq := ha
      conv_lhs at hq => lhs; rw [hb]
      rw [Nat.mul_mod] at hq
      have h₁ := Nat.mod_lt a.minFac (by decide : 0 < 4)
      have h₂ := Nat.mod_lt b (by decide : 0 < 4)
      interval_cases a.minFac%4 <;> omega
    have hl : b < a := by
      conv_rhs => rw [hb]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt (show 0 < b by omega)
    obtain ⟨p,hp',hr,hd⟩ := ih b hl h₁
    exact ⟨p,hp',hr,hd.trans ⟨a.minFac,by rw [mul_comm]; exact hb⟩⟩

def splitOnly (t : ℕ) := ∀ l : ℕ, l.Prime → l ∣ t → l%4=1

theorem cofactor (ht : t%4=1) (hl : t < N^2)
    (hc : ∀ p ∈ primes N, ¬p ∣ t) : splitOnly t := by
  intro p hp hd
  obtain ⟨b,hb⟩ := hd
  rw [hb,Nat.mul_mod] at ht
  have h₁ := Nat.mod_lt p (by decide : 0 < 4)
  have h₂ := Nat.mod_lt b (by decide : 0 < 4)
  by_contra hh
  have he : p%4=3 ∧ b%4=3 := by interval_cases p%4 <;> omega
  have hv : N < p := lt_of_not_ge fun h => hc p (mem_primes.mpr ⟨hp,he.1,h⟩) ⟨b,hb⟩
  obtain ⟨q,hq,h₃,h₄⟩ := red_prime he.2
  have hu : N < q := lt_of_not_ge fun h => hc q (mem_primes.mpr ⟨hq,h₃,h⟩)
    (h₄.trans ⟨p,by rw [mul_comm]; exact hb⟩)
  have hh := hu.trans_le (Nat.le_of_dvd (by have := he.2; omega) h₄)
  rw [hb,sq] at hl
  exact hl.not_ge (Nat.mul_le_mul hv.le hh.le)


def Pair (n i N : ℕ) := ∃ p q t, p.Prime ∧ q.Prime ∧ p%4=3 ∧ q%4=3 ∧
  N < p ∧ p < q ∧ Sift.residual n i = p*q*t ∧ 0 < t ∧ t < N^2 ∧ splitOnly t

theorem make_pair (hi : i ∈ clean n N H) (hm : 8*n+1 < N^4)
    (hp : p ∈ factors n N i) (hq : q ∈ factors n N i) (he : p < q) : Pair n i N := by
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  obtain ⟨hq,hf⟩ := mem_filter.mp hq
  obtain ⟨hp,h₁,_,ha⟩ := mem_pool.mp hp
  obtain ⟨hq,h₂,_,hb⟩ := mem_pool.mp hq
  have hh := (Nat.coprime_primes hp hq).mpr he.ne
  obtain ⟨t,ht⟩ := hh.mul_dvd_of_dvd_of_dvd hd hf
  have hl := (RedLog.residual_le n i).trans_lt hm
  have hu : t < N^2 := by
    rw [ht,show (4:ℕ)=2+2 by decide,pow_add] at hl
    exact lt_of_not_ge fun h => hl.not_ge
      (Nat.mul_le_mul (by rw [sq]; exact Nat.mul_le_mul ha.le hb.le) h)
  have hr : Sift.residual n i%4=1 := by unfold Sift.residual; omega
  rw [ht,Nat.mul_mod,Nat.mul_mod p q,h₁,h₂] at hr
  norm_num at hr
  have hc : ∀ l ∈ primes N, ¬l ∣ t := fun l h hlt =>
    (clean_spec.mp hi).2 l h (hlt.trans ⟨p*q,by rw [mul_comm]; exact ht⟩)
  exact ⟨p,q,t,hp,hq,h₁,h₂,ha,he,ht,by omega,hu,cofactor hr hu hc⟩

theorem pair_of_miss (hw : (2*H)^4 ≤ n) (hi : i ∈ clean n N H)
    (hm : 8*n+1 < N^4) (hf : ¬∃ y, P n (point n i) y) : Pair n i N := by
  have he := clean_many hw hi hf
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (factors n N i).card by omega)
  obtain ⟨q,hq,hh⟩ := exists_mem_ne he p
  rcases lt_or_gt_of_ne hh with ht|ht
  · exact make_pair hi hm hq hp ht
  exact make_pair hi hm hp hq ht

end
end LastPair


end A262954
