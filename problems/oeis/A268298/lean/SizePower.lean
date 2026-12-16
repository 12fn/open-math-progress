import SizeTwo
open Finset OMA.S_oeis_a268298
namespace A268298

lemma large_pair_sizes {Q T p : ℕ} (hp : 256 ≤ p) (hq : p^2 ≤ Q)
    (ht : T+2*p ≤ Q*p) (hc : 2*(Q*p) < 3*T) :
    2 ≤ Q ∧ Q < T ∧ 2*Q ≤ Q*p ∧ T+1 < Q*p ∧ 9*Q^2 ≤ Q*p*T ∧ Q ≤ T*p := by
  have h := Nat.mul_le_mul_left Q hp
  have hq2 : 2 ≤ Q := by nlinarith
  have ht4 : 4*Q ≤ T := by omega
  exact ⟨by omega,by omega,by omega,by omega,
    by nlinarith [Nat.mul_le_mul h ht4],by nlinarith⟩

theorem size_left {p j m k : ℕ} (hp : p.Prime) (hp5 : 256 ≤ p)
    (ht : 3^(k+1)*p^m+2*p ≤ p^(j+1)) (hc : 2*p^(j+1) < 3*(3^(k+1)*p^m))
    (hq2 : p^2 ≤ p^j) (he : a (3^k*p^(j+1+m)) = 1) :
    2*p^j < p^(j+1)+1-3^(k+1)*p^m ∧ 2*(p^(j+1)+1-3^(k+1)*p^m)<5*p^j := by
  have hp0 := hp.pos
  have h3 : ¬3 ∣ p^(j+1+m) := fun hd => (by omega : p ≠ 3)
    ((hp.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow hd)).resolve_left (by decide)).symm
  have hh := large_pair_sizes (Q:=p^j) (T:=3^(k+1)*p^m) hp5 hq2 (by rwa [← pow_succ]) (by rwa [← pow_succ])
  rw [← pow_succ] at hh
  obtain ⟨hq,hq',hd,hl,hs,he1⟩ := hh
  refine two_term_window (by positivity) h3 (pow_add p (j+1) m).symm
    (show p^j*p^(m+1) = p^(j+1+m) by rw [← pow_add, show j+(m+1)=j+1+m by omega])
    (Or.inr ⟨rfl,rfl⟩) (min_eq_right (by rw [pow_succ p m,← mul_assoc];exact he1))
    hq hq' hd hl (by rw [pow_succ]) hc hp5 hq2 (hp.odd_of_ne_two (by omega)).pow hs ?_ he
  intro x y heq hx hx'
  have hv := near_rest hp (by omega) (by decide : 0 < 1) (by positivity : 0 < 3^(k+1))
    heq hx hx' (by simpa only [one_mul] using ht)
  rwa [one_mul,one_mul,min_comm] at hv
#print axioms size_left

theorem size_right {p j m k : ℕ} (hp : p.Prime) (hp5 : 256 ≤ p)
    (ht : p^m+2*p ≤ 3^(k+1)*p^(j+1)) (hc : 2*(3^(k+1)*p^(j+1)) < 3*p^m)
    (hq2 : p^2 ≤ 3^(k+1)*p^j) (he : a (3^k*p^(j+1+m)) = 1) :
    2*(3^(k+1)*p^j) < 3^(k+1)*p^(j+1)+1-p^m ∧
    2*(3^(k+1)*p^(j+1)+1-p^m)<5*(3^(k+1)*p^j) := by
  have hp0 := hp.pos
  have h3 : ¬3 ∣ p^(j+1+m) := fun hd => (by omega : p ≠ 3)
    ((hp.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow hd)).resolve_left (by decide)).symm
  have hh := large_pair_sizes (Q:=3^(k+1)*p^j) (T:=p^m) hp5 hq2
    (by rwa [mul_assoc,← pow_succ]) (by rwa [mul_assoc,← pow_succ])
  rw [mul_assoc (3^(k+1)) (p^j),← pow_succ] at hh
  obtain ⟨hq,hq',hd,hl,hs,he1⟩ := hh
  refine two_term_window (by positivity) h3
    (show p^m*p^(j+1) = p^(j+1+m) by rw [← pow_add,add_comm])
    (show p^(m+1)*p^j = p^(j+1+m) by rw [← pow_add,show m+1+j=j+1+m by omega])
    (Or.inl ⟨rfl,rfl⟩) (min_eq_left (by rw [pow_succ p m];exact he1))
    hq hq' hd hl (by rw [pow_succ p j,mul_assoc]) hc hp5 hq2 (((by decide : Odd 3).pow).mul (hp.odd_of_ne_two (by omega)).pow) hs ?_ he
  intro x y heq hx hx'
  have hy : y ≠ p^(j+1) := by
    intro h
    apply hx
    apply Nat.mul_right_cancel (by positivity : 0 < p^(j+1))
    rw [← h,heq,h,← pow_add,add_comm m]
  have hy' : y ≠ p^j := by
    intro h
    apply hx'
    apply Nat.mul_right_cancel (by positivity : 0 < p^j)
    rw [← h,heq,h,← pow_add,show m+1+j=j+1+m by omega]
  have hv := near_rest hp (by omega) (by positivity : 0 < 3^(k+1)) (by decide : 0 < 1)
    ((mul_comm y x).trans heq) hy hy' (by simpa only [one_mul] using ht)
  rwa [one_mul] at hv
#print axioms size_right
