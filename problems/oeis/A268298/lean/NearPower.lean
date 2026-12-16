import Near
open Finset OMA.S_oeis_a268298
namespace A268298

lemma near_rest {p X Y A B j m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hA : 0 < A) (_hB : 0 < B) (h : X*Y=p^(j+1+m)) (hx : X ≠ p^(j+1)) (hx' : X ≠ p^j)
    (ht : B*p^m+2*p ≤ A*p^(j+1)) :
    min (A*X) (B*Y) ≤ A*p^j-2 := by
  have hp0 := hp.pos
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp (show X ∣ p^(j+1+m) from ⟨Y,h.symm⟩)
  have hi1 : i ≠ j+1 := fun e => hx (by rw [e])
  have hi2 : i ≠ j := fun e => hx' (by rw [e])
  rcases lt_or_ge i j with hlt|hge
  · apply le_trans (min_le_left _ _)
    have hh := Nat.mul_le_mul_left A (Nat.pow_le_pow_right hp0 hlt)
    rw [pow_succ,← mul_assoc] at hh
    have : 0 < A*p^i := by positivity
    have := Nat.mul_le_mul_left (A*p^i) hp5
    omega
  · apply le_trans (min_le_right _ _)
    have he : Y=p^(j+1+m-i) := by
      apply Nat.mul_left_cancel (by positivity : 0 < p^i)
      rw [h,← pow_add,Nat.add_sub_of_le hi]
    have hh := Nat.mul_le_mul_left B (Nat.pow_le_pow_right hp0 (by omega : j+1+m-i+1 ≤ m))
    rw [pow_succ,← he,← mul_assoc] at hh
    rw [pow_succ,← mul_assoc] at ht
    have hu : (B*Y+2)*p ≤ (A*p^j)*p := by rw [add_mul];omega
    have := (Nat.mul_le_mul_right_iff hp0).mp hu
    omega

lemma near_sizes {Q T p : ℕ} (hp : 5 ≤ p)
    (ht : T+2*p ≤ Q*p) (hc : Q*p+3 ≤ T+Q) :
    2 ≤ Q ∧ Q < T ∧ 2*Q ≤ Q*p ∧ T+1 < Q*p ∧ 9*Q^2 ≤ Q*p*T ∧ Q ≤ T*p := by
  have h := Nat.mul_le_mul_left Q hp
  have ht4 : 4*Q ≤ T := by omega
  exact ⟨by omega,by omega,by omega,by omega,
    by nlinarith [Nat.mul_le_mul h ht4],by nlinarith⟩

theorem near_left {p j m k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ht : 3^(k+1)*p^m+2*p ≤ p^(j+1)) (hc : p^(j+1)+3 ≤ 3^(k+1)*p^m+p^j) :
    a (3^k*p^(j+1+m)) ≠ 1 := by
  have hp0 := hp.pos
  have h3 : ¬3 ∣ p^(j+1+m) := fun hd => (by omega : p ≠ 3)
    ((hp.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow hd)).resolve_left (by decide)).symm
  have hh := near_sizes (Q:=p^j) (T:=3^(k+1)*p^m) hp5 (by rwa [← pow_succ]) (by rwa [← pow_succ])
  rw [← pow_succ] at hh
  obtain ⟨hq,hq',hd,hl,hs,he⟩ := hh
  refine near_exclude (by positivity) h3 (pow_add p (j+1) m).symm
    (show p^j*p^(m+1) = p^(j+1+m) by rw [← pow_add, show j+(m+1)=j+1+m by omega])
    (Or.inr ⟨rfl,rfl⟩) (min_eq_right (by rw [pow_succ p m,← mul_assoc];exact he))
    hq hq' hd hl hc hs ?_
  intro x y heq hx hx'
  have hv := near_rest hp hp5 (by decide : 0 < 1) (by positivity : 0 < 3^(k+1))
    heq hx hx' (by simpa only [one_mul] using ht)
  rwa [one_mul,one_mul,min_comm] at hv
#print axioms near_left

theorem near_right {p j m k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ht : p^m+2*p ≤ 3^(k+1)*p^(j+1)) (hc : 3^(k+1)*p^(j+1)+3 ≤ p^m+3^(k+1)*p^j) :
    a (3^k*p^(j+1+m)) ≠ 1 := by
  have hp0 := hp.pos
  have h3 : ¬3 ∣ p^(j+1+m) := fun hd => (by omega : p ≠ 3)
    ((hp.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow hd)).resolve_left (by decide)).symm
  have hh := near_sizes (Q:=3^(k+1)*p^j) (T:=p^m) hp5
    (by rwa [mul_assoc,← pow_succ]) (by rwa [mul_assoc,← pow_succ])
  rw [mul_assoc (3^(k+1)) (p^j),← pow_succ] at hh
  obtain ⟨hq,hq',hd,hl,hs,he⟩ := hh
  refine near_exclude (by positivity) h3
    (show p^m*p^(j+1) = p^(j+1+m) by rw [← pow_add,add_comm])
    (show p^(m+1)*p^j = p^(j+1+m) by rw [← pow_add,show m+1+j=j+1+m by omega])
    (Or.inl ⟨rfl,rfl⟩) (min_eq_left (by rw [pow_succ p m];exact he))
    hq hq' hd hl hc hs ?_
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
  have hv := near_rest hp hp5 (by positivity : 0 < 3^(k+1)) (by decide : 0 < 1)
    ((mul_comm y x).trans heq) hy hy' (by simpa only [one_mul] using ht)
  rwa [one_mul] at hv
#print axioms near_right
