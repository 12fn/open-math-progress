import ReflectSum
open Finset OMA.S_oeis_a268298
namespace A268298


theorem reflect_congruence {p b r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 1 ≤ r) :
    F (p^(b+r)-1) (p^b) ≡ 1 [ZMOD (p:ℤ)^(r+3)] := by
  have ho : Odd (p^b) := (hp.odd_of_ne_two (by omega)).pow
  have hp0 := hp.pos
  let f := reflS (p^(b+r)) (p^b)
  have h : (∑ i ∈ Ico 1 (p^b), f i) ≡ ∑ i ∈ Ico 1 (p^b), 4*f (2*i%p^b) [ZMOD (p:ℤ)^(r+3)] := by
    apply Int.ModEq.sum
    intro i hi
    obtain ⟨hi',hb⟩ := mem_Ico.mp hi
    obtain ⟨hj,hc⟩ := mem_Ico.mp (double_Ico ho i hi)
    exact reflect_double hp hr hi' hb hj hc (by simp [Nat.ModEq])
  rw [← mul_sum,double_sum ho] at h
  unfold f at h
  rw [refl_total (by positivity) (by positivity),Int.modEq_iff_dvd] at h
  have hn : ¬(p:ℤ) ∣ 6 := by
    have hn : ¬p ∣ 6 := by
      rw [show 6=2*3 by decide,hp.dvd_mul]
      exact fun hd => hd.elim (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
        (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    exact_mod_cast hn
  symm
  rw [Int.modEq_iff_dvd]
  apply (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left _ hn
  convert! h using 1
  ring

lemma central_even_strong {p a b : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hab : b < a) :
    (p:ℤ)^b * ↑((p^a).choose (p^b)) ≡ (p:ℤ)^a [ZMOD (p:ℤ)^(a+(a-b+3))] := by
  have hp0 := hp.pos
  have ha : 0 < p^a := by positivity
  have hb : 0 < p^b := by positivity
  have hm := reflect_congruence (b:=b) hp hp5 (by omega : 1 ≤ a-b)
  have hev : Even (p^b-1) := by
    obtain ⟨v,hv⟩ := (hp.odd_of_ne_two (by omega)).pow (n:=b);exact ⟨v,by omega⟩
  rw [Nat.add_sub_of_le hab.le,F,hev.neg_one_pow,one_mul] at hm
  have h := Nat.add_one_mul_choose_eq (p^a-1) (p^b-1)
  rw [Nat.sub_add_cancel ha,Nat.sub_add_cancel hb] at h
  have hx := hm.mul_left' (c:=(p:ℤ)^a)
  rw [mul_one,← pow_add] at hx
  convert! hx using 1
  exact_mod_cast (by rw [mul_comm];exact h.symm :
    p^b * (p^a).choose (p^b) = p^a * (p^a-1).choose (p^b-1))

