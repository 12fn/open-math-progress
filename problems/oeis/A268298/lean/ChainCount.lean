import PQPower
open Finset OMA.S_oeis_a268298
namespace A268298

lemma chain_injective {q x y f i j : ℕ} (hq : q.Prime)
    (hx : x=f*q^i) (hy : y=f*q^j) (hl : x<q*y) (hu : y<q*x) : x=y := by
  have hlt {a b : ℕ} (h : f*q^a<q*(f*q^b)) : a≤b := by
    by_contra! hh
    rw [mul_left_comm,← pow_succ'] at h
    exact h.not_ge (Nat.mul_le_mul_left f (Nat.pow_le_pow_right hq.pos hh))
  rw [hx,hy] at hl hu
  rw [hx,hy,le_antisymm (hlt hl) (hlt hu)]

lemma chain_count {L q r : ℕ} (hq : q.Prime) (hL : 0<L) (S : Finset ℕ)
    (hd : ∀ x ∈ S, x ∣ L*q^r) (hs : ∀ x ∈ S, ∀ y ∈ S, x < q*y) :
    S.card ≤ L.divisors.card := by
  have h (x : ℕ) (hx : x ∈ S) : ∃ f : ℕ, f ∈ L.divisors ∧ ∃ i : ℕ, x=f*q^i := by
    obtain ⟨b,c,hb,hc,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (hd x hx)
    obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hq).mp hc
    exact ⟨b,Nat.mem_divisors.mpr ⟨hb,hL.ne'⟩,j,rfl⟩
  choose! f hf hi using h
  apply Finset.card_le_card_of_injOn f hf
  intro x hx y hy he
  obtain ⟨i,hx'⟩ := hi x hx
  obtain ⟨j,hy'⟩ := hi y hy
  rw [he] at hx'
  exact chain_injective hq hx' hy' (hs x hx y hy) (hs y hy x hx)

lemma chain_triple {L q r x u v : ℕ} (hq : q.Prime) (hL : 0<L)
    (hm : u*v=L*q^r) (hx : x ∣ u*v) (hxu : x<u) (huv : u<v) (hvx : v<q*x) :
    3 ≤ L.divisors.card := by
  have hd : ∀ z ∈ ({x,u,v} : Finset ℕ), z ∣ L*q^r := by
    rw [← hm]
    simp [hx]
  have hs (z : ℕ) (hz : z ∈ ({x,u,v} : Finset ℕ)) : x≤z ∧ z≤v := by
    simp at hz;omega
  have hc := chain_count hq hL _ hd (by
    intro i hi j hj
    exact (hs i hi).2.trans_lt (hvx.trans_le (Nat.mul_le_mul_left _ (hs j hj).1)))
  simpa [hxu.ne,huv.ne,(hxu.trans huv).ne] using hc

lemma chain_four {L q r x u v y : ℕ} (hq : q.Prime) (hL : 0<L)
    (hm : u*v=L*q^r) (hxy : x*y=u*v) (hxu : x<u) (huv : u<v) (hyx : y<q*x) :
    4 ≤ L.divisors.card := by
  have hvy : v<y := by
    by_contra! h
    have := Nat.mul_lt_mul_of_lt_of_le hxu h (by omega : 0<v)
    omega
  have hd : ∀ z ∈ ({x,u,v,y} : Finset ℕ), z ∣ L*q^r := by
    rw [← hm]
    have h1 : x ∣ u*v := ⟨y,hxy.symm⟩
    have h2 : y ∣ u*v := ⟨x,hxy.symm.trans (mul_comm _ _)⟩
    simp [h1,h2]
  have hs (z : ℕ) (hz : z ∈ ({x,u,v,y} : Finset ℕ)) : x≤z ∧ z≤y := by
    simp at hz;omega
  have hc := chain_count hq hL _ hd (by
    intro i hi j hj
    exact (hs i hi).2.trans_lt (hyx.trans_le (Nat.mul_le_mul_left _ (hs j hj).1)))
  simpa [hxu.ne,huv.ne,(hxu.trans huv).ne,hvy.ne,(huv.trans hvy).ne,(hxu.trans (huv.trans hvy)).ne] using hc
