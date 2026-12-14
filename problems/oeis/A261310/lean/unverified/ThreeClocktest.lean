import EarlyCount
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

structure TrioCycle (b n p q r : ℕ) : Prop where
  chain : Cycle b n
  bad : ¬(X n).Prime
  support : bases b n = {p,q,r}
  pq : p < q
  qr : q < r

namespace Cycle
variable (h : Cycle b n)
include h

theorem three_duration (hc : ¬(X n).Prime) (hs : (bases b n).card ≤ 3) :
    b+2^161 < prevJump b n n := by
  let m := tenth b
  have hl := h.log_lower hc
  have hv := (tenth_root b m hl rfl).2
  have hu := (tenth_pow b m hl rfl).1
  have hb := h.final_post hc
  have hh := h.previous_value h.lt le_rfl
  rw [h.stop,gapTime] at hh
  by_contra! he
  let D := 2^161+11*B b
  have ht : T b n ≤ D := by unfold T D;unfold prevJump at he;omega
  have hd : D ≤ 2^(162+5*m) := by
    unfold D
    rw [pow_add] at hv ⊢
    have := Nat.one_le_pow (5*m) 2 (by decide)
    omega
  have hr : D ≤ (trioRoot m)^10 := by
    unfold trioRoot
    rw [←pow_mul]
    exact hd.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hp := h.three_drift hs (by unfold D;omega) (by unfold D;omega) ht hr
  have hm : m+1 ≤ 2^m := Nat.lt_two_pow_self
  have hf := Nat.mul_le_mul_left (2^42) (Nat.mul_le_mul hm hd)
  have hz := hp.trans_le (Nat.mul_le_mul_right _ hf)
  unfold trioRoot at hz
  rw [←pow_add,←pow_add,←pow_add] at hz
  exact hz.not_ge ((Nat.pow_le_pow_right (by decide) (by omega)).trans hu)
end Cycle

theorem as_trio {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime) (hs : (bases b n).card ≤ 3) :
    ∃ p q r, TrioCycle b n p q r := by
  have he := le_antisymm hs (h.support_three hc)
  let r := (bases b n).max' (card_pos.mp (by omega))
  have hr : r ∈ bases b n := max'_mem _ _
  obtain ⟨p,q,hp,hq⟩ := card_eq_two.mp (show ((bases b n).erase r).card=2 by
    rw [card_erase_of_mem hr,he])
  have hh (x : ℕ) (hx : x ∈ ({p,q}:Finset ℕ)) : x < r := by
    rw [←hq] at hx
    exact lt_of_le_of_ne (le_max' _ _ (mem_erase.mp hx).2) (mem_erase.mp hx).1
  have hu : bases b n = {r,p,q} := by rw [←hq,insert_erase hr]
  rcases lt_or_gt_of_ne hp with hp|hp
  · exact ⟨p,q,r,h,hc,by rw [hu];ext; simp only [mem_insert,mem_singleton];tauto,hp,hh q (by simp)⟩
  exact ⟨q,p,r,h,hc,by rw [hu];ext;simp only [mem_insert,mem_singleton];tauto,hp,hh p (by simp)⟩

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem few : (bases b n).card ≤ 3 := by
  rw [f.support]
  exact (card_insert_le _ _).trans (by have := card_insert_le q ({r}:Finset ℕ);simp at this;omega)

theorem max_lt : r < 2^47 := f.chain.three_max f.bad f.few r (by rw [f.support];simp)
theorem duration : b+2^161 < prevJump b n n := f.chain.three_duration f.bad f.few

theorem primes : (p.Prime ∧ p.Coprime 10) ∧ (q.Prime ∧ q.Coprime 10) ∧
    (r.Prime ∧ r.Coprime 10) := by
  exact ⟨bases_prime (b:=b) (n:=n) (by rw [f.support];simp),
    bases_prime (b:=b) (n:=n) (by rw [f.support];simp),
    bases_prime (b:=b) (n:=n) (by rw [f.support];simp)⟩

theorem letter (hi : i ∈ events b n) {a : ℕ} (ha : a.Prime) (hd : a ∣ g i) :
    a=p ∨ a=q ∨ a=r := by
  have hh := uses_bases hi a ha hd
  simpa [f.support] using hh

theorem least (hi : i ∈ events b n) :
    (g i).minFac=p ∨ (g i).minFac=q ∨ (g i).minFac=r :=
  f.letter hi (Nat.minFac_prime (mem_events.mp hi).2.ne') (Nat.minFac_dvd _)

theorem short_wait (hi : i ∈ events b n) : gapTime b n i ≤ r := by
  have := f.least hi
  have := f.pq
  have := f.qr
  exact (f.chain.wait_minFac hi).trans (by omega)

end TrioCycle
end ZeroSpacing

