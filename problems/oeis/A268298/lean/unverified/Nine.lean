import Eleven
open Finset OMA.S_oeis_a268298
namespace A268298

lemma inner_prime_sum {q : ℕ} (hq : q.Prime) (t p r : ℕ) :
    interior p r t q = inner p r (t*q) 1 + inner p r t q := by
  rw [interior,prime_anti hq (fun f g => inner p r (t*g) f),mul_one]

def NineCase (p q : ℕ) : Prop :=
  (p=13 ∧ (q=2 ∨ q=5)) ∨ (p=17 ∧ (q=5 ∨ q=7 ∨ q=11 ∨ q=13))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 20000 in
lemma nine_seed {p q : ℕ} (h : NineCase p q) :
    ¬(p:ℤ)^5 ∣ interior p 3 9 q := by
  have hq : q.Prime := by
    rcases h with ⟨_,(rfl|rfl)⟩|⟨_,(rfl|rfl|rfl|rfl)⟩ <;> decide
  rw [inner_prime_sum hq]
  rcases h with ⟨rfl,(rfl|rfl)⟩|⟨rfl,(rfl|rfl|rfl|rfl)⟩ <;>
    simp only [inner,sum_range_succ,sum_range_zero,G,B,F,choose_short] <;> decide +kernel
#print axioms nine_seed

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma nine_small {p q : ℕ} (h : NineCase p q) : a (3^1*(q*p^3)) ≠ 1 := by
  have hc : 3*(3^1*(q*p^3)) ≤ 760^2 := by
    rcases h with ⟨rfl,(rfl|rfl)⟩|⟨rfl,(rfl|rfl|rfl|rfl)⟩ <;> decide
  have hn : 0 < 3^1*(q*p^3) := by
    rcases h with ⟨rfl,(rfl|rfl)⟩|⟨rfl,(rfl|rfl|rfl|rfl)⟩ <;> decide
  rw [coefficient_eq hn hc]
  rcases h with ⟨rfl,(rfl|rfl)⟩|⟨rfl,(rfl|rfl|rfl|rfl)⟩ <;> decide +kernel
#print axioms nine_small

lemma prime_persist {k p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hq3 : q ≠ 3)
    (htp : 3^(k+1) < p) (hqp : q < p) (hd : ¬p ∣ 3^(k+1)*q-1)
    (hn : ¬(p:ℤ)^(r+2) ∣ interior p r (3^(k+1)) q) (i : ℕ) :
    a (3^k*(q*p^(r+2*i+2))) ≠ 1 := by
  let t : ℕ := 3^(k+1)
  have ht : 2 < t := by dsimp [t];rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  have ht' : t < p := htp
  have h3 : ¬3 ∣ q*p^(r+2*i+2) := by
    intro h
    rcases Nat.prime_three.dvd_or_dvd h with h|h
    · exact hq3 ((hq.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
    exact (by omega : p ≠ 3) ((hp.eq_one_or_self_of_dvd 3
      (Nat.prime_three.dvd_of_dvd_pow h)).resolve_left (by decide)).symm
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hh := split_boundary (k:=k) hp ((Nat.coprime_primes hq hp).mpr hqp.ne)
    hq.pos (r+2*i) h3
  have h1 := prime_edge hp hq ht ht' hqp (by omega : 2 ≤ r+2*i+2)
  have h2 := F_mod hp (dvd_refl (p^(r+2*i+2))) (by positivity) (by nlinarith : 1 < t*q) hd
  have h3' := (h1.trans h2.neg)
  rw [neg_zero,Int.modEq_zero_iff_dvd] at h3'
  intro he
  rw [he,sub_self] at hh
  apply interior_persist hp (by positivity) q le_rfl hn i
  rw [eq_neg_of_add_eq_zero_left hh.symm,dvd_neg]
  exact (pow_dvd_pow _ (by omega : r+2+i ≤ r+2*i+2)).trans h3'

lemma nine_later {p q s : ℕ} (hp : p.Prime) (hq : q.Prime) (h : NineCase p q) (hs : 0 < s) :
    a (3^1*(q*p^(2*s+1))) ≠ 1 := by
  by_cases h1 : s=1
  · rw [h1];exact nine_small h
  have hu : q ≠ 3 ∧ 9 < p ∧ q < p ∧ ¬ p ∣ 9*q-1 := by
    rcases h with ⟨rfl,(rfl|rfl)⟩|⟨rfl,(rfl|rfl|rfl|rfl)⟩ <;> decide
  rw [show 2*s+1=3+2*(s-2)+2 by omega]
  exact prime_persist (k:=1) hp hq hu.1 hu.2.1 hu.2.2.1 hu.2.2.2 (nine_seed h) (s-2)

lemma nine_seven {p q : ℕ} (h0 : (p=7 ∧ (q=2 ∨ q=5)) ∨ (p=5 ∧ q=2)) (r : ℕ) (hr : 2 ≤ r) : a (3^1*(q*p^r)) ≠ 1 := by
  have h1 : ¬(p:ℤ)^2 ∣ interior p 0 9 q ∧ ¬(p:ℤ)^3 ∣ interior p 1 9 q := by
    have hq : q.Prime := by rcases h0 with ⟨_,(rfl|rfl)⟩|⟨_,rfl⟩ <;> decide
    rw [inner_prime_sum hq,inner_prime_sum hq]
    rcases h0 with ⟨rfl,(rfl|rfl)⟩|⟨rfl,rfl⟩ <;>
      simp only [inner,sum_range_succ,sum_range_zero,G,B,F,choose_short] <;> decide +kernel
  have h2 : p.Prime ∧ p ≠ 3 ∧ q.Coprime p ∧ 0 < q ∧ ¬3 ∣ q ∧ 9*q ≤ p^2 := by
    rcases h0 with ⟨rfl,(rfl|rfl)⟩|⟨rfl,rfl⟩ <;> decide
  obtain ⟨hp,hp3,hc,hq,hq3,hle⟩ := h2
  by_cases h : r < 4
  · have hp0 := hp.pos
    rw [coefficient_eq (b:=125) (by positivity)
      (by interval_cases r <;> rcases h0 with ⟨rfl,(rfl|rfl)⟩|⟨rfl,rfl⟩ <;> decide)]
    interval_cases r <;> rcases h0 with ⟨rfl,(rfl|rfl)⟩|⟨rfl,rfl⟩ <;> decide +kernel
  rcases Nat.even_or_odd r with ⟨i,hi⟩|⟨i,hi⟩
  · rw [show r=0+2*(i-1)+2 by omega]
    exact mixed_later (k:=1) (r:=0) (b:=2) (m:=1) hp hp3 hc hq hq3 hle
      (by decide) (by decide) h1.1 (i-1) (by omega)
  rw [show r=1+2*(i-1)+2 by omega]
  exact mixed_later (k:=1) (r:=1) (b:=2) (m:=2) hp hp3 hc hq hq3 hle
    (by decide) (by decide) h1.2 (i-1) (by omega)
#print axioms nine_later
#print axioms nine_seven
