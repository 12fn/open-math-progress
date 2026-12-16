import Ratio43
open Finset OMA.S_oeis_a268298
namespace A268298

lemma chain_residual {L k r : ℕ} (ho : Odd L) (h3 : ¬3 ∣ L) :
    a (3^k*(L*2^r)) - 1 =
      ∑ z ∈ L.divisorsAntidiagonal, chain r z.1 (3^(k+1)*z.2) := by
  have := ho.pos
  rw [residual (by positivity) (not_three_pow2 h3 r),
    sum_prime_factor Nat.prime_two (Nat.coprime_two_right.mpr ho) r
      (fun f g => G (3^(k+1)*g) f)]
  simp only [chain,mul_assoc]

lemma chain_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (k r : ℕ) :
    a (3^k*(p*2^r)) - 1 =
      chain r 1 (3^(k+1)*p) + chain r p (3^(k+1)) := by
  have h3 : ¬3 ∣ p := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  rw [chain_residual (hp.odd_of_ne_two hp2) h3,prime_anti hp
    (fun u v => chain r u (3^(k+1)*v)),mul_one]

lemma large_chain {L t r d P f g : ℕ} (ho : Odd L) (h3 : ¬3 ∣ L) (ht : Odd t)
    (ht3 : 3 ∣ t) (hd : 1 ≤ d) (hl : 2^(2*d+1)*(t*L) ≤ 2^r)
    (hP : P = t*(L*2^r)) (hsize : 524288 ≤ P) (he : f*g=L) :
    (∃ a, Leader P d f a (-chain r f (t*g))) ∨
      (∃ a, Leader P d (t*g) a (chain r f (t*g))) := by
  have hf : f ∣ L := ⟨g,he.symm⟩
  have hg : g ∣ L := ⟨f,by rw [mul_comm,he]⟩
  have hfo := ho.of_dvd_nat hf
  have hgo := ho.of_dvd_nat hg
  have h1 : f ≤ t*L := (Nat.le_of_dvd ho.pos hf).trans (Nat.le_mul_of_pos_left L ht.pos)
  have h2 : t*g ≤ t*L := Nat.mul_le_mul_left _ (Nat.le_of_dvd ho.pos hg)
  apply chain_leader hfo (ht.mul hgo) hd (fun h => h3 (dvd_trans h hf))
    (dvd_mul_of_dvd_left ht3 _) _ _ _ hsize
  · exact ((Nat.mul_le_mul_left _ h1).trans hl).trans
      (Nat.le_mul_of_pos_left _ (ht.mul hgo).pos)
  · exact ((Nat.mul_le_mul_left _ h2).trans hl).trans (Nat.le_mul_of_pos_left _ hfo.pos)
  rw [hP,← he];ring

theorem chain_prime_large {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hl : 24*p ≤ 2^r) (hs : 524288 ≤ 3*(p*2^r)) : a (p*2^r) ≠ 1 := by
  have h3 : ¬3 ∣ p := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have aux {f g : ℕ} := large_chain (f:=f) (g:=g) (hp.odd_of_ne_two hp2) h3 (by decide : Odd 3) (by decide)
    (by decide : 1 ≤ 1) (by norm_num;omega : 2^(2*1+1)*(3*p) ≤ 2^r) rfl hs
  have h1 := aux (one_mul p)
  have h2 := aux (mul_one p)
  rw [mul_one] at h2
  have h := chain_prime hp hp2 hp3 0 r
  simp only [pow_zero,one_mul,Nat.zero_add,pow_one] at h
  rcases h1 with ⟨x,hx⟩|⟨x,hx⟩ <;> rcases h2 with ⟨y,hy⟩|⟨y,hy⟩
  · have := hx.pos
    have := hy.pos
    omega
  · have hh := leader_triple hs hx (m:=chain r p 3) (c:=y) (by rw [mul_one];exact hy)
    omega
  · have hh := leader_triple hs hy hx
    omega
  have := hx.pos
  have := hy.pos
  omega
#print axioms chain_prime_large
