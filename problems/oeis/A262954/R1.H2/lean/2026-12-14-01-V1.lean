import Combined
open OMA.S_oeis_a262954
namespace A262954.Shorten
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open Moments (seen)
open scoped Classical
noncomputable section
variable {n H i j p q k m r a b X Y Z M N U V d s t L : ℕ} {S T : Finset ℕ}

def Simple (n p : ℕ) := p.Prime ∧ p≠2 ∧ ¬p ∣ 8*n+1 ∧ (blocked n p).Nonempty

theorem hit (hw : (2*H)^4 ≤ n) (hi : i < H)
    (hf : ¬∃ y, P n (point n i) y) (he : s^2*t = Sift.residual n i)
    (hn : t ≤ U^2) :
    ∃ q ∈ primes U, q ∣ t := by
  have ht : 0 < t := Nat.pos_of_mul_pos_left (he.symm ▸ res_pos n i)
  obtain ⟨k,hk,hb⟩ := sf_spec ht
  have ha : (s*k)^2 * sf t = Sift.residual n i := by rw [mul_pow,mul_assoc,hk,he]
  have hpos := card_pos.mpr (reds_nonempty hw hi ha hb hf)
  have hev := reds_even hb (squarefree_residue ha).2
  obtain ⟨p,hp⟩ := card_pos.mp hpos
  obtain ⟨q,hq,hnq⟩ := exists_mem_ne (by omega : 1 < (reds (sf t)).card) p
  have sub (l : ℕ) (hl : l ∈ reds (sf t)) : l.Prime ∧ l%4=3 ∧ l ∣ t := by
    obtain ⟨hu,hm⟩ := mem_filter.mp hl
    obtain ⟨hl,hd,_⟩ := Nat.mem_primeFactors.mp hu
    exact ⟨hl,hm,hd.trans (sf_dvd ht)⟩
  obtain ⟨hp,h₁,h₂⟩ := sub _ hp
  obtain ⟨hq,h₃,h₄⟩ := sub _ hq
  by_cases h : p ≤ U
  · exact ⟨p,mem_primes.mpr ⟨hp,h₁,h⟩,h₂⟩
  by_cases h' : q ≤ U
  · exact ⟨q,mem_primes.mpr ⟨hq,h₃,h'⟩,h₄⟩
  have hc := (Nat.coprime_primes hq hp).mpr hnq
  have h₅ := Nat.le_of_dvd ht (hc.mul_dvd_of_dvd_of_dvd h₄ h₂)
  rw [sq] at hn
  exact False.elim ((Nat.mul_lt_mul_of_lt_of_lt (by omega : U < q) (by omega : U < p)).not_ge
    (h₅.trans hn))



end
end A262954.Shorten
