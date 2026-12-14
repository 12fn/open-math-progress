import ChainRange
open Finset OMA.S_oeis_a268298
namespace A268298

theorem chain_length_neg {k L r A B s : ℕ} (ho : Odd L) (h3 : ¬3 ∣ L*2^(r+1))
    (hB : 0 < B) (h : ∀ q : ℕ, q.Prime → q ∣ L → A ≤ q ∧ q ≤ B)
    (hn : L.primeFactorsList.length=2*(s+1))
    (hgap : 2*(2^(r+1)*(3^(k+1)*B^s))+2 ≤ A^(s+1))
    (hl : 5*B^(s+1) ≤ 3^(k+1)*A^(s+1)*2^r)
    (hu : B^(s+1)*2^(r+1) < 4*(3^(k+1)*A^(s+1))) :
    a (3^k*(L*2^(r+1))) ≠ 1 := by
  apply chain_length (c:=-1) ho h3 (by omega) hB (by decide) h hn hgap
  intro f g hf hg h1 h2 h3 h4
  have ht : 3 ≤ 3^(k+1) := by rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have hh := Nat.mul_le_mul_left (3^(k+1)) h3
  apply chain_mass_neg (by omega) (((by decide : Odd 3).pow).mul hg)
    (ht.trans (Nat.le_mul_of_pos_right _ hg.pos))
  · exact (Nat.mul_le_mul_left _ h2).trans (hl.trans (Nat.mul_le_mul_right _ hh))
  exact (Nat.mul_le_mul_right _ h2).trans_lt (hu.trans_le (Nat.mul_le_mul_left _ hh))

theorem chain_length_pos {L A B s : ℕ} (ho : Odd L) (h3 : ¬3 ∣ L*2)
    (hB : 0 < B) (h : ∀ q : ℕ, q.Prime → q ∣ L → A ≤ q ∧ q ≤ B)
    (hn : L.primeFactorsList.length=2*(s+1))
    (hgap : 12*B^s+2 ≤ A^(s+1)) (ha : 15 ≤ A^(s+1))
    (hl : 3*B^(s+1) ≤ 4*A^(s+1)) : a (L*2) ≠ 1 := by
  rw [← one_mul (L*2)]
  apply chain_length (k:=0) (r:=1) (c:=1) ho h3 (by decide) hB (by decide) h hn (by norm_num;omega)
  intro f g hf hg h1 h2 h3 h4
  norm_num only [Nat.reduceAdd,pow_one]
  exact chain_mass_pos (by omega) (by omega) hf (by omega) (by omega)
#print axioms chain_length_neg
#print axioms chain_length_pos
