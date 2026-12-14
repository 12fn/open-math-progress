import AnyResidue
open Finset OMA.S_oeis_a268298
namespace A268298

def pairClass (p q : ℕ) : Prop :=
  (p ≡ 1 [MOD 3] ∧ q ≡ 1 [MOD 3] ∧
    ∀ i : ℕ, 3^(i+1) ∣ p-1 ∨ 3^(i+1) ∣ q-1 → 3^(i+2) ∣ p+q-2) ∨
  (p ≡ 1 [MOD 3] ∧ q ≡ 2 [MOD 3] ∧
    ∀ i : ℕ, 3^(i+1) ∣ p-1 ∨ 3^(i+1) ∣ q+1 → 3^(i+2) ∣ p+q) ∨
  (p ≡ 2 [MOD 3] ∧ q ≡ 1 [MOD 3] ∧
    ∀ i : ℕ, 3^(i+1) ∣ q-1 ∨ 3^(i+1) ∣ p+1 → 3^(i+2) ∣ q+p)

theorem pair_upper_class {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : 5 ≤ p) (hpq : p<q) (hl : 2*(p*q)<3*3^(k+1))
    (ht : 3^(k+1)<p*q) (he : a (3^k*(p*q))=1) : pairClass p q := by
  have hm := odd_step ((by decide : Odd 3).pow)
    ((hp.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega))) ht
  have hd := pair_last_digit hp5 hpq rfl hl hm
  have hz : (p*q+1).choose (3^(k+1)) ≡ 1 [MOD 3] := by
    rcases hd with h|h
    · exact h.of_dvd (by decide)
    exact (h.of_dvd (by decide : 3 ∣ 9)).trans (by decide)
  rcases three_classes hp (by omega) with hp1|hp2 <;>
    rcases three_classes hq (by omega) with hq1|hq2
  · exact .inl ⟨hp1,hq1,pair_equal_all hp hq hp5 (by omega) hpq.ne rfl hl hm hp1 hq1 he⟩
  · exact .inr (.inl ⟨hp1,hq2,pair_mixed_all hp hq hp5 (by omega) hpq.ne rfl hl hm hp1 hq2 hz he⟩)
  · rw [mul_comm p q] at hl hm hz he
    exact .inr (.inr ⟨hp2,hq1,pair_mixed_all hq hp (by omega) hp5 hpq.ne' rfl hl hm hq1 hp2 hz he⟩)
  have h5 := Nat.mul_le_mul_right q hp5
  have hq3 : q ≤ 3^k := by rw [pow_succ'] at hl;omega
  exact (pair_two_impossible hp.one_lt hq.one_lt hp2 hq2 hd
    (upper_pair_weight_product hp hq hp5 hpq rfl rfl (by omega) hq3 hm he)).elim
#print axioms pair_upper_class
