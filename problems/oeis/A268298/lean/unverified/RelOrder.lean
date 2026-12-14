import RelOther
open Finset OMA.S_oeis_a268298
namespace A268298


lemma rel_middle_order {p q J : ℕ} (hp : p ≡ 2 [MOD 3]) (hq : q ≡ 1 [MOD 3])
    (hJ : ¬3 ∣ J) (h : middleTest p q J) :
    q ≡ 1 [MOD 9] ∧ (∀ m : ℕ, 3^m ∣ q-1 ↔ 3^m ∣ (p-2)*(p+1)) := by
  have ha : 3 ∣ q-1 := by rw [Nat.ModEq] at hq;omega
  have hb : 9 ∣ (p-2)*(p+1) := by
    rw [Nat.ModEq] at hp
    exact mul_dvd_mul (by omega : 3 ∣ p-2) (by omega : 3 ∣ p+1)
  have hc : 3 ∣ (p-2)*(p+1) := dvd_trans (by decide : 3 ∣ 9) hb
  have hiff (m : ℕ) : 3^m ∣ q-1 ↔ 3^m ∣ (p-2)*(p+1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      cases m with
      | zero => exact iff_of_true ha hc
      | succ i =>
        constructor
        · intro hd
          have hz := dvd_mul_of_dvd_right hd J
          exact (Nat.dvd_add_right hz).mp
            (rel_middle_other hp hq hJ h i (.inl ((pow_dvd_pow 3 (Nat.le_succ _)).trans hz)))
        intro hd
        exact Nat.prime_three.prime.pow_dvd_of_dvd_mul_left _ hJ ((Nat.dvd_add_left hd).mp
          (rel_middle_other hp hq hJ h i (.inr ((pow_dvd_pow 3 (Nat.le_succ _)).trans hd))))
  have hq1 : 1 ≤ q := by rw [Nat.ModEq] at hq;omega
  exact ⟨((Nat.modEq_iff_dvd' hq1).mpr ((hiff 2).mpr hb)).symm,hiff⟩

