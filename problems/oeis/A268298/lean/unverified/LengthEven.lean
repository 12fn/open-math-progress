import LengthRange
open Finset OMA.S_oeis_a268298
namespace A268298

theorem even_length_bound {k M A B s : ℕ} (hM : 1 < M) (ho : Odd M) (h3 : ¬3 ∣ M)
    (hA : 0 < A) (hB : A ≤ B) (h : ∀ q : ℕ, q.Prime → q ∣ M → A ≤ q ∧ q ≤ B)
    (hn : M.primeFactorsList.length = 2*s+2) (hg : 9*B^s ≤ A^(s+1))
    (hc : B^(s+1) ≤ 2*A^(s+1)) (he : a (3^k*M)=1) :
    2*A^(s+2) < 3*(3^(k+1)*B^s) := by
  obtain ⟨i,j,hij,hl,hu⟩ := length_window hM ho h3 hA hB h hn.le hg he
  have hb : 0 < B := by omega
  have ht : 3 ≤ 3^(k+1) := by rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have hi : s+2 ≤ i := by
    by_contra! hh
    have hh' := Nat.pow_le_pow_right hb (by omega : i ≤ s+1)
    have := Nat.mul_le_mul ht (Nat.pow_le_pow_right hA (by omega : s+1 ≤ j))
    omega
  exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hA hi)).trans_lt
    (hl.trans_le (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (by omega)))))

theorem balanced_length {k M A B n : ℕ} (hM : 1 < M) (ho : Odd M) (h3 : ¬3 ∣ M)
    (hA : 18 ≤ A) (hB : A ≤ B) (h : ∀ q : ℕ, q.Prime → q ∣ M → A ≤ q ∧ q ≤ B)
    (hn : M.primeFactorsList.length=n) (hc : B^(n/2) ≤ 2*A^(n/2))
    (he : a (3^k*M)=1) : A^(2-n%2) < 3*3^(k+1) := by
  have ha : 0 < A := by omega
  have hb : 0 < B := by omega
  have hn0 : 0 < n := by
    by_contra! hn0
    have hnil := List.length_eq_zero_iff.mp (show M.primeFactorsList.length=0 by omega)
    have := Nat.prod_primeFactorsList (by omega : M ≠ 0)
    rw [hnil,List.prod_nil] at this;omega
  rcases Nat.even_or_odd n with hne|hne
  · obtain ⟨s,hs⟩ : ∃ s, n=2*s+2 := by obtain ⟨v,hv⟩ := hne;exact ⟨v-1,by omega⟩
    rw [show n/2=s+1 by omega] at hc
    have hcb : B^s ≤ 2*A^s := by
      rw [pow_succ,pow_succ,← mul_assoc] at hc
      exact (Nat.mul_le_mul_right_iff ha).mp ((Nat.mul_le_mul_left _ hB).trans hc)
    have hg : 9*B^s ≤ A^(s+1) := by
      rw [pow_succ];have := Nat.mul_le_mul_left (A^s) hA;omega
    have hh := even_length_bound hM ho h3 ha hB h (hn.trans hs) hg hc he
    rw [show 2-n%2=2 by omega]
    apply (Nat.mul_lt_mul_left (by positivity : 0 < 2*A^s)).mp
    rw [pow_add] at hh
    nlinarith only [hh,Nat.mul_le_mul_left (3^(k+1)) hcb]
  obtain ⟨s,hs⟩ := hne
  rw [show n/2=s by omega] at hc
  rw [show 2-n%2=1 by omega,pow_one]
  have hh := odd_length_bound hM ho h3 ha hb h (by omega : M.primeFactorsList.length=2*s+1) he
  have ht := Nat.mul_le_mul_left (A^s) hA
  have hx := pow_pos ha s
  rcases hh with ⟨_,h'⟩|⟨_,h'⟩
  · rw [pow_succ] at h';omega
  rw [pow_succ A] at h'
  apply (Nat.mul_lt_mul_left hx).mp
  nlinarith only [h',Nat.mul_le_mul_left (3^(k+1)) hc]
#print axioms balanced_length
