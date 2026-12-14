import Mathlib
namespace ZeroSpacing
open Finset

def level (q P d : ℕ) (f : ℕ → ℕ) (S : Finset ℕ) :=
  S.filter fun i => P ≤ q^d * f i

theorem band_aux {q P d : ℕ} (hq : 16 ≤ q) (f : ℕ → ℕ) (k t : ℕ) (S : Finset ℕ)
    (hf : P ≤ k+t) (hsmall : ∀ i ∈ S, q^(d+t)*f i < P)
    (hcard : ∀ r, 0 < r → (level q P (d+r) f S).card ≤ 64*8^r) :
    q^(d+t)*(∑ i ∈ S, f i) ≤ 1024*8^t*P := by
  induction k generalizing t S with
  | zero =>
    have hh : P ≤ q^(d+t) := by
      have hpow := Nat.pow_le_pow_left (show 2 ≤ q by omega) (d+t)
      have := Nat.lt_two_pow_self (n := d+t)
      omega
    have hs : ∑ i ∈ S, f i = 0 := by
      apply sum_eq_zero
      intro i hi
      by_contra hn
      exact not_le_of_gt (hsmall i hi) (hh.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn)))
    simp [hs]
  | succ k ih =>
    let A := level q P (d+(t+1)) f S
    let R := S \ A
    have ha : A ⊆ S := filter_subset _ _
    have hr : R ⊆ S := sdiff_subset
    have hi := ih (t+1) R (by omega) (by
      intro i h
      have he := mem_sdiff.mp h
      exact lt_of_not_ge (fun hp => he.2 (mem_filter.mpr ⟨he.1,hp⟩))) (by
      intro r h
      exact (card_le_card (filter_subset_filter _ hr)).trans (hcard r h))
    have hu : q^(d+t) * (∑ i ∈ A, f i) ≤ 64*8^(t+1)*P := by
      rw [Finset.mul_sum]
      exact (sum_le_card_nsmul _ _ _ (fun i h => (hsmall i (ha h)).le)).trans
        (by rw [smul_eq_mul]; exact Nat.mul_le_mul_right P (hcard (t+1) (by omega)))
    have he : (∑ i ∈ S, f i) = (∑ i ∈ R, f i)+(∑ i ∈ A, f i) :=
      (sum_sdiff ha).symm
    have hl : 16*(q^(d+t) * (∑ i ∈ R, f i)) ≤ 1024*8^(t+1)*P := by
      rw [← Nat.add_assoc, pow_succ', mul_assoc] at hi
      exact (Nat.mul_le_mul_right _ hq).trans hi
    rw [he, Nat.mul_add]
    rw [pow_succ] at hl hu
    nlinarith only [hu,hl]


theorem band {q P d : ℕ} (hq : 16 ≤ q) (f : ℕ → ℕ) (S : Finset ℕ)
    (hm : 1024*P < q^d * ∑ i ∈ S, f i) :
    (∃ i ∈ S, P ≤ q^d*f i) ∨ ∃ t, 0 < t ∧ 64*8^t < (level q P (d+t) f S).card := by
  by_contra! hn
  have hh := band_aux (q := q) (P := P) (d := d) hq f P 0 S le_rfl hn.1 hn.2
  simp only [pow_zero, mul_one, Nat.add_zero] at hh
  omega


theorem spread {k R : ℕ} {S : Finset ℕ} (f : ℕ → ℕ)
    (h : k < S.card) (gap : ∀ i ∈ S, ∀ j ∈ S, i < j → f i + R ≤ f j) :
    ∃ i ∈ S, ∃ j ∈ S, i ≤ j ∧ f i+k*R ≤ f j := by
  induction k generalizing S with
  | zero =>
    obtain ⟨i,hi⟩ := card_pos.mp h
    exact ⟨i,hi,i,hi,le_rfl,by simp⟩
  | succ k ih =>
    have hs := card_pos.mp (show 0 < S.card by omega)
    let m := S.max' hs
    have hm : m ∈ S := max'_mem S hs
    have hc : k < (S.erase m).card := by rw [card_erase_of_mem hm]; omega
    obtain ⟨i,hi,j,hj,hij,hf⟩ := ih hc (fun a ha b hb =>
      gap a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
    have hlt : j < m := lt_of_le_of_ne (le_max' S _ (mem_of_mem_erase hj)) (mem_erase.mp hj).1
    have := gap j (mem_of_mem_erase hj) m hm hlt
    exact ⟨i,mem_of_mem_erase hi,m,hm,by omega,by rw [Nat.succ_mul]; omega⟩

#print axioms ZeroSpacing.spread
