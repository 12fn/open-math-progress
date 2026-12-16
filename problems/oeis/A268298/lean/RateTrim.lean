import UniqueNext
open Finset OMA.S_oeis_a268298
namespace A268298


lemma choose_top_step {n k : ℕ} (hk : 0 < k) (hn : 2*k ≤ n) :
    n.choose k ≤ 2 * (n-1).choose k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.choose_succ_succ,Nat.succ_sub_one]
  have h := choose_prev_upper (by omega : 0 < i.succ) (by omega : i.succ ≤ m) (by omega : i.succ ≤ 1*(m-i.succ+1))
  rw [Nat.succ_sub_one,one_mul] at h
  omega

lemma choose_trim {n k b : ℕ} (hk : 1 < k) (hn : 2*k≤n)
    (hu : n≤6*k) (hb : b≤3) :
    n.choose k ≤ 48 * (n-b).choose (k-1) := by
  have h0 := choose_prev_lower (by omega : 0<k) (by omega : k≤n) (by omega : n-k+1≤6*k)
  have h1 := choose_top_step (by omega : 0<k-1) (by omega : 2*(k-1)≤n)
  have h2 := choose_top_step (by omega : 0<k-1) (by omega : 2*(k-1)≤n-1)
  have h3 := choose_top_step (by omega : 0<k-1) (by omega : 2*(k-1)≤n-1-1)
  have h4 := Nat.choose_le_choose (k-1) (by omega : n-1-1-1≤n-b)
  omega

lemma rate_trim {A B D b : ℕ} (ha : 0<A) (hl : 2*A≤B) (hu : B≤6*A)
    (hd : 2≤D) (hb : b≤3) :
    rateNum B ^ D ≤ (B*D+1)*48*((B*D-b).choose (A*D-1)*rateDen A B ^ D) := by
  have h1 := (rate_bin (D:=D) ha (by omega : A<B)).2
  have h2 := choose_trim (by nlinarith : 1<A*D) (by nlinarith : 2*(A*D)≤B*D)
    (by nlinarith : B*D≤6*(A*D)) hb
  rw [mul_assoc (B*D+1),← mul_assoc 48]
  exact h1.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2))

