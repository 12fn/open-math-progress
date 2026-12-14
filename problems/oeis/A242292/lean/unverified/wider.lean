
def oddPart (n : ℕ) := n / 2^n.factorization 2

theorem odd_witness {n : ℕ} (hn : 0 < n) (h : ¬∃ j : ℕ, n = 2^j) :
    ∃ q : ℕ, q.Prime ∧ ¬q ∣ 2 ∧ q ∣ n := by
  by_contra! hh
  refine h ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd hn.ne' ?_⟩
  intro q hq hd
  exact ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp (by by_contra hh'; exact hh q hq hh' hd)).symm

theorem odd_transfer {n k q : ℕ} (hr : Related n k) (hq : q.Prime) (hq2 : ¬q ∣ 2)
    (hd : q ∣ k) : q ∣ n := by
  obtain ⟨_,_,a,b,e,ha,_,_,_,h⟩ := hr
  have hqk := hd.trans (dvd_pow_self k ha.ne')
  rw [h] at hqk
  rcases hq.dvd_mul.mp hqk with h1|h1
  · exact (hq2 (hq.dvd_of_dvd_pow h1)).elim
  · exact hq.dvd_of_dvd_pow h1

theorem three_scale (l : ℕ) : l*2^l ≤ 3^l := by
  by_cases hl : l < 2
  · interval_cases l <;> decide
  have hl' : 2 ≤ l := by omega
  clear hl
  induction l,hl' using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    rw [pow_succ,pow_succ 3]
    calc
      _ = ((l+1)*2)*2^l := by ring
      _ ≤ (l*3)*2^l := Nat.mul_le_mul_right _ (by omega)
      _ = l*2^l*3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih

theorem scale_from_k {n k q L : ℕ} (hr : Related n k)
    (hq : q.Prime) (hq2 : ¬q ∣ 2) (hd : q ∣ n) (hkL : k ≤ 2^L) :
    let t := k.factorization q
    let l := n.factorization q
    0 < t ∧ t < l ∧ l ≤ L ∧
    ∃ h : ℕ, h ≤ L^2 ∧ l*k = t*n+h ∧ k^l = 2^h*n^t := by
  obtain ⟨ht,htl,h,hh,h1,h2⟩ := normalize_relation hr hq hq2 hd
  let t := k.factorization q
  let l := n.factorization q
  change l*k = t*n+h at h1
  change k^l = 2^h*n^t at h2
  have hk3 := hr.1
  have hkn := hr.2.1
  have hn : 0 < n := by omega
  have hl : 0 < l := ht.trans htl
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    have : q ≠ 2 := fun he => hq2 (by rw [he])
    omega
  have hlL : l ≤ L := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    apply Nat.le_of_mul_le_mul_left _ hl
    calc
      _ ≤ 3^l := three_scale _
      _ ≤ q^l := Nat.pow_le_pow_left hq3 _
      _ ≤ n := Nat.le_of_dvd hn (Nat.ordProj_dvd _ _)
      _ ≤ t*n := Nat.le_mul_of_pos_left _ ht
      _ ≤ l*k := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ hkL
  refine ⟨ht,htl,hlL,h,?_,h1,h2⟩
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ ≤ 2^h*n^t := Nat.le_mul_of_pos_right _ (pow_pos hn t)
    _ = k^l := h2.symm
    _ ≤ (2^L)^L := (Nat.pow_le_pow_left hkL l).trans
      (Nat.pow_le_pow_right (by positivity) hlL)
    _ = _ := by rw [← pow_mul, sq]

