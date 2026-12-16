import Finish
namespace RieselBatch

def folded (k n y : ℕ) : ℕ :=
  let a := y >>> n
  (y &&& (2^n-1)) + ((a%k) <<< n) + a/k

theorem fold_eq (k n y : ℕ) (h : 1 ≤ k*2^n) :
    folded k n y + ((y >>> n) / k) * (k * 2^n - 1) = y := by
  unfold folded
  simp only [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
  generalize ht : y / 2^n = t
  have hd := Nat.mod_add_div y (2^n)
  rw [ht] at hd
  calc
    _ = y % 2^n + (t % k + k * (t/k)) * 2^n := by
      have hu := Nat.sub_add_cancel h
      calc
        _ = y % 2^n + t%k * 2^n + t/k * ((k * 2^n - 1) + 1) := by ring
        _ = _ := by rw [hu]; ring
    _ = y := by rw [Nat.mod_add_div, mul_comm t]; exact hd

def fast (k n s : ℕ) : ℕ → ℕ
  | 0 => s
  | j+1 =>
    let y := fast k n s j
    let m := k*2^n-1
    (folded k n (y*y) + m - 2) % m

theorem fast_eq (k n s j : ℕ) (h : 3 ≤ k*2^n) :
    fast k n s j = loop (k*2^n-1) s j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [fast, loop, ih]
    generalize loop _ _ _ = x
    have hh := fold_eq k n (x*x) (by omega)
    let m := k * 2^n - 1
    let t := ((x*x) >>> n) / k
    have he : x*x + m - 2 = (folded k n (x*x) + m - 2) + t*m := by
      change folded k n (x*x) + t*m = x*x at hh
      have hm : 2 ≤ m := by unfold m; omega
      omega
    change _ = (x*x + m - 2) % m
    rw [he, Nat.add_mul_mod_self_right]

theorem fast_prime (k n t : ℕ) (hn : 2 ≤ n) (hm : 3 ≤ k*2^n)
    (ho : (k*2^n-1)%2 = 1) (hb : k*2^n-1 < (2^(n-2+1)+1)^2)
    (h : fast k n (ladder (k*2^n-1) t k 19).1 (n-2) = 0) : Success k := by
  rw [fast_eq _ _ _ _ hm] at h
  exact ⟨n, by omega, loop_prime _ _ _ (by omega) ho hb h⟩

theorem large_ok (k n t : ℕ) (hk : 1 ≤ k ∧ k < 509203) (hn : 21 ≤ n)
    (h : fast k n (ladder (k*2^n-1) t k 19).1 (n-2) = 0) : Success k := by
  have h2 : 2^21 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) hn
  have hm := Nat.mul_le_mul_right (2^n) hk.1
  have h3 : 3 ≤ k*2^n := by omega
  apply fast_prime k n t (by omega) h3 _ _ h
  · have he : 2 ∣ k*2^n :=
      dvd_mul_of_dvd_right (dvd_pow_self _ (show n ≠ 0 by omega)) _
    omega
  · have hl : k ≤ 2^(n-2) :=
      le_trans (by omega : k ≤ 2^19) (Nat.pow_le_pow_right (by decide) (by omega))
    have ha : k * 2^n ≤ (2^(n-2+1))^2 := by
      rw [← pow_mul, show (n-2+1)*2 = n-2 + n by omega, pow_add]
      exact Nat.mul_le_mul_right _ hl
    have hb := Nat.pow_le_pow_left (Nat.le_succ (2^(n-2+1))) 2
    exact lt_of_lt_of_le (by omega : k*2^n-1 < k*2^n) (ha.trans hb)

theorem by_trace (k n t : ℕ)
    (h : (1 ≤ k ∧ k < 509203) ∧ 21 ≤ n ∧
      fast k n (ladder (k*2^n-1) t k 19).1 (n-2) = 0) : Success k :=
  large_ok k n t h.1 h.2.1 h.2.2

end RieselBatch
