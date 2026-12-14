import R96
namespace A239428.Search
open OMA.S_oeis_a239428
open Triple (order order_tends)
open Finset Filter

theorem square_index {n r : ℕ} (hr : 0 < order r)
    (hn : n ≤ 4*intervalCount n * order n) (hs : n ≤ (intervalCount n)^2)
    (hp : intervalCount n ≤ 4*r^2) : n ≤ 192*r^2*order r := by
  have ht : n ≤ 2^(4+(order r+1)*4) := by
    have hu : r ≤ 2^(order r+1) := (Nat.lt_pow_succ_log_self (by decide) _).le
    apply le_trans (hs.trans (Nat.pow_le_pow_left
      (hp.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hu 2))) 2))
    rw [pow_add (2:ℕ) 4,pow_mul]
    exact le_of_eq (by ring)
  have hb := Nat.log_mono_right (b := 2) ht
  rw [Nat.log_pow (by decide)] at hb
  have hm : order n ≤ 12*order r := by unfold order at *;omega
  exact hn.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) hm).trans (by exact le_of_eq (by ring)))

theorem growth_clash {r n k C D : ℕ} (hr : 0 < r) (ho : 192*D^2*C^2 < order r)
    (hn : n ≤ 192*r^2*order r) (hk : k ≤ C*n.sqrt) (hg : order r*r ≤ D*k) :
    False := by
  have ht : k^2 ≤ C^2*n := by
    apply le_trans (Nat.pow_le_pow_left hk 2)
    rw [mul_pow,pow_two n.sqrt]
    exact Nat.mul_le_mul_left _ (Nat.sqrt_le _)
  have h₁ := Nat.pow_le_pow_left hg 2
  rw [mul_pow D] at h₁
  have h₂ := h₁.trans (Nat.mul_le_mul_left _ (ht.trans (Nat.mul_le_mul_left _ hn)))
  have hh : 0 < order r := by omega
  linarith only [h₂,Nat.mul_lt_mul_of_pos_right ho (show 0 < order r*r^2 by positivity)]

theorem legendre_of_sqrt (C : ℕ)
    (h : ∀ᶠ n : ℕ in atTop, ∃ k ∈ reps n, k ≤ C*n.sqrt) :
    ∀ᶠ r : ℕ in atTop, ∃ p, p.Prime ∧ r^2 < p ∧ p < (r+1)^2 := by
  obtain ⟨D,hD⟩ := distance
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and first_size)
  filter_upwards [eventually_ge_atTop N,order_tends.eventually (eventually_ge_atTop 1600),
    order_tends.eventually (eventually_gt_atTop (192*D^2*C^2)),eventually_gt_atTop 0]
    with r hn hk ho hr
  obtain ⟨n,hn',he,hf⟩ := first_hit (r^2+2*r)
  obtain ⟨⟨k,hk',hl⟩,hs,hs'⟩ := hN n (by omega)
  obtain ⟨hi,_,hp⟩ := mem_filter.mp hk'
  obtain ⟨hi,hj⟩ := mem_Icc.mp hi
  have hu := square_index (r := r) (by omega) hs hs' (by rw [he];nlinarith)
  have hh : intervalCount n < intervalCount (n-k)+r := by
    by_contra! hx
    exact growth_clash hr ho hu hl (hD n k r hk hj hx)
  have ht := hf (n-k) (by omega)
  exact ⟨_,hp,by omega,by nlinarith⟩
end A239428.Search
#print axioms A239428.Search.legendre_of_sqrt
