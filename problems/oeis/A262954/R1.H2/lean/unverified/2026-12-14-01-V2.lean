import V1
open OMA.S_oeis_a262954
namespace A262954.Shorten
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open Moments (seen)
open scoped Classical
noncomputable section
variable {n H i j p q k m r a b X Y Z M N U V d s t L : ℕ} {S T : Finset ℕ}

theorem choose_power (hp : p.Prime) (hr : 1 < r) (h : p ≤ r^3) :
    ∃ k : ℕ, 0 < k ∧ r^3 ≤ (p^k)^2 ∧ (p^k)^2 ≤ r^6 := by
  have h₀ : 1 < r^3 := one_lt_pow₀ hr (by decide)
  have h₁ : ∃ k : ℕ, r^3 ≤ (p^k)^2 := by
    refine ⟨r^3,?_⟩
    exact (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp.two_le _)).trans
      (Nat.le_self_pow (by decide) _)
  have h₂ := Nat.find_spec h₁
  generalize he : Nat.find h₁ = k at h₂
  cases k with
  | zero => simp at h₂; omega
  | succ k =>
    refine ⟨k+1,by omega,h₂,?_⟩
    have ha : (p^k)^2 < r^3 := lt_of_not_ge (Nat.find_min h₁ (by omega : k < Nat.find h₁))
    rw [show 6=3*2 by decide,pow_mul r]
    cases k with
    | zero => simpa using Nat.pow_le_pow_left h 2
    | succ k =>
      have hb := Nat.pow_le_pow_left (Nat.le_self_pow (by omega : k+1 ≠ 0) p) 2
      rw [pow_succ p (k+1),mul_pow,sq (r^3)]
      exact Nat.mul_le_mul ha.le (hb.trans ha.le)

theorem Simple.roots (h : Simple n p) (hk : 0 < k) : (blocked n (p^k)).Nonempty := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h.2.2.2
  | succ k hk ih =>
    rw [pow_succ,← card_pos,Local.unique_lift h.1 h.2.1 h.2.2.1
      (dvd_pow_self _ (by omega : k ≠ 0)) (pow_pos h.1.pos _)]
    exact card_pos.mpr ih

theorem Simple.escape (h : Simple n p) (hk : 0 < k) :
    ∃ u < (p^k)^2*p, 8*u^4 ≡ 8*n+1 [MOD (p^k)^2] ∧
      ¬ 8*u^4 ≡ 8*n+1 [MOD (p^k)^2*p] := by
  let d := (p^k)^2
  have hd : p ∣ d := (dvd_pow_self p hk.ne').trans (dvd_pow_self _ (by decide : 2 ≠ 0))
  have h₀ : (blocked n d).Nonempty := by
    rw [show d=p^(k*2) from (pow_mul ..).symm];exact h.roots (by omega)
  obtain ⟨x,hx⟩ := h₀
  obtain ⟨j,_,hu⟩ := Local.simple_root h.1 h.2.1 h.2.2.1 hd hx
  obtain ⟨i,hi,hj⟩ : ∃ i < p, i ≠ j := by
    have := h.1.two_le
    by_cases hj : j=0
    · exact ⟨1,by omega,by omega⟩
    exact ⟨0,by omega,Ne.symm hj⟩
  have ht : x+d*i ≡ x [MOD d] := Nat.add_mul_mod_self_left ..
  exact ⟨x+d*i,Wave.digit_lt (mem_range.mp (mem_filter.mp hx).1) hi,
    ((ht.pow 4).mul_left 8).trans (mem_filter.mp hx).2, fun hf => hj (hu _ ⟨hi,hf⟩)⟩

end
end A262954.Shorten
