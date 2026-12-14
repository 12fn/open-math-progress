import Density
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem smallSet_next (n : ℕ) :
    smallSet (n+1) = if (n+1).Prime ∧ (n+1).Coprime 10
      then insert (n+1) (smallSet n) else smallSet n := by
  ext i
  split
  · rename_i h
    rw [smallSet_mem,mem_insert,smallSet_mem]
    constructor
    · rintro ⟨hi,hm⟩
      rcases eq_or_lt_of_le hi with he|he
      · exact Or.inl he
      · exact Or.inr ⟨by omega,hm⟩
    · rintro (rfl|⟨hi,hm⟩)
      · exact ⟨le_rfl,h⟩
      · exact ⟨by omega,hm⟩
  · rename_i h
    rw [smallSet_mem,smallSet_mem]
    constructor
    · rintro ⟨hi,hm⟩
      have hn : i ≠ n+1 := fun he => h (he ▸ hm)
      exact ⟨by omega,hm⟩
    · rintro ⟨hi,hm⟩
      exact ⟨by omega,hm⟩

theorem smallSet_even (n : ℕ) : smallSet (2*n+2) = smallSet (2*n+1) := by
  rw [show 2*n+2=2*n+1+1 by omega,smallSet_next,if_neg]
  rintro ⟨_,hc⟩
  have h2 : Nat.Coprime 2 10 := hc.of_dvd_left (by omega)
  exact absurd h2 (by decide)

theorem smallSet_one : smallSet 1 = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨h1,h2,_⟩ := smallSet_mem.mp hp
  exact h2.one_lt.not_ge h1


theorem sieve_square (n : ℕ) :
    sieveD (smallSet (2*n+1)) ^ 2 ≤ (2*n+1)*sieveA (smallSet (2*n+1)) ^ 2 := by
  induction n with
  | zero => simp [smallSet_one,sieveD,sieveA]
  | succ n ih =>
    rw [show 2*n.succ+1=2*n+2+1 by omega,smallSet_next,smallSet_even]
    split
    · have hn : 2*n+2+1 ∉ smallSet (2*n+1) := by rw [smallSet_mem];omega
      unfold sieveA sieveD at *
      rw [prod_insert hn,prod_insert hn,mul_pow,mul_pow]
      refine (Nat.mul_le_mul_left _ ih).trans ?_
      rw [←mul_assoc,←mul_assoc]
      apply Nat.mul_le_mul_right
      rw [show 2*n+2+1-1 = 2*n+2 by omega]
      nlinarith
    · exact ih.trans (Nat.mul_le_mul_right _ (by omega))

theorem sieve_general_ratio (R : ℕ) :
    R * sieveD (smallSet (2*R^2+1)) ≤ (2*R^2+1)*sieveA (smallSet (2*R^2+1)) := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by omega)
  rw [mul_pow,mul_pow]
  apply (Nat.mul_le_mul_left _ (sieve_square (R^2))).trans
  rw [←mul_assoc, sq (2*R^2+1)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

theorem Cycle.half_time {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime) (R : ℕ) :
    (2*R+1)*T b n+(2*R^2+1) ≤ (R+1)*X b + R*B b +
      (2*R^2+1)*2^(smallSet (2*R^2+1)).card :=
  h.time_sieve hc (sieve_general_ratio R)


theorem sieve_sqrt_bound {b R : ℕ} (hp : 13*R^2 ≤ X b) : R*B b ≤ X b := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by omega)
  rw [mul_pow]
  have hs : B b^2 ≤ 13*X b := by
    apply (Nat.le_sqrt'.mp (show B b ≤ (11*X b+10).sqrt from le_rfl)).trans
    unfold X;omega
  apply (Nat.mul_le_mul_left _ hs).trans
  rw [←mul_assoc,mul_comm _ 13,sq (X b)]
  exact Nat.mul_le_mul_right _ hp

theorem half_time_eventually (L : ℕ) : ∃ P : ℕ, ∀ b n, P ≤ X b →
    Cycle b n → ¬(X n).Prime → 2*L*T b n ≤ (L+1)*X b := by
  let H := 2*(3*L)^2+1
  refine ⟨max (13*(3*L)^2) (H*2^(smallSet H).card),?_⟩
  intro b n hp h hc
  obtain ⟨h1,h2⟩ := max_le_iff.mp hp
  have hv := h.half_time hc (3*L)
  have hu := sieve_sqrt_bound h1
  unfold H at h2
  linarith only [h2,hv,hu,Nat.zero_le (T b n),Nat.zero_le (L^2)]

end ZeroSpacing

