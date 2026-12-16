import BlockFinish
open Finset OMA.S_oeis_a268298
namespace A268298

lemma null_shift {x y b m : ℕ} (hx : 0 < x) (hy : 1 < y)
    (hd : 3^(b+m) ∣ x) (hn : ¬3^(b+1) ∣ y-1)
    (hz : (3:ℤ) ∣ F (x-1) (y-1)) :
    (3:ℤ)^(m+1) ∣ F x y := by
  have h : (3:ℤ)^(b+1+m) ∣ F x y * ↑(y-1) := by
    rw [F_mul hx hy,dvd_neg,show b+1+m=b+m+1 by omega,pow_succ]
    apply mul_dvd_mul (by exact_mod_cast hd : (3:ℤ)^(b+m) ∣ x)
    simpa only [F, show y-1-1=y-2 by omega] using hz
  have h' := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_mul,mul_comm,Int.natAbs_natCast,Int.natAbs_pow] at h'
  have hh := prime_split_aux Nat.prime_three (b+1) m _ _ hn h'
  apply Int.natAbs_dvd_natAbs.mp
  simpa using hh

lemma null_three {y g b m : ℕ} (hy : 1 < y) (hg : 0 < g)
    (ht : 2 < 3^(b+m))
    (h1 : 3^(b+m)*g+1 < y ∨ ¬3^b ∣ y-1 ∨
      (¬3^(b+1) ∣ y-1) ∧ (3:ℤ) ∣ F (3^(b+m)*g-1) (y-1))
    (h2 : y+1 < 3^(b+m)*g ∨ ¬3^b ∣ y+1) :
    (3:ℤ)^(m+1) ∣ G (3^(b+m)*g) y := by
  rcases h1 with h|h|⟨h,h'⟩
  · exact other_three hy hg ht (.inl h) h2
  · exact other_three hy hg ht (.inr h) h2
  have hd : 3^(b+m) ∣ 3^(b+m)*g := dvd_mul_right _ _
  have hx : 2 < 3^(b+m)*g := ht.trans_le (Nat.le_mul_of_pos_right _ hg)
  rw [G,B,if_neg hy.ne',if_neg (by omega : 3^(b+m)*g ≠ 1),sub_zero,add_zero]
  apply dvd_sub (null_shift (by omega) hy hd h h')
  rcases h2 with h|h
  · simp [F,Nat.choose_eq_zero_of_lt (by omega : y < 3^(b+m)*g-1)]
  exact choose_back Nat.prime_three hd (by omega) h
