import WeightScale
open Finset OMA.S_oeis_a268298
namespace A268298

lemma scaled_other_three {k b g y : ℕ} {D : ℤ} (hy : 1 < y) (hg : 0 < g)
    (hd : (3:ℤ)^(b+1) ∣ D)
    (h1 : 3^(k+1)*g+1 < y ∨ ¬3^b ∣ y-1)
    (h2 : y+1 < 3^(k+1)*g ∨ ¬3^b ∣ y+1) :
    D*G (3^(k+1)*g) y ≡ 0 [ZMOD 9*↑(3^(k+1):ℕ)] := by
  rw [Int.modEq_zero_iff_dvd,Nat.cast_pow,Nat.cast_ofNat,
    show 9*(3:ℤ)^(k+1)=3^(k+3) by ring]
  rcases lt_or_ge (k+1) b with hb|hb
  · exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega : k+3 ≤ b+1)).trans hd) _
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hb
  have ht : 2 < 3^(k+1) := by rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  rw [hm] at ht h1 h2
  rw [hm]
  have hi := mul_dvd_mul hd (other_three hy hg ht h1 h2)
  rw [← pow_add,show b+1+(m+1)=k+3 by omega] at hi
  exact hi

lemma factor_weight {p d w u : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hd : 0 < d) (hd1 : 3 ∣ p^d-1) (hd2 : ∀ n : ℕ, 3 ∣ p^n-1 → d ∣ n)
    (h : u=d*3^w) : (3:ℤ)^(padicValNat 3 (p^d-1)+w+1) ∣ (p:ℤ)^(u*840)-1 := by
  have h3 : ¬3 ∣ p := fun h => hp3 ((hp.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
  have hu : 0 < u := by rw [h];positivity
  have h' := (three_period (a:=w+1) (i:=u*840) hp.one_lt h3 hd hd1 hd2 (by positivity)).mpr
    (by rw [pow_succ,← mul_assoc,← h];exact mul_dvd_mul_left _ (by decide))
  rw [← Nat.cast_pow,← Nat.cast_one (R:=ℤ),← Nat.cast_sub (Nat.one_le_pow _ p hp.pos),
    add_assoc _ w]
  exact_mod_cast h'
