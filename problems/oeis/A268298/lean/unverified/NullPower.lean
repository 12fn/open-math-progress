import NullShift
open Finset OMA.S_oeis_a268298
namespace A268298

lemma null_power {p k r j b : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (ho : Odd p)
    (hj : 0 < j) (hjr : j < r) (ht : p^j < 3^(k+1)) (hd : 3^b ∣ p^j-1)
    (hu : ∀ i, 0 < i → i ≤ r → i ≠ j →
      (3^(k+1)*p^(r-i)+1 < p^i ∨ ¬3^b ∣ p^i-1 ∨
        (¬3^(b+1) ∣ p^i-1) ∧ (3:ℤ) ∣ F (3^(k+1)*p^(r-i)-1) (p^i-1)) ∧
      (p^i+1 < 3^(k+1)*p^(r-i) ∨ ¬3^b ∣ p^i+1)) :
    a (3^k*p^r) ≠ 1 := by
  have hp0 := hp.pos
  have h3 : ¬3 ∣ p := fun h => hp3 ((hp.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
  have h3' (u : ℕ) : ¬3 ∣ p^u := fun h => h3 (Nat.prime_three.dvd_of_dvd_pow h)
  have ht' : 2 < 3^(k+1) := by rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  have hx := one_lt_pow₀ hp.one_lt hj.ne'
  have hb : b ≤ k+1 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) h.le
    have := Nat.le_of_dvd (by omega : 0 < p^j-1) hd
    omega
  let m := k+1-b
  have hm : b+m=k+1 := by dsimp [m];omega
  have hj' : p^j+1 < 3^(k+1)*p^(r-j) := by
    obtain ⟨z,hz⟩ := ho.pow (n:=j)
    obtain ⟨w,hw⟩ := (show Odd 3 by decide).pow (n:=k+1)
    have := Nat.le_mul_of_pos_right (3^(k+1)) (by positivity : 0 < p^(r-j))
    omega
  have hmod : a (3^k*p^r)-1 ≡ F (3^(k+1)*p^(r-j)) (p^j) [ZMOD (3:ℤ)^(m+1)] := by
    rw [residual (by positivity) (h3' _), Nat.sum_divisorsAntidiagonal (fun x y => G (3^(k+1)*y) x),
      Nat.sum_divisors_prime_pow hp]
    apply Int.ModEq.trans (b:= ∑ i ∈ range (r+1),
      if i=j then F (3^(k+1)*p^(r-j)) (p^j) else 0)
    · apply Int.ModEq.sum
      intro i hi
      have hi' := mem_range.mp hi
      rw [Nat.pow_div (by omega : i ≤ r) hp0]
      split
      next he => rw [he,G_F hx hj']
      next he =>
        by_cases h0 : i=0
        · rw [h0,pow_zero,G_unit (ht'.trans_le (Nat.le_mul_of_pos_right _ (by positivity)))]
        obtain ⟨h1,h2⟩ := hu i (by omega) (by omega) he
        rw [Int.modEq_zero_iff_dvd,← hm]
        exact null_three (b:=b) (one_lt_pow₀ hp.one_lt h0) (by positivity)
          (by rwa [hm]) (by rwa [hm]) (by rwa [hm])
    · rw [sum_ite_eq',if_pos (mem_range.mpr (by omega : j < r+1))]
  intro he
  rw [he,sub_self,← hm] at hmod
  exact front_exact_three hx (by rw [hm];exact ht.le) (h3' _) hd (Int.modEq_zero_iff_dvd.mp hmod.symm)
