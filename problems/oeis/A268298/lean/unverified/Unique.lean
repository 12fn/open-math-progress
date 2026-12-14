import Digits
open Finset OMA.S_oeis_a268298
namespace A268298

lemma front_exact_three {x g b m : ℕ} (hx : 1 < x)
    (hx' : x ≤ 3^(b+m)) (hg : ¬ 3 ∣ g) (hd : 3^b ∣ x-1) :
    ¬(3:ℤ)^(m+1) ∣ F (3^(b+m)*g) x := by
  have hg0 : 0 < g := Nat.pos_of_ne_zero (by intro h;subst g;simp at hg)
  let y := 3^(b+m)*g
  have hy : 0 < y := by unfold y;positivity
  have hu := alt_choose (d := y-1) (i := x-2) (b:=b+m) Nat.prime_three
    (by rw [Nat.sub_add_cancel hy];exact dvd_mul_right _ _) (by omega)
  intro h
  have hh := mul_dvd_mul h (show (3:ℤ)^b ∣ (↑(x-1):ℤ) by exact_mod_cast hd)
  rw [F_mul hy hx, dvd_neg,← pow_add,show m+1+b=b+m+1 by omega,pow_succ] at hh
  unfold y at hh hu
  rw [Nat.cast_mul,Nat.cast_pow,← Nat.cast_ofNat (R:=ℤ) (n:=3),mul_assoc,
    mul_dvd_mul_iff_left (by positivity : (↑(3:ℕ):ℤ)^(b+m) ≠ 0)] at hh
  have h1 := ((Nat.prime_iff_prime_int.mp Nat.prime_three).dvd_or_dvd hh).resolve_left
    (by exact_mod_cast hg)
  have hz := Int.modEq_zero_iff_dvd.mpr h1
  have hbad := hu.symm.trans hz
  exact (by decide : ¬(1:ℤ) ≡ 0 [ZMOD 3]) hbad
#print axioms front_exact_three

lemma other_three {y g b m : ℕ} (hy : 1 < y) (hg : 0 < g)
    (ht : 2 < 3^(b+m))
    (h1 : 3^(b+m)*g+1 < y ∨ ¬3^b ∣ y-1)
    (h2 : y+1 < 3^(b+m)*g ∨ ¬3^b ∣ y+1) :
    (3:ℤ)^(m+1) ∣ G (3^(b+m)*g) y := by
  have hd : 3^(b+m) ∣ 3^(b+m)*g := dvd_mul_right _ _
  have hx : 2 < 3^(b+m)*g := ht.trans_le (Nat.le_mul_of_pos_right _ hg)
  rw [G,B,if_neg hy.ne',if_neg (by omega : 3^(b+m)*g ≠ 1),sub_zero,add_zero]
  apply dvd_sub
  · rcases h1 with h|h
    · simp [F,Nat.choose_eq_zero_of_lt (by omega : 3^(b+m)*g < y-1)]
    exact choose_front Nat.prime_three hd (by omega) hy h
  · rcases h2 with h|h
    · simp [F,Nat.choose_eq_zero_of_lt (by omega : y < 3^(b+m)*g-1)]
    exact choose_back Nat.prime_three hd (by omega) h

theorem unique_three {k M x b : ℕ} (hm : 0 < M) (h3 : ¬3 ∣ M)
    (hx : x ∣ M) (hx1 : 1 < x) (hxt : x ≤ 3^(k+1))
    (hx' : x+1 < 3^(k+1)*(M/x)) (hd : 3^b ∣ x-1)
    (hu : ∀ y : ℕ, y ∣ M → 1 < y → y ≠ x →
      (3^(k+1)*(M/y)+1 < y ∨ ¬3^b ∣ y-1) ∧ (y+1 < 3^(k+1)*(M/y) ∨ ¬3^b ∣ y+1)) :
    a (3^k*M) ≠ 1 := by
  have hle : b ≤ k+1 := by
    by_contra! hn
    have hb := Nat.pow_le_pow_right (by decide : 0 < 3) hn.le
    have hl := Nat.le_of_dvd (by omega : 0 < x-1) hd
    omega
  let m := k+1-b
  have hb : b+m=k+1 := by unfold m;omega
  have ht : 2 < 3^(k+1) := by rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  have hg : ¬3 ∣ M/x := fun h => h3 (h.trans (Nat.div_dvd_of_dvd hx))
  have hmod : a (3^k*M)-1 ≡ F (3^(k+1)*(M/x)) x [ZMOD (3:ℤ)^(m+1)] := by
    rw [residual hm h3,Nat.sum_divisorsAntidiagonal (fun f g => G (3^(k+1)*g) f)]
    apply Int.ModEq.trans (b := ∑ y ∈ M.divisors,
      if y=x then F (3^(k+1)*(M/x)) x else 0)
    · apply Int.ModEq.sum
      intro y hy
      have hy0 := Nat.pos_of_mem_divisors hy
      have hdy := (Nat.mem_divisors.mp hy).1
      have hv : 0 < M/y := Nat.div_pos (Nat.le_of_dvd hm hdy) hy0
      split
      next he => rw [he,G_F hx1 hx']
      next he =>
        by_cases hy1 : y=1
        · rw [hy1,G_unit (ht.trans_le (Nat.le_mul_of_pos_right _ (by simpa [hy1] using hv)))]
        obtain ⟨h1,h2⟩ := hu y hdy (by omega) he
        rw [Int.modEq_zero_iff_dvd,← hb]
        exact other_three (by omega) hv (by rwa [hb]) (by rwa [hb]) (by rwa [hb])
    · rw [sum_ite_eq',if_pos (Nat.mem_divisors.mpr ⟨hx,hm.ne'⟩)]
  intro he
  rw [he,sub_self,← hb] at hmod
  exact front_exact_three hx1 (by rwa [hb]) hg hd (Int.modEq_zero_iff_dvd.mp hmod.symm)
#print axioms unique_three

lemma power_unique_three {k r p j b : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (ho : Odd p)
    (hj : 0 < j) (hjr : j < r) (ht : p^(r-1) < 3^(k+1)) (hm : 3^(k+1) < p^r)
    (hd : 3^b ∣ p^j-1) (he : ¬ 3^b ∣ p^r+1)
    (hu : ∀ i : ℕ, 0 < i → i < r → i ≠ j → ¬3^b ∣ p^i-1) :
    a (3^k*p^r) ≠ 1 := by
  have hp0 := hp.pos
  have h3 : ¬3 ∣ p^r := fun hh => hp3
    ((hp.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow hh)).resolve_left (by decide)).symm
  have hto : Odd (3^(k+1)) := (show Odd 3 by decide).pow
  have small (i : ℕ) (hi : i < r) : p^i+1 < 3^(k+1) := by
    have hv := Nat.pow_le_pow_right hp0 (by omega : i ≤ r-1)
    obtain ⟨v,hv'⟩ := ho.pow (n := i)
    obtain ⟨u,hu'⟩ := hto
    omega
  have high (i : ℕ) (hi : i < r) : p^i+1 < 3^(k+1)*(p^r/p^i) :=
    (small i hi).trans_le (Nat.le_mul_of_pos_right _ (Nat.div_pos
      (Nat.pow_le_pow_right hp0 hi.le) (by positivity)))
  refine unique_three (by positivity) h3 (pow_dvd_pow _ hjr.le) (one_lt_pow₀ hp.one_lt hj.ne')
    (by have := small j hjr;omega) (high j hjr) hd ?_
  intro y hy hy1 hyj
  obtain ⟨i,hir,rfl⟩ := (Nat.dvd_prime_pow hp).mp hy
  rcases hir.eq_or_lt with h|h
  · subst i
    rw [Nat.div_self (by positivity : 0 < p^r),mul_one]
    refine ⟨Or.inl ?_,Or.inr he⟩
    obtain ⟨v,hv⟩ := ho.pow (n := r)
    obtain ⟨u,hu'⟩ := hto
    omega
  have hi : 0 < i := by by_contra! hh;rw [show i=0 by omega,pow_zero] at hy1;omega
  exact ⟨Or.inr (hu _ hi h (fun h' => hyj (by rw [h']))),Or.inl (high _ h)⟩
#print axioms power_unique_three
