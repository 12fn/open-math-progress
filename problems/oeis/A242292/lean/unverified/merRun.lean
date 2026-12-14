import Mathlib
namespace OMA.S_oeis_a242292

/-- p is a primitive prime divisor of 2^n - n: a prime dividing 2^n - n and no 2^k - k with
0 < k < n. -/
def Prim (n p : ℕ) : Prop := p.Prime ∧ p ∣ 2 ^ n - n ∧ ∀ k : ℕ, 0 < k → k < n → ¬ p ∣ 2 ^ k - k
end OMA.S_oeis_a242292

namespace PrimeCollision

open OMA.S_oeis_a242292 Finset

theorem pow_congr {x p : ℕ} (h : p ∣ 2^x - x) : x ≡ 2^x [MOD p] :=
  (Nat.modEq_iff_dvd' Nat.lt_two_pow_self.le).mpr h


def First (n m : ℕ) : Prop :=
  0 < n ∧ m ∣ 2^n-n ∧ ∀ i : ℕ, 0 < i → i < n → ¬m ∣ 2^i-i

theorem before_mersenne {r d : ℕ} (hd : 2 ≤ d) (hr : r < d) :
    2^r < mersenne d := by
  have h : 2^(r+1) ≤ 2^d := Nat.pow_le_pow_right (by decide) hr
  have h4 : 2^2 ≤ 2^d := Nat.pow_le_pow_right (by decide) hd
  rw [pow_succ] at h
  have := succ_mersenne d
  omega

theorem mer_reduce (k d : ℕ) : 2^k ≡ 2^(k%d) [MOD mersenne d] := by
  have hper : 2^d ≡ 1 [MOD mersenne d] :=
    Nat.ModEq.symm ((Nat.modEq_iff_dvd' (one_le_pow₀ (by decide : (1:ℕ) ≤ 2) : 1 ≤ 2^d)).mpr (dvd_refl _))
  conv_lhs => rw [← Nat.mod_add_div k d, pow_add, pow_mul]
  simpa only [one_pow,mul_one] using (hper.pow (k/d)).mul_left (2^(k%d))

theorem mer_iff {d k : ℕ} (hd : 2 ≤ d) (hk : k < mersenne d) :
    mersenne d ∣ 2^k-k ↔ ∃ r : ℕ, 0 < r ∧ r < d ∧ k = 2^r ∧ d ∣ 2^r-r := by
  have hd0 : 0 < d := by omega
  constructor
  · intro h
    have hr := Nat.mod_lt k hd0
    have he := ((pow_congr h).trans (mer_reduce k d)).eq_of_lt_of_lt hk (before_mersenne hd hr)
    have hh : d ∣ 2^(k%d) - k%d := by
      rw [← he]
      exact Nat.dvd_sub_mod _
    refine ⟨k%d,?_,hr,he,hh⟩
    by_contra! hle
    rw [show k%d = 0 by omega, pow_zero, Nat.sub_zero] at hh
    have := Nat.le_of_dvd (by decide : 0 < 1) hh
    omega
  · rintro ⟨r,_,hr,rfl,hh⟩
    have he : 2^r % d = r := Eq.trans (pow_congr hh).symm (Nat.mod_eq_of_lt hr)
    apply (Nat.modEq_iff_dvd' Nat.lt_two_pow_self.le).mp
    have h := mer_reduce (2^r) d
    rw [he] at h
    exact h.symm


theorem First.mersenne_first {n d : ℕ} (h : First n d) (hnd : n < d) :
    First (2^n) (mersenne d) := by
  have hn := h.1
  have hd : 2 ≤ d := by omega
  have hlt := before_mersenne hd hnd
  refine ⟨by positivity,(mer_iff hd hlt).mpr ⟨_,hn,hnd,rfl,h.2.1⟩,?_⟩
  intro k _ hk hdiv
  obtain ⟨r,hr,_,he,hrd⟩ := (mer_iff hd (hk.trans hlt)).mp hdiv
  rw [he] at hk
  exact h.2.2 _ hr ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hk) hrd

theorem mersenne_primitive {n d : ℕ} (h : First n d) (hnd : n < d)
    (hp : (mersenne d).Prime) : Prim (2^n) (mersenne d) :=
  ⟨hp,(h.mersenne_first hnd).2⟩

theorem first_of_finite {n d : ℕ} (hn : 0 < n) (hd : d ∣ 2^n-n)
    (h : ∀ k : Fin n, 0 < k.val → ¬ d ∣ 2^k.val-k.val) : First n d :=
  ⟨hn,hd,fun k hk hkn => h ⟨k,hkn⟩ hk⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mersenne_2203 : Prim (2^1277) (mersenne 2203) := by
  apply mersenne_primitive _ (by decide)
  · apply lucas_lehmer_sufficiency _ (by decide)
    norm_num
  · apply first_of_finite (by decide) (by decide +kernel)
    decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mersenne_2281 : Prim (2^1277) (mersenne 2281) := by
  apply mersenne_primitive _ (by decide)
  · apply lucas_lehmer_sufficiency _ (by decide)
    norm_num
  · apply first_of_finite (by decide) (by decide +kernel)
    decide +kernel

theorem two_at_1277 :
    ∃ p q : ℕ, p < q ∧ Prim (2^1277) p ∧ Prim (2^1277) q :=
  ⟨_,_,mersenne_lt_mersenne.mpr (by decide : 2203 < 2281),mersenne_2203,mersenne_2281⟩

theorem term_mono : Monotone (fun k : ℕ => 2^k-k) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [pow_succ]
  have := Nat.lt_two_pow_self (n := n)
  omega

theorem first_large_divisor {m d : ℕ} (hm : 0 < m) (hd : d ∣ 2^m-m)
    (hlarge : 2^(m-1)-(m-1) < d) : First m d := by
  refine ⟨hm,hd,?_⟩
  intro k _ hk hd'
  have hh : 2^k-k ≤ 2^(m-1)-(m-1) := term_mono (by omega : k ≤ m-1)
  exact hlarge.not_ge ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hd').trans hh)

theorem exp_growth {m : ℕ} (hm : 4 ≤ m) : 4*m ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ]; omega

theorem first_half {m : ℕ} (hm : 4 ≤ m) (he : Even m) :
    First (2^m) (mersenne ((2^m-m)/2)) := by
  have hh := exp_growth hm
  have hd : 2 ∣ 2^m-m := Nat.dvd_sub (dvd_pow_self _ (by omega)) (even_iff_two_dvd.mp he)
  have hs : 2^(m-1)*2 = 2^m := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  exact First.mersenne_first (first_large_divisor (by omega)
    (Nat.div_dvd_of_dvd hd) (by omega)) (by omega)

theorem first_full {m : ℕ} (hm : 3 ≤ m) :
    First (2^m) (mersenne (2^m-m)) := by
  have hh : 2*m < 2^m := by
    rcases eq_or_lt_of_le hm with rfl|hlt
    · decide
    · have := exp_growth hlt; omega
  have hs : 2^(m-1)*2 = 2^m := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  exact First.mersenne_first (first_large_divisor (by omega) (dvd_refl _) (by omega)) (by omega)
#print axioms two_at_1277


