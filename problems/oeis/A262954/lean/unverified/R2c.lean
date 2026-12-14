import R2b
open OMA.S_oeis_a262954
namespace A262954

namespace Local
open Finset Wave Sift DivSum ArithmeticFunction
noncomputable section

theorem blocked_mul {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : r.Coprime s) (n : ℕ) :
    (blocked n (r*s)).card = (blocked n r).card * (blocked n s).card := by
  rw [← card_product]
  apply card_bij (fun x _ => (x%r,x%s))
  · intro x hx
    obtain ⟨h₁,h₂⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hc).mpr (mem_filter.mp hx).2
    have ht (d : ℕ) : x%d ≡ x [MOD d] := Nat.mod_mod _ _
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hr),
      (((ht _).pow 4).mul_left 8).trans h₁⟩,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hs),
      (((ht _).pow 4).mul_left 8).trans h₂⟩⟩
  · intro x hx y hy h
    exact ((Nat.modEq_and_modEq_iff_modEq_mul (a := x) (b := y) hc).mp (Prod.mk.inj h)).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp hx).1) (mem_range.mp (mem_filter.mp hy).1)
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    obtain ⟨h₁,h₂⟩ := (Nat.chineseRemainder hc x y).property
    refine ⟨(Nat.chineseRemainder hc x y).val, mem_filter.mpr
      ⟨mem_range.mpr (Nat.chineseRemainder_lt_mul hc x y hr.ne' hs.ne'),
       (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨((h₁.pow 4).mul_left _).trans hx',
         ((h₂.pow 4).mul_left _).trans hy'⟩⟩,Prod.ext ?_ ?_⟩
    · exact Eq.trans h₁ (Nat.mod_eq_of_lt (mem_range.mp hx))
    · exact Eq.trans h₂ (Nat.mod_eq_of_lt (mem_range.mp hy))

theorem divisor_product {r s : ℕ} (hc : r.Coprime s) {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ d ∈ (r*s).divisors, f d =
    ∑ x ∈ r.divisors, ∑ y ∈ s.divisors, f (x*y) := by
  rw [hc.divisors_mul,sum_map]
  exact (sum_attach _ (fun v : ℕ × ℕ => f (v.1*v.2))).trans (sum_product ..)

theorem primitive_mul {r s : ℕ} (hc : r.Coprime s) (n : ℕ) :
    primitive n (r*s) = primitive n r * primitive n s := by
  unfold primitive
  rw [divisor_product hc,sum_mul_sum]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  obtain ⟨hx,hr⟩ := Nat.mem_divisors.mp hx
  obtain ⟨hy,hs⟩ := Nat.mem_divisors.mp hy
  have hx' := Nat.pos_of_dvd_of_pos hx (Nat.pos_of_ne_zero hr)
  have hy' := Nat.pos_of_dvd_of_pos hy (Nat.pos_of_ne_zero hs)
  rw [← Nat.div_mul_div_comm hx hy, isMultiplicative_moebius.map_mul_of_coprime
    (Nat.Coprime.of_dvd (Nat.div_dvd_of_dvd hx) (Nat.div_dvd_of_dvd hy) hc),
    blocked_mul hx' hy' (Nat.Coprime.of_dvd hx hy hc)]
  push_cast
  ring


def b (n d : ℕ) : ℚ :=
  if d%2 = 1 then (chi 2 d:ℚ) * primitive n d / d else 0

@[simp] theorem blocked_one (n : ℕ) : (blocked n 1).card = 1 := by
  have h (x : ℕ) : x%1 = 0 := by omega
  simp [blocked,Nat.ModEq,h]

@[simp] theorem b_one (n : ℕ) : b n 1 = 1 := by
  simp [b,chi,valid,primitive]

theorem b_mul {r s : ℕ} (h : r.Coprime s) (n : ℕ) : b n (r*s) = b n r * b n s := by
  by_cases ho : r*s%2 = 1
  · have hr := odd_dvd ho (dvd_mul_right ..)
    have hs := odd_dvd ho (dvd_mul_left ..)
    simp only [b,if_pos ho,if_pos hr,if_pos hs,primitive_mul h,chi_mul 2 hr hs]
    push_cast
    rw [div_mul_div_comm]
    ring
  · have ht : r%2 ≠ 1 ∨ s%2 ≠ 1 := by
      rw [Nat.mul_mod] at ho
      by_contra! he
      simp [he] at ho
    rcases ht with ht|ht <;> simp [b,ho,ht]

theorem b_vanish {p n k : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (hv : ¬p ∣ 8*n+1)
    (hk : 0 < k) : b n (p^(k+1)) = 0 := by
  have h := unique_lift hp h₂ hv (dvd_pow_self p hk.ne') (pow_pos hp.pos k)
  unfold b
  rw [primitive_pow hp,pow_succ,h]
  simp


theorem prev_bound {p k u : ℕ} (hp : p.Prime) (h₂ : p ≠ 2)
    (n : ℕ) (hu : 4*u ≤ k) : (blocked n (p^k)).card ≤ 4*p^(k-u) := by
  cases u with
  | zero =>
    have h : (blocked n (p^k)).card ≤ p^k := (card_filter_le ..).trans_eq (card_range _)
    rw [Nat.sub_zero]
    omega
  | succ u => exact root_bound hp h₂ n u (by omega)

theorem b_bound {p k u : ℕ} (hp : p.Prime) (h₂ : p ≠ 2)
    (n : ℕ) (hu : 4*u ≤ k) : |b n (p^(k+1))| ≤ 8/(p:ℚ)^(u+1) := by
  have h₁ := root_bound (k := k+1) hp h₂ n u (by omega)
  have h₂' := prev_bound hp h₂ n hu
  rw [Nat.add_sub_add_right] at h₁
  have hi : |primitive n (p^(k+1))| ≤ ((8*p^(k-u):ℕ):ℤ) := by
    rw [primitive_pow hp,abs_le]
    omega
  unfold b
  split
  · have hc : |(chi 2 (p^(k+1)):ℚ)| = 1 := by unfold chi; split <;> norm_num
    rw [abs_div,abs_mul,hc,one_mul,show |(↑(p^(k+1)):ℚ)| = ↑(p^(k+1):ℕ) from abs_of_nonneg (Nat.cast_nonneg _),Nat.cast_pow]
    have hp' : 0 < (p:ℚ) := by exact_mod_cast hp.pos
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h : |(primitive n (p^(k+1)):ℚ)| ≤ 8*(p:ℚ)^(k-u) := by exact_mod_cast hi
    apply le_trans (mul_le_mul_of_nonneg_right h (by positivity))
    rw [mul_assoc,← pow_add,show k-u+(u+1) = k+1 by omega]
  · positivity

theorem weighted_b {p u t : ℕ} (hp : p.Prime) (h : 32 ≤ p) (n : ℕ) (ht : t < 4) :
    (2:ℚ)^(4*u+t+1) * |b n (p^(4*u+t+1))| ≤ (1/2:ℚ)^u * (128/p) := by
  have h₁ := b_bound (k := 4*u+t) hp (by omega) n (Nat.le_add_right (4*u) t)
  have h₂ : (2:ℚ)^(4*u+t+1) ≤ 16^u * 16 := by
    rw [show (16:ℚ) = 2^4 by norm_num,← pow_mul,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h₃ : (32:ℚ) ≤ p := by exact_mod_cast h
  have h₄ : 16/(p:ℚ) ≤ 1/2 := by rw [div_le_iff₀ (by linarith)]; linarith
  apply le_trans (mul_le_mul h₂ h₁ (abs_nonneg _) (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) h₄ u) (by positivity : (0:ℚ) ≤ 128/p))
  rw [div_pow,pow_succ]
  exact le_of_eq (by ring)


theorem weighted_sum {p : ℕ} (hp : p.Prime) (h : 32 ≤ p) (n T : ℕ) :
    ∑ k ∈ range T, (2:ℚ)^(k+1) * |b n (p^(k+1))| ≤ 1024/p := by
  let f (k : ℕ) := (2:ℚ)^(k+1) * |b n (p^(k+1))|
  have ht (u : ℕ) : ∑ k ∈ range (4*u), f k + (1/2:ℚ)^u*(1024/p) ≤ 1024/p := by
    induction u with
    | zero => simp
    | succ u ih =>
      have he : ∑ t ∈ range 4, f (4*u+t) ≤ ∑ _t ∈ range 4, (1/2:ℚ)^u*(128/p) :=
        sum_le_sum fun _ ht => weighted_b hp h n (mem_range.mp ht)
      rw [mul_add,mul_one,sum_range_add,pow_succ]
      rw [sum_const,nsmul_eq_mul,card_range] at he
      push_cast at he
      simp only [div_eq_mul_inv] at he ih ⊢
      linarith
  have hs : ∑ k ∈ range T, f k ≤ ∑ k ∈ range (4*T), f k :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun _ _ _ => by unfold f; positivity)
  exact hs.trans ((le_add_of_nonneg_right (by positivity)).trans (ht T))


def ratio (n p k : ℕ) : ℚ := (blocked n (p^k)).card / ((p:ℚ)^k)
def factor (n p k : ℕ) := ∑ i ∈ range (k+1), b n (p^i)

theorem ratio_anti {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    ratio n p (k+1) ≤ ratio n p k := by
  have h₁ : (blocked n (p^(k+1))).card ≤ (blocked n (p^k)).card*p := by
    suffices h : (blocked n (p^(k+1))).card ≤ (blocked n (p^k) ×ˢ range p).card by
      simpa using h
    let d := p^k
    have hd : 0 < d := pow_pos hp.pos k
    apply card_le_card_of_injOn (fun x => (x%d,x/d))
    · intro x hx
      rw [pow_succ] at hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      have hm : x%d ≡ x [MOD d] := Nat.mod_mod ..
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd),
        ((hm.pow 4).mul_left 8).trans (he.of_dvd (dvd_mul_right ..))⟩,
        mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr (by rw [mul_comm]; exact mem_range.mp hx))⟩
    · intro x _ y _ he
      obtain ⟨h,h'⟩ := Prod.mk.inj he
      exact (Nat.mod_add_div x d).symm.trans (by rw [h,h',Nat.mod_add_div])
  have h₀ : 0 < (p:ℚ) := by exact_mod_cast hp.pos
  unfold ratio
  rw [div_le_div_iff₀ (by positivity) (by positivity),pow_succ (p:ℚ)]
  have h₂ : ((blocked n (p^(k+1))).card:ℚ) ≤ (blocked n (p^k)).card*(p:ℚ) :=
    by exact_mod_cast h₁
  exact (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans (le_of_eq (by ring))

theorem b_succ {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (n k : ℕ) :
    b n (p^(k+1)) = (chi 2 p:ℚ)^(k+1) * (ratio n p (k+1) - ratio n p k/p) := by
  have ho (i : ℕ) : p^i%2 = 1 :=
    Nat.odd_iff.mp ((Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left h₂)).pow)
  have hm (i : ℕ) : chi 2 (p^i) = (chi 2 p)^i := by
    induction i with
    | zero => simp [chi,valid]
    | succ i ih =>
      rw [pow_succ,chi_mul 2 (ho i) (hp.eq_two_or_odd.resolve_left h₂),ih,pow_succ]
  rw [b,if_pos (ho _),hm,primitive_pow hp,ratio,ratio]
  push_cast
  rw [div_div, pow_succ (p:ℚ)]
  ring


@[simp] theorem ratio_zero (n p : ℕ) : ratio n p 0 = 1 := by simp [ratio]
@[simp] theorem factor_zero (n p : ℕ) : factor n p 0 = 1 := by simp [factor]
theorem factor_succ (n p k : ℕ) :
    factor n p (k+1) = factor n p k + b n (p^(k+1)) := sum_range_succ .. 

theorem split_factor {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (hv : valid 2 p) (n k : ℕ) :
    1-1/(p:ℚ)+ratio n p (k+1) ≤ factor n p (k+1) := by
  have he : (chi 2 p:ℚ) = 1 := by simp [chi,hv]
  have hp' : 1 ≤ (p:ℚ) := by exact_mod_cast hp.pos
  induction k with
  | zero =>
    rw [factor_succ,factor_zero,b_succ hp h₂,he,ratio_zero,one_pow,one_mul]
    linarith
  | succ k ih =>
    rw [factor_succ,b_succ hp h₂,he,one_pow,one_mul]
    have h := div_le_self (show 0 ≤ ratio n p (k+1) by unfold ratio; positivity) hp'
    linarith

theorem inert_factor {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (hv : ¬valid 2 p) (n k : ℕ) :
    let A := (1+1/(p:ℚ))*(1-ratio n p 1)
    ((-1:ℚ)^(k+1) = 1 ∧ A + ratio n p (k+1) ≤ factor n p (k+1)) ∨
    ((-1:ℚ)^(k+1) = -1 ∧ A + ratio n p (k+1)/p ≤ factor n p (k+1)) := by
  have he : (chi 2 p:ℚ) = -1 := by simp [chi,hv]
  dsimp only
  induction k with
  | zero =>
    right
    rw [factor_succ,factor_zero,b_succ hp h₂,he,ratio_zero]
    refine ⟨by norm_num,le_of_eq ?_⟩
    ring
  | succ k ih =>
    rw [factor_succ,b_succ hp h₂,he,pow_succ (-1:ℚ) (k+1)]
    rcases ih with ⟨h,ih⟩|⟨h,ih⟩
    · right
      rw [h,one_mul]
      refine ⟨rfl,?_⟩
      have hm := ratio_anti hp n (k+1)
      linarith [div_le_div_of_nonneg_right hm (Nat.cast_nonneg (α := ℚ) p)]
    · left
      rw [h,neg_mul_neg,one_mul]
      exact ⟨rfl,by linarith⟩


theorem factor_lower {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    1/5 ≤ factor n p k ∧ 1-4/(p:ℚ) ≤ factor n p k := by
  cases k with
  | zero =>
    rw [factor_zero]
    exact ⟨by norm_num,sub_le_self _ (by positivity)⟩
  | succ k =>
    by_cases h₂ : p = 2
    · subst p
      have h (i : ℕ) : factor n 2 i = 1 := by
        induction i with
        | zero => simp
        | succ i ih =>
          rw [factor_succ,ih]
          have he : 2^(i+1)%2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega))
          simp [b,he]
      rw [h]
      norm_num
    have h₂' : (2:ℚ) ≤ p := by exact_mod_cast hp.two_le
    have hpos : (0:ℚ) < p := by linarith
    by_cases hv : valid 2 p
    · have hs := split_factor hp h₂ hv n k
      have h₁ : 1/(p:ℚ) ≤ 1/2 := by rw [div_le_iff₀ hpos]; linarith
      have h₂ := div_le_div_of_nonneg_right (by norm_num : (1:ℚ) ≤ 4) hpos.le
      have hr : 0 ≤ ratio n p (k+1) := by unfold ratio; positivity
      constructor <;> linarith
    have h₅ : 5 ≤ p := by
      simp [valid] at hv
      have := hp.eq_two_or_odd.resolve_left h₂
      omega
    have hr : ratio n p 1 ≤ 4/(p:ℚ) := by
      have hc := root_bound (k := 1) hp h₂ n 0 (by decide)
      rw [show 1-(0+1) = 0 by decide,pow_zero,mul_one] at hc
      rw [ratio,pow_one (p:ℚ)]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hc) hpos.le
    have hc : 4/(p:ℚ) ≤ 4/5 := by
      rw [div_le_iff₀ hpos]
      linarith [show (5:ℚ) ≤ p by exact_mod_cast h₅]
    have ht := le_mul_of_one_le_left (show 0 ≤ 1 - ratio n p 1 by linarith)
      (show (1:ℚ) ≤ 1+1/p by exact le_add_of_nonneg_right (by positivity))
    have hz : 0 ≤ ratio n p (k+1) := by unfold ratio; positivity
    have hz' := div_nonneg hz hpos.le
    rcases inert_factor hp h₂ hv n k with ⟨_,h⟩|⟨_,h⟩ <;> constructor <;> linarith

end
end Local
end A262954
