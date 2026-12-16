import Gaps
open OMA.S_oeis_a259899 Filter
namespace HeightSwitch.Gaps
noncomputable section

def Dense (s : ℝ) (N C : ℕ) :=
  ∀ M : ℕ, N ≤ M → ∃ n : ℕ, M ≤ n ∧ n ≤ C*M ∧ Bad s n

lemma choose_scale {N C d : ℕ} {e : ℝ} (hc : 1 ≤ C) (he : 0 < e)
    (h₁ : 10*(C:ℝ)^2*(N+1:ℝ)*e < 1) (h₂ : 100*(C:ℝ)^4*d*e < 1) :
    ∃ M : ℕ, N ≤ M ∧ 10*(C:ℝ)^2*d < (M:ℝ) ∧
      1 ≤ 10*(C:ℝ)^2*M*e ∧ 10*(C:ℝ)^2*M*e < 2 := by
  have hC : (0:ℝ) < C := by exact_mod_cast (show 0 < C from hc)
  let w := 10*(C:ℝ)^2*e
  have hw : 0 < w := by unfold w; positivity
  let M := ⌈1/w⌉₊
  have hl : 1 ≤ M*w := (div_le_iff₀ hw).mp (Nat.le_ceil _)
  have hu : M*w < 1+w := by
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/w)) hw
    rwa [add_mul, div_mul_cancel₀ _ hw.ne', one_mul] at h
  have hN : (N:ℝ)+1 < M := by
    apply lt_of_mul_lt_mul_right _ hw.le
    unfold w at *
    linarith only [h₁,hl]
  have ht : 10*(C:ℝ)^2*d < (M:ℝ) := by
    apply lt_of_mul_lt_mul_right _ hw.le
    unfold w at *
    linarith only [h₂,hl]
  have ha : (N:ℝ) ≤ M := by linarith
  refine ⟨M,by exact_mod_cast ha,ht,?_⟩
  have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hw.le
  unfold w at *
  constructor <;> linarith only [hl,hu,h₁,h0]

lemma integer_separation {s : ℝ} {u v d : ℕ} {p : ℤ}
    (h : |(d:ℝ)*(R s u - R s v)| < 0.2)
    (h' : |((v:ℝ)-u)*(d*s-p)| < 0.5) :
    (d:ℝ)*(R s u - R s v) = ((v:ℝ)-u)*(d*s-p) := by
  let b : ℤ := d*(A u-A v) + (v-u:ℤ)*p
  have he : (d:ℝ)*(R s u - R s v)-((v:ℝ)-u)*(d*s-p) = (b:ℝ) := by
    unfold R b
    push_cast
    ring
  have hb : |(b:ℝ)| < 1 := by
    rw [← he]
    exact (abs_sub _ _).trans_lt (by linarith only [h,h'])
  have hh : |b| < 1 := by exact_mod_cast hb
  rw [abs_lt] at hh
  apply sub_eq_zero.mp
  rw [he]
  exact_mod_cast (show b = 0 by omega)

variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

lemma rational_finite (hi : ¬ Irrational (K^2)) :
    ∀ᶠ n : ℕ in atTop, ¬ Bad (K^2) n := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (tendsto_atTop.mp (rational_grid hk hm hi) 0.18)
  filter_upwards [mode_unbounded.eventually (eventually_ge_atTop (M+1))] with n h
  intro hn
  have ht := mt (Local.pass_iff hn.1 _).mpr hn.2
  have hu := (Isolation.miss_position hk hm hn.1 ht).1.2
  exact hu.not_ge (hM _ (by omega))

lemma dense_irrational {N C : ℕ} (h : Dense (K^2) N C) : Irrational (K^2) := by
  by_contra hi
  obtain ⟨M,hM⟩ := eventually_atTop.mp (rational_finite hk hm hi)
  obtain ⟨i,hi,_,hb⟩ := h (M+N) (by omega)
  exact hM i (by omega) hb

lemma scale_forbidden {C M u v d : ℕ} {p : ℤ} (hc : 1 ≤ C)
    (hu : Bad (K^2) u) (hv : Bad (K^2) v)
    (hu' : M ≤ u) (hv' : 2*u ≤ v) (hv'' : v ≤ 2*C^2*M)
    (ht : 10*(C:ℝ)^2*d < (M:ℝ))
    (hl : 1 ≤ 10*(C:ℝ)^2*M*|(d:ℝ)*K^2-p|)
    (hh : 10*(C:ℝ)^2*M*|(d:ℝ)*K^2-p| < 2) : False := by
  let W := 10*(C:ℝ)^2
  have hW : 10 ≤ W := by
    unfold W
    have hC : (1:ℝ) ≤ C := by exact_mod_cast hc
    nlinarith
  have h₁ : ∀ k : ℕ, M ≤ k → Bad (K^2) k →
      0 ≤ W*(d*R (K^2) k) ∧ W*(d*R (K^2) k) < 0.105 := by
    intro k h h'
    obtain ⟨ha,hb⟩ := bad_residual hk hm h'
    have hk' : W*d < k := ht.trans_le (by exact_mod_cast h)
    rw [← mul_assoc]
    exact ⟨mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) ha.le,
      (mul_lt_mul_of_pos_right hk' ha).trans hb⟩
  have h₂ : W * |(d:ℝ)*(R (K^2) u - R (K^2) v)| < 0.105 := by
    rw [← abs_of_pos (show 0 < W by linarith), ← abs_mul,abs_lt]
    constructor <;> linarith only [h₁ u hu' hu,h₁ v (by omega) hv]
  have h₃ : (M:ℝ) ≤ (v:ℝ)-u := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show M+u ≤ v by omega)
  have h₄ : (v:ℝ)-u ≤ 2*C^2*M := (sub_le_self _ (Nat.cast_nonneg _)).trans
    (by exact_mod_cast hv'')
  have h₅ : 1 ≤ W * |((v:ℝ)-u)*(d*K^2-p)| ∧ |((v:ℝ)-u)*(d*K^2-p)| < 0.5 := by
    rw [abs_mul,abs_of_nonneg ((Nat.cast_nonneg _).trans h₃)]
    constructor
    · rw [← mul_assoc]
      exact le_trans hl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h₃ (by positivity)) (abs_nonneg _))
    · linarith only [hh,mul_le_mul_of_nonneg_right h₄ (abs_nonneg ((d:ℝ)*K^2-p))]
  have h₆ : |(d:ℝ)*(R (K^2) u - R (K^2) v)| < 0.2 := by
    linarith only [h₂,mul_le_mul_of_nonneg_right hW
      (abs_nonneg ((d:ℝ)*(R (K^2) u - R (K^2) v)))]
  rw [integer_separation h₆ h₅.2] at h₂
  linarith only [h₂,h₅.1]

lemma no_small_approx {N C d : ℕ} {p : ℤ} (hc : 1 ≤ C)
    (h : Dense (K^2) N C) (hd : 0 < d)
    (h₁ : 10*(C:ℝ)^2*(N+1:ℝ)*|(d:ℝ)*K^2-p| < 1)
    (h₂ : 100*(C:ℝ)^4*d*|(d:ℝ)*K^2-p| < 1) : False := by
  have he := abs_pos.mpr (sub_ne_zero.mpr
    (((dense_irrational hk hm h).natCast_mul hd.ne').ne_int p))
  obtain ⟨M,hM,ht,hl,hh⟩ := choose_scale hc he h₁ h₂
  obtain ⟨u,hu,hu',bu⟩ := h M hM
  have hv : M ≤ C*M := Nat.le_mul_of_pos_left M hc
  obtain ⟨v,hv',hv'',bv⟩ := h (2*(C*M)) (by omega)
  rw [show C*(2*(C*M)) = 2*C^2*M by ring] at hv''
  exact scale_forbidden hk hm hc bu bv hu (by omega) hv'' ht hl hh

def BadlyApproximable (s : ℝ) :=
  ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 0 < d → ∀ p : ℤ, c ≤ (d:ℝ)*|(d:ℝ)*s-p|

theorem bounded_type {N C : ℕ} (hc : 1 ≤ C) (h : Dense (K^2) N C) :
    BadlyApproximable (K^2) := by
  have hC : (1:ℝ) ≤ C := by exact_mod_cast hc
  let W := 100*(C:ℝ)^4*(N+1:ℝ)
  have hp : 0 < W := by unfold W; positivity
  refine ⟨1/W,by positivity,?_⟩
  intro d hd p
  rw [div_le_iff₀ hp]
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  by_contra! he
  apply no_small_approx hk hm (p := p) hc h hd
  · have hC' : 10*(C:ℝ)^2 ≤ 100*(C:ℝ)^4 := by
      have hl := pow_le_pow_right₀ hC (by decide : 2 ≤ 4)
      linarith [sq_nonneg (C:ℝ)]
    have hL : 10*(C:ℝ)^2*((N:ℝ)+1) ≤ (d:ℝ)*W := by
      refine le_trans (mul_le_mul_of_nonneg_right hC' (by positivity)) ?_
      exact le_mul_of_one_le_left hp.le hd'
    linarith only [he,mul_le_mul_of_nonneg_right hL (abs_nonneg ((d:ℝ)*K^2-p))]
  · have hL : 100*(C:ℝ)^4 ≤ W := by
      unfold W
      exact le_mul_of_one_le_right (by positivity) (by simp)
    linarith only [he,mul_le_mul_of_nonneg_right hL
      (show 0 ≤ (d:ℝ)*|(d:ℝ)*K^2-p| by positivity)]

theorem multiplicative_gap {N C i j : ℕ} (hc : 1 ≤ C) (h : Dense (K^2) N C)
    (hi : Bad (K^2) i) (hj : Bad (K^2) j) (hij : i < j)
    (hi' : 2*C^2*(N+1) ≤ i) : 9*i < 100*C^4*(j-i) := by
  let d := j-i
  let p := A j-A i
  have hd : 0 < d := by unfold d; omega
  have he : (d:ℝ)*K^2-p = R (K^2) i - R (K^2) j := by
    unfold R d p
    rw [Nat.cast_sub hij.le]
    push_cast
    ring
  have he' : (i:ℝ)*|(d:ℝ)*K^2-p| < 0.105 := by
    rw [he,← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) i),← abs_mul,abs_lt]
    obtain ⟨ha,hb⟩ := bad_residual hk hm hi
    obtain ⟨hu,hv⟩ := bad_residual hk hm hj
    have hl : (i:ℝ) < j := by exact_mod_cast hij
    constructor <;> linarith only [hb,hv,mul_lt_mul_of_pos_right hl hu,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hu.le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) i) ha.le]
  by_contra! hh
  apply no_small_approx hk hm (p := p) hc h hd
  · have h₁ : 2*(C:ℝ)^2*(N+1:ℝ) ≤ i := by exact_mod_cast hi'
    linarith only [he',mul_le_mul_of_nonneg_right h₁ (abs_nonneg ((d:ℝ)*K^2-p))]
  · have h₂ : 100*(C:ℝ)^4*d ≤ 9*i := by exact_mod_cast hh
    linarith only [he',mul_le_mul_of_nonneg_right h₂ (abs_nonneg ((d:ℝ)*K^2-p))]

theorem gap_alternative (C : ℕ) (hc : 1 ≤ C) :
    (∀ N : ℕ, ∃ M : ℕ, N ≤ M ∧ 1 ≤ M ∧
      ∀ n : ℕ, M ≤ n → n ≤ C*M → Local.Pass n (guess (K^2) n)) ∨
    (BadlyApproximable (K^2) ∧ ∃ L : ℕ, ∀ i j : ℕ, L ≤ i → i < j →
      Bad (K^2) i → Bad (K^2) j → 9*i < 100*C^4*(j-i)) := by
  by_cases h : ∃ N, Dense (K^2) N C
  · obtain ⟨N,h⟩ := h
    exact .inr ⟨bounded_type hk hm hc h, _, fun _ _ hi hij bi bj =>
      multiplicative_gap hk hm hc h bi bj hij hi⟩
  · left
    intro N
    have hn : ¬ Dense (K^2) (N+1) C := fun hh => h ⟨_,hh⟩
    unfold Dense Bad at hn
    push Not at hn
    obtain ⟨M,hM,ht⟩ := hn
    exact ⟨M,by omega,by omega,fun n hu hv => ht n hu hv (by omega)⟩
end
end HeightSwitch.Gaps
