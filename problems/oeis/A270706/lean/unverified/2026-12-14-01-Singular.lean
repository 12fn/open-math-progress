import Exceptional
namespace A270706.Fine
open Finset
noncomputable section

def discr (n : ℕ) := 2*(8*n+1)*(64*(8*n+1)+27)
def secant (x y : ℤ) := 4*(y^3 + y^2*x + y*x^2 + x^3 + y^2+y*x+x^2)

lemma simple_root {n p : ℕ} {x y : ℤ} (hp : p.Prime) (hg : ¬p ∣ discr n)
    (hx : (p:ℤ) ∣ shift n x) (he : (p:ℤ) ∣ y-x) : IsCoprime (p:ℤ) (secant x y) := by
  have hp' := Nat.prime_iff_prime_int.mp hp
  apply hp'.coprime_iff_not_dvd.mpr
  intro h
  have hd : (p:ℤ) ∣ 4*x^2*(4*x+3) := by
    have h' := dvd_sub h (dvd_mul_of_dvd_left he (4*(y^2+2*x*y+3*x^2+y+2*x)))
    convert h' using 1
    all_goals first | rfl | (unfold secant; ring)
  apply hg
  rw [← Int.natCast_dvd_natCast,discr]
  push_cast
  unfold shift at hx
  rcases hp'.dvd_or_dvd hd with h1|h1
  · rcases hp'.dvd_or_dvd h1 with h2|h2
    · have h3 : (p:ℤ) ∣ 2 := hp'.dvd_of_dvd_pow (by norm_num;exact h2 : (p:ℤ) ∣ 2^2)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3 _) _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((dvd_sub_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (dvd_pow (hp'.dvd_of_dvd_pow h2) (by decide : 3 ≠ 0)) _) _)).mp hx) _) _
  apply dvd_mul_of_dvd_right
  have hz := dvd_add (dvd_mul_of_dvd_right hx (64:ℤ))
    (dvd_mul_of_dvd_left h1 (64*x^3+16*x^2-12*x+9))
  convert hz using 1
  ring

lemma lift_inj {n p k : ℕ} (hp : p.Prime) (hg : ¬p ∣ discr n) (hk : 0 < k) :
    (rootsAt n (p^k)).card ≤ (rootsAt n p).card := by
  have hp0 := hp.pos
  have hb : (p:ℤ) ∣ ↑(p^k:ℕ) := by exact_mod_cast dvd_pow_self p hk.ne'
  refine card_le_card_of_injOn (fun x => x%p) ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt x hp0),
      (same_residue (Nat.mod_modEq x p)).mpr (hb.trans (mem_filter.mp hx).2)⟩
  intro x hx y hy he
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  have hh := Nat.modEq_iff_dvd.mp (show x ≡ y [MOD p] from he)
  have hi := simple_root (y := (y:ℤ)+1) hp hg (hb.trans hx') (by simpa using hh)
  apply Nat.ModEq.eq_of_lt_of_lt _ (mem_range.mp hx) (mem_range.mp hy)
  rw [Nat.modEq_iff_dvd,Nat.cast_pow]
  apply (hi.pow_left).dvd_of_dvd_mul_right
  have h := dvd_sub hx' hy'
  rw [Nat.cast_pow,shift,shift] at h
  convert h using 1
  unfold secant;ring


lemma good_roots {n p : ℕ} (hp : p.Prime) (hg : ¬p ∣ discr n) (k : ℕ) :
    (rootsAt n (p^k)).card ≤ 4 := by
  cases k with
  | zero => simp [roots_one]
  | succ k =>
    apply (lift_inj hp hg (Nat.succ_pos k)).trans
    by_cases h : 5 ≤ p
    · exact roots_bound hp h
    exact (card_filter_le ..).trans (by rw [card_range];omega)

lemma simple_bound {n p : ℕ} (hp : p.Prime) (hg : ¬p ∣ discr n) (k : ℕ) :
    |coeffMean n (p^(k+1))| ≤ 4/(p:ℝ)^(k+1) := by
  rw [coeffMean,abs_div,Nat.abs_cast,abs_mul,Nat.cast_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh (k : ℕ) : ((rootsAt n (p^k)).card:ℝ) ≤ 4 := by exact_mod_cast good_roots hp hg k
  refine (mul_le_of_le_one_left (abs_nonneg _) (chi_abs _)).trans ?_
  rw [prim_step hp,abs_le]
  constructor <;> linarith [hh k,hh (k+1),Nat.cast_nonneg (α := ℝ) (rootsAt n (p^k)).card,
    Nat.cast_nonneg (α := ℝ) (rootsAt n (p^(k+1))).card]

open Real Moment

lemma coarse_bound {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    |coeffMean n (p^(k+1))| ≤ 16/(p:ℝ) ∧
    |coeffMean n (p^(k+1))| ≤ 16/((p:ℝ)^(k+1))^(1/10:ℝ) := by
  rw [mean_step hp,abs_mul,abs_pow]
  by_cases he : p = 2
  · subst p; norm_num [chi]; positivity
  have hp0 := hp.pos
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp0
  have h1 := prob_nonneg n p (k+1)
  have h2 : 0 ≤ prob n p k/p := div_nonneg (prob_nonneg ..) (by positivity)
  have h3 : prob n p k/p ≤ 16/(p:ℝ) := div_le_div_of_nonneg_right
    (by linarith [prob_one n p k]) (by positivity)
  have h4 : prob n p k/p ≤ 16/((p:ℝ)^(k+1))^(1/10:ℝ) := by
    rw [pow_succ,Real.mul_rpow (by positivity) (by positivity),←div_div]
    apply le_trans (div_le_div_of_nonneg_right (prob_raw hp he n k) (by positivity : 0 ≤ (p:ℝ)))
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact Real.rpow_le_self_of_one_le hp' (by norm_num)
  constructor
  · apply (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (chi_abs p))).trans
    rw [abs_le]; constructor <;> linarith [prob_simple hp n k]
  · apply (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (chi_abs p))).trans
    rw [abs_le]; constructor <;> linarith [prob_raw hp he n (k+1)]

end
end A270706.Fine
