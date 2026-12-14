import salvage
open OMA.S_oeis_a262954
namespace A262954

namespace Repeat
open Finset Local Sift Moment DivSum
noncomputable section

theorem unramified {p n : ℕ} (hp : p.Prime) (h₂ : p ≠ 2)
    (hn : ¬ p ∣ 8*n+1) (k : ℕ) :
    (blocked n (p^(k+1))).card ≤ 4 := by
  induction k with
  | zero => simpa using root_bound (k:=1) hp h₂ n 0 (by decide)
  | succ k ih =>
    rw [pow_succ _ (k+1),unique_lift hp h₂ hn (dvd_pow_self _ (by omega)) (pow_pos hp.pos _)]
    exact ih

theorem split_root {d : ℕ} (ho : d%2=1) (n : ℕ) :
    ∃ s ∈ d.divisors, (∀ p : ℕ, p.Prime → p ∣ s → p ∣ 8*n+1) ∧
      height s*(blocked n d).card ≤ d.divisors.card^2*s := by
  induction d using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    by_cases hn : p ∣ 8*n+1
    · refine ⟨p^k,Nat.mem_divisors.mpr ⟨dvd_refl _,(pow_pos hp.pos _).ne'⟩,
        fun q hq hd => ?_,height_roots ho n⟩
      rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)]
      exact hn
    have h₁ : height 1 ≤ 1 := height_le (by decide) (by decide) (by decide)
    refine ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,(pow_pos hp.pos _).ne'⟩,
      fun q hq hd => (hq.not_dvd_one hd).elim,?_⟩
    rw [Nat.divisors_prime_pow hp,card_map,card_range,mul_one]
    cases k with
    | zero => simpa using h₁
    | succ k =>
      have := odd_dvd ho (dvd_pow_self p (Nat.succ_ne_zero k))
      exact (Nat.mul_le_mul h₁ (unramified hp (by omega) hn k)).trans
        (Nat.pow_le_pow_left (show 2 ≤ k+1+1 by omega) 2)
  | coprime a b ha hb hc ih ih' =>
    obtain ⟨s,hs,h₁,h₂⟩ := ih (odd_dvd ho (dvd_mul_right ..))
    obtain ⟨t,ht,h₃,h₄⟩ := ih' (odd_dvd ho (dvd_mul_left ..))
    have ha' : 0 < a := by omega
    have hb' : 0 < b := by omega
    have hu := (Nat.mem_divisors.mp hs).1
    have hv := (Nat.mem_divisors.mp ht).1
    refine ⟨s*t,Nat.mem_divisors.mpr ⟨mul_dvd_mul hu hv,by positivity⟩,
      fun p hp hd => (hp.dvd_mul.mp hd).elim (h₁ p hp) (h₃ p hp),?_⟩
    have h₅ := Nat.pos_of_dvd_of_pos hu ha'
    have h₆ := Nat.pos_of_dvd_of_pos hv hb'
    have h₇ := height_spec h₅
    have h₈ := height_spec h₆
    have h₉ : height (s*t) ≤ height s*height t :=
      height_le (by positivity) (Nat.mul_pos h₇.1 h₈.1) (by rw [mul_pow]; exact mul_dvd_mul h₇.2 h₈.2)
    rw [blocked_mul ha' hb' hc,hc.card_divisors_mul]
    apply (Nat.mul_le_mul_right _ h₉).trans
    rw [mul_mul_mul_comm]
    exact (Nat.mul_le_mul h₂ h₄).trans_eq (by ring)


theorem support {s M A : ℕ} (hs : 0 < s) (ha : 0 < A)
    (h : ∀ p : ℕ, p.Prime → p ∣ s → p ∣ M) :
    ∃ v : ℕ, 0 < v ∧ v^A ≤ s ∧ s ∣ (M*v)^A := by
  induction s using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    by_cases hk : k=0
    · subst k
      exact ⟨1,by simp⟩
    have hd := h p hp (dvd_pow_self _ hk)
    refine ⟨p^(k/A),pow_pos hp.pos _,?_,?_⟩
    · rw [← pow_mul]
      exact Nat.pow_le_pow_right hp.pos (Nat.div_mul_le_self ..)
    · have hv := pow_dvd_pow_of_dvd (mul_dvd_mul_right hd (p^(k/A))) A
      apply dvd_trans _ hv
      rw [← pow_succ',← pow_mul,mul_comm _ A]
      exact pow_dvd_pow _ (Nat.lt_mul_div_succ k ha).le
  | coprime a b ha' hb' hc ih ih' =>
    obtain ⟨u,hu,hu',hd⟩ := ih (by omega) (fun p hp hh => h p hp (dvd_mul_of_dvd_left hh _))
    obtain ⟨v,hv,hv',he⟩ := ih' (by omega) (fun p hp hh => h p hp (dvd_mul_of_dvd_right hh _))
    refine ⟨u*v,Nat.mul_pos hu hv,by rw [mul_pow]; exact Nat.mul_le_mul hu' hv',?_⟩
    exact hc.mul_dvd_of_dvd_of_dvd
      (hd.trans (pow_dvd_pow_of_dvd (mul_dvd_mul_left M (dvd_mul_right u v)) A))
      (he.trans (pow_dvd_pow_of_dvd (mul_dvd_mul_left M (dvd_mul_left v u)) A))

def ample (K : ℕ) := ∀ d ≤ K^10000000000000000000, (Nat.divisors d).card ≤ K

def listS (K n : ℕ) :=
  (Icc 1 K).biUnion fun v => (((8*n+1)*v)^1000000000).divisors

theorem list_size {K n : ℕ} (hk : 10 ≤ K) (hx : ample K) (hn : n < K^4860000000) :
    (listS K n).card ≤ K^2 := by
  apply card_biUnion_le.trans
  apply le_trans (b:=∑ _v ∈ Icc 1 K, K)
  · apply sum_le_sum
    intro v hv
    have hp : 0 < K := by omega
    have hh : 8*n+1 ≤ K^4860000001 := by
      rw [pow_succ]
      exact (show 8*n+1 ≤ K^4860000000*10 by omega).trans (Nat.mul_le_mul_left _ hk)
    apply hx
    apply (Nat.pow_le_pow_left (Nat.mul_le_mul hh (mem_Icc.mp hv).2) 1000000000).trans
    rw [← pow_succ,← pow_mul]
    exact Nat.pow_le_pow_right hp (by decide)
  · simp [sq]

theorem list_pos {K n s : ℕ} (hs : s ∈ listS K n) : 0 < s := by
  obtain ⟨v,_,h⟩ := mem_biUnion.mp hs
  exact Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp h).1
    (Nat.pos_of_ne_zero (Nat.mem_divisors.mp h).2)

theorem list_contains {K n s : ℕ} (hs : 0 < s) (hv : s ≤ K^1000000000)
    (h : ∀ p : ℕ, p.Prime → p ∣ s → p ∣ 8*n+1) : s ∈ listS K n := by
  obtain ⟨v,hv',he,hd⟩ := support hs (by decide : 0 < 1000000000) h
  have hv₁ : v ≤ K := le_of_not_gt fun h => (Nat.pow_lt_pow_left h
    (by decide : 1000000000 ≠ 0)).not_ge (he.trans hv)
  exact mem_biUnion.mpr ⟨v,mem_Icc.mpr ⟨hv',hv₁⟩,Nat.mem_divisors.mpr ⟨hd,by positivity⟩⟩


def budget (K n q : ℕ) := K^60 + ∑ s ∈ listS K n, if s ∣ q then s else 0

theorem root_charge {q e K : ℕ} (_hk : 0 < K) (hq : q ≤ K^1000000000)
    (ho : q%2=1) (he : e ∈ q.divisors) (n : ℕ) :
    K^12 * (blocked n e).card ≤ budget K n q * q.divisors.card^2 := by
  obtain ⟨hd,hq'⟩ := Nat.mem_divisors.mp he
  obtain ⟨s,hs,h₁,h₂⟩ := split_root (odd_dvd ho hd) n
  have hd' := (Nat.mem_divisors.mp hs).1.trans hd
  have hp := Nat.pos_of_dvd_of_pos hd' (Nat.pos_of_ne_zero hq')
  obtain ⟨hv,hw⟩ := height_spec hp
  have ha : K^12*s ≤ height s * budget K n q := by
    by_cases hl : s ≤ K^48
    · apply (Nat.mul_le_mul_left _ hl).trans
      rw [← pow_add]
      exact le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ hv)
    have hh : K^12 ≤ height s := by
      by_contra! hh
      have h₀ := Nat.pow_lt_pow_left hh (by decide : 4 ≠ 0)
      rw [← pow_mul] at h₀
      exact hl ((Nat.le_of_dvd (pow_pos hv 4) hw).trans h₀.le)
    have hm := list_contains hp ((Nat.le_of_dvd (Nat.pos_of_ne_zero hq') hd').trans hq) h₁
    apply Nat.mul_le_mul hh
    apply le_trans _ (Nat.le_add_left _ _)
    have h₀ := single_le_sum (f:=fun a : ℕ => if a ∣ q then a else 0)
      (fun _ _ => Nat.zero_le _) hm
    rwa [if_pos hd'] at h₀
  have ht := Nat.pow_le_pow_left (card_le_card (Nat.divisors_subset_of_dvd hq' hd)) 2
  apply Nat.le_of_mul_le_mul_left _ hv
  calc
    _ = K^12*(height s * (blocked n e).card) := by ring
    _ ≤ K^12*(e.divisors.card^2*s) := Nat.mul_le_mul_left _ h₂
    _ = (K^12*s)*e.divisors.card^2 := by ring
    _ ≤ (height s * budget K n q)*q.divisors.card^2 := Nat.mul_le_mul ha ht
    _ = _ := by ring

theorem term_charge {q H e K : ℕ} (hk : 0 < K) (hq : q ≤ K^1000000000)
    (ho : q%2=1) (hH : q ≤ H) (he : e ∈ q.divisors) (n : ℕ) :
    K^12 * (e*(rootsOn (range H) n e).card) ≤ budget K n q * (2*H*q.divisors.card^2) := by
  obtain ⟨hd,hq'⟩ := Nat.mem_divisors.mp he
  have hp := Nat.pos_of_ne_zero hq'
  have h₁ := class_total (Nat.pos_of_dvd_of_pos hd hp) ((Nat.le_of_dvd hp hd).trans hH) n
  apply (Nat.mul_le_mul_left _ h₁).trans
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ (root_charge hk hq ho he n)).trans_eq (by ring)
theorem charged {H q K : ℕ} (hk : 0 < K) (hh : q ≤ K^1000000000) (hq : 0 < q) (hH : q ≤ H) (n : ℕ) :
    (K:ℝ)^12 * |mass H q n| ≤ budget K n q*(2*H*((q.divisors.card:ℝ)^3))/q := by
  rw [mass_eq,abs_mul]
  by_cases ho : q%2=1
  swap
  · simp only [Arc.kernelL,Arc.char2,if_neg ho,zero_div,abs_zero,zero_mul,mul_zero]
    positivity
  have hs : (K:ℝ)^12 * ‖traceR (range H) n q‖ ≤
      budget K n q*(2*H*((q.divisors.card:ℝ)^3)) := by
    rw [trace_eq _ n hq]
    apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity))
    rw [mul_sum]
    apply le_trans (b := ∑ _e ∈ q.divisors, (budget K n q:ℝ)*(2*H*(q.divisors.card:ℝ)^2))
    · apply sum_le_sum
      intro e he
      have hm : ‖(ArithmeticFunction.moebius (q/e):ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=q/e))
      rw [_root_.norm_mul,_root_.norm_mul,Complex.norm_natCast,Complex.norm_natCast]
      apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm
        (by positivity : (0:ℝ) ≤ e * ((rootsOn (range H) n e).card:ℝ))) (by positivity))
      rw [one_mul]
      exact_mod_cast term_charge hk hh ho hH he n
    · rw [sum_const,nsmul_eq_mul]
      exact le_of_eq (by ring)
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul (Mesh.kernel_abs hq)
    (Complex.abs_re_le_norm _) (abs_nonneg _) (by positivity)) (by positivity))
  rw [mul_left_comm,one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hs (by positivity)

end
end Repeat
end A262954
