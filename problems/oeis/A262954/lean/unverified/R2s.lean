import R2r
open OMA.S_oeis_a262954
namespace A262954

namespace Moment
open Finset Wave Local Sift DivSum
noncomputable section

theorem depth_ex {q : ℕ} (hq : 0 < q) : ∃ t : ℕ, 0 < t ∧ q ∣ t^4 :=
  ⟨q,hq,dvd_pow_self _ (by decide)⟩

def height (q : ℕ) := if hq : 0 < q then Nat.find (depth_ex hq) else 1

theorem height_spec {q : ℕ} (hq : 0 < q) : 0 < height q ∧ q ∣ (height q)^4 := by
  rw [height,dif_pos hq]
  exact Nat.find_spec (depth_ex hq)

theorem height_le {q t : ℕ} (hq : 0 < q) (ht : 0 < t) (h : q ∣ t^4) : height q ≤ t := by
  rw [height,dif_pos hq]
  exact Nat.find_min' _ ⟨ht,h⟩

theorem height_sub {q d : ℕ} (hq : 0 < q) (hd : d ∣ q) :
    height q*d ≤ height d*q := by
  obtain ⟨s,rfl⟩ := hd
  have hs := Nat.pos_of_mul_pos_left hq
  have h₁ := height_spec (Nat.pos_of_mul_pos_right hq)
  have he : height (d*s) ≤ height d*s :=
    height_le hq (Nat.mul_pos h₁.1 hs) (by
      rw [mul_pow]; exact mul_dvd_mul h₁.2 (dvd_pow_self _ (by decide)))
  exact (Nat.mul_le_mul_right _ he).trans_eq (by ring)

theorem height_prime {p q : ℕ} (hp : p.Prime) (hq : 0 < q) (hd : p ∣ height q) :
    p ∣ q := by
  by_contra hn
  obtain ⟨k,hk⟩ := hd
  obtain ⟨h₁,h₂⟩ := height_spec hq
  rw [hk] at h₁
  rw [hk,mul_pow] at h₂
  have h₃ := Nat.pos_of_mul_pos_left h₁
  have he := height_le hq h₃ (((hp.coprime_iff_not_dvd.mpr hn).pow_left 4).symm.dvd_of_dvd_mul_left h₂)
  rw [hk] at he
  nlinarith [hp.two_le]

theorem height_roots {q : ℕ} (ho : q%2=1) (n : ℕ) :
    height q * (blocked n q).card ≤ q.divisors.card^2*q := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    cases k with
    | zero =>
      simp only [pow_zero,blocked_one,mul_one,Nat.divisors_one,card_singleton,one_pow]
      exact height_le (by decide) (by decide) (by decide)
    | succ k =>
      have h₂ := odd_dvd ho (dvd_pow_self p (Nat.succ_ne_zero k))
      have he := root_bound (k:=k+1) hp (by omega) n (k/4) (by omega)
      have ht : height (p^(k+1)) ≤ p^(k/4+1) := by
        apply height_le (by have := hp.pos; positivity) (by have := hp.pos; positivity)
        rw [← pow_mul]
        exact pow_dvd_pow p (by omega)
      apply (Nat.mul_le_mul ht he).trans
      rw [mul_left_comm,← pow_add,Nat.add_sub_of_le (by omega),Nat.divisors_prime_pow hp,
        card_map,card_range]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show 2 ≤ k+1+1 by omega) 2)
  | coprime a b ha hb hc ih ih' =>
    have h₁ : 0 < a := by omega
    have h₂ : 0 < b := by omega
    have h₃ := height_spec h₁
    have h₄ := height_spec h₂
    have h₅ : height (a*b) ≤ height a*height b :=
      height_le (by positivity) (Nat.mul_pos h₃.1 h₄.1) (by rw [mul_pow]; exact mul_dvd_mul h₃.2 h₄.2)
    rw [blocked_mul h₁ h₂ hc,hc.card_divisors_mul]
    apply (Nat.mul_le_mul_right _ h₅).trans
    rw [mul_mul_mul_comm]
    exact (Nat.mul_le_mul (ih (odd_dvd ho (dvd_mul_right ..)))
      (ih' (odd_dvd ho (dvd_mul_left ..)))).trans_eq (by ring)


theorem class_total {e H : ℕ} (he : 0 < e) (hH : e ≤ H) (n : ℕ) :
    e*(rootsOn (range H) n e).card ≤ 2*H*(blocked n e).card := by
  let S := rootsOn (range H) n e
  let m := H/e+1
  have hs : ∀ x ∈ S, x%e ∈ blocked n e := by
    intro x hx
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ he),?_⟩
    have hm : x%e ≡ x [MOD e] := Nat.mod_mod x e
    exact ((hm.pow 4).mul_left 8).trans (mem_filter.mp hx).2
  have hc : S.card ≤ ∑ _r ∈ blocked n e, m := by
    have ha : S.card = ∑ r ∈ blocked n e, #{x ∈ S | x%e=r} := by
      rw [sum_card_fiberwise_eq_card_filter S _ (fun x => x%e),filter_true_of_mem hs]
    rw [ha]
    apply sum_le_sum
    intro r _
    apply class_size he
    · intro x hx
      exact (mem_range.mp (mem_filter.mp (mem_filter.mp hx).1).1).trans (Nat.lt_mul_div_succ _ he)
    · intro x hx y hy
      exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  rw [sum_const,smul_eq_mul,mul_comm] at hc
  have hh : e*m ≤ 2*H := by
    rw [show e*m=e*(H/e)+e by unfold m; ring]
    have := Nat.mul_div_le H e
    omega
  exact (Nat.mul_le_mul_left _ hc).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hh)

theorem depth_div {e q H : ℕ} (ho : q%2=1) (hH : q ≤ H) (he : e ∈ q.divisors) (n : ℕ) :
    height q * (e*(rootsOn (range H) n e).card) ≤ q*(2*H*q.divisors.card^2) := by
  obtain ⟨hd,hq⟩ := Nat.mem_divisors.mp he
  have hp := Nat.pos_of_ne_zero hq
  have h₁ := Nat.pos_of_dvd_of_pos hd hp
  have h₂ := height_sub hp hd
  have h₃ := height_roots (odd_dvd ho hd) n
  have h₄ := class_total h₁ ((Nat.le_of_dvd hp hd).trans hH) n
  have h₅ := Nat.pow_le_pow_left (card_le_card (Nat.divisors_subset_of_dvd hq hd)) 2
  apply Nat.le_of_mul_le_mul_left _ h₁
  calc
    _ = (height q*e)*(e*(rootsOn (range H) n e).card) := by ring
    _ ≤ (height e*q)*(2*H*(blocked n e).card) := Nat.mul_le_mul h₂ h₄
    _ = (height e*(blocked n e).card)*(q*(2*H)) := by ring
    _ ≤ (q.divisors.card^2*e)*(q*(2*H)) := Nat.mul_le_mul_right _ (h₃.trans (Nat.mul_le_mul_right _ h₅))
    _ = _ := by ring


def mass (H q n : ℕ) := ∑ x ∈ range H, Arc.trace n q x

theorem mass_eq (H q n : ℕ) :
    mass H q n = Arc.kernelL q * (traceR (range H) n q).re := by
  simp only [mass,Arc.trace,traceR,Complex.re_sum,mul_sum]

theorem mass_bound {H q : ℕ} (hq : 0 < q) (hH : q ≤ H) (n : ℕ) :
    (height q:ℝ) * |mass H q n| ≤ 2*H*((q.divisors.card:ℝ)^3) := by
  rw [mass_eq,abs_mul]
  by_cases ho : q%2=1
  swap
  · simp only [Arc.kernelL,Arc.char2,if_neg ho,zero_div,abs_zero,zero_mul,mul_zero]
    positivity
  have hs : (height q:ℝ) * ‖traceR (range H) n q‖ ≤
      q*(2*H*((q.divisors.card:ℝ)^3)) := by
    rw [trace_eq _ n hq]
    apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity))
    rw [mul_sum]
    apply le_trans (b := ∑ _e ∈ q.divisors, (q:ℝ)*(2*H*(q.divisors.card:ℝ)^2))
    · apply sum_le_sum
      intro e he
      have hm : ‖(ArithmeticFunction.moebius (q/e):ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=q/e))
      rw [_root_.norm_mul,_root_.norm_mul,Complex.norm_natCast,Complex.norm_natCast]
      apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm
        (by positivity : (0:ℝ) ≤ e * ((rootsOn (range H) n e).card:ℝ))) (by positivity))
      rw [one_mul]
      exact_mod_cast depth_div ho hH he n
    · rw [sum_const,nsmul_eq_mul]
      exact le_of_eq (by ring)
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul (Mesh.kernel_abs hq)
    (Complex.abs_re_le_norm _) (abs_nonneg _) (by positivity)) (by positivity))
  rw [mul_left_comm,one_div,inv_mul_le_iff₀ (by positivity)]
  exact hs

end
end Moment
end A262954
