import OneTail
open Finset OMA.S_oeis_a268298
namespace A268298

theorem even_twice_general {p d k : ℕ} (hp : 0 < p) (hd : 5 ≤ d)
    (h3 : ¬3 ∣ 2*d*p) (hl : 3^(k+1)*(2*d) < p) (hu : p ≤ 2*(3^(k+1)*(2*d)))
    (hsml : ∀ x y : ℕ, x*y=2*d*p → x ≠ p → x ≠ 2*p → x ≤ 2*d ∨ 3*y ≤ 2*d) :
    a (3^k*(2*d*p)) ≠ 1 := by
  intro he
  let t := 3^(k+1)
  let c := 3^k*d
  have ht : 3 ≤ t := by dsimp [t];rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have ht3 : 3 ∣ t := dvd_pow_self _ (by omega)
  have hc : t*d=3*c := by dsimp [t,c];rw [pow_succ',mul_assoc]
  have hc5 : 5 ≤ c := by nlinarith
  change t*(2*d)<p at hl
  change p ≤ 2*(t*(2*d)) at hu
  have hd2 : t*(2*d)=2*(3*c) := by nlinarith
  let P := 3*c*(2*p)
  have hP : P=t*(2*d*p) := by unfold P;rw [← hc];ring
  have hs : 9*(2*c)^2 ≤ P := by unfold P;nlinarith [Nat.mul_le_mul_left c (by omega : 6*c ≤ p)]
  have hd0 : 0 < d := by omega
  have hi : (p,2*d) ∈ (2*d*p).divisorsAntidiagonal :=
    Nat.mem_divisorsAntidiagonal.mpr ⟨mul_comm _ _,by positivity⟩
  have hj : (2*p,d) ∈ (2*d*p).divisorsAntidiagonal :=
    Nat.mem_divisorsAntidiagonal.mpr ⟨by dsimp;ring,by positivity⟩
  have hne : (p,2*d) ≠ (2*p,d) := by simp;omega
  have hw : |G (t*d) (2*p)| = (↑((2*p).choose (3*c-1)):ℤ) := by
    rw [hc,G_swap,abs_neg,G_F (by omega) (by omega),F,abs_mul]
    simp
  have hz := residual (k:=k) (by positivity : 0 < 2*d*p) h3
  rw [he,sub_self] at hz
  refine one_tail (2*d*p).divisorsAntidiagonal (fun z => min (t*z.2) z.1)
    (fun z => G (t*z.2) z.1) hi hj hne (min_inj (by omega) ht3 h3)
    ?_ (by omega : 0 < 2*c) hs ?_ ?_ ?_ hz.symm
  · intro z hz
    exact lt_min (Nat.mul_pos (by omega) (Nat.pos_of_mem_divisors
      (Nat.snd_mem_divisors_of_mem_antidiagonal hz)))
      (Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz))
  · change 2*|G (t*(2*d)) p| ≤ |G (t*d) (2*p)|
    rw [hw,hd2]
    exact twice_peak (by omega) (by omega) (by omega)
  · change _ ≤ |G (t*d) (2*p)|
    rw [hw,mag_prod (by omega : 0 < 2*c) (show P=2*c*(3*p) by unfold P;ring)]
    exact_mod_cast (two_three_ratio (by omega : 2 ≤ c) (by omega : 6*c ≤ p)).le
  · intro z hz hf' hu'
    have hx := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
    have hy := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
    have heq := (Nat.mem_divisorsAntidiagonal.mp hz).1
    have heq' : ∀ a b, a*b=2*d*p → z.1=a → z=(a,b) := by
      intro a b hab ha
      exact Prod.ext ha (Nat.eq_of_mul_eq_mul_left hx (by rw [heq,ha,hab]))
    have hxy := hsml z.1 z.2 heq (fun h => hf' (heq' p (2*d) (by ring) h))
      (fun h => hu' (heq' (2*p) d (by ring) h))
    have hh : min (t*z.2) z.1 ≤ 2*c := by
      rcases hxy with h|h
      · exact le_trans (min_le_right _ _) (by nlinarith)
      exact le_trans (min_le_left _ _) (by nlinarith [Nat.mul_le_mul_left t h])
    exact ⟨hh,abs_G_small (by omega : 2 < t) hx hy (by rw [hP,← heq];ring)
      ((Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hh 2)).trans hs)⟩
#print axioms even_twice_general

theorem large_even_twice {p d k : ℕ} (hp : p.Prime) (hd : 5 ≤ d)
    (h3 : ¬3 ∣ 2*d*p) (hl : 3^(k+1)*(2*d) < p) (hu : p ≤ 2*(3^(k+1)*(2*d))) :
    a (3^k*(2*d*p)) ≠ 1 := by
  apply even_twice_general hp.pos hd h3 hl hu
  intro x y heq hx hx'
  have hh := even_tail_small (t:=3) hp (by omega) (by decide) (rfl : 3*d=3*d) heq hx hx'
  omega
#print axioms large_even_twice
