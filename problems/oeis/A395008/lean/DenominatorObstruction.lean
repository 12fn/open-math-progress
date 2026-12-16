import Mathlib
namespace DenominatorObstruction

theorem integral_column {D t : ℤ} {a b u : Fin 3 → ℤ}
    (h : ∀ i, D*u i=a i*(1+D*t)+D*b i) :
    ∃ c : Fin 3 → ℤ, ∀ i, a i=D*c i := by
  refine ⟨fun i => u i-a i*t-b i, fun i => ?_⟩
  have := h i
  nlinarith only [this]

theorem integral_unit_vector {a b c : ℤ} (h : a^2+b^2+c^2=1) :
    (a=1 ∧ b=0 ∧ c=0) ∨ (a = -1 ∧ b=0 ∧ c=0) ∨
    (a=0 ∧ b=1 ∧ c=0) ∨ (a=0 ∧ b = -1 ∧ c=0) ∨
    (a=0 ∧ b=0 ∧ c=1) ∨ (a=0 ∧ b=0 ∧ c = -1) := by
  have ha : -1  ≤  a ∧ a  ≤  1 := by constructor  <;> nlinarith [sq_nonneg b,sq_nonneg c]
  have hb : -1  ≤  b ∧ b  ≤  1 := by constructor  <;> nlinarith [sq_nonneg a,sq_nonneg c]
  have hc : -1  ≤  c ∧ c  ≤  1 := by constructor  <;> nlinarith [sq_nonneg a,sq_nonneg b]
  rcases ha with ⟨haL,haU⟩
  rcases hb with ⟨hbL,hbU⟩
  rcases hc with ⟨hcL,hcU⟩
  interval_cases a  <;> interval_cases b  <;> interval_cases c  <;> norm_num at *

theorem small_coordinates {D v w : ℤ} (hD : 0  ≤  D) (h : v^2+w^2=D^2) :
    |v|  ≤  D ∧ |w|  ≤  D := by
  constructor
  · rw [abs_le]
    constructor  <;> nlinarith [sq_nonneg w]
  · rw [abs_le]
    constructor  <;> nlinarith [sq_nonneg v]

def span (x y z : ℤ) : ℤ := max |x| (max |y| |z|)-min |x| (min |y| |z|)

theorem span_lower {x D u v w : ℤ} (hD : 0  ≤  D) (hx : 0  ≤  x)
    (hn : u^2+v^2+w^2=x^2+D^2) (hu : |u|=x) : x-D  ≤  span u v w := by
  have hu2 : u^2=x^2 := by rw [←hu,sq_abs]
  have hv := (small_coordinates hD (by nlinarith only [hn,hu2] : v^2+w^2=D^2)).1
  have hlo : min |u| (min |v| |w|)  ≤  |v| := (min_le_right _ _).trans (min_le_left _ _)
  have hhi : |u|  ≤  max |u| (max |v| |w|) := le_max_left _ _
  dsimp [span]
  omega



theorem forced_coordinate {x : ℤ} (hx : 0  ≤  x) {a b u : Fin 3 → ℤ}
    (ha : a 0^2+a 1^2+a 2^2=1) (hab : a 0*b 0+a 1*b 1+a 2*b 2=0)
    (hu : ∀ i, u i=a i*x+b i) : |u 0|=x ∨ |u 1|=x ∨ |u 2|=x := by
  rcases integral_unit_vector ha with h|h|h|h|h|h
  all_goals obtain ⟨h0,h1,h2⟩ := h
  all_goals simp only [h0,h1,h2,mul_zero,zero_mul,one_mul,neg_mul,zero_add,add_zero] at hab
  · left; rw [hu,h0,one_mul,hab,add_zero,abs_of_nonneg hx]
  · left; have hb : b 0=0 := by omega
    rw [hu,h0,neg_one_mul,hb,add_zero,abs_neg,abs_of_nonneg hx]
  · right; left; rw [hu,h1,one_mul,hab,add_zero,abs_of_nonneg hx]
  · right; left; have hb : b 1=0 := by omega
    rw [hu,h1,neg_one_mul,hb,add_zero,abs_neg,abs_of_nonneg hx]
  · right; right; rw [hu,h2,one_mul,hab,add_zero,abs_of_nonneg hx]
  · right; right; have hb : b 2=0 := by omega
    rw [hu,h2,neg_one_mul,hb,add_zero,abs_neg,abs_of_nonneg hx]

theorem span_symmetric_one (u v w : ℤ) : span v u w=span u v w := by
  simp [span,max_left_comm,min_left_comm]
theorem span_symmetric_two (u v w : ℤ) : span w v u=span u v w := by
  simp [span,max_comm,max_left_comm,min_comm,min_left_comm]

theorem denominator_lower_bound {D t : ℤ} (hD : 0 < D) (ht : 0 ≤ t)
    {a b u : Fin 3 → ℤ}
    (ha : a 0^2+a 1^2+a 2^2=D^2)
    (hb : b 0^2+b 1^2+b 2^2=D^2)
    (hab : a 0*b 0+a 1*b 1+a 2*b 2=0)
    (hu : ∀ i, D*u i=a i*(1+D*t)+D*b i) :
    1+D*t-D  ≤  span (u 0) (u 1) (u 2) := by
  obtain ⟨c,hc⟩ := integral_column hu
  have hcN : c 0^2+c 1^2+c 2^2=1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hD.ne')
    rw [hc 0,hc 1,hc 2] at ha
    nlinarith only [ha]
  have hcB : c 0*b 0+c 1*b 1+c 2*b 2=0 := by
    apply mul_left_cancel₀ hD.ne'
    rw [hc 0,hc 1,hc 2] at hab
    nlinarith only [hab]
  have hu' (i : Fin 3) : u i=c i*(1+D*t)+b i := by
    apply mul_left_cancel₀ hD.ne'
    have hh := hu i
    rw [hc i] at hh
    nlinarith only [hh]
  have hn : (u 0)^2+(u 1)^2+(u 2)^2=(1+D*t)^2+D^2 := by
    rw [hu' 0,hu' 1,hu' 2]
    calc
      _ = (1+D*t)^2*(c 0^2+c 1^2+c 2^2)+2*(1+D*t)*(c 0*b 0+c 1*b 1+c 2*b 2)+(b 0^2+b 1^2+b 2^2) := by ring
      _ = _ := by rw [hcN,hcB,hb]; ring
  have hx : 0 ≤ 1+D*t := by positivity
  rcases forced_coordinate hx hcN hcB hu' with hh|hh|hh
  · exact span_lower hD.le hx hn hh
  · have he : (u 1)^2+(u 0)^2+(u 2)^2=(1+D*t)^2+D^2 := by nlinarith only [hn]
    simpa only [span_symmetric_one] using span_lower hD.le hx he hh
  · have he : (u 2)^2+(u 1)^2+(u 0)^2=(1+D*t)^2+D^2 := by nlinarith only [hn]
    simpa only [span_symmetric_two] using span_lower hD.le hx he hh



theorem denominator_not_narrow {D t : ℤ} (hD : 0 < D) (ht : 5 ≤ t)
    {a b u : Fin 3 → ℤ}
    (ha : a 0^2+a 1^2+a 2^2=D^2)
    (hb : b 0^2+b 1^2+b 2^2=D^2)
    (hab : a 0*b 0+a 1*b 1+a 2*b 2=0)
    (hu : ∀ i, D*u i=a i*(1+D*t)+D*b i) :
    81*((1+D*t)^2+D^2)  <  148*(span (u 0) (u 1) (u 2))^2 := by
  have hl := denominator_lower_bound hD (by omega : 0 ≤ t) ha hb hab hu
  let X := 1+D*t
  have hx : 5*D ≤ X := by dsimp [X]; nlinarith [mul_nonneg hD.le (show 0 ≤ t-5 by omega)]
  have hl' : X-D  ≤  span (u 0) (u 1) (u 2) := hl
  have hp := mul_nonneg (show 0 ≤ X-5*D by omega) (show 0 ≤ 67*X+39*D by omega)
  have hq := mul_nonneg (show 0 ≤ span (u 0) (u 1) (u 2)-(X-D) by omega)
    (show 0 ≤ span (u 0) (u 1) (u 2)+(X-D) by omega)
  change 81*(X^2+D^2)  <  148*(span (u 0) (u 1) (u 2))^2
  nlinarith [sq_pos_of_pos hD]

end DenominatorObstruction
#print axioms DenominatorObstruction.denominator_not_narrow

namespace ModThreeSpread

theorem no_three_reflection_mod_one {x y z : ℤ}
    (hn : (x^2+y^2+z^2)%3=1) : ¬3 ∣ x+y+z := by
  have hx : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  have hy : y%3=0 ∨ y%3=1 ∨ y%3=2 := by omega
  have hz : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  have hm := (((Int.mod_modEq x 3).pow 2).add ((Int.mod_modEq y 3).pow 2)).add
    ((Int.mod_modEq z 3).pow 2)
  have hm' : ((x%3)^2+(y%3)^2+(z%3)^2)%3=1 := (show _ = _ from hm).trans hn
  intro hd
  have hs : (x+y+z)%3=0 := Int.emod_eq_zero_of_dvd hd
  rcases hx with hx|hx|hx <;> rcases hy with hy|hy|hy <;> rcases hz with hz|hz|hz <;>
    norm_num [hx,hy,hz] at hm' <;> omega

end ModThreeSpread
#print axioms ModThreeSpread.no_three_reflection_mod_one
