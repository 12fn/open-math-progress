import Irregular
namespace A270706.Level
open Finset Real Filter Moment
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

open Grid

def live (n X B : ℕ) := (range X).filter (Avoids n (primes B))

lemma live_card (E : Finset ℕ) (X B : ℕ) :
    C E X 1 (primes B) = ∑ n ∈ E, ((live n X B).card:ℝ) := by
  simp only [live,card_filter,Nat.cast_sum]
  simp [C,hitShift]

lemma density_lower {B : ℕ} (hB : 7 ≤ B) (n : ℕ) :
    1 ≤ density n (primes B) * (5*(4*log B)^40) := by
  have hw := window_small hB
  have hd := density_pos (small_admissible B) n
  have hw0 : 0 ≤ weight B (small B) := by linarith [(weight_bounds hw).1,log_large hB]
  have h2 := (weighted_density n hw).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0 (weight_bounds hw).2 40) hd.le)
  have hn : 5 ∉ small B := by simp [small_spec]
  have e : density n (primes B) = (1-((rootsAt n 5).card:ℝ)/5) * density n (small B) := by
    simp only [primes,inc5,density,prod_insert hn,Nat.cast_ofNat]
  rw [e]
  have hl : 1 ≤ (1-((rootsAt n 5).card:ℝ)/5)*5 := by
    have h : ((rootsAt n 5).card:ℝ) ≤ 4 := by exact_mod_cast roots_bound (by decide : Nat.Prime 5) le_rfl
    linarith
  exact (one_le_mul_of_one_le_of_one_le hl h2).trans_eq (by ring)

lemma mass_lower {B t : ℕ} (hB : 7 ≤ B) (h : (4*log B)^40 ≤ t) (E : Finset ℕ) (X : ℕ) :
    E.card * (X:ℝ) ≤ mass E X 1 B * (5*t:ℝ) := by
  rw [mass,M,sum_mul,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro n _
  have h1 := density_lower hB n
  have h2 : 0 ≤ density n (primes B) := (density_pos (adm5 (small_admissible B)) n).le
  have h3 : 1 ≤ density n (primes B) * (5*t:ℝ) :=
    h1.trans (by gcongr)
  rw [mterm,roots_one,Nat.cast_one,mul_one,div_one,mul_assoc]
  exact le_mul_of_one_le_right (by positivity) h3

lemma supply {E : Finset ℕ} {t H J R D B V X : ℕ} (ht : 100 ≤ t)
    (hH : 10000000 ≤ H) (hD : R*(t^(3*H))^240 ≤ D)
    (he : ∀ n ∈ E, Regular t H J n) (hB : 7 ≤ B) (hJ : B < t^J)
    (hR : 0 < R) (hb : B^42 ≤ R^40) (hg : (4*log B)^40 ≤ t)
    (hx : X = V*t^2) (hsmall : ∀ n ∈ E, (live n X B).card ≤ V) :
    E.card*(V:ℝ) ≤ total E X (D*5) := by
  have hs := main_term X (by omega : 1 < t) hH hD he hB hJ hR hb
  rw [live_card] at hs
  have hc : ∑ n ∈ E, ((live n X B).card:ℝ) ≤ E.card*(V:ℝ) := by
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun n hn => by exact_mod_cast hsmall n hn
  have he' := mass_lower hB hg E X
  have h1 : (X:ℝ) = V*(t:ℝ)^2 := by exact_mod_cast hx
  have h2 : (100:ℝ) ≤ t := by exact_mod_cast ht
  rw [h1] at he'
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 50*t)
  linarith [mul_le_mul_of_nonneg_right (hs.trans (mul_le_mul_of_nonneg_left (add_le_add hc le_rfl) (by norm_num)))
    (by positivity : 0 ≤ (5:ℝ)*t),mul_le_mul_of_nonneg_left h2
    (by positivity : 0 ≤ E.card*(V:ℝ)*t)]


end
end A270706.Level
