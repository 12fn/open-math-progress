import Pointwise
namespace A270706.Sift
open Finset Real Filter
open ArithmeticFunction hiding log id
open scoped ArithmeticFunction
noncomputable section

def eps (s : ℕ) := (91/(s:ℝ))^10
def margin (t : ℕ) := ∀ n X M a s : ℕ, 0 < M → 0 < s → M*t^s ≤ X →
    (∀ p ∈ small (t^9), M.Coprime p) →
    |((survivors n X (small (t^9)) M a).card : ℝ) - (X:ℝ)/M * density n (small (t^9))| ≤
      (X:ℝ)/M * density n (small (t^9)) * eps s

lemma F_sliced {A : ℝ} (ha : 0 ≤ A) {t s : ℕ} (ht : 1 < t) (hs : 0 < s)
    (hl : 1670+10*A ≤ log t) {N : ℝ} (hn : (t:ℝ)^s ≤ N) :
    F A (W (t^9)) (1+log N) ≤ eps s := by
  have h0 := Real.log_pos (show (1:ℝ) < t by exact_mod_cast ht)
  have h := Real.log_le_log (by positivity : 0 < (t:ℝ)^s) hn
  rw [Real.log_pow] at h
  have hl' : 0 < 1+log N := by linarith [show (0:ℝ) < s*log t by positivity]
  have hw := (W_bds (by positivity : 0 < t^9)).2
  rw [Nat.cast_pow,Real.log_pow] at hw
  push_cast at hw
  have hw' := W_pos (t^9)
  have h1 : W (t^9) ≤ 91/10 * log t := by linarith
  have h2 : W (t^9) + A ≤ 91/10 * log t := by linarith
  rw [F,eps]
  calc
    _ ≤ 10^10*(91/10*log t)^9*(91/10*log t)/(s*log t)^10 := by gcongr;linarith
    _ = _ := by field_simp

lemma margin_large : ∀ᶠ t : ℕ in atTop, margin t := by
  have hl : Tendsto (fun B : ℕ => log B) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨b,hb⟩ := eventually_atTop.mp ((eventually_ge_atTop 100).and
    (hl.eventually (eventually_ge_atTop 4000)))
  let A := (25:ℝ)^(small b).card
  have ha : 0 ≤ A := by unfold A;positivity
  have h (n X B : ℕ) (hB : b ≤ B) : sieved n X B A := by
    induction B, hB using Nat.le_induction with
    | base => exact fun _ _ hM hX hc => initial_sieve hM hX hc le_rfl
    | succ B hB ih =>
      have hh := hb (B+1) (by omega)
      exact sieved_step ha ih hh.1 hh.2
  filter_upwards [eventually_ge_atTop b,hl.eventually (eventually_ge_atTop (1670+10*A))]
    with t ht hh
  intro n X M a s hM hs hX hc
  have ht0 : 1 < t := lt_of_lt_of_le (by decide : 1 < 100) (hb t ht).1
  have hm := (Nat.le_mul_of_pos_right M (by positivity : 0 < t^s)).trans hX
  apply (h n X (t^9) (ht.trans (Nat.le_self_pow (by decide) _)) M a hM hm hc).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (density_pos (small_admissible _) n).le)
  apply F_sliced ha ht0 hs hh
  rw [le_div_iff₀ (by positivity : 0 < (M:ℝ)),mul_comm]
  exact_mod_cast hX

def ticks (j : ℕ) :=
  1000000*(168-j)*((223-j)^10+91^10)/(168*j*(223-j)^10)+1

lemma ticks_total : ∑ i ∈ range 159, ticks (i+9) = 2288860 := by decide +kernel

lemma ticks_major {j : ℕ} (hj : 9 ≤ j) (hh : j < 168) :
    (1+eps (223-j))*price j ≤ (ticks j:ℝ)/1000000 := by
  have h1 : 0 < 223-j := by omega
  have h2 : 0 < 168*j*(223-j)^10 := by positivity
  have h3 : 1000000*(168-j)*((223-j)^10+91^10) ≤ ticks j*(168*j*(223-j)^10) := by
    unfold ticks
    let a := 1000000*(168-j)*((223-j)^10+91^10)
    let d := 168*j*(223-j)^10
    change a ≤ (a/d+1)*d
    rw [add_mul,one_mul,mul_comm (a/d)]
    have := Nat.mod_add_div a d
    have := Nat.mod_lt a (show 0 < d from h2)
    omega
  have h4 : 1000000*((168:ℝ)-j)*((↑(223-j:ℕ):ℝ)^10+91^10) ≤
      (ticks j:ℝ)*(168*j*(↑(223-j:ℕ):ℝ)^10) := by
    rw [←show (↑(168-j:ℕ):ℝ) = 168-j by rw [Nat.cast_sub hh.le];norm_num]
    exact_mod_cast h3
  unfold eps price
  field_simp
  linarith

end
end A270706.Sift
