import Signed
namespace A270706.Fourier
open Finset Real Filter Fine
open A270706.Moment (depth magnify magnify_ge level order order_id order_even piece partition_abs)
noncomputable section
set_option exponentiation.threshold 5000

def mid (t j : ℕ) := t^(500*2^j)
def big (j : ℕ) := 6*2^(39-j)

lemma ids {j : ℕ} (hj : j < depth) :
    2^j*big j = 3*2^depth ∧ order j ≤ big j ∧ big j ≤ 3*2^depth := by
  have hh := order_id hj
  have h : 2*big j = 3*order j := by unfold big order;ring
  have h1 : 2^j*big j = 3*2^depth := by nlinarith [congrArg (fun a => 2^j*a) h]
  have h2 := Nat.le_mul_of_pos_left (big j) (by positivity : 0 < (2:ℕ)^j)
  exact ⟨h1,by omega,by omega⟩

lemma boost_pow (t a s c : ℕ) (ha : a*s*12=2^depth*c*25) :
    push (t^a)^s = (magnify t:ℝ)^c := by
  unfold push magnify
  rw [Nat.cast_pow,Nat.cast_pow,←Real.rpow_mul_natCast (by positivity),
    ←Real.rpow_natCast_mul (by positivity),←pow_mul]
  have hh := congrArg (Nat.cast : ℕ → ℝ) ha
  push_cast at hh
  rw [show (a:ℝ) * (12/25*s) = ((2^depth*c:ℕ):ℝ) by push_cast;linarith,Real.rpow_natCast]

lemma cost_same (t a s c : ℕ) (ha : a*s=2^depth*c) : (t^a)^s = magnify t^c := by
  rw [magnify,←pow_mul,←pow_mul,ha]

lemma main_exponents {j : ℕ} (hj : j < depth) (t : ℕ) :
    push (level t j)^big j = (magnify t:ℝ)^576 ∧
    push (mid t j)^order j = (magnify t:ℝ)^480 ∧
    mid t j^big j = magnify t^1500 ∧ level t (j+1)^order j = magnify t^1600 := by
  have h1 := (ids hj).1
  have h2 := order_id hj
  unfold level mid
  rw [pow_succ 2 j]
  refine ⟨boost_pow _ _ _ _ ?_,boost_pow _ _ _ _ ?_,cost_same _ _ _ _ ?_,cost_same _ _ _ _ ?_⟩ <;> nlinarith

lemma cost_pow {s t : ℕ} (hs : s ≤ 3*2^depth) (ht : 640 ≤ t)
    (hw : penalty (t^400) ≤ t) :
    (640*penalty (t^400))^s ≤ (magnify t:ℝ)^6 := by
  have ht' : 640 ≤ (t:ℝ) := by exact_mod_cast ht
  have ht0 : (1:ℝ) ≤ t := by linarith
  have hp := penalty_pos (show 2 ≤ t^400 from le_trans (by omega : 2 ≤ t)
    (Nat.le_self_pow (by decide) t))
  apply (pow_le_pow_left₀ (by positivity) (mul_le_mul ht' hw hp.le (by positivity)) s).trans
  rw [←sq,←pow_mul,magnify,Nat.cast_pow,←pow_mul]
  exact pow_le_pow_right₀ ht0 (by omega)


lemma loss_arith {e β r c g n : ℝ} (hr : 1 ≤ r) (hc : c ≤ r)
    (hg : r^480 ≤ g) (hb : 0 < β) (hb' : β ≤ r^6) (hn : 0 ≤ n) (he : 0 ≤ e)
    (h : e/β ≤ 18*n*c/g) : e*r^400 ≤ 18*n := by
  have hr0 : 0 < r := by linarith
  have hg0 : 0 < g := (by positivity : 0 < r^480).trans_le hg
  have h1 : e*g ≤ 18*n*c*β := (div_le_div_iff₀ hb hg0).mp h
  apply le_of_mul_le_mul_right _ (by positivity : 0 < r^80)
  rw [mul_assoc,←pow_add]
  apply (mul_le_mul_of_nonneg_left hg he).trans
  apply h1.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (mul_le_mul hc hb' hb.le hr0.le).trans
  rw [←pow_succ']
  exact pow_le_pow_right₀ hr (by decide)

def loud (t N : ℕ) (v : Finset ℕ) :=
  (range N).filter fun n => 1/(640*penalty (t^400)) ≤ |∑ q ∈ v, coeffMean n q|

lemma loud_bound {t N B H s : ℕ} (ht : 640 ≤ t) (hw : penalty (t^400) ≤ t)
    (hN : 0 < N) (hB : 0 < B) (hs : Even s) (hs' : s ≤ 3*2^depth)
    (hc : constant s ≤ (magnify t:ℝ)) (hH : H^s ≤ N)
    (hg : (magnify t:ℝ)^480 ≤ push B^s) {v : Finset ℕ} (hv : v ⊆ Icc B H)
    (hn : ∀ q ∈ v, ¬thin q) :
    (loud t N v).card * magnify t^400 ≤ 18*N := by
  have hp := penalty_pos (show 2 ≤ t^400 from le_trans (by omega : 2 ≤ t)
    (Nat.le_self_pow (by decide) t))
  have h := even_rare hB hv hn hs hN hH (show loud t N v ⊆ range N from filter_subset ..)
    (by positivity : 0 ≤ 1/(640*penalty (t^400))) (fun n h => (mem_filter.mp h).2)
  rw [div_pow,one_pow,mul_one_div] at h
  have hr : (1:ℝ) ≤ magnify t := by exact_mod_cast (show 1 ≤ t by omega).trans (magnify_ge t)
  exact_mod_cast loss_arith hr hc hg (by positivity) (cost_pow hs' ht hw)
    (by positivity) (by positivity) h

end
end A270706.Fourier
