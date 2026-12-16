import SizeFloor
namespace A270706.Selective
open Finset Real Filter A270706.Interval
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

def Nice (H b : ℕ) :=
  (L H < 100 ∧ b = 0) ∨
    (100 ≤ L H ∧ ready (L H) b ∧ log b ≤ L H/25 ∧ (b = 23 ∨ level (L H) b ≤ L H/84))

lemma nice_exists (H : ℕ) : ∃ b, Nice H b := by
  by_cases hl : L H < 100
  · exact ⟨0,.inl ⟨hl,rfl⟩⟩
  obtain ⟨b,h⟩ := pick (le_of_not_gt hl)
  exact ⟨b,.inr ⟨le_of_not_gt hl,h⟩⟩

lemma fit_err {N l : ℝ} (hn : 1 ≤ N) (hl : 100 ≤ l) (h : l/2-3 ≤ log N)
    {b : ℕ} (hb : level l b ≤ l/84) : e (W l b) (1+log N) ≤ 1/200 := by
  have hd : 0 < 1+log N := add_pos_of_pos_of_nonneg zero_lt_one (log_nonneg hn)
  have hw := W_pos (by linarith : 0 < l) b
  have he : 9*W l b/(1+log N) ≤ 5/8 := by
    rw [div_le_iff₀ hd]
    unfold W
    linarith
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 15)
    (by norm_num : (0:ℝ) ≤ 4)).trans (by norm_num)

lemma relative {X M b : ℕ} {l : ℝ} (hl : 100 ≤ l) (hb : log b ≤ l/25)
    (hm : 0 < M) (hx : M ≤ X) (hc : ∀ q ∈ small b, M.Coprime q)
    (h : l/2-3 ≤ log ((X:ℝ)/M)) (he : b = 23 ∨ level l b ≤ l/84) (n a : ℕ) :
    |((survivors n X (small b) M a).card:ℝ) - (X:ℝ)/M*density n (small b)| ≤
      (X:ℝ)/M*density n (small b)*(1/200) := by
  have hN : 1 ≤ (X:ℝ)/M := by
    rw [le_div_iff₀ (by positivity),one_mul];exact_mod_cast hx
  rcases he with rfl|he
  · apply (sieve_estimate n X _ (small_admissible 23) M a hm hc).trans
    have h1 := d_base (s := small 23) (by
      intro p hp
      obtain ⟨_,hi,h5⟩ := small_spec.mp hp
      exact ⟨hi.1,by have := hi.2;omega⟩) n
    rw [small_23] at h1 ⊢
    have h2 : (2:ℝ)^20 ≤ (X:ℝ)/M := by
      apply (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _).trans
      rw [←Real.exp_nat_mul,←Real.le_log_iff_exp_le (by linarith)]
      push_cast
      linarith
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul h2 h1 (by norm_num) (by positivity)) (by norm_num : (0:ℝ) ≤ 1/200))
    norm_num
  exact (sieve (by linarith : 0 < l) n X b hb M a hm hx hc).trans
    (mul_le_mul_of_nonneg_left (fit_err hN hl h he)
      (mul_nonneg (by positivity) (density_pos (small_admissible b) n).le))

lemma enough {H b : ℕ} (ht : 100000 ≤ H) (h : Nice H b) (n a : ℕ) :
    512 ≤ (Grid.track n H b a).card ∧
    199/200 * Grid.measure n H b ≤ (Grid.track n H b a).card := by
  rcases h with ⟨_,rfl⟩|⟨hl,hb,hlog,he⟩
  · have h0 : small 0 = ∅ := by ext p;simp [small_spec];omega
    rw [Grid.track_empty (by decide),Grid.measure,h0]
    simp only [density,prod_empty,Nat.cast_mul,Nat.cast_ofNat]
    constructor
    · omega
    · linarith [Nat.cast_nonneg (α := ℝ) H]
  have h1 := volume hl hb.1 hlog n
  have h2 : L H/2-3 ≤ log ((↑(5*H:ℕ):ℝ)/↑(5:ℕ)) := by
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num)]
    unfold L at *
    linarith
  have hv := (abs_le.mp (relative hl hlog (by decide : 0 < 5)
    (by omega : 5 ≤ 5*H) (Sift.share_coprime _) h2 he n a)).1
  have h3 : 199/200 * Grid.measure n H b ≤ (Grid.track n H b a).card := by
    norm_num only [Nat.cast_ofNat] at hv
    unfold Grid.measure Grid.track
    linarith
  exact ⟨by exact_mod_cast (by linarith : (512:ℝ) ≤ (Grid.track n H b a).card),h3⟩

def tol (H : ℕ) : ℝ := if L H < 20 then 1/4 else 1/200

lemma tol_min (H : ℕ) : 1/200 ≤ tol H := by unfold tol;split <;> norm_num

lemma split_ratio {H p : ℕ} (ht : 100000 ≤ H) (hp : 0 < p) (he : (p:ℝ) ≤ exp (L H)) :
    p ≤ H ∧ L H/2-3 ≤ log ((↑(5*H:ℕ):ℝ)/↑(5*p:ℕ)) ∧ (p:ℝ) ≤ tol H * H := by
  have hl := L_min ht
  have h0 := (Real.log_le_iff_le_exp (by positivity : (0:ℝ)<p)).mpr he
  have hh : L H/2-3 ≤ log ((H:ℝ)/p) := by
    rw [Real.log_div (by positivity) (by positivity)]
    unfold L at *
    linarith
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,mul_div_mul_left _ _ (by norm_num : (5:ℝ) ≠ 0)]
  refine ⟨(free_room ht he).1,hh,?_⟩
  by_cases hz : L H < 20
  · simpa [tol,allowance,hz,show L H < 40 by linarith] using (free_room ht he).2
  have h1 : (200:ℝ) ≤ (H:ℝ)/p := by
    apply le_trans _ ((Real.le_log_iff_exp_le (by positivity)).mp hh)
    apply le_trans _ (exp_le_exp.mpr (by norm_num;linarith : (↑(6:ℕ):ℝ)*1 ≤ L H/2-3))
    rw [exp_nat_mul]
    exact le_trans (by norm_num : (200:ℝ) ≤ 2.5^6)
      (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
  rw [le_div_iff₀ (by positivity)] at h1
  rw [tol,if_neg hz];linarith

end
end A270706.Selective
