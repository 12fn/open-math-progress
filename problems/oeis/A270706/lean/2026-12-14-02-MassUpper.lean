import Major
namespace A270706
open Finset Real
noncomputable section

lemma absolute_mult {f : ℕ → ℝ} (h : multi f) : multi (fun i => |f i|) :=
  ⟨by simp [h.1],fun i j hc => by dsimp; rw [h.2 _ _ hc,abs_mul]⟩

theorem mass_upper {N m s : ℕ} {β W f : ℕ → ℝ} (hn : 0 < N)
    (h : Control N s β W) (hw : 1 ≤ W 1)
    (hd : m ∣ N) (hf : Law m β f) : mass (fun i => |f i|) m ≤ (W m)^s := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hm := Nat.pos_of_dvd_of_pos hd hn
    by_cases he : m = 1
    · subst m
      simpa [mass,hf.mult.1] using one_le_pow₀ (n := s) hw
    obtain ⟨p,k,r,hp,hc,rfl,ht⟩ := top_power (show 1 < m by omega)
    have hr := Nat.pos_of_mul_pos_left hm
    have hlt := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt
      (Nat.lt_succ_self k)) hr
    have hd' := (reduce_dvd p k r).trans hd
    have hi := ih _ hlt hd' (hf.restrict hm.ne' (reduce_dvd p k r))
    let q := p^(k+1)
    have hq : q ∈ heights (q*r) :=
      mem_heights.mpr ⟨⟨dvd_mul_right ..,hm.ne'⟩,p,k,hp,rfl⟩
    have hb := hf.size q hq
    have hv : mass (fun i => |f i|) r ≤ mass (fun i => |f i|) (p^k*r) := by
      apply sum_le_sum_of_subset_of_nonneg _ (by intros; exact abs_nonneg _)
      intro d h
      exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp h).1.trans (dvd_mul_left ..),
        (Nat.pos_of_dvd_of_pos hd' hn).ne'⟩
    have hb0 := (abs_nonneg _).trans hb
    have hW := h.nonneg _ hd'
    have hs := h.degree
    have hh := one_add_mul_le_pow (a := 24*β q/(s:ℝ))
      (le_trans (show (-2:ℝ) ≤ 0 by norm_num) (by positivity)) s
    rw [mul_div_cancel₀ _ (show (s:ℝ) ≠ 0 by positivity)] at hh
    rw [mass_step (k := k) (absolute_mult hf.mult) hp hc hr]
    calc
      _ ≤ W (p^k*r)^s + β q * W (p^k*r)^s := add_le_add hi
        (mul_le_mul hb (hv.trans hi) (sum_nonneg fun _ _ => abs_nonneg _) hb0)
      _ = W (p^k*r)^s * (1+β q) := by ring
      _ ≤ W (p^k*r)^s * (1+24*β q/s)^s :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := by
        rw [←mul_pow]
        exact pow_le_pow_left₀ (by positivity) (h.step hp hc hd ht) s

theorem coeff_l1 {K : ℕ} (hk : 2 ≤ K) (n : ℕ) :
    ∑ q ∈ Icc 1 K, |coeffMean n q| ≤ penalty K := by
  obtain ⟨m,hm,hd,ht⟩ := cutoff_lcm K
  have hm1 : 1 < m := Nat.le_of_dvd hm (hd 2 (mem_Icc.mpr ⟨by decide,hk⟩))
  have hs := mean_control hm
  have htm := topSize_one m
  have hh := log_le_log (by positivity : (0:ℝ)<topSize m)
    (show (topSize m:ℝ) ≤ K by exact_mod_cast topSize_le (by omega) ht)
  have hr : rate envelope m ≤ 38403*log K := by linarith [rate_upper hm1]
  have hw1 : 1 ≤ rate envelope 1 := by
    have h := rate_base (m := 1) (β := envelope)
      (fun q _ => by unfold envelope dy; positivity)
    linarith [log_topSize (m := 1)]
  have hu := mass_upper hm hs hw1 dvd_rfl (mean_law m n)
  apply le_trans _ (hu.trans (pow_le_pow_left₀ (hs.nonneg m dvd_rfl) hr degree))
  apply sum_le_sum_of_subset_of_nonneg _ (by intros; exact abs_nonneg _)
  exact fun d h => Nat.mem_divisors.mpr ⟨hd d h,hm.ne'⟩

end
end A270706
