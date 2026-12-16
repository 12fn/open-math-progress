import Elementary
namespace A270706.Refine
open Finset Real Filter A270706.Interval A270706.Selective
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

open Grid (measure track)
lemma mass_pos {H : ℕ} (ht : 10000 ≤ H) (n b : ℕ) : 0 < Grid.measure n H b :=
  mul_pos (by positivity) (density_pos (small_admissible b) n)

lemma lower_mass {H b : ℕ} (ht : 10000 ≤ H) (h : Good H b) (n a : ℕ) :
    900 ≤ (track n H b a).card ∧
    999/1000 * Grid.measure n H b ≤ (track n H b a).card := by
  rcases h with ⟨_,rfl⟩|⟨hl,hb,_,hlog,he⟩
  · have h0 : small 0 = ∅ := by ext p;simp [small_spec];omega
    rw [Grid.track_empty (by decide),Grid.measure,h0]
    simp only [density,prod_empty,Nat.cast_mul,Nat.cast_ofNat]
    constructor
    · omega
    · linarith [Nat.cast_nonneg (α := ℝ) H]
  have h1 := volume_main hl hb hlog n
  have hh : (↑(5*H:ℕ):ℝ)/↑(5:ℕ) = H := by
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_cancel_left₀ _ (by norm_num)]
  have h2 : L H/2-3 ≤ log ((↑(5*H:ℕ):ℝ)/↑(5:ℕ)) := by
    rw [hh];unfold L at *;linarith
  have hv : |((track n H b a).card:ℝ) - Grid.measure n H b| ≤ Grid.measure n H b * (1/1000) := by
    unfold track Grid.measure
    rcases he with he|⟨h100,he⟩
    · simpa only [Nat.cast_ofNat] using inc_exc hl (by decide : 0 < 5)
        (Sift.share_coprime _) h2 he n a
    have hp : 0 < L H := by linarith
    have hs := twin hp n (5*H) b hlog 5 a (by decide) (by omega) (Sift.share_coprime _)
    have hd : 0 < 1+log ((↑(5*H:ℕ):ℝ)/↑(5:ℕ)) := by linarith
    have hf : 0 ≤ 9*spanL (L H) b/(1+log ((↑(5*H:ℕ):ℝ)/↑(5:ℕ))) := by
      have := level_pos hp b
      unfold spanL
      positivity
    have hu : 9*spanL (L H) b/(1+log ((↑(5*H:ℕ):ℝ)/↑(5:ℕ))) ≤ 1/2 := by
      rw [div_le_iff₀ hd,hh]
      unfold L at *
      linarith
    have hh' := (pow_le_pow_left₀ hf hu 15).trans (by norm_num : (1/2:ℝ)^15 ≤ 1/1000)
    norm_num only [Nat.cast_ofNat] at hs hh'
    exact hs.1.trans (mul_le_mul_of_nonneg_left hh' (mass_pos ht n b).le)
  have h3 : 999/1000 * Grid.measure n H b ≤ (track n H b a).card := by
    linarith [(abs_le.mp hv).1]
  exact ⟨by exact_mod_cast (by linarith : (900:ℝ) ≤ (track n H b a).card),h3⟩

lemma L8 {H : ℕ} (ht : 10000 ≤ H) : 8 ≤ L H := by
  have h1 : exp (9:ℝ) ≤ H := by
    rw [show (9:ℝ) = ↑(9:ℕ)*1 by norm_num,Real.exp_nat_mul]
    apply (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 9).trans
    exact (by norm_num : (2.7182818286:ℝ)^9 ≤ 10000).trans (by exact_mod_cast ht)
  have h2 := (Real.le_log_iff_exp_le (by positivity : (0:ℝ)<H)).mpr h1
  unfold L
  linarith

end
end A270706.Refine
