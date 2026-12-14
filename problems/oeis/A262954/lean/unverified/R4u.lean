import R4t
open OMA.S_oeis_a262954
namespace A262954
namespace RedLog
open Finset Sift SplitSieve Straight
open scoped Classical
noncomputable section
variable {n N H m i r p q K X Y Z M b : ℕ} {S T d : Finset ℕ} {u v t : ℝ} {a : ℕ → ℝ}
open Local Wave Bilinear LowFreq
open scoped ComplexConjugate
variable {x y b₁ b₂ c l h j W A L : ℕ}

theorem red_nonzero (hb : 1 < b) : red b ⊆ nonzero b := by
  intro h hh
  obtain ⟨hl,hc⟩ := mem_red.mp hh
  refine mem_erase.mpr ⟨?_,mem_range.mpr hl⟩
  rintro rfl
  simp at hc
  omega

theorem tail_block (hw : 0 < W) (hb : 1 < b) (n m r A q : ℕ) :
    ‖blockSum (tailSet W) n m r W A q b‖ ≤
      (blocked n b).card * ((A:ℝ)*(1/2)^q) := by
  have ht : tailSet W b ⊆ range b := sdiff_subset.trans ((red_nonzero hb).trans (erase_subset ..))
  have hn : (tailSet W b).card ≤ b := (card_le_card ht).trans (card_range _).le
  have hp : 0 < b := by omega
  have hu (h : ℕ) (hh : h ∈ tailSet W b) := kernel_high hw hp
    (red_nonzero hb (mem_sdiff.mp hh).1)
    (fun he => (mem_sdiff.mp hh).2 (mem_inter.mpr ⟨(mem_sdiff.mp hh).1,he⟩)) A q
  apply le_trans (block_le hu n m r)
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hn : ((tailSet W b).card:ℝ) ≤ b)
      (by positivity : (0:ℝ) ≤ A*(1/2)^q)) (Nat.cast_nonneg _)).trans_eq (by ring)

theorem support_size (n Z : ℕ) : (support n Z).card ≤ 8*n+1 := by
  have he : Set.InjOn modulus ↑(support n Z) := by
    intro d hd s hs h
    exact (mod_primes (support_ps hd)).symm.trans
      ((congrArg Nat.primeFactors h).trans (mod_primes (support_ps hs)))
  have hu : (support n Z).image modulus ⊆ Icc 1 (8*n+1) := by
    intro b hb
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hb
    exact mem_Icc.mpr ⟨mod_val (support_ps hd),support_le hd⟩
  rw [← card_image_of_injOn he]
  exact (card_le_card hu).trans (by rw [Nat.card_Icc]; omega)


def peak (n m r Z W A q : ℕ) := weighted (thin W) n m r Z W A q

theorem tail_estimate (g : Range n Z H K) (hw : 0 < W) (m r A q : ℕ) :
    ‖weighted (tailSet W) n m r Z W A q‖ ≤
      ((8*n+1:ℕ):ℝ)^2 * scale n * (A*(1/2)^q) := by
  let M := 8*n+1
  have hn := scale_nn n
  have he (d : Finset ℕ) (hd : d ∈ support n Z) :
      ‖(amp n Z d:ℂ)*blockSum (tailSet W) n m r W A q (modulus d)‖ ≤
        scale n * (M * (A*(1/2:ℝ)^q)) := by
    have hl := g.fine.1.trans (support_lt hd)
    have hc : (blocked n (modulus d)).card ≤ M :=
      (card_le_card (filter_subset ..)).trans ((card_range _).le.trans (support_le hd))
    rw [_root_.norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (amp_abs g hd) ((tail_block hw hl n m r A q).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))) (norm_nonneg _) hn
  apply le_trans ((norm_sum_le ..).trans (sum_le_sum he))
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast support_size n Z : ((support n Z).card:ℝ) ≤ (M:ℝ)) (by positivity))
  unfold M
  ring_nf
  exact le_rfl

theorem peak_error (g : Range n Z H K) (hm : smooth Z m) (hr : r < m) (hw : 0 < W)
    (ha : A+q*W = len m H r) :
    |row H m r (centered n Z) - (peak n m r Z W A q).re| ≤
      q*(W:ℝ)*scale n + ((8*n+1:ℕ):ℝ)^2*scale n*(A*(1/2)^q) := by
  have he := norm_sub_le_norm_sub_add_norm_sub (row H m r (centered n Z):ℂ)
    (weighted red n m r Z W A q) (peak n m r Z W A q)
  have ht := (Complex.abs_re_le_norm _).trans he
  rw [Complex.sub_re,Complex.ofReal_re,peak,split_weight] at ht
  exact ht.trans (add_le_add (smear_row g hm hr hw ha) (tail_estimate g hw m r A q))

end
end RedLog


end A262954
