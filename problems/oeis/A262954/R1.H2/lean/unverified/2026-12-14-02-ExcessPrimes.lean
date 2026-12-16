import ExcessMoment

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

theorem reserve_power (hz : 1≤Z) (hl : 7≤log Z) (hx : X≤Z^(16+j)) (n : ℕ) :
    reserve n X ≤ 12^j*reserve n (Z^16) := by
  induction j generalizing X with
  | zero => simpa using reserve_mono hx n
  | succ j ih =>
    have ht : 8*(log Z+7)≤log (↑(Z^(16+j):ℕ)) := by
      rw [Nat.cast_pow,log_pow]
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (show 0≤log Z by linarith)]
    rw [← add_assoc,pow_succ] at hx
    apply (moment_gain hz (by positivity) ht hx n).trans
    rw [pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih le_rfl) (by norm_num)

structure Strip (S : Finset ℕ) (V B A : ℕ) : Prop where
  small : V<B
  prime : ∀ p∈S, p.Prime
  lower : ∀ p∈S, B≤p
  upper : ∀ p∈S, p*V≤A

def fuel (n : ℕ) (S : Finset ℕ) := ∑ p∈S,surplus n p/p

theorem Strip.prod_mem (h : Strip S V B A) {z : ℕ × ℕ} (hz : z∈S ×ˢ Icc 1 V) :
    z.1*z.2∈Icc B A := by
  obtain ⟨hp,he⟩ := mem_product.mp hz
  exact mem_Icc.mpr ⟨(h.lower _ hp).trans (Nat.le_mul_of_pos_right _ (mem_Icc.mp he).1),
    (Nat.mul_le_mul_left _ (mem_Icc.mp he).2).trans (h.upper _ hp)⟩

theorem Strip.coprime (h : Strip S V B A) (hp : p∈S) (he : e∈Icc 1 V) :
    p.Coprime e := by
  apply (h.prime _ hp).coprime_iff_not_dvd.mpr
  have ht := (mem_Icc.mp he).2.trans_lt (h.small.trans_le (h.lower _ hp))
  exact fun hh => ht.not_ge (Nat.le_of_dvd (mem_Icc.mp he).1 hh)

theorem Strip.prod_inj (h : Strip S V B A) :
    Set.InjOn (fun z : ℕ×ℕ => z.1*z.2) ↑(S ×ˢ Icc 1 V) := by
  rintro ⟨p,d⟩ h₁ ⟨q,e⟩ h₂ he
  obtain ⟨hp,hd⟩ := mem_product.mp h₁
  obtain ⟨hq,hq'⟩ := mem_product.mp h₂
  change p*d=q*e at he
  have hpd : p∣q*e := he ▸ dvd_mul_right ..
  have ht := (h.coprime hp hq').dvd_of_dvd_mul_right hpd
  have hh := (Nat.prime_dvd_prime_iff_eq (h.prime _ hp) (h.prime _ hq)).mp ht
  change p=q at hh
  subst q
  rw [Nat.eq_of_mul_eq_mul_left (h.prime _ hp).pos he]

theorem Strip.bulk_lower (h : Strip S V B A) (n : ℕ) :
    fuel n S * reserve n V ≤ bulk (unram n) B A := by
  have hs : (S ×ˢ Icc 1 V).image (fun z => z.1*z.2) ⊆ Icc B A := by
    rintro d hd
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
    exact h.prod_mem hz
  unfold bulk
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ =>
    div_nonneg (unram_nn n _) (by positivity)))
  rw [sum_image h.prod_inj,sum_product,fuel,sum_mul,reserve,avg]
  apply sum_le_sum
  intro p hp
  rw [mul_sum]
  apply sum_le_sum
  intro e he
  change _ ≤ surplus n (p*e)/(↑(p*e:ℕ):ℝ)
  rw [(surplus_mult n).map_mul_of_coprime (h.coprime hp he),Nat.cast_mul]
  exact le_of_eq (by ring)

end
end A262954.LogMean

