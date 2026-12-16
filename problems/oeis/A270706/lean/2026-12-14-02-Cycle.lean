import MassUpper
namespace A270706
namespace Moment
open Finset
noncomputable section

def cycles (q : ℕ) (f : ℕ → ℝ) := ∀ {a b : ℕ}, a ≡ b [MOD q] → f a = f b
def avg (q : ℕ) (f : ℕ → ℝ) := (∑ i ∈ range q, f i) / q

lemma cycles.mul_period {q m : ℕ} {f : ℕ → ℝ} (h : cycles q f) (hd : q ∣ m) :
    cycles m f := fun he => h (he.of_dvd hd)

lemma sum_periods {q : ℕ} {f : ℕ → ℝ} (h : cycles q f) (k : ℕ) :
    ∑ i ∈ range (q*k), f i = (k:ℝ) * ∑ i ∈ range q, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he (i : ℕ) : f (q*k+i) = f i := h Nat.ModEq.modulus_mul_add
    rw [Nat.mul_succ,sum_range_add,ih]
    simp_rw [he]
    push_cast
    ring

lemma avg_dvd {q m : ℕ} {f : ℕ → ℝ} (h : cycles q f) (hm : 0 < m)
    (hd : q ∣ m) : avg m f = avg q f := by
  obtain ⟨k,rfl⟩ := hd
  have hq := Nat.pos_of_mul_pos_right hm
  have hk := Nat.pos_of_mul_pos_left hm
  rw [avg,avg,sum_periods h,Nat.cast_mul]
  field_simp

lemma avg_abs {q : ℕ} {f : ℕ → ℝ} {C : ℝ} (hq : 0 < q)
    (h : ∀ n, |f n| ≤ C) : |avg q f| ≤ C := by
  rw [avg,abs_div,Nat.abs_cast,div_le_iff₀ (by positivity),mul_comm]
  apply (abs_sum_le_sum_abs ..).trans
  simpa using (sum_le_sum (s := range q) fun i _ => h i)

lemma avg_const {q : ℕ} (hq : 0 < q) (c : ℝ) : avg q (fun _ => c) = c := by
  rw [avg,sum_const,card_range,nsmul_eq_mul]
  field_simp

lemma avg_crt {a b : ℕ} {f g : ℕ → ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (hf : cycles a f) (hg : cycles b g) :
    avg (a*b) (fun n => f n * g n) = avg a f * avg b g := by
  unfold avg
  rw [div_mul_div_comm,Nat.cast_mul,sum_mul_sum]
  congr 1
  rw [←sum_product']
  apply sum_bij (fun x _ => (x%a,x%b))
  · exact fun x _ => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt x ha),
      mem_range.mpr (Nat.mod_lt x hb)⟩
  · intro x hx y hy hxy
    have hh : x ≡ y [MOD a*b] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hc).mp (Prod.mk.inj hxy)
    exact hh.eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  · rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := mem_product.mp h
    let z := Nat.chineseRemainder hc i j
    obtain ⟨h1,h2⟩ := z.property
    refine ⟨z.val,mem_range.mpr (Nat.chineseRemainder_lt_mul hc i j ha.ne' hb.ne'),?_⟩
    exact Prod.ext ((@Eq.trans ℕ _ _ _ h1) (Nat.mod_eq_of_lt (mem_range.mp hi)))
      ((@Eq.trans ℕ _ _ _ h2) (Nat.mod_eq_of_lt (mem_range.mp hj)))
  · intro i _
    exact congrArg₂ (· * ·) (hf (Nat.mod_modEq i a).symm) (hg (Nat.mod_modEq i b).symm)

lemma roots_cycle (q : ℕ) : cycles q (fun n => ((rootsAt n q).card:ℝ)) := by
  intro a b h
  have he : rootsAt a q = rootsAt b q := by
    ext i
    simp only [rootsAt,mem_filter]
    have hh : (shift a (i+1)) ≡ (shift b (i+1)) [ZMOD (q:ℤ)] :=
      (((Int.natCast_modEq_iff.mpr h).mul_left 8).add_right 1).sub_right _
    rw [hh.dvd_iff]
  dsimp only
  rw [he]

lemma coeff_cycle (q : ℕ) : cycles q (fun n => coeffMean n q) := by
  intro a b h
  have he : primitiveAF a q = primitiveAF b q := by
    rw [primitiveAF,primitiveAF,ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
    refine sum_congr rfl fun z hz => ?_
    have hd : z.1 ∣ q := ⟨z.2,(Nat.mem_divisorsAntidiagonal.mp hz).1.symm⟩
    exact congrArg (· * _) (roots_cycle _ (h.of_dvd hd))
  simp only [coeffMean,he]

end
end Moment
end A270706
