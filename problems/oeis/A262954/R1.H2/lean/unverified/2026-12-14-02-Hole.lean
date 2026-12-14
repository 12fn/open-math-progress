import Masked
namespace A262954.Majority
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

variable {P : ℕ → ℝ}

def blank (n H r : ℕ) := ∀ i<H, i≠r → ∀ c, c=1 ∨ c=2 → sigma c (Sift.residual n i)=0

theorem one_blank (hf : ¬GoalAt n) (g : Box n H T) (hp : 0<H) :
    ∃ r<H, blank n H r := by
  have he (i) (hi : i<H) (h : ¬∃ y, OMA.S_oeis_a262954.P n (point n i) y)
      (c) (hc : c=1 ∨ c=2) : sigma c (Sift.residual n i)=0 := by
    rcases hc with rfl|rfl
    · exact miss_zero hf g.le hi h
    · by_contra hh
      exact h (of_sigma (phase_spec g.le hi).1 hh)
  by_cases hh : ∃ i<H, ∃ y, OMA.S_oeis_a262954.P n (point n i) y
  · obtain ⟨r,hr,y,hy⟩ := hh
    refine ⟨r,hr,fun i hi hne => he i hi ?_⟩
    rintro ⟨z,hz⟩
    exact hf (ofTwo hy hz (.inl (by unfold point;omega)))
  exact ⟨0,hp,fun i hi _ => he i hi fun h => hh ⟨i,hi,h⟩⟩

theorem row_abs (ht : 0<T) (hl : 3*T^2 ≤ 4*R) (hu : R ≤ T^2) (hm : R%8=1)
    (hM : R ≤ M) (c m : ℕ) :
    |row c T m R - sigma c R| ≤ tax M m := by
  have hr : 0<R := by omega
  have he (d : ℕ) (hd : d ∈ R.divisors) : R/d ∈ R.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1,hr.ne'⟩
  have hv (d : ℕ) (hd : d ∈ R.divisors) : R/(R/d) = d :=
    Nat.div_div_self (Nat.mem_divisors.mp hd).1 hr.ne'
  have h : row c T m R = ∑ d ∈ R.divisors,weight T m R (R/d) * (chi c d:ℝ) := by
    symm
    refine sum_bij' (fun d _ => R/d) (fun d _ => R/d) he he hv hv ?_
    intro d hd
    rw [Joint.complement_chi c hm (Nat.mem_divisors.mp hd).1]
  have hc : R.divisors.card ≤ M := by
    have hh : R.divisors ⊆ Icc 1 M := by
      intro d hd
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,(Nat.le_of_dvd hr (Nat.mem_divisors.mp hd).1).trans hM⟩
    simpa using card_le_card hh

  have ha (d) (hd : d ∈ R.divisors) :
      |weight T m R d * (chi c d:ℝ) + weight T m R (R/d) * (chi c d:ℝ) - 2*(chi c d:ℝ)| ≤
        2*(3/4:ℝ)^m := by
    rw [← add_mul,← sub_mul,abs_mul,show |(chi c d:ℝ)|=1 by unfold chi;split <;> norm_num,mul_one]
    have hdv := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
    simpa only [hdv] using pair (d:=d) (r:=R/d) ht (by rwa [hdv]) (by rwa [hdv]) m
  have hb := (abs_sum_le_sum_abs ..).trans (sum_le_sum ha)
  rw [sum_sub_distrib,sum_add_distrib,← h,← mul_sum,sum_const,nsmul_eq_mul,
    show (∑ d ∈ R.divisors,weight T m R d*(chi c d:ℝ))=row c T m R by rfl,
    show (∑ d ∈ R.divisors,(chi c d:ℝ))=sigma c R by rw [sigma,Int.cast_sum]] at hb
  have hh := mul_le_mul_of_nonneg_right (show (R.divisors.card:ℝ) ≤ M by exact_mod_cast hc)
    (show 0≤2*(3/4:ℝ)^m by positivity)
  unfold tax

  rw [abs_le] at hb ⊢
  constructor <;> linarith only [hb,hh,show 0≤(M:ℝ)*(3/4)^m by positivity]

theorem mask_small (g : Box n H T) (hr : blank n H r) (hf : P r=0)
    (hP : Poly n H j u P) (hc : c=1 ∨ c=2) (hi : i<H) (m : ℕ) :
    ‖mask P (signal c n T m) i‖ ≤ u*tax (8*n+1) m := by
  have hu := hP.nn
  by_cases he : i=r
  · rw [mask,he,hf,Complex.ofReal_zero,zero_mul,norm_zero]
    unfold tax
    positivity
  obtain ⟨hl,hM⟩ := g.fit hi
  have hh := row_abs g.pos hl (hM.trans g.upper) (by unfold Sift.residual;omega) hM c m
  rw [hr i hi he c hc,Int.cast_zero,sub_zero] at hh
  rw [mask,signal,_root_.norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_mul (hP.le hi) hh (abs_nonneg _) hu

theorem smear_norm {F : ℕ → ℂ} (h : ∀ i<H, ‖F i‖ ≤ u) (hw : 0<W) (ha : b+A+q*W≤H) :
    ‖smear W A q F b‖ ≤ A*u := by
  induction q generalizing b with
  | zero =>
    rw [smear]
    exact LowFreq.range_norm _ fun i hi => h _ (by omega)
  | succ q ih =>
    rw [Nat.succ_mul] at ha
    rw [smear,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity),mul_comm _ (W:ℝ)]
    exact LowFreq.range_norm _ fun i hi => ih (by omega)

theorem masked_le (g : Box n H T) (hr : blank n H r) (hf : P r=0)
    (hP : Poly n H j u P) (hc : c=1 ∨ c=2) (hw : 0<W)
    (hW : 8*(j+4*N m)*W ≤ H) (ha : A+q*W≤H) :
    ‖smear W A q (mask P (kept c n H T m W)) 0‖ ≤
      u*(A*tax (8*n+1) m+A*toll T m q) := by
  have hh := smear_norm (fun i hi => mask_small g hr hf hP hc hi m) hw
    (by omega : 0+A+q*W≤H)
  have he (i) (hi : i<H) : mask P (signal c n T m) i =
      mask P (kept c n H T m W) i + mask P (layer (highBand W) c n H T m) i := by
    rw [mask,mask,mask,ribbon g hi c m W,mul_add]
  rw [smear_congr he (by omega : 0+A+q*W≤H),Spectrum.smear_add] at hh
  have ht := (norm_sub_le ..).trans (add_le_add hh (discard_mul g hP hw hW ha c))
  rw [add_sub_cancel_right] at ht
  exact ht.trans_eq (by ring)

end
end A262954.Majority
