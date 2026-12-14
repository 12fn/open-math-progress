import WideABC
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

variable {P : ℕ → ℝ}

def signal (c n T m i : ℕ) : ℂ :=
  if safe c n i then (↑(Majority.row c T m (res n i)):ℂ) else 0

def avg (c n H T m i : ℕ) := ∑ d ∈ roughSet 2 (2*T),
    (panel n H T m d i:ℂ)*mean c n d

def kept (c n H T m W i : ℕ) :=
  layer (fun d => band d W) c n H T m i + avg c n H T m i

theorem signal_eq (g : Data n H T) (hi : i<H) (c m : ℕ) :
    signal c n T m i = layer nonzero c n H T m i + avg c n H T m i := by
  have hx := g.lt hi
  rw [signal,weight_filter (by unfold res;omega),Complex.ofReal_sum,layer,avg,← sum_add_distrib]
  have he (d) (hd : d ∈ roughSet 2 (2*T)) :
      chan nonzero c n H T m d i + (panel n H T m d i:ℂ)*mean c n d =
      (Majority.weight T m (res n i) d:ℂ)*(if safe c n i ∧ d ∣ res n i then (chi c d:ℂ) else 0) := by
    have hp := (mem_rough.mp hd).1
    rw [chan,← mul_add,tone_eq hp hx,panel_eq g hi hp]
  rw [sum_congr rfl he]
  by_cases h : safe c n i
  · simp only [h,if_true,true_and,Complex.ofReal_mul]
    exact sum_congr rfl fun d _ => by split <;> simp
  · simp [h]

theorem ribbon (g : Data n H T) (hi : i<H) (c m W : ℕ) :
    signal c n T m i = kept c n H T m W i + layer (highBand W) c n H T m i := by
  rw [signal_eq g hi,kept,add_right_comm]
  congr 1
  rw [layer,layer,layer,← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  rw [chan,chan,chan,← mul_add,tone,tone,tone,← mul_add,← sum_add_distrib]
  congr 2
  exact sum_congr rfl fun a _ => by
    rw [add_comm,highBand,sum_sdiff (show band (56*d) W ⊆ nonzero (56*d) from filter_subset ..)]

theorem mask_small (g : Data n H T) (hr : uniqueAt n H r) (hf : P r=0)
    (hP : Poly 1 H j u P) (hc : c=1 ∨ c=2) (hi : i<H) (m : ℕ) :
    ‖mask P (signal c n T m) i‖ ≤ u*tax (8*n+1) m := by
  have hu := hP.nn
  have hp : 0≤u*tax (8*n+1) m := by unfold tax;positivity
  by_cases he : i=r
  · rw [mask,he,hf,Complex.ofReal_zero,zero_mul,norm_zero]
    exact hp
  rw [mask,signal]
  split
  · rename_i hh
    have hc' := hr i hi he c hc
    rw [present,if_pos hh] at hc'
    have hl : 3*T^2≤4*res n i := by
      have := Nat.pow_le_pow_left hi.le 4
      have := g.lower
      unfold res
      omega
    have hM : res n i ≤ 8*n+1 := by unfold res;omega
    have hv := row_abs g.pos hl (hM.trans g.upper) (by unfold res;omega) hM c m
    rw [hc',Int.cast_zero,sub_zero] at hv
    rw [_root_.norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul (hP.le hi) hv (abs_nonneg _) hu
  · rwa [mul_zero,norm_zero]
theorem masked_le (g : Data n H T) (hr : uniqueAt n H r) (hf : P r=0)
    (hP : Poly 1 H j u P) (hc : c=1 ∨ c=2) (hw : 0<W)
    (hW : 8*(j+4*N m)*W ≤ H) (ha : A+q*W≤H) :
    ‖smear W A q (mask P (kept c n H T m W)) 0‖ ≤
      u*(A*tax (8*n+1) m+56*A*toll T m q) := by
  have hh := smear_norm (fun i hi => mask_small g hr hf hP hc hi m) hw
    (by omega : 0+A+q*W≤H)
  have he (i) (hi : i<H) : mask P (signal c n T m) i =
      mask P (kept c n H T m W) i + mask P (layer (highBand W) c n H T m) i := by
    rw [mask,mask,mask,ribbon g hi c m W,mul_add]
  rw [smear_congr he (by omega : 0+A+q*W≤H),Spectrum.smear_add] at hh
  have ht := (norm_sub_le ..).trans (add_le_add hh (discard_mul g hP hw hW ha c))
  rw [add_sub_cancel_right] at ht
  exact ht.trans_eq (by ring)

def height (n : ℕ) := 2*(n.sqrt.sqrt/3)

theorem upper4 (n : ℕ) : 81*(height n)^4 ≤ 16*n := by
  have ht : (3*(n.sqrt.sqrt/3))^4 ≤ n := by
    rw [show (4:ℕ)=2*2 by rfl,pow_mul,← Nat.le_sqrt',← Nat.le_sqrt',mul_comm]
    exact Nat.div_mul_le_self _ _
  unfold height
  rw [mul_pow] at ht ⊢
  omega

theorem height_pos (hn : 40000000<n) : 52≤height n := by
  have h : 26 ≤ n.sqrt.sqrt/3 := by
    rw [Nat.le_div_iff_mul_le (by decide),Nat.le_sqrt',Nat.le_sqrt']
    omega
  unfold height
  omega

theorem setup (hn : 40000000<n) : Data n (height n) (spanT n) := by
  have h₁ := Nat.sqrt_lt'.mp (Nat.lt_succ_self (8*n+1).sqrt)
  have h₂ := Nat.le_sqrt'.mp (le_refl (8*n+1).sqrt)
  have h₃ : 1000 ≤ (8*n+1).sqrt := Nat.le_sqrt'.mpr (by omega)
  have h₄ := upper4 n
  refine ⟨Nat.succ_pos _,h₁.le,?_,by omega⟩
  unfold spanT
  nlinarith only [h₂,h₃,h₄]

variable {B : ℕ}
theorem wide_bound (h : 8 ≤ B) (hm : M≤2^B) (ha : A≤2^B) (ht : T≤2^B) :
    2*(M:ℝ)*(56*A*toll T (12*B) (512*B)) ≤ 1 := by
  have hv : (2:ℝ)*M*(56*A*((2*(T:ℝ))^2*price (12*B))) ≤ 2^(60*B) := by
    have h₁ : (M:ℝ) ≤ 2^B := by exact_mod_cast hm
    have h₂ : (A:ℝ) ≤ 2^B := by exact_mod_cast ha
    have h₃ : (T:ℝ) ≤ 2^B := by exact_mod_cast ht
    have h₄ : 56*(A:ℝ) ≤ 2^(6+B) := by
      rw [pow_add]; exact mul_le_mul (by norm_num) h₂ (by positivity) (by positivity)
    rw [price,show (4:ℝ)=2^2 by norm_num,← pow_mul]
    apply le_trans (b:=(2:ℝ)*2^B*(2^(6+B)*((2*2^B)^2*(2*2^(2*N (12*B)))) ))
    · gcongr
    rw [← pow_succ' (2:ℝ) B,← pow_mul,← pow_succ',← pow_add,← pow_add,← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    unfold N
    omega
  have hp : (3/4:ℝ)^(512*B) ≤ 1/2^(60*B) :=
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤3/4) (by norm_num)
      (show 3*(60*B)≤512*B by omega)).trans (decay (60*B))
  have hh := mul_le_mul hv hp (by positivity) (by positivity)
  rw [mul_one_div,div_self (by positivity)] at hh
  rw [toll]
  exact le_trans (le_of_eq (by ring)) hh


theorem accurate (hn : 40000000<n) (ha : A ≤ height n) :
    A*tax (8*n+1) (12*bits n)+56*A*toll (spanT n) (12*bits n) (512*bits n)
      ≤ 1/(↑(8*n+1:ℕ):ℝ) := by
  have h : 8≤bits n := Nat.succ_le_succ
    (Nat.le_log_of_pow_le (by decide : 1<2) (by omega : 2^7 ≤ 8*n+1))
  have hm : A ≤ 2^bits n := by
    have := (setup hn).size
    have := Nat.le_self_pow (by decide : 4≠0) (height n)
    exact le_trans (by omega) (precision n)
  have h₁ := mass_bound (by omega : 2≤bits n) (precision n) hm
  have h₂ := wide_bound h (precision n) hm ((span_upper hn).trans (precision n))
  rw [le_div_iff₀ (by positivity)]
  linarith only [h₁,h₂]

end
end A262954.Wide
