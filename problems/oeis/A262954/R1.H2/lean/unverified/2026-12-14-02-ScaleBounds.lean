import RangeMeans
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
def start (T d : ℕ) := max 1 ((T-1)/(2*d))

theorem start_pos (T d : ℕ) : 0 < start T d := by unfold start;omega

theorem start_le (hd : 0<d) (ht : d≤2*T) : start T d ≤ 2*T/d := by
  apply max_le
  · rw [Nat.le_div_iff_mul_le hd,one_mul];exact ht
  rw [Nat.le_div_iff_mul_le hd]
  have h := Nat.div_mul_le_self (T-1) (2*d)
  rw [← mul_assoc,mul_comm _ 2,mul_assoc] at h
  omega

theorem first_flat (ht : 0<T) (hd : 0<d) (m R : ℕ) (hi : 0< i) (he : i≤ start T d) :
    Majority.weight T m R (d*i) = Majority.weight T m R (d*start T d) := by
  by_cases h : start T d=1
  · rw [show i=start T d by omega]
  have hh : 2*(d*start T d)<T := by
    have hu : start T d ≤ (T-1)/(2*d) := by unfold start at *;omega
    rw [Nat.le_div_iff_mul_le (by positivity)] at hu
    rw [← mul_assoc,mul_comm (2*d)]
    omega
  rw [Majority.weight,Majority.weight,if_pos hh,if_pos (lt_of_le_of_lt
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left d he)) hh)]

def lowerScale (T d : ℕ) (u : ℝ) := if 2*d<T then 2*u else min 0 (2*u)
def upperScale (T d : ℕ) (u : ℝ) := if 2*d<T then 2*u else max 0 (2*u)

theorem scale_compare (ht : 0<T) (hr : R≤T^2) (hu : d≤2*T) (m : ℕ) (u : ℝ) :
    lowerScale T d u ≤ Majority.weight T m R d * u ∧
    Majority.weight T m R d * u ≤ upperScale T d u := by
  unfold lowerScale upperScale
  split
  · rename_i hh;rw [Majority.weight,if_pos hh];exact ⟨le_rfl,le_rfl⟩
  have hv := weight_in ht hr hu m
  rcases le_total 0 u with he|he
  · exact ⟨min_le_of_left_le (mul_nonneg hv.1 he),le_max_of_le_right
      (mul_le_mul_of_nonneg_right hv.2 he)⟩
  exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right hv.2 he),le_max_of_le_left
    (mul_nonpos_of_nonneg_of_nonpos hv.1 he)⟩

def atScale (c n T m R j : ℕ) :=
  primeSum c n (2*T) (onSeven (Majority.weight T m R) j)

theorem bound_scale (ht : 0<T) (hr : R≤T^2) (hu : 7^j≤2*T) (m : ℕ)
    (h : within (reducedCoeff c n) (start T (7^j)) (2*T/7^j) u v) :
    lowerScale T (7^j) u ≤ atScale c n T m R j ∧
    atScale c n T m R j ≤ upperScale T (7^j) v := by
  have hd : 0<7^j := by positivity
  have he := weighted_within (w:=onSeven (Majority.weight T m R) j)
    (start_pos ..) (start_le hd hu) h (fun _ => first_flat ht hd m R)
    (fun i => weight_nn ht hr _ _) (fun _ _ hi => weight_anti ht hr m (Nat.mul_le_mul_left _ hi))
  simp only [onSeven,scaled,mul_one] at he
  rw [atScale,as_partialSum,trim_partialSum (Nat.div_le_self (2*T) (7^j)) _ (by
    intro i hi
    rw [Nat.div_lt_iff_lt_mul hd,mul_comm i] at hi
    rw [onSeven,scaled,weight_stop _ _ _ _ hi,zero_mul])]
  exact ⟨(scale_compare ht hr hu m u).1.trans he.1, he.2.trans (scale_compare ht hr hu m v).2⟩

end
end A262954.Wide
