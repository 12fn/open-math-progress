import Jump
namespace A262954.Majority
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

variable {f : ℕ → ℝ}
def price (m : ℕ) : ℝ := 2*4^(N m)

theorem poly_vote (ha : Poly n H 4 2 f) (hb : Poly n H 4 2 (fun i => 1-f i)) (m : ℕ) :
    Poly n H (4*N m) (price m) (fun i => vote m (f i)) := by
  let w (j) := (2:ℝ)^(N m)*(N m).choose j
  have hp (j) (hj : j ∈ range (N m+1)) : Poly n H (4*N m) (w j)
      (fun i => if m<j then term m j (f i) else 0) := by
    by_cases h : m<j
    · simp only [if_pos h,term]
      have hh := ((ha.pow j).mul (hb.pow (N m-j))).mul
        (Poly.const (j:=0) (abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) ((N m).choose j))).le)
      rw [← mul_add,← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))] at hh
      exact hh
    · simp only [if_neg h]
      exact Poly.const (by unfold w;rw [abs_zero];positivity)
  have hh := (Poly.const (j:=0) (n:=n) (H:=H) (by norm_num : |(2:ℝ)|≤2)).mul
    (Poly.sum _ hp)
  have he : ∑ j ∈ range (N m+1),w j = 4^(N m) := by
    unfold w
    rw [← mul_sum,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
    norm_num
  rw [he,zero_add] at hh
  exact hh

def slope (T d H : ℕ) := (8:ℝ)*(2*(H:ℝ))^4/(4*d*T)
def chart (n H T d i : ℕ) := pos T (8*n+1) d + (-slope T d H)*(coord n H i)^4
def panel (n H T m d i : ℕ) :=
  if 2*d<T then (2:ℝ) else if d≤2*T then vote m (chart n H T d i) else 0

theorem chart_eq (e : Box n H T) (hi : i<H) (hd : 0<d) :
    chart n H T d i = pos T (Sift.residual n i) d := by
  have hh : 0<H := by omega
  have ht := e.pos
  have ha := (phase_spec e.le hi).1.le
  simp only [chart,pos,coord,slope,Sift.residual,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
    Nat.cast_ofNat,Nat.cast_sub ha,Nat.cast_pow,point]
  field_simp
  ring

theorem panel_eq (e : Box n H T) (hi : i<H) (hd : 0<d) :
    panel n H T m d i = weight T m (Sift.residual n i) d := by
  simp only [weight,panel,chart_eq e hi hd]

theorem poly_chart (e : Box n H T) (hd : T≤2*d) (hd' : d≤2*T) :
    Poly n H 4 2 (chart n H T d) ∧ Poly n H 4 2 (fun i => 1-chart n H T d i) := by
  have ht := e.pos
  have hp : 0<d := by omega
  have ha : 0 ≤ (8*(n:ℝ)+1)/d := by positivity
  have hb : ((8*n+1:ℕ):ℝ)/d ≤ 2*T := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (show 8*n+1 ≤ 2*T*d by nlinarith [e.upper])
  have hc : |((↑(8*n+1:ℕ):ℝ)/d-d)/(2*T)| ≤ 1 := by
    rw [abs_div,abs_of_nonneg (by positivity : (0:ℝ)≤2*T),div_le_one (by positivity),abs_le]
    exact ⟨by linarith [show (d:ℝ)≤2*T by exact_mod_cast hd',
      show (0:ℝ) ≤ (↑(8*n+1:ℕ):ℝ)/d by positivity],by linarith [Nat.cast_nonneg (α:=ℝ) d]⟩
  have h₁ : |pos T (8*n+1) d| ≤ 1 := by
    unfold pos;rw [abs_le];constructor <;> linarith only [(abs_le.mp hc).1,(abs_le.mp hc).2]
  have h₂ : |1-pos T (8*n+1) d| ≤ 1 := by
    unfold pos;rw [abs_le];constructor <;> linarith only [(abs_le.mp hc).1,(abs_le.mp hc).2]
  have hs : |slope T d H| ≤ 1 := by
    unfold slope
    rw [abs_of_nonneg (by positivity),div_le_one (by positivity)]
    exact_mod_cast (show 8*(2*H)^4 ≤ 4*d*T by nlinarith [e.upper,e.small])
  constructor
  · exact ((Poly.const (j:=4) h₁).add (Poly.single 4 (-slope T d H))).up le_rfl
      (by rw [abs_neg];linarith only [hs])
  · have he (i) : 1-chart n H T d i =
        (1-pos T (8*n+1) d)+slope T d H*(coord n H i)^4 := by unfold chart;ring
    simp_rw [he]
    exact ((Poly.const (j:=4) h₂).add (Poly.single 4 (slope T d H))).up le_rfl
      (by linarith only [hs])

theorem poly_panel (e : Box n H T) (d m : ℕ) :
    Poly n H (4*N m) (price m) (panel n H T m d) := by
  have he : 2 ≤ price m := by
    unfold price
    exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))
  unfold panel
  by_cases hd : 2*d<T
  · simp only [if_pos hd]
    exact Poly.const (by rw [abs_of_pos (by norm_num)]; exact he)
  simp only [if_neg hd]
  by_cases h : d≤2*T
  · simp only [if_pos h]
    exact poly_vote (poly_chart e (by omega) h).1 (poly_chart e (by omega) h).2 m
  simp only [if_neg h]
  exact Poly.const (by rw [abs_zero];linarith)

end
end A262954.Majority
