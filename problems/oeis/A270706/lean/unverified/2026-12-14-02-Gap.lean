import Pairs
namespace A270706
open OMA.S_oeis_a270706

def T (z : ℕ) : ℕ := z*(z+1)/2
def F (x : ℕ) : ℕ := x^2*T x

lemma cast_T (z : ℕ) : (T z : ℤ) = triangular z := by
  unfold T triangular
  push_cast; rfl

lemma twice_T (z : ℕ) : 2*T z = z*(z+1) := by
  zify
  rw [cast_T,double_T]

lemma T_step (z : ℕ) : T (z+1) = T z + z + 1 := by
  nlinarith [twice_T z,twice_T (z+1)]

lemma two_explicit (z y j : ℕ) (hy : 0 < y) :
    DoubleRep (1+9*(T z+y^2)+F j) := by
  let x : ℤ := if j = 0 then -1 else j
  have hx : x ≠ 0 := by unfold x; split <;> omega
  have ex : (F j : ℤ) = x^2*triangular x := by
    unfold x
    split
    · subst j
      decide
    · unfold F; push_cast; rw [cast_T]
  let v := (z:ℤ) - 4*y
  let u := if 0 ≤ v then v else -1-v
  have hu : 0 ≤ u := by unfold u; split <;> omega
  have eu : 2*triangular u = ((z:ℤ)-4*y)*(z-4*y+1) := by
    rw [double_T]
    unfold u v
    split <;> ring
  refine ⟨(x,3*y,3*z+1),(x,2*z+1+y,u),⟨hx,?_,?_,?_⟩,⟨hx,?_,hu,?_⟩,?_⟩
  · dsimp; omega
  · dsimp; omega
  · dsimp; rw [ex,cast_T]
    apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
    linear_combination double_T (3*z+1) - 9*double_T z
  · dsimp; omega
  · dsimp; rw [ex,cast_T]
    apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
    linear_combination eu - 9*double_T z
  · intro h
    have e : (3:ℤ)*y=2*z+1+y := congrArg (fun t : ℤ × ℤ × ℤ => t.2.1) h
    omega


lemma pick_level (f : ℕ → ℕ) (n : ℕ) (h0 : f 0 ≤ n) (he : ∃ k, n < f k) :
    ∃ k, f k ≤ n ∧ n < f (k+1) := by
  classical
  have hk := Nat.find_spec he
  obtain ⟨k,h⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find he ≠ 0 by
    intro e; rw [e] at hk; omega)
  exact ⟨k, le_of_not_gt (Nat.find_min he (by omega : k < Nat.find he)),by rw [h] at hk; exact hk⟩

lemma pick_pair {n : ℕ} (hn : 10 ≤ n) :
    ∃ z y, 0 < y ∧ 1+9*(T z+y^2) ≤ n ∧
      n < 1+9*(T z+y^2) + 27*y ∧ y^4 ≤ n := by
  obtain ⟨z,hz,hz'⟩ := pick_level (fun z => 10+9*T z) n (by simpa [T]) (by
    exact ⟨n,by nlinarith [twice_T n]⟩)
  obtain ⟨j,hj,hj'⟩ := pick_level (fun j => 1+9*(T z+(j+1)^2)) n
    (by dsimp; linarith) ⟨n, by nlinarith [Nat.zero_le (T z)]⟩
  refine ⟨z,j+1,by omega,hj,by linarith,?_⟩
  rw [T_step] at hz'
  have hle : (j+1)^2 ≤ z+1 := by omega
  rw [show (j+1)^4 = ((j+1)^2)^2 by ring]
  exact (Nat.pow_le_pow_left hle 2).trans (by nlinarith [twice_T z])


lemma quartic_lb (j : ℕ) : j^4 ≤ 2*F j := by
  unfold F
  nlinarith [congrArg (fun t : ℕ => j^2*t) (twice_T j), Nat.zero_le (j^3)]

lemma quartic_gap (j : ℕ) (hj : 0 < j) : F (j+1) ≤ F j + 16*j^3 := by
  unfold F
  have h1 := congrArg (fun t : ℕ => j^2*t) (twice_T j)
  have h2 := congrArg (fun t : ℕ => (j+1)^2*t) (twice_T (j+1))
  have h3 : j ≤ j^2 := by nlinarith
  have h4 : j^2 ≤ j^3 := by nlinarith
  nlinarith

theorem approach_from_below {n : ℕ} (hn : 10 ≤ n) :
    ∃ m : ℕ, DoubleRep m ∧ m ≤ n ∧ (n-m)^16 ≤ 16^16 * 54^12 * n^3 := by
  obtain ⟨z,y,hy,hy1,hy2,hy4⟩ := pick_pair hn
  let b := 1+9*(T z+y^2)
  let R := n-b
  have hr : R < 27*y := by dsimp [R,b]; omega
  obtain ⟨j,hj,hj'⟩ := pick_level F R (by simp [F])
    ⟨2*R+1,by
      have hv : 2*R+1 ≤ (2*R+1)^4 := Nat.le_self_pow (by decide : 4 ≠ 0) _
      have := quartic_lb (2*R+1)
      omega⟩
  refine ⟨b+F j,two_explicit z y j hy,?_,?_⟩
  · dsimp [R,b] at *; omega
  have gap : n-(b+F j) ≤ 16*j^3 := by
    by_cases h : j = 0
    · subst j
      have : F (0+1) = 1 := by decide
      dsimp [R,b] at *; omega
    · have := quartic_gap j (by omega)
      dsimp [R,b] at *; omega
  have j4 : j^4 ≤ 54*y := by have := quartic_lb j; omega
  calc
    _ ≤ (16*j^3)^16 := Nat.pow_le_pow_left gap 16
    _ = 16^16*(j^4)^12 := by ring
    _ ≤ 16^16*(54*y)^12 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left j4 12)
    _ = 16^16*54^12*(y^4)^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy4 3)

end A270706
