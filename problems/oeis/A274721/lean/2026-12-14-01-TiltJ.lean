import TiltI
namespace OMA.A274721.Tilt
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (cn svd Frame cap cap_pos frame_up frame_bound product_formula comp_coeff
  two expand Index Take left)
variable {N K n Q d i h e : ℕ}
def G : ℝ := 102185/100000

theorem absorb (hr : 800000 ≤ Q) (hn : n ≤ 128*Q+127) :
    (5:ℝ)^127 * G^n ≤ B^(128*Q) := by
  have h : (5:ℝ)^127 * G^127 ≤ Real.sqrt ε ^ Q := by
    apply le_of_sq_le_sq _ (by have := epos; positivity)
    rw [← pow_mul,Nat.mul_comm Q 2,pow_mul,Real.sq_sqrt epos.le,← mul_pow,← pow_mul]
    refine le_trans ?_ (exp_bound (a:=3*(127*2)) (by omega))
    rw [pow_mul (2:ℝ) 3]
    exact pow_le_pow_left₀ (by unfold G; positivity) (by unfold G; norm_num) _
  have v : Real.sqrt ε * G^128 ≤ B^128 := by
    apply le_of_sq_le_sq _ (by have := bpos; positivity)
    rw [mul_pow,Real.sq_sqrt epos.le]
    unfold G ε B
    norm_num
  have g : 1 ≤ G := by unfold G; norm_num
  have gp := zero_lt_one.trans_le g
  calc
    _ ≤ (5:ℝ)^127 * G^(128*Q+127) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ g hn) (by positivity)
    _ = (5^127 * G^127) * (G^128)^Q := by rw [pow_add,pow_mul]; ring
    _ ≤ (Real.sqrt ε * G^128)^Q := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := by
      rw [pow_mul B]
      exact pow_le_pow_left₀ (by have := epos; positivity) v _

theorem mag_floor {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hn : 105000000 < n) :
    (102185/100000:ℝ)^n < mag c := by
  let Q := n/128
  have hr : 800000 ≤ Q := by unfold Q; omega
  have hb : n ≤ 128*Q+127 := by unfold Q; omega
  have he : 128*Q+(n-128*Q) = n := by unfold Q; omega
  have sc' : (J^(128*Q)*(J^(n-128*Q)*c)).im = -1 := by
    rw [← mul_assoc,← pow_add,he]; exact sc
  have a := (absorb hr hb).trans_lt (exponential sc' hr)
  rw [mag_mul,show mag (J^(n-128*Q)) = mag J ^ (n-128*Q) by simp [mag]] at a
  have hm : 0 ≤ mag c := norm_nonneg _
  have hj : 0 ≤ mag J := norm_nonneg _
  have ht : mag J ≤ 5 := by
    have : mag J ^ 2 = 17 := Near.norm_pi
    nlinarith
  have j : mag J^(n-128*Q) ≤ 5^127 := (pow_le_pow_left₀ hj ht _).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))
  by_contra! h
  exact a.not_ge (mul_le_mul j h hm (by positivity))

theorem large_root {x n : ℕ} (hn : 105000000 < n) (hd : 17^n ∣ x^2+1) :
    (17 * (102185/100000)^2:ℝ)^n < (x:ℝ)^2 + 1 := by
  obtain ⟨z,hz,⟨c,e⟩,_⟩ := oriented (by omega) hd
  have bn := mag_floor (c:=c) (by rw [← e]; simp [I]) hn
  have eq := norm_quot e
  rw [hz] at eq
  have t : (x:ℝ)^2+1 = 17^n * (c.norm:ℝ) := by
    rw [← GaussianInt.abs_natCast_norm]
    exact_mod_cast eq
  rw [mul_pow,t,← mag_sq]
  rw [← pow_mul, Nat.mul_comm 2 n, pow_mul]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ bn (by positivity) (by decide : (2:ℕ) ≠ 0)) (by positivity)


theorem root_size {x n : ℕ} (hn : 105000000 < n) (hd : 17^n ∣ x^2+1) :
    (4213/1000:ℝ)^n < x := by
  have h := large_root hn hd
  let r : ℝ := 4213/1000
  let b : ℝ := 17 * (102185/100000)^2
  have h1 := Near.power_diff (by unfold r; norm_num : 1 ≤ r^2)
    (show r^2 ≤ b by unfold r b; norm_num) n
  have h2 : (1:ℝ) ≤ n*(b-r^2) := by
    have ht : (105000000:ℝ) < n := by exact_mod_cast hn
    unfold r b
    linarith
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  change (r^n)^2 < (x:ℝ)^2
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  change b^n < _ at h
  linarith


open OMA.S_oeis_a274721

def InWindow (n x : ℕ) : Prop :=
  (4213/1000:ℝ)^n < x ∧ x < limit5 n ∧ 17^n ∣ x^2+1 ∧ ¬17^(n+1) ∣ x^2+1

theorem window_iff : Exception n ↔ 105000000 < n ∧ ∃! x, InWindow n x := by
  constructor
  · intro he
    have hl := exception_large he
    obtain ⟨x,hx,dx,ex⟩ := (exception_iff_short he.1).mp he
    refine ⟨hl,x,⟨root_size hl dx,hx,dx,ex⟩,?_⟩
    rintro y ⟨_,hy,dy,_⟩
    have b := (limit_spec he.1).1
    have p : 2*5^n < (17:ℕ)^n := by
      have w : 2 < (3:ℕ)^n := lt_of_lt_of_le (by decide : 2 < (3:ℕ)^1)
        (Nat.pow_le_pow_right (by decide) (by omega))
      calc
        _ < 3^n * 5^n := Nat.mul_lt_mul_of_pos_right w (by positivity)
        _ ≤ 17^n := by rw [← mul_pow]; exact Nat.pow_le_pow_left (by decide) n
    by_contra ne
    have := root_sum (by decide) (by decide) (by omega) dy dx ne (by omega) (by omega)
    omega
  · rintro ⟨hl,x,⟨_,hx,dx,ex⟩,_⟩
    exact (exception_iff_short (by omega)).mpr ⟨x,hx,dx,ex⟩

theorem small_limit (hn : 1 < n) (h : (limit5 n : ℝ) ≤ (4213/1000:ℝ)^n) :
    a n = A034939 n ∨ a n = 5^n - A034939 n := by
  by_contra bad
  obtain ⟨_,x,⟨l,u,_⟩,_⟩ := window_iff.mp ⟨hn,bad⟩
  exact l.not_ge ((show (x:ℝ) < limit5 n by exact_mod_cast u).le.trans h)

theorem from_window (cover : ∀ n x : ℕ, 105000000 < n → ¬ InWindow n x) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  obtain ⟨l,x,hx,_⟩ := window_iff.mp ⟨hn,bad⟩
  exact cover n x l hx


end
end OMA.A274721.Tilt
