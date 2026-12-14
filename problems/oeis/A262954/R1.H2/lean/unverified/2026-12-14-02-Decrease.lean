import Separate
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

theorem vote_nn (hu : 0 ≤ u) (hh : u≤1) (m : ℕ) : 0 ≤ vote m u := by
  have : 0≤1-u := by linarith
  unfold vote Majority.term
  positivity

theorem vote_le (hu : 0≤u) (hh : u≤1) (m : ℕ) : vote m u ≤ 2 := by
  linarith only [complementary m u,vote_nn (by linarith : 0≤1-u) (by linarith) m]

theorem vote_half (hu : 0≤u) (hv : u≤v) (hh : v≤1)
    (h : u*(1-u) ≤ v*(1-v)) (m : ℕ) : vote m u ≤ vote m v := by
  unfold vote
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro j hj
  split
  · rename_i h₁
    have he (x : ℝ) : Majority.term m j x =
        (x*(1-x))^(N m-j) * x^(j-(N m-j)) * (N m).choose j := by
      have hl : N m-j ≤ j := by unfold N;omega
      rw [Majority.term,mul_pow,mul_right_comm (x^(N m-j)) ((1-x)^_) (x^(j-(N m-j))),← pow_add,Nat.add_sub_of_le hl]
    rw [he,he]
    have : 0 ≤ u*(1-u) := mul_nonneg hu (by linarith)
    have : 0 ≤ v*(1-v) := this.trans h
    gcongr
  · exact le_rfl

theorem vote_mono (hu : 0≤u) (hv : u≤v) (hh : v≤1) (m : ℕ) :
    vote m u ≤ vote m v := by
  rcases le_total (u*(1-u)) (v*(1-v)) with h|h
  · exact vote_half hu hv hh h m
  have ha := vote_half (by linarith : 0≤1-v) (by linarith : 1-v≤1-u)
    (by linarith) (by linarith only [h]) m
  linarith only [ha,complementary m u,complementary m v]

theorem pos_in (ht : 0<T) (hr : R≤T^2) (h₁ : T≤2*d) (h₂ : d≤2*T) :
    0 ≤ Majority.pos T R d ∧ Majority.pos T R d ≤ 1 := by
  have hp : 0<d := by omega
  have hb : (R:ℝ)/d ≤ 2*T := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (show R ≤ 2*T*d by nlinarith)
  have hc : |((R:ℝ)/d-d)/(2*T)| ≤ 1 := by
    rw [abs_div,abs_of_nonneg (by positivity : (0:ℝ)≤2*T),div_le_one (by positivity),abs_le]
    exact ⟨by linarith [show (d:ℝ)≤2*T by exact_mod_cast h₂,
      show (0:ℝ) ≤ (R:ℝ)/d by positivity],by linarith [Nat.cast_nonneg (α:=ℝ) d]⟩
  unfold Majority.pos
  constructor <;> linarith only [(abs_le.mp hc).1,(abs_le.mp hc).2]

theorem weight_in (ht : 0<T) (hr : R≤T^2) (hd : d≤2*T) (m : ℕ) :
    0 ≤ Majority.weight T m R d ∧ Majority.weight T m R d ≤ 2 := by
  unfold Majority.weight
  rw [if_pos hd]
  split
  · norm_num
  have hv := pos_in ht hr (by omega) hd
  exact ⟨vote_nn hv.1 hv.2 _,vote_le hv.1 hv.2 _⟩

theorem decrease (ht : 0<T) (hr : R≤T^2) (hd : d<2*T) (m : ℕ) :
    Majority.weight T m R (d+1) ≤ Majority.weight T m R d := by
  by_cases h : 2*d<T
  · rw [show Majority.weight T m R d=2 by rw [Majority.weight,if_pos h]]
    exact (weight_in ht hr hd _).2
  have hv := pos_in ht hr (d:=d+1) (by omega) hd
  have ha := pos_in ht hr (d:=d) (by omega) hd.le
  rw [Majority.weight,Majority.weight,if_neg (by omega : ¬2*(d+1)<T),if_neg h,
    if_pos (by omega : d+1≤2*T),if_pos hd.le]
  apply vote_mono hv.1 _ ha.2
  have hp : 0<d := by omega
  unfold Majority.pos
  gcongr <;> omega

end
end A262954.Wide
