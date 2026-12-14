import R3ai
open OMA.S_oeis_a262954
namespace A262954

namespace Bilinear
open Finset Sift
open SplitSieve (modulus point)
noncomputable section
variable {P S U V : Finset ℕ} {n i m H Z p r j L s Q : ℕ} {A M : ℚ} {f : ℕ → ℚ}
open Local Short DivSum Shift
open scoped Classical
variable {k a d b : ℕ}

def middleCut (j : ℕ) := cutoff (2*j)
def length (j : ℕ) := (middleCut j)^140000
def start (j : ℕ) := (4*length j)^4
def depth (j : ℕ) := 10000*2^j
def orderCap (j : ℕ) := 2300000*2^j
def saving (j : ℕ) : ℚ := 2^(800*j+10)

theorem mid_eq (j : ℕ) : middleCut j = (cutoff j)^(2^j) := by
  unfold middleCut cutoff
  rw [two_mul,pow_add,← pow_mul]

theorem mid_large (j : ℕ) : 1 < middleCut j := cutoff_le _

theorem mid_step (j : ℕ) : middleCut (j+1) = (middleCut j)^4 := by
  unfold middleCut cutoff
  rw [Nat.mul_succ,pow_add,← pow_mul]
  rfl

theorem len_pos (j : ℕ) : 0 < length j := pow_pos (by have := mid_large j; omega) _

theorem depth_eq (j : ℕ) : (cutoff j)^(depth j) = (middleCut j)^10000 := by
  rw [mid_eq,← pow_mul,depth,mul_comm 10000]

theorem cap_eq (j : ℕ) : (cutoff j)^(orderCap j) = (middleCut j)^2300000 := by
  rw [mid_eq,← pow_mul,orderCap,mul_comm 2300000]

theorem len_fit (j : ℕ) :
    (cutoff j)^498 ≤ length j ∧ (cutoff j)^(depth j) ≤ length j := by
  have hh : (cutoff j)^(depth j) ≤ length j := by
    rw [depth_eq,length]
    exact Nat.pow_le_pow_right (by have := mid_large j; omega) (by decide)
  have hi : 498 ≤ depth j := by unfold depth; have := Nat.one_le_pow j 2 (by decide); omega
  exact ⟨(Nat.pow_le_pow_right (by have := cutoff_le j; omega) hi).trans hh,hh⟩

theorem start_large (j : ℕ) : j ≤ start j := by
  have h : j < 2^j := Nat.lt_two_pow_self
  have h₁ : 2^j ≤ cutoff j := Nat.pow_le_pow_right (by decide) h.le
  have h₂ : cutoff j ≤ length j :=
    (Nat.le_self_pow (by decide : 498 ≠ 0) _).trans (len_fit j).1
  exact (by omega : j ≤ 4*length j).trans (Nat.le_self_pow (by decide) _)

theorem choose_j (hn : start 1024 ≤ n) :
    ∃ j ≥ 1024, start j ≤ n ∧ n < start (j+1) :=
  greedy_step start start_large hn


theorem bound_cap (hh : n < start (j+1)) : 8*n+1 ≤ (cutoff j)^(orderCap j) := by
  rw [cap_eq]
  have h₁ : 8*n+1 ≤ 2048 * (middleCut j)^2240000 := by
    have ht : n < 256*(middleCut j)^2240000 := by
      rw [start,length,mid_step,mul_pow,← pow_mul,← pow_mul] at hh
      exact hh
    exact (show ∀ a b : ℕ, a < 256*b → 8*a+1 ≤ 2048*b by intros; omega) _ _ ht
  have he : 2048 ≤ (middleCut j)^60000 := by
    have hm := mid_large j
    apply le_trans (b:=2^11) (by decide)
    exact (Nat.pow_le_pow_left hm 11).trans (Nat.pow_le_pow_right (by omega) (by decide))
  exact h₁.trans ((Nat.mul_le_mul_right _ he).trans_eq (by rw [← pow_add]))

theorem size_aux (hn : (4*H)^4 ≤ n) (hR : R ≤ H) (hH : 0 < H) (hi : i < H) :
    8*(point n i)^4+R^2 ≤ 8*n := by
  have ht : point n i < 2*H := by unfold point phase; split <;> omega
  have h₁ := Nat.pow_le_pow_left ht.le 4
  have h₂ := (Nat.pow_le_pow_left hR 2).trans (Nat.pow_le_pow_right hH (by decide : 2 ≤ 4))
  rw [mul_pow] at hn h₁
  norm_num at hn h₁
  omega

theorem start_fit (hn : start j ≤ n) :
    (2*length j)^4 ≤ n ∧
      ∀ i < length j, 8*(point n i)^4+((middleCut j)^65260)^2 ≤ 8*n := by
  have he : (middleCut j)^65260 ≤ length j :=
    Nat.pow_le_pow_right (by have := mid_large j; omega) (by decide)
  exact ⟨(Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)) 4).trans hn,
    fun _ hi => size_aux hn he (len_pos j) hi⟩

theorem fit_small (j : ℕ) :
    8*(2:ℚ)^(120*(2*j)+1)*2^(120*j) ≤ length j := by
  have ht : 8*2^(120*(2*j)+1)*2^(120*j) ≤ length j := by
    have hx : 2*j < 2^(2*j) := Nat.lt_two_pow_self
    unfold length middleCut cutoff
    rw [show (8:ℕ) = 2^3 by decide,← pow_add,← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast ht

theorem fit_E (j : ℕ) :
    48*(2:ℚ)^(120*(2*j)+1)*(2^(120*j))^2 ≤ saving j := by
  unfold saving
  have ht : (48:ℚ) ≤ 2^6 := by norm_num
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (by positivity))
    (by positivity))
  rw [← pow_mul,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)


theorem Q_small (hj : 1024 ≤ j) : j*2^500 ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [show (1024:ℕ) = 2^10 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  | succ j hj ih =>
    rw [pow_succ,add_mul,one_mul]
    have ht : 2^500 ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem fit_Q (hj : 1024 ≤ j) :
    64*(2:ℚ)^(orderCap j)*2^(120*(2*j)+1)*2^(120*j)*(2^(120*j))^(2^500:ℕ) ≤
      ((↑(2^500:ℕ)):ℚ)^(depth j) := by
  have ht := Q_small hj
  have hu : j < 2^j := Nat.lt_two_pow_self
  rw [Nat.cast_pow,Nat.cast_ofNat,show (64:ℚ) = 2^6 by norm_num,
    ← pow_mul _ _ (2^500:ℕ),← pow_mul _ 500,← pow_add,← pow_add,← pow_add,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  unfold orderCap depth
  rw [Nat.mul_assoc 120 j]
  omega

theorem fit_total (j : ℕ) :
    saving j*(cutoff j:ℚ)^(depth j)*
        ((↑((middleCut j)^65260:ℕ)):ℚ)*2^(240*(2*j+16)) ≤ length j := by
  have ht : 2^(800*j+10)*(cutoff j)^(depth j)*(middleCut j)^65260*2^(240*(2*j+16)) ≤
      length j := by
    rw [depth_eq,length]
    have hx : 2*j < 2^(2*j) := Nat.lt_two_pow_self
    unfold middleCut cutoff
    rw [← pow_mul _ _ 10000,← pow_mul _ _ 65260,← pow_mul _ _ 140000,
      ← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold saving
  exact_mod_cast ht

theorem solve_bilinear (hj : 1024 ≤ j) (hn : start j ≤ n) (hy : n < start (j+1))
    {T : Finset ℕ} (ht : T ⊆ Icc 1 ((middleCut j)^65260))
    (hc : 1 ≤ (2:ℚ)^(120*(2*j)+1)*mainTerm (cutoff j) n T)
    (hf : flat (length j) (cutoff j) (depth j) (tailFun n (cutoff j) T) (1/saving j)) :
    GoalAt n := by
  have hh := len_fit j
  apply solve_flat (start_fit hn).1 (bound_cap hy) ht
    (pow_pos (by have := mid_large j; omega) _) (cut_sixteen (2*j)) (start_fit hn).2
    (one_le_pow₀ (by norm_num)) hc hh.1 hh.2 (fit_small j) (fit_E j)
    (pow_pos (by decide) 500) (fit_Q hj) _ hf
  rw [← mul_assoc]
  exact fit_total j

end
end Bilinear

end A262954
