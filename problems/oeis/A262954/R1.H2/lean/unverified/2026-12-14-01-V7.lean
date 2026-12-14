import V6
open OMA.S_oeis_a262954
namespace A262954.Shorten
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open Moments (seen)
open scoped Classical
noncomputable section
variable {n H i j p q k m r a b X Y Z M N U V d s t L : ℕ} {S T : Finset ℕ}

def avoid (S : Finset ℕ) (x : ℕ) : ℝ := if ∀ p ∈ S, ¬p ∣ x then 1 else 0

def left (S : Finset ℕ) (a m H : ℕ) := ∑ i ∈ range H, avoid S (a+m*i)

def ratio (S : Finset ℕ) := ∏ p ∈ S, (1-1/(p:ℝ))

theorem ratio_bounds (hs : ∀ p ∈ S, Nat.Prime p) :
    1 ≤ 2^S.card * ratio S ∧ ratio S ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp [ratio]
  | @insert p S hp ih =>
    have h := ih (fun q hq => hs q (mem_insert_of_mem hq))
    have ht : (2:ℝ) ≤ p := by exact_mod_cast (hs p (mem_insert_self ..)).two_le
    have hu : 1/(p:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) ht
    have hv : 0 ≤ ratio S := nonneg_of_mul_nonneg_right (by linarith [h.1] : 0 ≤ 2^S.card * ratio S)
      (by positivity)
    rw [show ratio (insert p S) = (1-1/(p:ℝ))*ratio S from prod_insert hp,card_insert_of_notMem hp,pow_succ]
    constructor
    · nlinarith only [h.1,mul_le_mul_of_nonneg_right hu
        (mul_nonneg (by positivity : (0:ℝ) ≤ 2^S.card) hv)]
    · exact (mul_le_of_le_one_left hv (sub_le_self _ (by positivity))).trans h.2

theorem left_step (hp : 0 < p) (hc : p.Coprime m) (S : Finset ℕ) (a H : ℕ) :
    ∃ j, left (insert p S) a m H = left S a m H - left S (a+m*j) (m*p) (len p H j) := by
  obtain ⟨j,hj,h⟩ := index_residue (a:=a) hc hp
  refine ⟨j,?_⟩
  unfold left
  rw [← sum_class (avoid S) a m H hj,sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  simp only [avoid,forall_mem_insert, Nat.dvd_iff_mod_eq_zero,h]
  split_ifs <;> first | norm_num;done | tauto

theorem left_error (hs : ∀ p ∈ S, p.Prime) (hc : ∀ p ∈ S, p.Coprime m) (a H : ℕ) :
    |left S a m H - (H:ℝ)*ratio S| ≤ 2*2^S.card-1 := by
  induction S using Finset.induction_on generalizing m a H with
  | empty => simp [left,avoid,ratio]
  | @insert p S hp ih =>
    have hq := hs p (mem_insert_self ..)
    have hs' : ∀ q ∈ S, q.Prime := fun _ h => hs _ (mem_insert_of_mem h)
    have hc' : ∀ q ∈ S, q.Coprime m := fun _ h => hc _ (mem_insert_of_mem h)
    have ht : ∀ q ∈ S, q.Coprime (m*p) := fun q h => (hc' q h).mul_right
      ((Nat.coprime_primes (hs' q h) hq).mpr (by rintro rfl;contradiction))
    obtain ⟨j,hj⟩ := left_step hq.pos (hc p (mem_insert_self ..)) S a H
    have h₀ := abs_le.mp (ih hs' hc' a H)
    have h₁ := abs_le.mp (ih hs' ht (a+m*j) (len p H j))
    have h₂ := abs_le.mp (len_real (H:=H) (r:=j) hq.pos)
    have h₃ := ratio_bounds hs'
    have hn := nonneg_of_mul_nonneg_right (zero_le_one.trans h₃.1) (by positivity)
    rw [hj,show ratio (insert p S) = (1-1/(p:ℝ))*ratio S from prod_insert hp,
      card_insert_of_notMem hp,pow_succ,abs_le]
    simp only [div_eq_mul_inv] at h₂ ⊢
    constructor <;> linarith only [h₀,h₁,h₃.2,mul_le_mul_of_nonneg_right h₂.1 hn,
      mul_le_mul_of_nonneg_right h₂.2 hn]


end
end A262954.Shorten
