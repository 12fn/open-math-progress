import Layer
namespace A282161.Brun
open Finset

def height : ℕ → ℕ
  | 0 => 2
  | i+1 => height i ^ 2

lemma ge_two (i : ℕ) : 2 ≤ height i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [height];nlinarith

noncomputable def err (j : ℕ) := (1/2:ℝ)^(256*j+1)

lemma small_error (j : ℕ) : (err (j+1)+(1/2:ℝ)^(256*(j+1)))*2^192 ≤ err j := by
  unfold err
  rw [show 256*(j+1)=256*j+256 by ring,pow_succ,pow_add,pow_succ _ (256*j)]
  have : 0 ≤ (1/2:ℝ)^(256*j) := by positivity
  norm_num
  linarith

lemma lower (j : ℕ) : 1 ≤ err j * (↑(2^(512*(j+2)):ℕ):ℝ) := by
  unfold err
  rw [Nat.cast_pow,Nat.cast_ofNat,one_div,inv_pow]
  all_goals
    rw [inv_mul_eq_div,one_le_div (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (by omega)

namespace Rule
variable (f : Rule)

theorem accurate (i j N : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, valid p ∧ p ≤ height i) :
    f.Accurate N (height i ^ (512*(j+2))) (err j) S := by
  induction i generalizing j S with
  | zero =>
    have he : S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨⟨-,h₁⟩,h₂⟩ := hS _ hp
      change p≤2 at h₂
      omega
    subst S
    intro M a hm _ hn
    refine (f.base N M a hm).trans ?_
    rw [W,prod_empty,mul_one]
    refine (lower _).trans (mul_le_mul_of_nonneg_left ?_ (by unfold err;positivity))
    rw [le_div_iff₀ (by exact_mod_cast hm : (0:ℝ)<M),mul_comm,← Nat.cast_mul]
    exact_mod_cast hn
  | succ i ih =>
    let L := height i
    let A := S.filter (fun p => L<p)
    let T := S.filter (fun p => ¬L<p)
    have hl : 2≤L := ge_two _
    have hA : ∀ p ∈ A, valid p ∧ L<p ∧ p ≤ L^2 := by
      intro p h
      obtain ⟨h,h'⟩ := mem_filter.mp h
      exact ⟨(hS _ h).1,h',(hS _ h).2⟩
    have hT : ∀ p ∈ T, valid p ∧ p ≤ L := by
      intro p h
      obtain ⟨h,h'⟩ := mem_filter.mp h
      exact ⟨(hS _ h).1,le_of_not_gt h'⟩
    have hd : Disjoint A T := disjoint_left.mpr
      (fun p hp hp' => (mem_filter.mp hp').2 (mem_filter.mp hp).2)
    have e : S=A ∪ T := (filter_union_filter_not_eq _ _).symm
    rw [e,height]
    intro M a hm hc hn
    have he : L^(512*(j+1+2))*(L^2)^(256*(j+1)) = (L^2)^(512*(j+2)) := by
      rw [← pow_mul,← pow_mul,← pow_add]
      rw [show 512*(j+1+2)+2*(256*(j+1))=2*(512*(j+2)) by ring]
    have hk := f.layer (fun p hp => (hT p hp).1)
      (by positivity : 0<L^2) (by unfold err;positivity) (ih (j+1) T hT)
      (256*(j+1)) A (fun p hp => ⟨(hA p hp).1,(hA p hp).2.2⟩) hd M a hm hc (by rw [he];exact hn)
    have h₁ := f.weight_pos (fun p hp => (hA p hp).1)
    have h₂ := f.weight_pos (fun p hp => (hT p hp).1)
    have hb := f.bound hl A hA
    refine hk.trans ?_
    calc
      _ ≤ (err (j+1)+(1/2:ℝ)^(256*(j+1)))*(2^192*f.W A)*(N/M*f.W T) := by
        have : 0 ≤ err (j+1) := by unfold err;positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (add_nonneg this (pow_nonneg (by norm_num) _))) (by positivity)
      _ = ((err (j+1)+(1/2:ℝ)^(256*(j+1)))*2^192)*(N/M*(f.W A*f.W T)) := by ring
      _ ≤ _ := by rw [f.weight_union hd];exact mul_le_mul_of_nonneg_right (small_error j) (by positivity)

theorem survive (i : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, valid p ∧ p ≤ height i) :
    ∃ a < height i ^ 1024, ∀ p ∈ S, a%p ∉ f.bad p := by
  let N := height i ^ 1024
  have h := f.accurate i 0 N S hS 1 0 (by decide) (fun _ _ => Nat.coprime_one_left _) (by rw [one_mul])
  have h₁ : 0<height i := lt_of_lt_of_le (by decide) (ge_two _)
  have h₂ : 0<N := by unfold N;positivity
  have h₃ := f.weight_pos (fun p hp => (hS p hp).1)
  have h₄ : (0:ℝ)<(N:ℝ)*f.W S := by positivity
  rw [diff,abs_le,err,Nat.cast_one,div_one,show 256*0+1=1 by decide,pow_one] at h
  have hp : (0:ℝ) < (f.sift N 1 0 S).card := by linarith
  obtain ⟨a,ha⟩ := card_pos.mp (by exact_mod_cast hp : 0 < (f.sift N 1 0 S).card)
  exact ⟨a,mem_range.mp (mem_filter.mp ha).1,(mem_filter.mp ha).2.2⟩
end Rule
end A282161.Brun
