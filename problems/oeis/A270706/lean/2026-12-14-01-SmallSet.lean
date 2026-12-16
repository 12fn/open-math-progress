import TinyBound
namespace A270706.Pocket
open Finset Real Filter Smooth Average Curve
open scoped Topology
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

open OMA.S_oeis_a270706

def Rich (n : ℕ) (U : ℝ) : Prop :=
  ∃ R : Finset (ℤ × ℤ × ℤ), 2 ≤ R.card ∧ 1+log n ≤ R.card ∧
    ∀ t ∈ R, Represents n t ∧ 1 ≤ t.1 ∧ (t.1:ℝ) ≤ U*(1+log n)

lemma Rich.two {n : ℕ} {U : ℝ} (h : Rich n U) : DoubleRep n := by
  obtain ⟨R,hR,_,hr⟩ := h
  obtain ⟨t,w,ht,hw,he⟩ := one_lt_card_iff.mp hR
  exact ⟨t,w,(hr t ht).1,(hr w hw).1,he⟩

lemma Rich.mono {n : ℕ} {U V : ℝ} (h : Rich n U) (hu : U ≤ V) : Rich n V := by
  obtain ⟨R,hR,hL,hr⟩ := h
  refine ⟨R,hR,hL,fun t ht => ?_⟩
  obtain ⟨h1,h2,h3⟩ := hr t ht
  have h : 0 ≤ log n := by
    by_cases hn : n = 0
    · simp [hn]
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  exact ⟨h1,h2,h3.trans (mul_le_mul_of_nonneg_right hu (by linarith))⟩

lemma rich_of_list {n X : ℕ} {U : ℝ} (hn : 3*X^4 ≤ n)
    (hx : (X:ℝ) ≤ U*(1+log n)) (hm : 1+log n < (listX n X).card)
    (he : 1 < (listX n X).card) : Rich n U := by
  choose! f hf using (fun u hu => actual hn (u:=u) hu)
  have hin : Set.InjOn f ↑(listX n X) := by
    intro u hu v hv huv
    have h1 := (hf u hu).2.2.2
    have h2 := (hf v hv).2.2.2
    rw [huv,h2] at h1
    exact h1.symm
  refine ⟨(listX n X).image f,?_,?_,?_⟩
  · rw [card_image_of_injOn hin]
    exact he
  · rw [card_image_of_injOn hin]
    exact hm.le
  intro t ht
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  obtain ⟨h1,h2,h3,_⟩ := hf u hu
  exact ⟨h1,h2,(by exact_mod_cast h3 : ((f u).1:ℝ) ≤ X).trans hx⟩

def lengthX (B m : ℕ) := B * ⌈1+log m⌉₊

lemma length_low {B m : ℕ} (hb : 0 < B) :
    1+log m ≤ (lengthX B m:ℝ)/B := by
  rw [lengthX,Nat.cast_mul,mul_div_cancel_left₀ _ (by positivity)]
  exact Nat.le_ceil _

lemma length_high {B m : ℕ} (hm : 1 ≤ m) :
    (lengthX B m:ℝ) ≤ B*(2+log m) := by
  have hl := log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hm)
  rw [lengthX,Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [Nat.ceil_lt_add_one (show 0 ≤ 1+log m by linarith)]

end
end A270706.Pocket
