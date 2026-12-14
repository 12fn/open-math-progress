import DiscCover4
namespace FourSquareRefinement.Sieve
open Finset Real
variable {p q Y X : ℕ} [Fact p.Prime]

lemma sum_step {A B : ℝ} (hA : 0<A) (hB : 0<B) (h : A+2*log q/q≤log q)
    (hq : 0<q) (he : B=A+2*log q/q) :
    2/(q:ℝ) ≤ log B-log A := by
  have h₁ : A/B>0 := div_pos hA hB
  have hh := log_le_sub_one_of_pos h₁
  rw [log_div hA.ne' hB.ne'] at hh
  have h₂ : 2/(q:ℝ) ≤ 1-A/B := by
    rw [le_sub_comm,div_le_iff₀ hB]
    rw [he]
    have hx := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ)≤2/q)
    linear_combination hx
  linarith

lemma weights_pos {s : Finset ℕ} : 0≤∑ q ∈ s, 2*log q/q := by
  apply sum_nonneg
  intro i _
  by_cases h : i=0
  · simp [h]
  have : 0≤log (i:ℝ) := log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
  positivity

lemma sum_accum {s : Finset ℕ} (hY : 2≤Y) (hA : 0<log Y-29)
    (hs : ∀ q ∈ s, q.Prime ∧ IsSquare (-1:ZMod q) ∧ Y<q) :
    ∑ q ∈ s, 2/(q:ℝ) ≤ log (log Y-29+∑ q ∈ s, 2*log q/q)-log (log Y-29) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert q s h ih =>
    have hn : q ∉ s := by intro hq; exact (h q hq).false
    have ht := hs q (mem_insert_self _ _)
    have he := Weight.split_interval hY ht.2.2.le (s:=insert q s) (fun a ha =>
      ⟨(hs a ha).1,(hs a ha).2.1,(hs a ha).2.2,
       (mem_insert.mp ha).elim (fun e => e.le) (fun h' => (h a h').le)⟩)
    have ha := ih (fun a h' => hs a (mem_insert_of_mem h'))
    rw [sum_insert hn] at he
    rw [sum_insert hn,sum_insert hn]
    have h₁ := add_pos_of_pos_of_nonneg hA (weights_pos (s:=s))
    have h₂ := add_pos_of_pos_of_nonneg hA (weights_pos (s:=insert q s))
    rw [sum_insert hn] at h₂
    have hu := sum_step (q:=q) h₁ h₂ (by linarith) ht.1.pos (by ring)
    linarith

lemma reciprocals {s : Finset ℕ} (hY : 2≤Y) (hX : Y≤X) (hA : 0<log Y-29)
    (hs : ∀ q ∈ s, q.Prime ∧ IsSquare (-1:ZMod q) ∧ Y<q ∧ q≤X) :
    ∑ q ∈ s, 2/(q:ℝ) ≤ log (log X/(log Y-29)) := by
  have he := Weight.split_interval hY hX hs
  have ht := sum_accum hY hA (s:=s) (fun q hq => ⟨(hs q hq).1,(hs q hq).2.1,(hs q hq).2.2.1⟩)
  have hh := log_le_log (add_pos_of_pos_of_nonneg hA (weights_pos (s:=s)))
    (by linarith : log Y-29+∑ q ∈ s, 2*log q/q≤log X)
  have hX' : 0<log X := log_pos (by exact_mod_cast (show 1<X by omega))
  rw [log_div hX'.ne' hA.ne']
  linarith


end FourSquareRefinement.Sieve
