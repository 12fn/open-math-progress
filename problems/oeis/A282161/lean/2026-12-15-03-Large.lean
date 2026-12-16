import Rough
namespace A282161.Brun.Rule
open Finset
variable (f : Rule)

def den (h : ℕ) := (h+7)*(h+8)*(h+9)*(h+10)

lemma prod_lower (S : Finset ℕ) (hs : ∀ p ∈ S, valid p) :
    1 ≤ den S.card*f.W S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : S.Nonempty
    · let p := S.max' he
      have hp : p ∈ S := max'_mem _ _
      have hv := hs p hp
      have h₀ : S.card+10 ≤ p := by
        have h₁ : S ⊆ Icc 11 p := fun q hq => mem_Icc.mpr ⟨(hs q hq).2,le_max' _ _ hq⟩
        have h₂ := card_le_card h₁
        rw [Nat.card_Icc] at h₂
        have := hv.2
        omega
      let T := S.erase p
      have ht : ∀ q ∈ T, valid q := fun q hq => hs _ (mem_erase.mp hq).2
      have hsub : T ⊂ S := erase_ssubset hp
      have h := ih T hsub ht
      have heq : S.card = T.card+1 := (card_erase_add_one hp).symm
      have hpp : (0:ℝ)<p := by exact_mod_cast hv.1.pos
      have hp' : (T.card:ℝ)+11 ≤ p := by exact_mod_cast (show T.card+11 ≤ p by omega)
      have hδ : ((T.card:ℝ)+11)*(1-f.δ p) ≥ (T.card:ℝ)+7 := by
        rw [δ]
        have hc : ((f.bad p).card:ℝ) ≤ 4 := by exact_mod_cast f.size p
        field_simp
        nlinarith
      have hden : (den T.card:ℝ) ≤ den S.card*(1-f.δ p) := by
        rw [heq]
        unfold den
        push_cast
        convert mul_le_mul_of_nonneg_left hδ
          (show 0 ≤ ((T.card:ℝ)+8)*((T.card:ℝ)+9)*((T.card:ℝ)+10) by positivity) using 1 <;> first | rfl | ring
      have hw : f.W S=(1-f.δ p)*f.W T := by
        exact (prod_erase_mul _ _ hp).symm.trans (mul_comm _ _)
      rw [hw,← mul_assoc]
      exact h.trans (mul_le_mul_of_nonneg_right hden (f.weight_pos ht).le)
    · rw [not_nonempty_iff_eq_empty.mp he]
      norm_num [den,W]

lemma lower_sieve (i : ℕ) {S : Finset ℕ} (hS : ∀ p ∈ S, valid p ∧ p ≤ height i)
    (N : ℕ) (hn : height i^1024 ≤ N) :
    N ≤ 2*(S.card+10)^4*(f.sift N 1 0 S).card := by
  have h := f.accurate i 0 N S hS 1 0 (by decide) (fun _ _ => Nat.coprime_one_left _)
    (by rw [one_mul]; exact hn)
  rw [diff,abs_le,err,Nat.cast_one,div_one,show 256*0+1=1 by decide,pow_one] at h
  have hl := f.prod_lower S (fun p hp => (hS p hp).1)
  have hd : den S.card ≤ (S.card+10)^4 := by
    unfold den
    rw [show (S.card+10)^4=(S.card+10)*(S.card+10)*(S.card+10)*(S.card+10) by ring]
    gcongr <;> omega
  have hd' : (den S.card:ℝ) ≤ ((S.card:ℝ)+10)^4 := by exact_mod_cast hd
  have h₁ := hl.trans (mul_le_mul_of_nonneg_right hd' (f.weight_pos (fun p hp => (hS p hp).1)).le)
  have h₂ : (N:ℝ)*f.W S ≤ 2*(f.sift N 1 0 S).card := by linarith
  have h₃ := mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ N)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ ((S.card:ℝ)+10)^4)
  have : (N:ℝ) ≤ 2*((S.card:ℝ)+10)^4*(f.sift N 1 0 S).card := by linarith only [h₃,h₄]
  exact_mod_cast this
end A282161.Brun.Rule
