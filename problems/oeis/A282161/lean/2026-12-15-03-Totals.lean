import Lifts
namespace A282161.Sum
open Finset

lemma pstep {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (labels (p^e)).card ≤ ((labels (p^(e+2))).filter (fun v => ¬v.1=1)).card := by
  apply card_le_card_of_injOn (fun v => (p*v.1,v.2))
  · intro v h
    obtain ⟨hg,q,hq,hb,hd⟩ := mem_labels.mp h
    refine mem_filter.mpr ⟨mem_labels.mpr ⟨Nat.mul_pos hp.pos hg,q,?_,hb,hd⟩,?_⟩
    · dsimp only; rw [pow_add,hq];ring
    · dsimp only
      nlinarith [hp.two_le]
  intro v _ w _ h
  exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp.pos (Prod.mk.inj h).1) (Prod.mk.inj h).2

lemma prime_total {p : ℕ} (hp : p.Prime) (h5 : p≠5) (e : ℕ) :
    0 ≤ R (p^e) ∧ R (p^e) ≤ (labels (p^e)).card := by
  induction e using Nat.twoStepInduction with
  | zero =>
    have h : (1,0) ∈ labels 1 := mem_labels.mpr ⟨by decide,1,by decide,by decide,by decide⟩
    have hl := card_pos.mpr (show (labels 1).Nonempty from ⟨_,h⟩)
    rw [pow_zero,r_one];omega
  | one =>
    by_cases h : p=2
    · subst p
      have h : (1,1) ∈ labels 2 := mem_labels.mpr ⟨by decide,2,by decide,by decide,by decide⟩
      have hl := card_pos.mpr (show (labels 2).Nonempty from ⟨_,h⟩)
      rw [r_prime hp]
      rw [sum_range_succ,sum_range_one,pow_zero,pow_one,show chi 2=0 by norm_num [chi],pow_one]
      omega
    have ex := extra hp h5 0
    rw [if_neg h] at ex
    have hh := nonnegative hp
    rw [if_neg h] at hh
    have hle := card_le_card (filter_subset (fun v => v.1=1) (labels (p^(0+1))))
    rw [r_prime hp,sum_range_succ,sum_range_one,pow_zero,pow_one]
    simp only [zero_add,pow_one] at hle ex ⊢
    omega
  | more e ih _ =>
    rw [prime_step hp h5]
    have he := extra hp h5 (e+1)
    rw [Nat.add_assoc] at he
    change (if p=2 then 0 else 1+chi p) ≤ (((labels (p^(e+2))).filter (fun v => v.1=1)).card:ℤ) at he
    have hl := pstep hp e
    have hn := nonnegative hp
    have := card_filter_add_card_filter_not (s:=labels (p^(e+2))) (fun v => v.1=1)
    omega

theorem label_count {k : ℕ} (hk : ¬5 ∣ k) :
    0 ≤ R k ∧ R k ≤ (labels k).card := by
  induction k using Nat.recOnPrimeCoprime with
  | zero => simp at hk
  | prime_pow p e hp =>
    by_cases h5 : p=5
    · by_cases he : e=0
      · rw [he,pow_zero]
        simpa using prime_total Nat.prime_two (by decide) 0
      exact (hk (h5 ▸ dvd_pow_self p he)).elim
    exact prime_total hp h5 e
  | coprime m n _ _ hc ih ih' =>
    have h₁ := ih (fun h => hk (dvd_mul_of_dvd_left h _))
    have h₂ := ih' (fun h => hk (dvd_mul_of_dvd_right h _))
    rw [r_mul hc]
    exact ⟨mul_nonneg h₁.1 h₂.1,(mul_le_mul h₁.2 h₂.2 h₂.1 (by positivity)).trans
      (by exact_mod_cast labels_mul hc)⟩
end A282161.Sum
