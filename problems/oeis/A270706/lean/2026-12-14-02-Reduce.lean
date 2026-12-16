import Card
import Finite
namespace A270706
open OMA.S_oeis_a270706

lemma double_good {n : ℕ} (h : DoubleRep n) : Good n := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  exact ⟨⟨a,ha⟩,fun hu => False.elim (he (hu.unique ha hb))⟩

theorem target_iff :
    ((∀ n : ℕ, 0 < n → ∃ t : ℤ × ℤ × ℤ, Represents n t) ∧
     (∀ n : ℕ, (∃! t : ℤ × ℤ × ℤ, Represents n t) →
       n = 1 ∨ n = 3 ∨ n = 90 ∨ n = 438 ∨ n = 480 ∨ n = 7108)) ↔
    ∀ n : ℕ, 2097152 ≤ n → 4 ≤ score n := by
  constructor
  · rintro ⟨hex,hu⟩ n hn
    obtain ⟨t,ht⟩ := hex n (by omega)
    apply (score_four n).mpr
    by_contra hf
    have h1 : ∃! t, Represents n t := by
      exact ⟨t,ht,fun w hw => by_contra fun he => hf ⟨w,t,hw,ht,he⟩⟩
    have := hu n h1
    omega
  · intro h
    have hc (n : ℕ) (hn : 0 < n) : Good n := by
      rcases lt_or_ge n 2097152 with hl|hl
      · exact finite_result hn hl
      · exact double_good ((score_four n).mp (h n hl))
    refine ⟨fun n hn => (hc n hn).1,fun n hu => ?_⟩
    have hn : 0 < n := by
      obtain ⟨t,ht,_⟩ := hu
      have ⟨_,hy,_,he⟩ := ht
      have h1 := mul_nonneg (sq_nonneg t.1) (triangle_nonneg t.1)
      have h2 := triangle_nonneg t.2.2
      have : 0 < (n:ℤ) := by nlinarith
      omega
    exact (hc n hn).2 hu

end A270706

#print axioms A270706.target_iff
