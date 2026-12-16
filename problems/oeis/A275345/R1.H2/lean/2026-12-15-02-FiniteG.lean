import EqualG
import RatioG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

def tails (n : ℕ) : Set (Multiset ℕ) := {s | (∀ e ∈ s, 1 ≤ e) ∧ s.sum ≤ n}

lemma tails_finite (n : ℕ) : (tails n).Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton 0).subset
    intro s hs
    change s = 0
    by_contra hn
    obtain ⟨e,he⟩ := Multiset.exists_mem_of_ne_zero hn
    exact (Nat.not_succ_le_zero 0) ((hs.1 e he).trans
      ((Multiset.le_sum_of_mem he).trans hs.2))
  | succ n ih =>
    have hf := (Set.finite_Iic (n+1)).prod ih
    apply ((Set.finite_singleton 0).union (hf.image
      (fun x : ℕ × Multiset ℕ => x.1 ::ₘ x.2))).subset
    intro s hs
    by_cases hn : s = 0
    · exact Or.inl hn
    obtain ⟨e,he⟩ := Multiset.exists_mem_of_ne_zero hn
    obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem he
    have hh := hs.1 e (Multiset.mem_cons_self _ _)
    have ht := hs.2
    rw [Multiset.sum_cons] at ht
    exact Or.inr ⟨(e,t),⟨show e ≤ n+1 by omega,
      fun j hj => hs.1 j (Multiset.mem_cons_of_mem hj),show t.sum ≤ n by omega⟩,rfl⟩

lemma MatchAt.max_tail {a : ℕ} {s t : Multiset ℕ} {u : ℝ}
    (h : MatchAt (a ::ₘ s) t u) :
    ∃ b r, t = b ::ₘ r ∧ (r.sum : ℝ) < 2 * (growth s 1 - 1) := by
  obtain ⟨b,hb,hle⟩ := t.toFinset.exists_max_image id
    (by simpa using h.tn)
  obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_toFinset.mp hb)
  exact ⟨b,r,rfl,h.tail_weight fun e he =>
    hle e (Multiset.mem_toFinset.mpr (Multiset.mem_cons_of_mem he))⟩


lemma bounded_collisions (n : ℕ) : ∃ N : ℕ, ∀ (a : ℕ) (s t : Multiset ℕ) (u : ℝ),
    s.sum ≤ n → MatchAt (a ::ₘ s) t u → (a ::ₘ s).sum < N := by
  let f := fun x : Multiset ℕ × Multiset ℕ => max (tailCap x.1 x.2) (tailCap x.2 x.1)
  obtain ⟨M,hM⟩ := (((tails_finite n).prod (tails_finite (2*2^n))).image f).bddAbove
  obtain ⟨N,hN⟩ := exists_nat_gt M
  refine ⟨N,?_⟩
  intro a s t u hs h
  obtain ⟨b,r,rfl,hr⟩ := h.max_tail
  have hs' : s ∈ tails n := ⟨fun e he => h.hs e (Multiset.mem_cons_of_mem he),hs⟩
  have hr' : r ∈ tails (2*2^n) := by
    refine ⟨fun e he => h.ht e (Multiset.mem_cons_of_mem he),?_⟩
    have hg : growth s 1 ≤ (2 : ℝ)^s.sum := by
      simpa [one_add_one_eq_two] using growth_max s 1
    have hg' : (2 : ℝ)^s.sum ≤ (2 : ℝ)^n := pow_le_pow_right₀ (by norm_num) hs
    exact_mod_cast (show (r.sum : ℝ) ≤ 2*2^n by linarith)
  have he : f (s,r) ≤ M := hM (Set.mem_image_of_mem _ (show (s,r) ∈
    (tails n) ×ˢ (tails (2*2^n)) from ⟨hs',hr'⟩))
  exact_mod_cast (h.tail_cap.trans he).trans_lt hN

end
end Granvik
