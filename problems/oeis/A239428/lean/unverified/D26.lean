import D25
namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


def admissible (B q : ℕ) : Prop :=
  1 < q ∧ tax q ≤ 1/8 ∧ ∀ p ∈ q.primeFactors, B < p

theorem admissible_prime {B q : ℕ} (hq : q.Prime) (hb : B < q) (hl : 16 ≤ q) :
    admissible B q := by
  refine ⟨hq.one_lt,?_,?_⟩
  · rw [tax,hq.primeFactors,sum_singleton,div_le_iff₀ (by positivity : (0:ℝ) < q)]
    linarith only [show (16:ℝ) ≤ q by exact_mod_cast hl]
  · simpa [hq.primeFactors]

theorem separate {P : ℕ → Prop} (h : ∀ B : ℕ, ∃ q, admissible B q ∧ P q) (k : ℕ) :
    ∃ T : Finset ℕ, T.card = k ∧ (T:Set ℕ).Pairwise Nat.Coprime ∧
      ∀ q ∈ T, 1 < q ∧ tax q ≤ 1/8 ∧ P q := by
  induction k with
  | zero => exact ⟨∅,by simp⟩
  | succ k ih =>
    obtain ⟨T,hk,ht,hT⟩ := ih
    obtain ⟨q,⟨hq,he,hp⟩,hf⟩ := h (T.sup id)
    have hc (r : ℕ) (hr : r ∈ T) : q.Coprime r := by
      apply Nat.coprime_of_dvd
      intro p hpr hd hdr
      have hu : r ≤ T.sup id := le_sup (f := id) hr
      exact (hp p (Nat.mem_primeFactors.mpr ⟨hpr,hd,by omega⟩)).not_ge
        ((Nat.le_of_dvd (by have := (hT r hr).1;omega) hdr).trans hu)
    have hn : q ∉ T := fun hh => (by have := (Nat.coprime_self q).mp (hc q hh);omega)
    refine ⟨insert q T,by rw [card_insert_of_notMem hn,hk],?_,?_⟩
    · intro x hx y hy hne
      rcases mem_insert.mp hx with rfl|hx₁ <;> rcases mem_insert.mp hy with rfl|hy₁
      · exact (hne rfl).elim
      · exact hc y hy₁
      · exact (hc x hx₁).symm
      · exact ht hx₁ hy₁ hne
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact ⟨hq,he,hf⟩
      · exact hT x hx

theorem choose_count {c : ℝ} (hc : 0 < c) (K : ℕ) :
    ∃ k : ℕ, 0 < k ∧ 32*(6/7:ℝ)^k < c*factor K := by
  have := factor_pos K
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 6/7) (by norm_num : (6:ℝ)/7 < 1)
  obtain ⟨k,hk,h⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (gt_mem_nhds (by positivity : (0:ℝ) < c*factor K/32)))).exists
  exact ⟨k,hk,by linarith⟩

end A239428.Classes
