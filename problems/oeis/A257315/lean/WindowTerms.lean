import WindowReturns
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

lemma LocalFew.rescale {f : ℕ → ℕ} (h : LocalFew l f) (hd : 1 ≤ d) :
    LocalFew l (fun X => f (X^d)) := by
  intro k hk
  obtain ⟨U,hu,T,hT⟩ := h (k*d) (Nat.mul_pos hk hd)
  refine ⟨d*U,Nat.mul_pos hd hu,max T 1,fun X hx hq => ?_⟩
  have he := Nat.le_self_pow (by omega : d ≠ 0) X
  have hh := hT (X^d) (by omega) (hq.move hu hd (by omega)
    (he.trans (Nat.le_self_pow (by omega) _)) le_rfl)
  rw [pow_mul,Nat.pow_lt_pow_iff_left (by omega : d ≠ 0)] at hh
  exact hh

lemma LocalFew.smaller {f g : ℕ → ℕ} (hf : LocalFew l f) (h : ∀ X ≥ 1, g X ≤ f X) :
    LocalFew l g := by
  intro k hk
  obtain ⟨U,hu,T,hT⟩ := hf k hk
  exact ⟨U,hu,max T 1,fun X hx hq =>
    (Nat.pow_le_pow_left (h X (by omega)) k).trans_lt (hT X (by omega) hq)⟩

lemma local_square (hr : Regime l B) :
    LocalFew l (fun X => (termSet 2 X).card) := by
  intro k hk
  have hl := hr.1
  obtain ⟨U,hu,D,hD⟩ := ((local_positions hr).add (local_positions hr)) k hk
  have he : 1 ≤ l^5 := Nat.one_le_pow _ _ (by omega)
  refine ⟨l^5*U,Nat.mul_pos he hu,(max B D)^(l^4),fun X hx hq => ?_⟩
  have hb : 35 ≤ max B D := hr.2.1.trans (le_max_left _ _)
  obtain ⟨A,ha',hax,hlo,hhi⟩ := root_cut hr.1 hb (by decide : 1 ≤ 4) hx
  have ha : B ≤ A := by omega
  have hq' := hq.move hu he (by omega) hhi
    (hax.le.trans (Nat.le_self_pow (by omega) _))
  exact ((Nat.pow_le_pow_left (square_at hr ha hlo hhi (termSet 2 X)
    (fun _ h => mem_termSet.mp h)) k).trans_lt (hD A (by omega) hq')).trans hax

lemma local_iter (hr : Regime l B) (m : ℕ) :
    LocalFew l (fun X => (termSet (2^m) X).card) := by
  induction m with
  | zero =>
    apply (local_square hr).smaller
    intro X hx
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hlo,hhi⟩ := mem_termSet.mp hi
    exact mem_termSet.mpr ⟨hlo,hhi.trans (Nat.pow_le_pow_right hx (by decide))⟩
  | succ m ih =>
    apply ((local_square hr).add (ih.rescale (by decide : 1 ≤ 2))).smaller
    intro X hx
    apply le_trans _ (Finset.card_union_le _ _)
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hlo,hhi⟩ := mem_termSet.mp hi
    rcases le_or_gt (a i) (X^2) with hle|hgt
    · exact Finset.mem_union_left _ (mem_termSet.mpr ⟨hlo,hle⟩)
    rw [pow_succ' 2 m,pow_mul] at hhi
    exact Finset.mem_union_right _ (mem_termSet.mpr ⟨hgt,hhi⟩)

lemma local_terms (hr : Regime l B) (W : ℕ) :
    LocalFew l (fun X => (termSet W X).card) := by
  apply (local_iter hr W).smaller
  intro X hx
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hlo,hhi⟩ := mem_termSet.mp hi
  exact mem_termSet.mpr ⟨hlo,hhi.trans (Nat.pow_le_pow_right hx Nat.lt_two_pow_self.le)⟩

#print axioms local_terms
