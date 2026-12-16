import Quiet
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

lemma local_return_bound (hr : Regime l B) (hp : 1 ≤ p)
    (hu : (l+1)*p ≤ U) (hx : 2^p ≤ X)
    (h : FewDesertsNear l U X)
    (hc : ∀ Y ≥ 1, Y ≤ X → X ≤ Y^U → ∃ n < Y, 0 < n ∧ 2^p*n ≤ Y ∧
      retCount l Y + 1 ≤ retCount l n + excCount l Y) :
    ∀ Y ≥ 1, Y ≤ X → (retCount l Y)^p ≤ X*Y := by
  have hl := hr.1
  have hp' := (Nat.le_mul_of_pos_left p (Nat.succ_pos l)).trans hu
  intro Y
  induction Y using Nat.strong_induction_on with
  | h Y ih =>
    intro hy hyx
    rcases hy.eq_or_lt with he | hgt
    · subst Y
      have hr1 := return_size l 1
      simp at hr1
      rw [mul_one]
      exact (Nat.pow_le_pow_left hr1 p).trans hx
    rcases lt_or_ge (Y^U) X with hsmall | hbig
    · have hle : retCount l Y ≤ Y^(l+1) := by
        refine (return_size l Y).trans ?_
        rw [pow_succ]
        have hY : 1 ≤ Y^l := Nat.one_le_pow _ _ hy
        exact le_trans (by omega : Y^l+1 ≤ Y^l*2) (Nat.mul_le_mul_left _ hgt)
      apply (Nat.pow_le_pow_left hle _).trans
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right hy hu).trans (hsmall.le.trans (Nat.le_mul_of_pos_right X hy))
    obtain ⟨n,hn,hn',hpn,hcomp⟩ := hc Y hy hyx hbig
    rcases le_total (excCount l Y) (retCount l n) with hle|hle
    · calc
        _ ≤ (2 * retCount l n)^p := Nat.pow_le_pow_left (by omega) _
        _ = 2^p * (retCount l n)^p := mul_pow _ _ _
        _ ≤ 2^p * (X*n) := Nat.mul_le_mul_left _ (ih n hn hn' (hn.le.trans hyx))
        _ = X*(2^p*n) := by ring
        _ ≤ X*Y := Nat.mul_le_mul_left _ hpn
    have he := h Y hy hbig (hyx.trans (Nat.le_self_pow (by omega) _))
    have hb : (excCount l Y)^p ≤ Y := by
      have hd := exc_le_desert hl hy
      rcases Nat.eq_zero_or_pos (excCount l Y) with hh|hh
      · simp [hh,zero_pow (by omega : p ≠ 0)]
      exact (Nat.pow_le_pow_right hh hp').trans ((Nat.pow_le_pow_left hd _).trans he.le)
    calc
      _ ≤ (2 * excCount l Y)^p := Nat.pow_le_pow_left (by omega) _
      _ = 2^p * (excCount l Y)^p := mul_pow _ _ _
      _ ≤ X*Y := Nat.mul_le_mul hx hb

lemma local_returns (hr : Regime l B) : LocalFew l (retCount l) := by
  intro k hk
  let U := (l+1)*(3*k)
  have hu : 1 ≤ U := Nat.mul_pos (Nat.succ_pos l) (by omega)
  obtain ⟨M,hm⟩ := compare_eventually (by have := hr.1; omega) hr.2.1 hr.2.2.1 (3*k)
  refine ⟨U,hu,max 2 (max (2^(3*k)) (M^U)),fun X hx hq => ?_⟩
  have hb := local_return_bound hr (by omega : 1 ≤ 3*k) (le_refl U)
    (by omega : 2^(3*k) ≤ X) hq (fun Y _ _ hY => hm Y
      ((Nat.pow_le_pow_iff_left (by omega : U ≠ 0)).mp (by omega))) X (by omega) le_rfl
  by_contra! he
  rw [mul_comm 3,pow_mul,← pow_two] at hb
  exact (Nat.pow_lt_pow_right (by omega : 1 < X) (by decide : 2 < 3)).not_ge
    ((Nat.pow_le_pow_left he _).trans hb)

lemma local_positions (hr : Regime l B) : LocalFew l (posBudget l) := by
  have hl := hr.1
  have hp : LocalFew l (modBudget l) :=
    (((local_desert l).add (local_returns hr)).add (LocalFew.const l 1)).power
      (show 1 ≤ l^11 from Nat.one_le_pow _ _ (by omega))
  exact hp.add ((LocalFew.const l _).mul hp)

#print axioms local_positions
