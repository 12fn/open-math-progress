import CrossCost
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {H J : ℝ}

def PureWindows : Prop :=
  ∀ D : ℝ, ∃ J : ℝ, D < J ∧ 0 < J ∧
    ∀ H : ℝ, 707*H ≤ 1000*J → 24*J ≤ 17*H → ∃ p, Straddles H p

lemma count_minimum (D : ℝ) :
    ∃ J : ℝ, D < J ∧ ∀ H ≥ J, markCount J ≤ markCount H := by
  classical
  let P (n : ℕ) := ∃ J : ℝ, D < J ∧ markCount J = n
  have he : ∃ n, P n := ⟨_,D+1,by linarith,rfl⟩
  obtain ⟨J,hJ,hc⟩ := Nat.find_spec he
  exact ⟨J,hJ,fun H hH => hc.le.trans (Nat.find_min' he ⟨H,hJ.trans_le hH,rfl⟩)⟩

lemma good_window (hn : ¬Perm) (hf : FastControl B) (D : ℝ) :
    ∃ J : ℝ, D < J ∧ 0 < J ∧
      ∀ H : ℝ, 707*H ≤ 1000*J → 24*J ≤ 17*H →
        ∃ P : Finset ℕ, markCount H + 1 ≤ markCount J + P.card ∧
          markCount J ≤ markCount H ∧ ∀ p ∈ P, Straddles H p := by
  obtain ⟨J,hJ,hmin⟩ := count_minimum (max (max D 0) (max (lg (a 3)) (10*lg B)))
  obtain ⟨hd,hh⟩ := max_lt_iff.mp hJ
  obtain ⟨hd,hp⟩ := max_lt_iff.mp hd
  obtain ⟨h3,hb⟩ := max_lt_iff.mp hh
  refine ⟨J,hd,hp,fun H hlo hhi => ?_⟩
  have w : LogWindow B J H := ⟨by linarith,by linarith,hb.le,hlo,hhi⟩
  obtain ⟨P,hcnt,hP⟩ := mark_excess hn w hf
  exact ⟨P,hcnt,hmin H w.base_lt.2.le,hP⟩

lemma pure_windows (hn : ¬Perm) (hf : FastControl B) : PureWindows := by
  intro D
  obtain ⟨J,hd,hp,hh⟩ := good_window hn hf D
  refine ⟨J,hd,hp,fun H hlo hhi => ?_⟩
  obtain ⟨P,hcnt,hle,hP⟩ := hh H hlo hhi
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
  exact ⟨p,hP p hp⟩

theorem explicit_windows (hn : ¬Perm) :
    (∀ b ≥ 3, FastGaps b) ∨
    (PureWindows ∧ ∀ D, ∃ p > D, ∃ r, OpenPartner p r) := by
  apply or_iff_not_imp_left.mpr
  intro hg
  have hx := (explicit_alternative hn).resolve_left hg
  push Not at hg
  obtain ⟨b,_,hg⟩ := hg
  obtain ⟨B,hf⟩ := fast_of_no_gap hn hg
  exact ⟨pure_windows hn hf,hx⟩

#print axioms explicit_windows

