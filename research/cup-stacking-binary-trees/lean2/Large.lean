import Assembly
import Upper
import Bands

namespace Cup.Large

/-- Split off the root until the prescribed level is reached, holding m+c fixed. -/
lemma extend {w L : ℕ} (base : ∀ l c, L+c=w → l<c → ZP L l c) :
    ∀ m l c, m+c=w → L ≤ m → l<c → ZP m l c := by
  intro m
  induction m with
  | zero =>
    intro l c e h hc
    rw [show L=0 by omega] at base
    exact base l c e hc
  | succ m ih =>
    intro l c e h hc
    by_cases eq : L=m+1
    · rw [eq] at base
      exact base l c e hc
    exact ZP.split hc (ih _ _ (by omega) (by omega) (by omega))
      (ih _ _ (by omega) (by omega) (by omega))

lemma at_level {w L s F : ℕ} (r : Resources w L s F) (hL : 5 ≤ L)
    (upper : ∀ t ≤ L, ZP (L-5) t (L+1)) :
    ∀ l c, L+c=w → l<c → ZP L l c := by
  intro l c e hc
  cases L with
  | zero => omega
  | succ m =>
    subst w
    exact export_step hc (by omega) r upper

theorem export_all (w : ℕ) (hw : 65536 ≤ w) :
    ∀ m l c, m+c=w → level w ≤ m → l<c → ZP m l c := by
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    obtain ⟨s,F,r⟩ := resources w hw
    apply extend
    by_cases e : w < 2^20
    · simp only [level,if_pos e] at r ⊢
      exact at_level r (by decide) upAll45
    by_cases f : w < 2^46
    · simp only [level,if_neg e,if_pos f] at r ⊢
      exact at_level r (by decide) upAll100
    have huge : 32770 ≤ level w := by
      have he : level w = w.sqrt / 10 := by simp only [level,if_neg e,if_neg f]
      have h : w < (w.sqrt+1)*(w.sqrt+1) := Nat.lt_succ_sqrt w
      by_contra! hn
      have b : w.sqrt+1 ≤ 327700 := by omega
      have := Nat.mul_le_mul b b
      omega
    apply at_level r (by omega)
    intro t ht
    let v := level w-5 + (level w+1)
    have hv : 65536 ≤ v := by unfold v; omega
    have hvw : v < w := by have := r.tall; unfold v; omega
    have hv' := (bandTheorem v hv).1
    exact ih v hvw hv _ _ _ rfl (by unfold v at hv' ⊢;omega) (by omega)

/-- All sufficiently large weights, with no bound on the stem beyond l < c. -/
theorem exportTheorem (m l c : ℕ) (hw : 65536 ≤ m+c) (hm : m+c ≤ 4*m)
    (hl : l<c) : ZP m l c :=
  export_all _ hw _ _ _ rfl (by have := (bandTheorem _ hw).1; omega) hl

end Cup.Large

#print axioms Cup.Large.exportTheorem
