import SeventhClass
open Finset OMA.S_oeis_a268298
namespace A268298

lemma shift_last {g : ℕ} (hg : 0 < g) (l : ℕ) :
    F (3^l*g-1) (3^l) ≡ 1 [ZMOD 9] := by
  induction l with
  | zero => simp [F]
  | succ l ih =>
    have hh := F_shift_scale (x:=3^l*g) (y:=3^l) (a:=0) Nat.prime_three
      (by decide) (by simp) (by positivity) (by positivity)
    rw [pow_succ,mul_right_comm]
    exact hh.trans ih

lemma shift_upper {k g y : ℕ} (hg : 0 < g) (hl : 2*3^k < y)
    (hu : y ≤ 3^(k+1)) : F (3^(k+1)*g-1) y ≡ 1 [ZMOD 9] := by
  suffices ∀ z, y ≤ z → z ≤ 3^(k+1) →
      F (3^(k+1)*g-1) y ≡ F (3^(k+1)*g-1) z [ZMOD 9] from
    (this _ hu le_rfl).trans (shift_last hg _)
  intro z hz hz'
  induction z,hz using Nat.le_induction with
  | base => exact Int.ModEq.refl _
  | succ z hz ih =>
    have hd : ¬3^k ∣ z := by
      rintro ⟨w,rfl⟩
      rw [pow_succ] at hz'
      rcases lt_or_ge w 3 with h|h
      · have := Nat.mul_le_mul_left (3^k) (by omega : w ≤ 2)
        omega
      have := Nat.mul_le_mul_left (3^k) h
      omega
    have h := choose_front (b:=k) (m:=1) Nat.prime_three (dvd_mul_right (3^(k+1)) g)
      (by positivity) (by omega : 1 < z+1) (by simpa using hd)
    apply (ih (by omega)).trans
    rw [signed_step (by positivity) (by omega),Int.modEq_iff_dvd,add_sub_cancel_left]
    exact h

lemma shift_good {k g y : ℕ} (hg : 0 < g) (hy : 1 < y) (hu : y ≤ 3^(k+1))
    (hb : y ≤ 3^k ∨ 2*3^k+1 < y) :
    F (3^(k+1)*g-1) (y-1) ≡ 1 [ZMOD 9] := by
  rcases hb with hb|hb
  · rw [F]
    exact alt_many (b:=k) (m:=1) Nat.prime_three
      (by rw [Nat.sub_add_cancel (by positivity : 0 < 3^(k+1)*g)];exact dvd_mul_right _ _) (by omega)
  exact shift_upper hg (by omega) (by omega)
