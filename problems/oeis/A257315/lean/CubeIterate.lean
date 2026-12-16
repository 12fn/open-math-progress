import CubeTally
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}
variable {S T w : ℕ}

lemma CubeSource.fee_le (h : CubeSource S p) (hnp : ¬Perm) (hc : CubeBand S (S^2)) :
    (cubeFees S p).card ≤ fCount S := by
  simpa using cube_fees_le hnp hc {p} (by simpa using h)

lemma cube_descend (hnp : ¬Perm) (hc : CubeBand S (S^2)) (h3 : incoming 3 ≤ S)
    (hpos : ∀ p, CubeSource S p → 0 < (cubeFees S p).card) :
    fCount (S^2) < fCount S := by
  obtain ⟨P,hcard,hP⟩ := cube_sources hnp hc (h3.trans (Nat.le_self_pow (by decide) _))
  have h := Finset.sum_le_sum (s := P) (fun p hp => show 1 ≤ (cubeFees S p).card from hpos p (hP p hp))
  simpa [hcard] using h.trans (cube_fees_le hnp hc P hP)

lemma cube_step (hnp : ¬Perm) (hc : CubeBand U (U^(2^k))) (h3 : incoming 3 ≤ U)
    (hpos : ∀ S, U ≤ S → S^2 ≤ U^(2^k) → ∀ p, CubeSource S p → 0 < (cubeFees S p).card) :
    fCount (U^(2^k)) ≤ fCount U := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_mul] at hc hpos ⊢
    have hs := Nat.le_self_pow (by decide : 2 ≠ 0) (U^(2^k))
    have ht := Nat.le_self_pow (by positivity : 2^k ≠ 0) U
    exact (cube_descend hnp (hc.raise ht le_rfl) (h3.trans ht)
      (hpos _ ht le_rfl)).le.trans
        (ih (hc.raise le_rfl hs) (fun S hu hle => hpos S hu (hle.trans hs)))

lemma cube_sparse (hnp : ¬Perm) (hc : CubeBand U ((U^(2^k))^2)) (h3 : incoming 3 ≤ U)
    (hn : 1 ≤ n) (hk : 2*n ≤ 2^k) :
    ∃ S ≥ U, S^2 ≤ (U^(2^k))^2 ∧ ∃ p, CubeSource S p ∧ (cubeFees S p).card^n < p := by
  by_contra! h
  have ht := Nat.le_self_pow (by positivity : 2^k ≠ 0) U
  have hs := Nat.le_self_pow (by decide : 2 ≠ 0) (U^(2^k))
  have hpos (S : ℕ) (hu : U ≤ S) (hle : S^2 ≤ U^(2^k)) (p : ℕ) (hp : CubeSource S p) :
      0 < (cubeFees S p).card := by
    have he := h S hu (hle.trans hs) p hp
    have hpr := (hp.props (hc.raise hu (hle.trans hs))).1.pos
    by_contra! hz
    rw [show (cubeFees S p).card = 0 by omega,zero_pow (by omega : n ≠ 0)] at he
    omega
  have hd := cube_step hnp (hc.raise le_rfl hs) h3 hpos
  have hc' := hc.raise ht le_rfl
  obtain ⟨P,hcard,hP⟩ := cube_sources hnp hc' (h3.trans (ht.trans hs))
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
  have hle := ((hP p hp).fee_le hnp hc').trans (hd.trans (f_count_le hnp U))
  have hu := hc.1
  apply (hP p hp |>.props hc').2.1.not_ge
  apply (h _ ht le_rfl p (hP p hp)).trans
  apply (Nat.pow_le_pow_left hle n).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) hk

#print axioms cube_sparse

