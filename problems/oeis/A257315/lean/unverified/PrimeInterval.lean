import ProfitSum
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}
variable {F G H₁ J₁ : ℕ → ℕ} {R₁ : ℕ}
variable {Q T : ℕ → ℕ} {P : ℕ → ℕ → Prop}
variable {S : Finset ℕ} {H₂ : ℕ → ℕ}
variable {f g : ℕ → ℕ} {t₁ t₂ : ℕ → ℕ} {marks : ℕ → ℕ → ℕ}
variable {I : Finset (ℕ × ℕ)} {Z₁ : ℕ × ℕ → ℕ → ℕ} {P₁ : ℕ → ℕ → ℕ}
variable {E T₁ : Finset ℕ} {a₁ a₂ a₃ a₄ : ℕ}
variable {P₂ Q₂ X₂ Y₂ : ℕ → ℕ}
variable {w : ℕ → ℝ}

lemma forced_hole (hv : 1 ≤ V) :
    ∃ U ≥ V, U ≤ 6*V ∧ ∀ r : ℕ, U < r → r.Prime → U < 4^(r-U+2) := by
  let n := Nat.log 4 V + 1
  let P := primorial n
  have hn : V < 4^n := Nat.lt_pow_succ_log_self (by decide) V
  have hp : 0 < P := primorial_pos n
  have hp' : P ≤ 4*V := by
    have hh := Nat.pow_log_le_self 4 (show V ≠ 0 by omega)
    exact (primorial_le_four_pow n).trans
      (by unfold n; rw [pow_succ,mul_comm]; exact Nat.mul_le_mul_left _ hh)
  let T := P*(V/P+1)
  have ht : V < T ∧ T ≤ 5*V := by
    unfold T
    rw [Nat.mul_add,mul_one]
    have h1 := Nat.mod_add_div V P
    have h2 := Nat.mod_lt V hp
    omega
  refine ⟨T+1,by omega,by omega,fun r hr hpr => ?_⟩
  have hgt : n < r-T := by
    by_contra! hle
    have hs := Nat.minFac_prime (by omega : r-T ≠ 1)
    have hd : (r-T).minFac ∣ P :=
      hs.dvd_primorial_iff.mpr ((Nat.minFac_le (by omega)).trans hle)
    have hdt : (r-T).minFac ∣ T := hd.trans (dvd_mul_right _ _)
    have hdr : (r-T).minFac ∣ r := by
      simpa [Nat.sub_add_cancel (by omega : T ≤ r)] using
        dvd_add (Nat.minFac_dvd (r-T)) hdt
    have he := (Nat.prime_dvd_prime_iff_eq hs hpr).mp hdr
    have hh := Nat.minFac_le (by omega : 0 < r-T)
    omega
  have hu : T+1 < 4^(n+2) := by rw [pow_add]; norm_num; omega
  exact hu.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

lemma CutBand.near (h : CutBand k d b m n A L Z R₁ K F) (hb : 3 ≤ b)
    (hm : 6*b ≤ m) (hl : 72^(2*b) ≤ L) (hu : U ≤ 6*F L) : F U ≤ Z := by
  have hg := h.base.trans h.lower
  have hx := (h.grows L).trans (h.grows (F L))
  have h1 : F (F L)^(2*b) ≤ L^(2*b+1) :=
    narrow_iter (fun x => (h.scale x).1) (by omega) (by omega) (n := 2) (by norm_num; omega)
  have h2 : F U < 36*(F (F L)+1) := by
    apply (Nat.pow_lt_pow_iff_left (by omega : m ≠ 0)).mp
    rw [mul_pow]
    refine (h.scale U).1.trans_lt ((Nat.pow_le_pow_left hu (m+1)).trans_lt ?_)
    rw [mul_pow]
    have hh : 6^(m+1) ≤ 36^m := by
      rw [show 36 = 6^2 by norm_num,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.mul_le_mul_right _ hh).trans_lt
      (Nat.mul_lt_mul_of_pos_left (h.scale (F L)).2 (by positivity))
  have h3 : (F U)^(2*b) ≤ (L^(b+1))^2 := by
    refine (Nat.pow_le_pow_left (by omega : F U ≤ 72*F (F L)) (2*b)).trans ?_
    rw [mul_pow,← pow_mul L]
    refine (Nat.mul_le_mul hl h1).trans_eq ?_
    rw [← pow_succ']
    congr 1
    omega
  rw [mul_comm 2 b,pow_mul] at h3
  have hh := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp h3
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_left (by omega : b ≠ 0)).mp
    (hh.trans_lt h.width))
#print axioms forced_hole
#print axioms CutBand.near

lemma even_hole (hv : 4 ≤ V) :
    ∃ U ≥ V, U ≤ 18*V ∧ ∀ r : ℕ, U < r → r.Prime → U < 4^(r-U) := by
  let t := Nat.log 4 V
  let m := 2*((t+1)/2)+1
  have hm : t+1 ≤ m ∧ m ≤ t+2 := by unfold m; omega
  have ht : V < 4^m := (Nat.lt_pow_succ_log_self (by decide : 1 < 4) V).trans_le
    (Nat.pow_le_pow_right (by decide) hm.1)
  have hm' : m ≠ 1 := by
    have hm' : 4 ≤ V ∨ V < 4 := le_or_gt _ _
    by_contra he
    rw [he,pow_one] at ht
    have := hm.1
    omega
  let P := primorial (m+1)
  have hp : 0 < P := primorial_pos _
  have hp' : P ≤ 4^m := by
    unfold P
    rw [primorial_succ hm' (show Odd m from ⟨_,rfl⟩)]
    exact primorial_le_four_pow _
  have hpV : P ≤ 16*V := by
    apply (hp'.trans (Nat.pow_le_pow_right (by decide) hm.2)).trans
    rw [pow_add,mul_comm]
    exact Nat.mul_le_mul_left 16 (Nat.pow_log_le_self 4 (by omega))
  let T := P*(V/P+1)
  have hT : V < T ∧ T ≤ V+P := by
    unfold T
    rw [Nat.mul_add,mul_one]
    have h1 := Nat.mod_add_div V P
    have h2 := Nat.mod_lt V hp
    omega
  refine ⟨T+1,by omega,by omega,fun r hr hpr => ?_⟩
  have hgt : m+1 < r-T := by
    by_contra! hle
    have hs := Nat.minFac_prime (by omega : r-T ≠ 1)
    have hd : (r-T).minFac ∣ P :=
      hs.dvd_primorial_iff.mpr ((Nat.minFac_le (by omega)).trans hle)
    have hdt : (r-T).minFac ∣ T := hd.trans (dvd_mul_right _ _)
    have hdr : (r-T).minFac ∣ r := by
      simpa [Nat.sub_add_cancel (by omega : T ≤ r)] using dvd_add (Nat.minFac_dvd (r-T)) hdt
    have he := (Nat.prime_dvd_prime_iff_eq hs hpr).mp hdr
    have hh := Nat.minFac_le (by omega : 0 < r-T)
    omega
  have hu : T+1 < 4^(m+1) := by rw [pow_succ]; omega
  exact hu.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
#print axioms even_hole

lemma CutBand.fit_multiple (h : CutBand k d b m n A L Z R₁ K F) (hb : 3 ≤ b)
    (hm : 6*b ≤ m) (hs : 1 ≤ s) (hl : (2*s^2)^(2*b) ≤ L) (hu : U ≤ s*F L) : F U ≤ Z := by
  have hg := h.base.trans h.lower
  have hx := (h.grows L).trans (h.grows (F L))
  have h1 : F (F L)^(2*b) ≤ L^(2*b+1) :=
    narrow_iter (fun x => (h.scale x).1) (by omega) (by omega) (n := 2) (by norm_num; omega)
  have h2 : F U < s^2*(F (F L)+1) := by
    apply (Nat.pow_lt_pow_iff_left (by omega : m ≠ 0)).mp
    rw [mul_pow]
    refine (h.scale U).1.trans_lt ((Nat.pow_le_pow_left hu (m+1)).trans_lt ?_)
    rw [mul_pow]
    have hh : s^(m+1) ≤ (s^2)^m := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hs (by omega)
    exact (Nat.mul_le_mul_right _ hh).trans_lt
      (Nat.mul_lt_mul_of_pos_left (h.scale (F L)).2 (by positivity))
  have h3 : (F U)^(2*b) ≤ (L^(b+1))^2 := by
    refine (Nat.pow_le_pow_left (by nlinarith [Nat.mul_le_mul_left (s^2) (show 1 ≤ F (F L) by omega)] : F U ≤ 2*s^2*F (F L)) (2*b)).trans ?_
    rw [mul_pow,← pow_mul L]
    refine (Nat.mul_le_mul hl h1).trans_eq ?_
    rw [← pow_succ']
    congr 1
    omega
  rw [mul_comm 2 b,pow_mul] at h3
  have hh := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp h3
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_left (by omega : b ≠ 0)).mp
    (hh.trans_lt h.width))

#print axioms CutBand.fit_multiple
