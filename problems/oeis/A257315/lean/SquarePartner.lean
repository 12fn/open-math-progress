import SquareSources
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

def SquareReach (l b p : ℕ) : Prop :=
  p.Prime ∧ Odd p ∧ ∃ Y, p^2 ≤ Y ∧ Y ≤ p^l ∧ p ∣ Y ∧
    (Y-32).Prime ∧ ClearTo b p Y

lemma SquareReach.clear (hp : SquareReach l b p) : ClearTo b p (p^2) := by
  obtain ⟨_,_,_,hle,_,_,_,hc⟩ := hp
  exact fun t ht hd hu => hc t ht hd (hu.trans hle)

lemma FullSource.square_bound (h : FullSource l H p) (hr : Regime l B)
    (hs : Sealed b D) (hb : B ≤ D) (hD : 2*l*lg D ≤ H)
    (hi : 2 ≤ i) (hd : p ∣ a i) (hz : (Z-32).Prime) (hdz : p ∣ Z)
    (hlo : p^2 ≤ Z) (hhi : Z ≤ a (i+1)) : SquareReach l b p := by
  have hp := h.large hr.1 hD
  have hy := (hr.2.2.1 p (hb.trans hp.le)).2 i hi p h.prime hd le_rfl
  have ha := a_odd_and_ge_35 hi
  have hc := hs.2 i hi (hp.trans_le (Nat.le_of_dvd (by have := ha.2; omega) hd)) p h.prime hd
  exact ⟨h.prime,ha.1.of_dvd_nat hd,Z,hlo,hhi.trans hy,hdz,hz,
    fun t ht hd hu => hc t ht hd (hu.trans hhi)⟩

lemma CapUp.square_reach (h : CapUp H i) (hr : Regime l B) (ht : HighEnough l B H)
    (hs : Sealed b D) (hb : B ≤ D) (hD : 2*l*lg D ≤ H) :
    SquareReach l b (squareSource H i) := by
  classical
  have hi := h.1
  have h2 : 2 ≤ i := by omega
  have hx := (a_odd_and_ge_35 h2).2
  have hpr (j : ℕ) (hj : 1 ≤ j) : (a j-32).Prime :=
    sub_32_mapsTo (Set.mem_Ici.mpr hj)
  have hxy : a i < a (i+1) := lt_of_lg
    (by have := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2; omega)
    (h.sizes.1.trans_lt h.sizes.2.1)
  unfold squareSource
  split
  · rename_i hd
    have hp := h.full_direct hr ht hd
    by_cases hprime : (a i).Prime
    · have hdiv := (prime_neighbors (by omega) hprime).2
      have hsq : (a i).minFac^2 ≤ a (i+1) := by
        apply le_of_lg (by omega)
        rw [lg_pow]
        norm_num
        exact hd.trans h.sizes.2.1.le
      exact hp.square_bound hr hs hb hD h2 (Nat.minFac_dvd _) (hpr _ (by omega))
        (by rwa [hprime.minFac_eq]) hsq le_rfl
    exact hp.square_bound hr hs hb hD h2 (Nat.minFac_dvd _) (hpr _ (by omega))
      (Nat.minFac_dvd _) (Nat.minFac_sq_le_self (by omega) hprime) hxy.le
  rename_i hd
  obtain ⟨hp,hl,_,_⟩ := h.full_indirect_source hr ht hd
  have hj := joint_spec (by omega : 2 ≤ i-2)
  rw [← show i-2+1 = i-1 by omega] at hl
  exact hp.square_bound hr hs hb hD hj.1 hj.2.2.1 (hpr _ (by omega)) hj.2.2.2 hl.le le_rfl

#print axioms CapUp.square_reach


lemma SquareFriend.initial_gap (h : SquareFriend l b p q) :
    ∀ v ≥ 2, v^l ≤ q → ¬(q*v-32).Prime := by
  obtain ⟨hq,_,_,d,hd,_,hpd,_,hpow,_,_,_,hu⟩ := h
  intro v hv hvq hpr
  have hvd : v ≤ d := by
    by_contra! hgt
    have hp := Nat.le_of_dvd (by omega) hpd
    have hlt := lt_mul_of_one_lt_right hq.pos hd
    exact hlt.not_ge (hpow.trans ((Nat.pow_le_pow_left (hp.trans hgt.le) _).trans hvq))
  obtain ⟨s,_,hs,_,hsv,_⟩ := hu v hv hvd hpr
  exact (lt_mul_of_one_lt_right hq.pos hv).not_ge
    (hsv.trans ((Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) hs) _).trans hvq))

#print axioms SquareFriend.initial_gap
