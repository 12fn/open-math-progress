import StringTest
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}
variable {S T w : ℕ}

def CubeBand (S Y : ℕ) : Prop :=
  35 ≤ S ∧ ∀ i ≥ 2, ∀ t ≥ 2, t ≤ Y → t ∣ a i → a (i+1) ≤ max S (t^3)

def CubeShort (b p : ℕ) : Prop :=
  ∃ z : ℕ, z.Prime ∧ p ∣ z+32 ∧ z+32 ≤ p^3 ∧ Small b (z+32)

lemma cube_band (hr : Regime l B) (hs : Sealed b D)
    (hx : B ≤ X) (hd : D ≤ X) (hS : X^l ≤ S)
    (hc : ∀ p > X, p ≤ Y → p.Prime → Odd p → CubeShort b p) : CubeBand S Y := by
  have hl := hr.1
  have hle := Nat.le_self_pow (by omega : l ≠ 0) X
  refine ⟨hr.2.1.trans (hx.trans (hle.trans hS)),fun i hi t ht hty htd => ?_⟩
  have hp := Nat.minFac_prime (by omega : t ≠ 1)
  have hq := (Nat.minFac_dvd t).trans htd
  have hpt := Nat.minFac_le (by omega : 0 < t)
  rcases le_or_gt t.minFac X with h|h
  · exact le_max_of_le_left (((hr.2.2.1 X hx).2 _ hi _ hp hq h).trans hS)
  have hlt := hd.trans_lt (h.trans_le (Nat.le_of_dvd
    ((by decide : 0 < 35).trans_le (a_odd_and_ge_35 hi).2) hq))
  obtain ⟨z,hz,hzd,hzle,hsm⟩ := hc _ h (hpt.trans hty) hp ((a_odd_and_ge_35 hi).1.of_dvd_nat hq)
  have hne : a (i+1) < z+32 := lt_of_not_ge fun he => hs.2 _ hi hlt _ hp hq _ hz hzd he hsm
  exact le_max_of_le_right (hne.le.trans (hzle.trans (Nat.pow_le_pow_left hpt 3)))

lemma CubeBand.raise (h : CubeBand S Y) (ht : S ≤ T) (hu : U ≤ Y) : CubeBand T U :=
  ⟨h.1.trans ht,fun i hi t h2 hty hd => (h.2 i hi t h2 (hty.trans hu) hd).trans
    (max_le_max ht le_rfl)⟩

def FUp (S i : ℕ) := 3 ≤ i ∧ incoming i ≤ S ∧ S < incoming (i+1)
def FDown (S i : ℕ) := 3 ≤ i ∧ S < incoming i ∧ incoming (i+1) ≤ S
noncomputable def fCount (S : ℕ) := {i | FDown S i}.ncard

lemma FUp.depart (h : FUp T i) :
    joint i ≤ T ∧ a (i+1) = joint i * incoming (i+1) ∧ joint i * T < a (i+1) := by
  have hi := h.1
  have hp := joint_spec (by omega : 2 ≤ i)
  have hle := (joint_le_incoming hi).trans h.2.1
  have hgt := h.2.2
  have he : a (i+1) = joint i * incoming (i+1) := by
    rw [incoming_next,face] at hgt ⊢
    rw [max_eq_right (hle.trans ((lt_max_iff.mp hgt).resolve_left hle.not_gt).le)]
    exact (Nat.mul_div_cancel' hp.2.2.2).symm
  exact ⟨hle,he,(Nat.mul_lt_mul_of_pos_left hgt hp.2.1.pos).trans_eq he.symm⟩

lemma FUp.band (h : FUp (S^2) i) (hc : CubeBand S (S^2)) :
    S < joint i ∧ a (i+1) ≤ joint i ^ 3 ∧ S^3 < a (i+1) := by
  have hi := h.1
  have hp := joint_spec (by omega : 2 ≤ i)
  have hb := hc.1
  obtain ⟨hle,he,hlt⟩ := h.depart
  have ha := hc.2 i hp.1 _ hp.2.1.two_le hle hp.2.2.1
  have hS := (Nat.le_self_pow (by decide : 2 ≠ 0) S).trans
    (Nat.le_mul_of_pos_left (S^2) hp.2.1.pos)
  have hu := (le_max_iff.mp ha).resolve_left (hS.trans_lt hlt).not_ge
  have hgt : S < joint i := by
    by_contra! ht
    apply hlt.not_ge
    exact hu.trans (by rw [show joint i ^ 3 = joint i * joint i ^ 2 from pow_succ' _ 2]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _))
  refine ⟨hgt,hu,?_⟩
  rw [show S^3 = S * S^2 from pow_succ' S 2]
  exact (Nat.mul_le_mul_right _ hgt.le).trans_lt hlt


lemma FUp.big_divisor (h : FUp (S^2) i) (hc : CubeBand S (S^2))
    (ht : 2 ≤ t) (hd : t ∣ a i) : S < t := by
  have hi := h.1
  by_contra! hle
  have hu := hle.trans (Nat.le_self_pow (by decide : 2 ≠ 0) S)
  exact (h.band hc).2.2.not_ge ((hc.2 i (by omega) t ht hu hd).trans
    (max_le (Nat.le_self_pow (by decide : 3 ≠ 0) _) (Nat.pow_le_pow_left hle _)))

lemma FUp.shape (h : FUp (S^2) i) (hc : CubeBand S (S^2)) :
    a i = joint i ∨ ∃ q : ℕ, q.Prime ∧ S < q ∧ q ≤ S^2 ∧ a i = joint i * q := by
  have hi := h.1
  have hp := joint_spec (by omega : 2 ≤ i)
  have hd := hp.2.2.1
  obtain ⟨hw,c,he⟩ := entering hi
  have hx := (a_odd_and_ge_35 hp.1).2
  have hc0 : 0 < c := Nat.pos_of_ne_zero (by intro hh; rw [hh,mul_zero] at he; omega)
  have hle := h.2.1
  rw [incoming,he,face_mul hw.pos,max_le_iff] at hle
  rw [he] at hd
  by_cases h1 : c = 1
  · rw [h1,mul_one] at hd he
    exact Or.inl (he.trans ((Nat.prime_dvd_prime_iff_eq hp.2.1 hw).mp hd).symm)
  have hd' : c ∣ a i := by rw [he]; exact dvd_mul_left _ _
  have hpr : c.Prime := by
    by_contra hn
    have hgt := h.big_divisor hc (Nat.minFac_prime h1).two_le ((Nat.minFac_dvd _).trans hd')
    exact (Nat.pow_lt_pow_left hgt (by decide : 2 ≠ 0)).not_ge
      ((Nat.minFac_sq_le_self hc0 hn).trans hle.2)
  rcases hp.2.1.dvd_mul.mp hd with hd|hd
  · exact Or.inr ⟨c,hpr,h.big_divisor hc hpr.two_le hd',hle.2,by
      rwa [(Nat.prime_dvd_prime_iff_eq hp.2.1 hw).mp hd]⟩
  exact Or.inr ⟨_,hw,h.big_divisor hc hw.two_le (entering hi).2,hle.1,by
    rwa [(Nat.prime_dvd_prime_iff_eq hp.2.1 hpr).mp hd,mul_comm]⟩

lemma FUp.arrival (h : FUp (S^2) i) (hc : CubeBand S (S^2)) :
    a i ≤ joint i * S^2 := by
  rcases h.shape hc with he|⟨q,_,_,hle,he⟩
  · have := hc.1
    rw [he]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  rw [he]
  exact Nat.mul_le_mul_left _ hle

lemma FUp.distinct (h : FUp (S^2) i) (h' : FUp (S^2) j) (hc : CubeBand S (S^2))
    (hij : i < j) : joint i ≠ joint j := by
  have hi := h.1
  have hp := joint_spec (by omega : 2 ≤ i)
  intro he
  have hd := (joint_spec (by omega : 2 ≤ j)).2.2.1
  rw [← he] at hd
  have hu := h'.arrival hc
  rw [← he] at hu
  exact h.depart.2.2.not_ge ((later_ge hp.1 hij hp.2.1 hp.2.2.1 hd).trans hu)

#print axioms FUp.distinct

