import FFee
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

def SimpleRise (U i : ℕ) := FUp U i ∧ a i ≤ joint i*U
def ExtraRise (U i : ℕ) := FUp U i ∧ joint i*U < a i

lemma SimpleRise.unique (h : SimpleRise U i) (h' : SimpleRise U j) (he : joint i = joint j) :
    i = j := by
  wlog hij : i ≤ j generalizing i j
  · exact (this h' h he.symm (by omega)).symm
  apply hij.eq_of_not_lt
  intro hlt
  have hi := h.1.1
  have hj := h'.1.1
  have hp := joint_spec (by omega : 2 ≤ i)
  have hh := (joint_spec (by omega : 2 ≤ j)).2.2.1
  rw [← he] at hh
  exact h.1.depart.2.2.not_ge ((later_ge hp.1 hlt hp.2.1 hp.2.2.1 hh).trans
    (h'.2.trans_eq (by rw [he])))

lemma FUp.source (h : FUp (V^l) i) (hr : Regime l B) (hv : B ≤ V)
    (hs : s.Prime) (hd : s ∣ a i) :
    V < s ∧ s ≤ V^l ∧ a (i+1) ≤ s^l := by
  have hi := h.1
  have hp := joint_spec (by omega : 2 ≤ i)
  have hx := (a_odd_and_ge_35 hp.1).2
  have hgt : V < s := by
    by_contra! hle
    have hb := (hr.2.2.1 V hv).2 _ hp.1 _ hs hd hle
    exact h.depart.2.2.not_ge (hb.trans (Nat.le_mul_of_pos_left _ hp.2.1.pos))
  exact ⟨hgt,(prime_le_face (by omega) (entering hi).1 (entering hi).2 hs hd).trans h.2.1,
    (hr.2.2.1 s (hv.trans hgt.le)).2 _ hp.1 _ hs hd le_rfl⟩

lemma FUp.own (h : FUp (V^l) i) (hr : Regime l B) (hv : B ≤ V) :
    V < joint i ∧ joint i ≤ V^l ∧ a (i+1) ≤ joint i^l := by
  have hp := joint_spec (by have := h.1; omega : 2 ≤ i)
  exact h.source hr hv hp.2.1 hp.2.2.1

lemma FUp.super (h : FUp U i) : (joint i)^2 < a (i+1) := by
  rw [sq]
  exact (Nat.mul_le_mul_left _ h.depart.1).trans_lt h.depart.2.2

structure TripleRise (U p q x y t : ℕ) : Prop where
  shaped : x = q*(p*t)
  split : p*t ≤ U ∧ U < q*t
  small : 2 ≤ t
  order : p < q
  prev : p*U < x
  next : p*U < y

lemma ExtraRise.triple (h : ExtraRise U i) :
    ∃ t, TripleRise U (joint i) (joint (i-1)) (a i) (a (i+1)) t := by
  obtain ⟨h,hx⟩ := h
  have hi := h.1
  have hp := joint_spec (by omega : 2 ≤ i)
  obtain ⟨hq,c,he⟩ := entering hi
  have hle := h.2.1
  rw [incoming,he,face_mul hq.pos,max_le_iff] at hle
  have hd := hp.2.2.1
  rw [he] at hd
  have hne : joint i ≠ joint (i-1) := by
    intro hh
    rw [he,← hh] at hx
    exact hx.not_ge (Nat.mul_le_mul_left _ hle.2)
  obtain ⟨t,hc⟩ := (hp.2.1.dvd_mul.mp hd).resolve_left (fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq hp.2.1 hq).mp h))
  rw [hc] at he
  have hgt : U < joint (i-1)*t := by
    rw [he,mul_left_comm] at hx
    exact Nat.lt_of_mul_lt_mul_left hx
  have hpt : joint i*t ≤ U := hc.ge.trans hle.2
  have h2 : 2 ≤ t := by
    by_contra! hlt
    have h := (Nat.mul_le_mul_left (joint (i-1)) (by omega : t ≤ 1))
    rw [mul_one] at h
    exact hgt.not_ge (h.trans hle.1)
  exact ⟨t,he,⟨hpt,hgt⟩,h2,Nat.lt_of_mul_lt_mul_right (hpt.trans_lt hgt),hx,h.depart.2.2⟩

#print axioms ExtraRise.triple

lemma TripleRise.cubes (h : TripleRise U p q x y t) (h1 : 2 ≤ p) :
    x.minFac^3 ≤ p*U := by
  have hp : p ∣ x := by rw [h.shaped]; exact (dvd_mul_right p t).trans (dvd_mul_left _ _)
  have ht : t ∣ x := by rw [h.shaped]; exact (dvd_mul_left t p).trans (dvd_mul_left _ _)
  have hle := Nat.minFac_le_of_dvd h1 hp
  have hle' := Nat.minFac_le_of_dvd h.small ht
  rw [show x.minFac^3 = x.minFac*(x.minFac*x.minFac) by ring]
  exact (Nat.mul_le_mul hle ((Nat.mul_le_mul hle hle').trans h.split.1))

lemma TripleRise.mul_bound (h : TripleRise U p q x y t) :
    p^2*t ≤ p*U := by
  rw [sq,mul_assoc]
  exact Nat.mul_le_mul_left _ h.split.1

lemma TripleRise.power (h : TripleRise U p q x y t) (hl : 2 ≤ l) (hp : 0 < p)
    (hy : y ≤ t^l) : p^(2*l) < y^(l-1) := by
  have ht := h.small
  have h0 : 0 < p^2*t := by positivity
  have hh := h.mul_bound.trans_lt h.next
  have h1 := (Nat.pow_lt_pow_left hh (by omega : l ≠ 0))
  rw [mul_pow] at h1
  have h2 := (Nat.mul_le_mul_left ((p^2)^l) hy).trans_lt h1
  rw [← pow_mul,show y^l = y^(l-1)*y by
    conv => lhs; rw [show l = l-1+1 by omega,pow_succ]] at h2
  exact Nat.lt_of_mul_lt_mul_right h2

lemma ExtraRise.extra_dvd (h : ExtraRise (V^l) i) (hr : Regime l B) (hv : B ≤ V)
    (ht : TripleRise (V^l) (joint i) (joint (i-1)) (a i) (a (i+1)) t) :
    V < t ∧ a (i+1) ≤ t^l := by
  have hd : t ∣ a i := by rw [ht.shaped]; exact (dvd_mul_left _ _).trans (dvd_mul_left _ _)
  have hp := Nat.minFac_prime (show t ≠ 1 by have := ht.small; omega)
  have hgt := (h.1.source hr hv hp ((Nat.minFac_dvd _).trans hd)).1
  have hh := hgt.trans_le (Nat.minFac_le (show 0 < t by have := ht.small; omega))
  have h2 := h.1.1
  exact ⟨hh,(hr.at_divisor (by omega : 2 ≤ i) ht.small hd).trans_eq
    (by rw [max_eq_right (hv.trans hh.le)])⟩

#print axioms TripleRise.power
