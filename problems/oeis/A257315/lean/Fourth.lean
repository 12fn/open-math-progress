import UniformSquare
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

lemma enlarge_power : ∃ L ≥ 2, ∀ x ≥ 35, Majorizes 3 x (x^L) := by
  obtain ⟨L,hL,hm⟩ := polynomial_majorant
  refine ⟨L+1,by omega,fun x hx => ?_⟩
  have hh := Nat.pow_le_pow_right (by omega : 0 < x) (Nat.le_succ L)
  exact ⟨(hm _ hx).1.trans hh,fun d hd hp ho hc =>
    (hm _ hx).2 _ hd hp ho (fun y hy hdy hle => hc y hy hdy (hle.trans hh))⟩

structure ExcludedFault (l b n p c : ℕ) : Prop where
  reach : SquareReach l b p
  hit : SquareFault p c
  miss : ¬RegularFault b n p c

lemma ExcludedFault.avoid (h : ExcludedFault l b n p c)
    (hs : s.Prime) (hd : s ∣ c) :
    b < s ∧ MissingSmall b n (p*c) s := by
  have hc := h.hit.2.2.1
  have hge := hc.two_le
  have he : p*c-32+32 = p*c := by omega
  have hu : p*c-32+32 ≤ p^2 := by
    rw [he,pow_two]
    exact Nat.mul_le_mul_left _ h.hit.2.1
  refine ⟨?_,fun z hz hdz hsm => lt_of_not_ge fun hle =>
    h.miss ⟨h.hit,s,hs,hd,z,hz,hdz,hsm,hle⟩⟩
  by_contra! hlt
  exact h.reach.clear _ hc (by rw [he]; exact dvd_mul_right _ _) hu
    ⟨s,hs,hlt,by rw [he]; exact hd.trans (dvd_mul_left _ _)⟩

lemma ExcludedFault.factor_bound (h : ExcludedFault l b n p c)
    (hm : ∀ x ≥ 35, Majorizes 3 x (x^L)) (hb : 35 ≤ b) (hn : 1 ≤ n)
    (hs : s.Prime) (hd : s ∣ c) : p*c < s^(2*L) := by
  obtain ⟨hbs,hmiss⟩ := h.avoid hs hd
  by_contra! hle
  apply (hm s (by omega)).2 _ le_rfl hs (hs.odd_of_ne_two (by omega))
  intro z hz hd' hl hsm
  have hsm' : Small b (z+32) := by
    obtain ⟨t,ht,htb,htd⟩ := hsm
    exact ⟨t,ht,by omega,htd⟩
  apply (hmiss z hz hd' hsm').not_ge
  apply (Nat.pow_le_pow_left hl (n+1)).trans
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right hs.pos (show L*(n+1) ≤ 2*L*n by nlinarith)).trans
    (by rw [pow_mul]; exact Nat.pow_le_pow_left hle _)

lemma ExcludedFault.extra_bound (h : ExcludedFault l b n p c)
    (hm : ∀ x ≥ 35, Majorizes 3 x (x^L)) (hb : 35 ≤ b) (hn : 1 ≤ n)
    (ht : 2 ≤ t) (hd : t ∣ c) : p*c < t^(2*L) :=
  (h.factor_bound hm hb hn (Nat.minFac_prime (by omega))
    ((Nat.minFac_dvd t).trans hd)).trans_le (Nat.pow_le_pow_left (Nat.minFac_le (by omega)) _)


lemma ExcludedFault.factor_power (h : ExcludedFault l b n p c)
    (hL : 2 ≤ L) (hm : ∀ x ≥ 35, Majorizes 3 x (x^L)) (hb : 35 ≤ b)
    (hn : 1 ≤ n) (hs : s.Prime) (hd : s ∣ c) :
    s^(4*L+1) ≤ (p*c)^(2*L-1) := by
  have hc := h.hit.1
  have hp := h.reach.1.pos
  have hpos : 0 < p*c := by positivity
  by_cases hpr : c.Prime
  · have he := (Nat.prime_dvd_prime_iff_eq hs hpr).mp hd
    have hsq := h.hit.2.2.2.resolve_left (not_not.mpr hpr)
    have hcu : s^3 ≤ p*c := by rw [he,pow_succ]; exact Nat.mul_le_mul_right _ hsq
    exact (Nat.pow_le_pow_right hs.pos (show 4*L+1 ≤ 3*(2*L-1) by omega)).trans
      (by rw [pow_mul]; exact Nat.pow_le_pow_left hcu _)
  obtain ⟨t,he⟩ := hd
  have ht : 2 ≤ t := by
    by_contra! hle
    rcases (show t = 0 ∨ t = 1 by omega) with h0|h1
    · rw [h0,mul_zero] at he; omega
    rw [h1,mul_one] at he
    exact hpr (he.symm ▸ hs)
  have hbig := h.extra_bound hm hb hn ht (by rw [he]; exact dvd_mul_left _ _)
  have hsq : c^2 ≤ p*c := by rw [pow_two]; exact Nat.mul_le_mul_right _ h.hit.2.1
  have hhalf : s^(2*L) ≤ (p*c)^(L-1) := by
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc
      s^(2*L) * (p*c) ≤ s^(2*L) * t^(2*L) := Nat.mul_le_mul_left _ hbig.le
      _ = (c^2)^L := by rw [← mul_pow,he, pow_mul]
      _ ≤ (p*c)^L := Nat.pow_le_pow_left hsq _
      _ = (p*c)^(L-1)*(p*c) := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have hlow : s ≤ p*c := (Nat.le_of_dvd (by omega : 0 < c) ⟨t,he⟩).trans
    (Nat.le_mul_of_pos_left _ hp)
  rw [show 4*L+1 = (2*L)*2+1 by omega,show 2*L-1 = (L-1)*2+1 by omega,
    pow_succ,pow_succ,pow_mul,pow_mul (p*c)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hhalf _) hlow

lemma ExcludedFault.long_gap (h : ExcludedFault l b n p c)
    (hL : 2 ≤ L) (hm : ∀ x ≥ 35, Majorizes 3 x (x^L)) (hb : 35 ≤ b)
    (hn : 2*L ≤ n) (hs : s.Prime) (hd : s ∣ c)
    (hz : Z.Prime) (hdz : s ∣ Z+32) (hsm : Small b (Z+32)) :
    s^(4*L+1) < (Z+32)^(2*L) := by
  have hpos := Nat.mul_pos h.reach.1.pos (show 0 < c by have := h.hit.1; omega)
  apply (Nat.pow_lt_pow_iff_left (Nat.succ_ne_zero n)).mp
  apply (Nat.pow_le_pow_left (h.factor_power hL hm hb (by omega) hs hd) _).trans_lt
  have he : (2*L-1)*(n+1) ≤ n*(2*L) := by
    rw [mul_add,mul_one,Nat.sub_mul]
    rw [one_mul,mul_comm n (2*L)]
    have := Nat.le_mul_of_pos_left n (by omega : 0 < 2*L)
    omega
  rw [← pow_mul]
  apply (Nat.pow_le_pow_right hpos he).trans_lt
  rw [pow_mul,← pow_mul (Z+32),mul_comm (2*L) (n+1),pow_mul (Z+32)]
  exact (Nat.pow_lt_pow_iff_left (by omega : 2*L ≠ 0)).mpr
    ((h.avoid hs hd).2 _ hz hdz hsm)


lemma ExcludedFault.quartic (h : ExcludedFault l b n p c) (hco : ¬c.Prime)
    (hz : Z.Prime) (hdz : c.minFac ∣ Z+32) (hsm : Small b (Z+32)) :
    c.minFac^(4*n) < (Z+32)^(n+1) := by
  have hc := h.hit.1
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < c) hco
  have hh : c.minFac^4 ≤ p*c := by
    rw [show 4 = 2*2 by rfl,pow_mul,pow_two (c.minFac^2)]
    exact Nat.mul_le_mul (hsq.trans h.hit.2.1) hsq
  rw [pow_mul]
  exact (Nat.pow_le_pow_left hh n).trans_lt
    ((h.avoid (Nat.minFac_prime (by omega)) (Nat.minFac_dvd _)).2 _ hz hdz hsm)

#print axioms ExcludedFault.quartic
#print axioms ExcludedFault.long_gap
