import Mathlib

namespace FourSquares13

lemma small_prime_square {p K : ℕ} [hp : Fact p.Prime] (h7 : p % 8 = 7)
    (hk : K.factorial ∣ p+1) {q : ℕ} (hq : q.Prime) (h : q ≤ K) :
    IsSquare (q : ZMod p) := by
  have : Fact q.Prime := ⟨hq⟩
  have hneg : (p : ZMod q) = -1 := by
    have h1 := (ZMod.natCast_eq_zero_iff _ _).mpr ((Nat.dvd_factorial hq.pos h).trans hk)
    simpa [eq_neg_iff_add_eq_zero] using h1
  rcases hq.eq_two_or_odd with rfl | ho
  · simpa using (ZMod.exists_sq_eq_two_iff (show p ≠ 2 by omega)).mpr (Or.inr h7)
  by_cases hq1 : q % 4 = 1
  · rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hq1 (show p ≠ 2 by omega),
      hneg, ZMod.exists_sq_eq_neg_one_iff]
    omega
  have hne : p ≠ q := by
    rintro rfl
    simp at hneg
  rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (show p%4=3 by omega)
    (show q%4=3 by omega) hne, hneg, ZMod.exists_sq_eq_neg_one_iff]
  omega

def Smooth (K D : ℕ) := ∀ q : ℕ, q.Prime → q ∣ D → q ≤ K

lemma smooth_square {p K : ℕ} [hp : Fact p.Prime] (h7 : p%8=7)
    (hk : K.factorial ∣ p+1) (D : ℕ) (h : Smooth K D) :
    IsSquare (D : ZMod p) := by
  induction D using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime q hq => exact small_prime_square h7 hk hq (h q hq (dvd_refl q))
  | mul a b iha ihb =>
    rw [Nat.cast_mul]
    exact (iha (fun q hq hd => h q hq (hd.mul_right b))).mul
      (ihb (fun q hq hd => h q hq (hd.mul_left a)))

lemma excludes_smooth {p K n : ℕ} [hp : Fact p.Prime] (h7 : p%8=7)
    (hk : K.factorial ∣ p+1) (hpk : K < p) (hn : Squarefree n) (hd : p ∣ n)
    {w D v : ℕ} (he : n = w^2 + D*v^2) : ¬Smooth K D := by
  intro hs
  have hD : (D:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]; exact fun h => hpk.not_ge (hs p hp.out h)
  have hz : (w : ZMod p)^2 + D*(v : ZMod p)^2 = 0 := by
    rw [he] at hd
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  obtain ⟨r,hr⟩ := smooth_square h7 hk D hs
  have hr0 : r ≠ 0 := by intro h; simp [h] at hr; exact hD hr
  have hv : (v:ZMod p) = 0 := by
    by_contra h
    apply ZMod.mod_four_ne_three_of_sq_eq_neg_one (y := (w : ZMod p) / (r*(v:ZMod p))) _ (by omega)
    rw [hr] at hz
    field_simp
    linear_combination hz
  have hw : (w:ZMod p) = 0 := by simpa [hv] using hz
  rw [ZMod.natCast_eq_zero_iff] at hw hv
  apply Nat.squarefree_iff_prime_squarefree.mp hn p hp.out
  rw [he,← sq]
  exact dvd_add (pow_dvd_pow_of_dvd hw _) ((pow_dvd_pow_of_dvd hv _).mul_left _)

lemma minus_primes {n m : ℕ} (hs : Squarefree n) (h7 : n%8=7) (hm : 0 < m) (K : ℕ) :
    ∃ p u : ℕ, p.Prime ∧ K < p ∧ p%8=7 ∧ K.factorial ∣ p+1 ∧
      Squarefree u ∧ u%8=7 ∧ u ≡ n [MOD m] ∧ p ∣ u := by
  let L := 8*m*K.factorial
  have hL : 0 < L := by unfold L; positivity
  have : NeZero L := ⟨hL.ne'⟩
  have h8 : 8 ∣ L := (dvd_mul_right _ _).mul_right _
  have hM : m ∣ L := (dvd_mul_left _ _).mul_right _
  obtain ⟨p,hp,hpr,he⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    (isUnit_one.neg : IsUnit (-1 : ZMod L)) (n+K)
  obtain ⟨r,hr,hrr,he'⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    (isUnit_one.neg : IsUnit (-1 : ZMod L)) (n*p)
  have hpn : 0 < n := by omega
  have hp' : L ∣ p+1 := by rw [← ZMod.natCast_eq_zero_iff]; simp [he]
  have heq : n*p*r ≡ n [MOD L] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp [he,he']
  have hnp : Squarefree (n*p) := (Nat.squarefree_mul
    (hpr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpn (by omega))).symm).mpr
      ⟨hs,hpr.squarefree⟩
  have hnp' : Squarefree (n*p*r) := (Nat.squarefree_mul
    (hrr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.mul_pos hpn hpr.pos) hr)).symm).mpr
      ⟨hnp,hrr.squarefree⟩
  exact ⟨p,n*p*r,hpr,by omega,by have := h8.trans hp'; omega,
    dvd_trans (dvd_mul_left _ _) hp',hnp', (show (n*p*r)%8=n%8 from heq.of_dvd h8).trans h7,
    heq.of_dvd hM, (dvd_mul_left p n).mul_right _⟩

theorem dense_escaping {n : ℕ} (hs : Squarefree n) (h7 : n%8=7)
    {m : ℕ} (hm : 0 < m) (K N : ℕ) :
    ∃ k > N, Squarefree k ∧ k%8=7 ∧ k ≡ n [MOD m] ∧ Good k ∧
      ∀ w D v : ℕ, k = w^2 + D*v^2 → ¬Smooth K D := by
  obtain ⟨p,u,hpr,hp,hp7,hfac,hu,hu7,he,hpu⟩ := minus_primes hs h7 hm K
  have : Fact p.Prime := ⟨hpr⟩
  obtain ⟨k,hk,hks,hk7,hku,hg,-⟩ :=
    squarefree_progression hu hu7 (Nat.mul_pos hm hpr.pos) N
  have hpk := (hku.dvd_iff (dvd_mul_left p m)).mpr hpu
  exact ⟨k,hk,hks,hk7,(hku.of_dvd (dvd_mul_right m p)).trans he,hg,
    fun _ _ _ h => excludes_smooth hp7 hfac hp hks hpk h⟩

end FourSquares13
#print axioms FourSquares13.dense_escaping
