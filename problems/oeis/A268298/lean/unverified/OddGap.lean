import ThreeFive
open Finset OMA.S_oeis_a268298
namespace A268298

lemma three_five_total {R d : ℕ} (hd : 0 < d) (hR : 5*d ≤ R) :
    8*(3*d)^2 ≤ 5*d*(3*R) ∧
    ∑ i ∈ Ico 1 (3*d+1),mag (5*d*(3*R)) i < mag (5*d*(3*R)) (5*d) := by
  have hh : 8*(3*d)^2 ≤ 5*d*(3*R) := by nlinarith
  refine ⟨hh,?_⟩
  have h1 := mag_total8 (by omega) hh
  rw [sum_Ico_succ_top (by omega : 1 ≤ 3*d)]
  apply lt_trans (Nat.add_lt_add_right h1 _)
  rw [mag_prod (by omega : 0 < 3*d) (show 5*d*(3*R)=3*d*(5*R) by ring),
    mag_prod (by omega : 0 < 5*d) rfl]
  have := three_five_ratio hd hR
  omega

theorem odd_divisor_gap {M D R : ℕ} (ho : Odd M) (h3 : ¬3 ∣ M) (heq : D*R=M)
    (hd : 3 ≤ D) (hr : D ≤ R) (hr' : R < 3*D)
    (hgap : (∀ y : ℕ, y ∣ M → y < D → 6*y ≤ D) ∨
      (5 ∣ D ∧ ∀ y : ℕ, y ∣ M → y < D → 5*y ≤ D)) :
    a M ≠ 1 := by
  intro he
  have he' : a (3^0*M)=1 := by simpa using he
  have hw {b : ℕ} (hs : 8*b^2 ≤ D*(3*R))
      (hc : ∑ i ∈ Ico 1 (b+1),mag (D*(3*R)) i < mag (D*(3*R)) D) :
      ∃ y : ℕ, y ∣ M ∧ y < D ∧ b < 3*y := by
    obtain ⟨x,y,hx,hy,hxy,hn,hb⟩ := opposing_exists8 h3 he' (by omega : 1 < D)
      (by omega : 0 < R) heq (min_eq_right (by norm_num;omega))
      (show 3^(0+1)*M=D*(3*R) by rw [← heq];ring) hd (by omega) hs hc
    have hx' : 3*y < x := by
      have h := cross_sign ho (by decide : Odd 3) (dvd_refl _) h3 hx (by omega : 1 < D) hxy heq hn
      omega
    have hy' : y < D := by
      by_contra! hh
      have h1 : R < x := by omega
      exact (Nat.mul_lt_mul_of_lt_of_le h1 hh hy).ne ((mul_comm R D).trans (heq.trans hxy.symm))
    exact ⟨y,⟨x,(mul_comm y x).trans hxy |>.symm⟩,hy',hb.trans_le (min_le_left _ _)⟩
  rcases hgap with h|⟨h5,h⟩
  · have hh := cutoff_estimate hd (by omega : 3*D ≤ 2*(3*R))
    obtain ⟨y,hy,hy',hb⟩ := hw (by have := hh.1;omega) hh.2
    have := h y hy hy'
    unfold cutoff at hb
    split_ifs at hb <;> omega
  obtain ⟨d,rfl⟩ := h5
  have hh := three_five_total (by omega : 0 < d) hr
  obtain ⟨y,hy,hy',hb⟩ := hw hh.1 hh.2
  have := h y hy hy'
  omega
#print axioms odd_divisor_gap

theorem odd_factor_close {p L : ℕ} (hp : p.Prime) (hL : 1 < L)
    (ho : Odd L) (h3 : ¬3 ∣ L) (hl : L < p) (hu : p < 3*L) (s : ℕ) :
    a (L*p^(2*s+1)) ≠ 1 := by
  have hp0 := hp.pos
  have hL5 : 5 ≤ L := by obtain ⟨v,hv⟩ := ho;omega
  have hcp : ¬3 ∣ p := fun hd =>
    (hp.eq_one_or_self_of_dvd 3 hd).elim (by decide) (by omega)
  have hc : ¬3 ∣ L*p^(2*s+1) :=
    fun hd => (Nat.prime_three.dvd_or_dvd hd).elim h3
      (fun h' => hcp (Nat.prime_three.dvd_of_dvd_pow h'))
  have hd : 3 ≤ L*p^s := le_trans (by omega : 3 ≤ L) (Nat.le_mul_of_pos_right _ (by positivity))
  refine odd_divisor_gap (ho.mul (hp.odd_of_ne_two (by omega)).pow) hc
    (show L*p^s*p^(s+1)=L*p^(2*s+1) by rw [mul_assoc,← pow_add,show s+(s+1)=2*s+1 by omega])
    hd (by rw [pow_succ'];exact Nat.mul_le_mul_right _ hl.le)
    (by rw [pow_succ',← mul_assoc];exact Nat.mul_lt_mul_of_pos_right hu (by positivity)) ?_
  have hmf := Nat.minFac_prime hL.ne'
  have hmf5 : 5 ≤ L.minFac := by
    have hh := hmf.two_le
    have hn2 : L.minFac ≠ 2 := fun h =>
      Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr (h ▸ Nat.minFac_dvd L))
    have hn3 : L.minFac ≠ 3 := fun h => h3 (h ▸ Nat.minFac_dvd L)
    obtain ⟨v,hv⟩ := hmf.odd_of_ne_two hn2
    omega
  have main (y : ℕ) (hy : y ∣ L*p^(2*s+1)) (hyl : y < L*p^s) :
      L.minFac*y ≤ L*p^s := by
    have hh := before_general hp hL hl hy hyl
    apply (Nat.mul_le_mul_left _ hh).trans
    rw [← mul_assoc,Nat.mul_div_cancel' (Nat.minFac_dvd L)]
  by_cases h : L.minFac=5
  · right
    exact ⟨dvd_mul_of_dvd_left (by rw [← h];exact Nat.minFac_dvd L) _,
      fun y hy hyl => by simpa only [h] using main y hy hyl⟩
  exact Or.inl (fun y hy hyl => (Nat.mul_le_mul_right y (by omega : 6 ≤ L.minFac)).trans
    (main y hy hyl))

theorem odd_factor_all {p L s : ℕ} (hp : p.Prime) (hL : 1 < L)
    (ho : Odd L) (h3 : ¬3 ∣ L) (hl : L < p) (hs : 0 < s) :
    a (L*p^(2*s+1)) ≠ 1 := by
  rcases lt_trichotomy p (3*L) with h|h|h
  · exact odd_factor_close hp hL ho h3 hl h _
  · have hh := hp.eq_one_or_self_of_dvd L (show L ∣ p by rw [h];exact dvd_mul_left _ _)
    omega
  simpa using odd_large_prime (k:=0) hp hs (by omega : 0 < L) h3 h
#print axioms odd_factor_all
