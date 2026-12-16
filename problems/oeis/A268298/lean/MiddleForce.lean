import MiddleArb
open Finset OMA.S_oeis_a268298
namespace A268298

lemma middle_high {p q : ℕ} (ho : Odd (p*q)) (h3 : ¬3 ∣ p*q) (hp : 640 ≤ p)
    (hq : 6*p ≤ q) (hadj : ∀ x : ℕ, x ∣ p*q → x < q → x ≤ p) :
    a (p*q) ≠ 1 := by
  have hg : 2*A p q < B' p q := by
    by_contra! h
    have hr := upper_size_twice (q:=(28*p+4)/5) hp (by omega) (by omega)
    have ha := ratio_mono (p:=p) (q:=(28*p+4)/5) (r:=q) (by omega) (by omega) (by omega)
    have hB : 0 < B' p q := Nat.choose_pos (by omega)
    have h' := Nat.mul_lt_mul_of_pos_right hr hB
    nlinarith only [ha,h',Nat.mul_le_mul_right (B' p ((28*p+4)/5)) h]
  have h9 : 9*p^2 ≤ 3*p*q := by nlinarith
  have hh : (∑ i ∈ Ico 1 (p+1), mag (3*p*q) i) < mag (3*p*q) (3*p) := by
    rw [sum_Ico_succ_top (by omega : 1 ≤ p)]
    have ht := mag_total (by omega : 0 < p) h9
    rw [mag_prod (by omega : 0 < p) (show 3*p*q=p*(3*q) by ring)] at ht ⊢
    rw [mag_prod (by omega : 0 < 3*p) rfl]
    unfold A B' at hg
    omega
  intro he
  have he' : a (3^0*(p*q))=1 := by simpa using he
  obtain ⟨x,y,hx,hy,hxy,hn,hb⟩ := opposing_exists h3 he' (by omega : 1 < q) (by omega : 0 < p)
    (mul_comm q p) (min_eq_left (by norm_num;omega)) (show 3^(0+1)*(p*q)=3*p*q by ring)
    (by omega) (by omega) h9 hh
  have hs := cross_sign ho (by decide : Odd 3) (dvd_refl _) h3 hx (by omega : 1 < q) hxy
    (mul_comm q p) hn
  have hlt : x < q := by
    by_contra! h
    have : p < y := by omega
    exact (Nat.mul_lt_mul_of_le_of_lt h this (by omega : 0 < x)).ne ((mul_comm q p).trans hxy.symm)
  exact (hadj x ⟨y,hxy.symm⟩ hlt).not_gt (lt_of_lt_of_le hb (min_le_right _ _))
#print axioms middle_high

theorem middle_force {p q : ℕ} (ho : Odd (p*q)) (h3 : ¬3 ∣ p*q)
    (hp : 1152 ≤ p) (hpq : p ≤ q)
    (hadj : ∀ x : ℕ, x ∣ p*q → x < q → x ≤ p) (he : a (p*q)=1) :
    q < 6*p ∧ ∃ x : ℕ, x ∣ p*q ∧ x < p ∧ p < 1152*x := by
  refine ⟨lt_of_not_ge fun h => middle_high ho h3 (by omega) h hadj he,?_⟩
  by_contra! hh
  rcases lt_trichotomy q (3*p) with h|h|h
  · refine odd_divisor_gap ho h3 rfl (by omega) hpq h (Or.inl ?_) he
    intro x hx hx'
    have := hh x hx hx'
    omega
  · exact h3 (dvd_mul_of_dvd_right (show 3 ∣ q by rw [h];exact dvd_mul_right _ _) _)
  refine middle_product ho h3 hp h ?_ he
  intro x hx hx'
  exact (hadj x hx hx').eq_or_lt.imp_right (hh x hx)
#print axioms middle_force

theorem middle_rough {p q : ℕ} (hd : 6912 ≤ (p*q).minFac) (hp : 1 < p) (hpq : p ≤ q)
    (hadj : ∀ x : ℕ, x ∣ p*q → x < q → x ≤ p) (he : a (p*q)=1) :
    ¬p.Prime ∧ ¬q.Prime := by
  have hp' := Nat.minFac_le_of_dvd hp (dvd_mul_right p q)
  have h3 : ¬3 ∣ p*q := fun h => by
    have := Nat.minFac_le_of_dvd (by decide : 1 < 3) h
    omega
  obtain ⟨hq,x,hx,hxp,hpx⟩ := middle_force (odd_of_large_minFac (by omega)) h3
    (by omega) hpq hadj he
  have hv {y : ℕ} (hxy : x ∣ y) (hy : x < y) (hy' : y ∣ p*q) : 6912*x ≤ y := by
    obtain ⟨z,hz⟩ := hxy
    have hz1 : 1 < z := by by_contra! hn;nlinarith
    have h := Nat.minFac_le_of_dvd hz1 ((show z ∣ y from ⟨x,hz.trans (mul_comm _ _)⟩).trans hy')
    exact (Nat.mul_le_mul_right x (hd.trans h)).trans_eq ((mul_comm _ _).trans hz.symm)
  have hx0 : 0 < x := by omega
  obtain ⟨z,hz⟩ := hx
  constructor
  · intro h
    have hnot : ¬p ∣ x := fun h' => hxp.not_ge (Nat.le_of_dvd hx0 h')
    have hxq := ((prime_cofactor_pair h (hz.symm.trans (mul_comm _ _))).resolve_left (fun hh => hnot hh.1)).2
    have := hv hxq (by omega) (dvd_mul_left _ _)
    omega
  intro h
  have hnot : ¬q ∣ x := fun h' => by have := Nat.le_of_dvd hx0 h';omega
  have hxp' := ((prime_cofactor_pair h hz.symm).resolve_left (fun hh => hnot hh.1)).2
  have := hv hxp' hxp (dvd_mul_right _ _)
  omega
#print axioms middle_rough
