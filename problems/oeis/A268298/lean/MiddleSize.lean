import OddLength
open Finset OMA.S_oeis_a268298
namespace A268298

lemma prime_side_gap {p q x : ℕ} (hpq : p ≤ q) (h : p.Prime ∨ q.Prime)
    (hx : x ∣ p*q) (hxp : x < p) : (p*q).minFac*x ≤ q := by
  have hv {y : ℕ} (hxy : x ∣ y) (hy : x < y) (hy' : y ∣ p*q) : (p*q).minFac*x ≤ y := by
    obtain ⟨z,hz⟩ := hxy
    have hz1 : 1 < z := by by_contra! hn;nlinarith
    have h := Nat.minFac_le_of_dvd hz1 ((show z ∣ y from ⟨x,hz.trans (mul_comm _ _)⟩).trans hy')
    exact (Nat.mul_le_mul_right x h).trans_eq ((mul_comm _ _).trans hz.symm)
  have hx0 := Nat.pos_of_dvd_of_pos hx (by nlinarith)
  obtain ⟨z,hz⟩ := hx
  rcases h with h|h
  · have hnot : ¬p ∣ x := fun h' => hxp.not_ge (Nat.le_of_dvd hx0 h')
    have hxq := ((prime_cofactor_pair h (hz.symm.trans (mul_comm _ _))).resolve_left (fun hh => hnot hh.1)).2
    exact hv hxq (by omega) (dvd_mul_left _ _)
  have hnot : ¬q ∣ x := fun h' => by have := Nat.le_of_dvd hx0 h';omega
  have hxp' := ((prime_cofactor_pair h hz.symm).resolve_left (fun hh => hnot hh.1)).2
  exact (hv hxp' hxp (dvd_mul_right _ _)).trans hpq

theorem central_separated {p q k : ℕ} (hp : 1 < p) (hpq : p ≤ q)
    (hadj : ∀ x : ℕ, x ∣ p*q → x < q → x ≤ p) (h : p.Prime ∨ q.Prime)
    (hk : 1 ≤ k) (hd : 2*(3^(k+1))^2 ≤ (p*q).minFac) (he : a (3^k*(p*q))=1) :
    let t := 3^(k+1)
    t*p < q ∧ 2*q < 3*(t*p) ∧ (256 ≤ t → 2*p < q+1-t*p ∧ 2*(q+1-t*p) < 5*p) := by
  let t := 3^(k+1)
  have ht : 9 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ k+1)
  have hd' : 2*t^2 ≤ (p*q).minFac := hd
  have hp' := Nat.minFac_le_of_dvd hp (dvd_mul_right p q)
  have ho := odd_of_large_minFac (by nlinarith : 20 ≤ (p*q).minFac)
  have h3 : ¬3 ∣ p*q := fun h => by
    have := Nat.minFac_le_of_dvd (by decide : 1 < 3) h
    nlinarith
  obtain ⟨hq,hq'⟩ := central_near ho h3 hp hpq hk hadj he
  change 2*q < 3*(t*p) at hq
  have hv (x : ℕ) (hx : x ∣ p*q) (hxp : x < p) : t*x < p := by
    have hb := (Nat.mul_le_mul_right x hd').trans (prime_side_gap hpq h hx hxp)
    by_contra! hh
    nlinarith only [Nat.mul_le_mul_left t hh,hb,hq, Nat.zero_le (t*p)]
  have htp : t*p < q := hq'.resolve_right (by rintro ⟨x,hx,hxp,hv'⟩;exact (hv x hx hxp).not_ge hv')
  refine ⟨htp,hq,?_⟩
  intro ht'
  change 256 ≤ t at ht'
  have hh := separated_window ho h3 (mul_comm q p) (rfl : p*q=p*q)
    (Or.inr ⟨rfl,rfl⟩) (min_eq_right (by nlinarith : p ≤ t*q)) (by nlinarith : 256 ≤ p)
    (Nat.mul_le_mul_right p ht) ((Nat.mul_le_mul_right p ht').trans htp.le) htp (by
      intro x y hxy hx hx'
      rcases lt_or_gt_of_ne hx with hxq|hxq
      · exact lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_ne (hadj x ⟨y,hxy.symm⟩ hxq) hx')
      have hy : y < p := by
        by_contra! h'
        exact (Nat.mul_lt_mul_of_lt_of_le hxq h' (by omega : 0 < y)).ne ((mul_comm _ _).trans hxy.symm)
      exact lt_of_le_of_lt (min_le_left _ _) (hv y ⟨x,hxy.symm.trans (mul_comm _ _)⟩ hy)) he
  exact ⟨hh.2.2 (by nlinarith [Nat.mul_le_mul_right p (show t ≤ p by nlinarith)]),hh.2.1⟩
#print axioms central_separated
