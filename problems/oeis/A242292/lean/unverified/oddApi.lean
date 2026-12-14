import cube
namespace PrimeCollision
def oddPart (n : ℕ) := n / 2^n.factorization 2

theorem odd_witness {n : ℕ} (hn : 0 < n) (h : ¬∃ j : ℕ, n = 2^j) :
    ∃ q : ℕ, q.Prime ∧ ¬q ∣ 2 ∧ q ∣ n := by
  by_contra! hh
  refine h ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd hn.ne' ?_⟩
  intro q hq hd
  exact ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp (by by_contra hh'; exact hh q hq hh' hd)).symm

theorem odd_bounds {n k q L : ℕ} (hr : Related n k)
    (hq : q.Prime) (hq2 : ¬q ∣ 2) (hd : q ∣ n)
    (hL : n ≤ 2^L) (hL2 : 2 ≤ L) (hbig : L^5 < n) :
    let t := k.factorization q
    let l := n.factorization q
    0 < t ∧ t < l ∧ l ≤ L ∧ oddPart k ≤ L^2 ∧ L^3 < oddPart n ∧
    ∃ h : ℕ, h ≤ L^2 ∧ l*k = t*n+h ∧ k^l = 2^h*n^t := by
  obtain ⟨ht,htl,h,hh,h1,h2⟩ := normalize_relation hr hq hq2 hd
  let t := k.factorization q
  let l := n.factorization q
  change l*k = t*n+h at h1
  change k^l = 2^h*n^t at h2
  have hk3 := hr.1
  have hkn := hr.2.1
  have hk : 0 < k := by omega
  have hn := hk.trans hkn
  have hl : 0 < l := ht.trans htl
  have hlL : l ≤ L := factor_bound hn hq (hL.trans (Nat.pow_le_pow_left hq.two_le _))
  have hmax : h ≤ L^2 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      _ ≤ 2^h*n^t := Nat.le_mul_of_pos_right _ (pow_pos hn t)
      _ = k^l := h2.symm
      _ ≤ (2^L)^L := (Nat.pow_le_pow_left (hkn.le.trans hL) l).trans
        (Nat.pow_le_pow_right (by positivity) hlL)
      _ = _ := by rw [← pow_mul, sq]
  have hdiv {d : ℕ} (hd1 : d ∣ k) (hd2 : d ∣ n) : d ∣ h := by
    rw [show h = l*k-t*n by omega]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)
  refine ⟨ht,htl,hlL,?_,?_,h,hmax,h1,h2⟩
  · have hw : oddPart k ∣ k := Nat.ordCompl_dvd k 2
    have hcop : (oddPart k).Coprime 2 := (Nat.coprime_ordCompl Nat.prime_two hk.ne').symm
    have hdn : oddPart k ∣ n := by
      have hh' := pow_dvd_pow_of_dvd hw l
      rw [h2] at hh'
      have hdn' := ((hcop.pow_left l).pow_right h).dvd_of_dvd_mul_left hh'
      exact (Nat.pow_dvd_pow_iff hl.ne').mp (hdn'.trans (Nat.pow_dvd_pow n htl.le))
    exact (Nat.le_of_dvd hh (hdiv hw hdn)).trans hmax
  · have hi := (related_data hr hq hq2 hd hL hL2 hbig).2.1
    have hx : 2^n.factorization 2 ≤ L^2 := by
      have hm := hdiv
        ((Nat.pow_dvd_pow 2 (min_le_left (k.factorization 2) (n.factorization 2))).trans
          (Nat.ordProj_dvd k 2))
        ((Nat.pow_dvd_pow 2 (min_le_right _ _)).trans (Nat.ordProj_dvd n 2))
      have hb := (Nat.le_of_dvd hh hm).trans hmax
      rcases le_total (k.factorization 2) (n.factorization 2) with hle|hle
      · rw [min_eq_left hle] at hb; exact (hi.not_ge hb).elim
      · rwa [min_eq_right hle] at hb
    by_contra! hsmall
    apply hbig.not_ge
    calc
      n = 2^n.factorization 2 * oddPart n := (Nat.ordProj_mul_ordCompl_eq_self n 2).symm
      _ ≤ L^2*L^3 := Nat.mul_le_mul hx hsmall
      _ = _ := by ring

end PrimeCollision
