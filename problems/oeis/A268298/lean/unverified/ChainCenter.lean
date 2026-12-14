import ChainCount
open Finset OMA.S_oeis_a268298
namespace A268298

lemma chain_bounds {L q r u v c d : ℕ} (hq : q.Prime) (hL : 0<L)
    (hm : u*v=L*q^r) (huv : u<v) (hv : v<c*u)
    (hx : ∃ x : ℕ, x ∣ u*v ∧ x<u ∧ u<d*x) :
    (c*d ≤ q → 3 ≤ L.divisors.card) ∧ (c*d^2 ≤ q → 4 ≤ L.divisors.card) := by
  obtain ⟨x,hx,hxu,hux⟩ := hx
  have hvx : v<c*d*x := hv.trans_le (by rw [mul_assoc];exact Nat.mul_le_mul_left _ hux.le)
  constructor
  · exact fun h => chain_triple hq hL hm hx hxu huv (hvx.trans_le (Nat.mul_le_mul_right x h))
  intro h
  obtain ⟨y,hy⟩ := hx
  have hxy : x*y<x*(q*x) := calc
    x*y = u*v := hy.symm
    _ < d*x*(c*d*x) := Nat.mul_lt_mul_of_lt_of_le hux hvx.le (by omega)
    _ = x*(c*d^2*x) := by ring
    _ ≤ x*(q*x) := by gcongr
  exact chain_four hq hL hm hy.symm hxu huv (lt_of_mul_lt_mul_left hxy (by omega))

theorem chain_center {L q r : ℕ} (hq : q.Prime) (hL : 0<L)
    (ho : Odd (L*q^r)) (h3 : ¬3 ∣ L*q^r) (hl : 10616832 ≤ L*q^r)
    (hn : ∀ z : ℕ, z^2 ≠ L*q^r) (he : a (L*q^r)=1) :
    (6912 ≤ q → 3 ≤ L.divisors.card) ∧ (7962624 ≤ q → 4 ≤ L.divisors.card) ∧
      (108 ≤ q → L.divisors.card ≤ 3 → ∃ u v : ℕ, u*v=L*q^r ∧ 3*u<v ∧ v<6*u) := by
  have hnp : ¬(L*q^r).Prime := fun h => prime_cofactor h
    (by intro h';exact h3 (h' ▸ dvd_refl _)) 0 (by simpa using he)
  obtain ⟨u,v,hm,hu,huv,ha⟩ := central_factors (by omega) hnp
  have hu' : u<v := huv.lt_of_ne (by rintro rfl;exact hn u (by rwa [sq]))
  rw [← hm] at ho h3 hl he ha
  have h8 := (central_wide (k:=0) ho h3 hu ha (by simpa using he)).resolve_right (by omega)
  have h1152 : 1152 ≤ u := by
    by_contra! h
    have : v<9216 := by omega
    nlinarith [Nat.mul_le_mul h this.le]
  obtain ⟨h6,hx⟩ := middle_force ho h3 h1152 huv ha he
  obtain ⟨h1,h2⟩ := chain_bounds hq hL hm hu' h6 hx
  refine ⟨h1,h2,?_⟩
  intro hq' hcard
  refine ⟨u,v,hm,?_,h6⟩
  by_contra! h
  have hv : v<3*u := h.lt_of_ne (by
    intro h'; exact h3 (dvd_mul_of_dvd_right (show 3 ∣ v by rw [h'];exact dvd_mul_right _ _) _))
  have hx6 : ∃ x : ℕ, x ∣ u*v ∧ x<u ∧ u<6*x := by
    by_contra! hh
    exact odd_divisor_gap ho h3 rfl (by omega) huv hv (.inl hh) he
  have := (chain_bounds hq hL hm hu' hv hx6).2 hq'
  omega
