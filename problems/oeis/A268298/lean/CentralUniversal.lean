import EvenAdj
open Finset OMA.S_oeis_a268298
namespace A268298

theorem central_ratio {p q k : ℕ} (h3 : ¬3 ∣ p*q) (hp : 0 < p)
    (hadj : ∀ x : ℕ, x ∣ p*q → x < q → x ≤ p)
    (he : a (3^k*(p*q))=1) : 2*q < 5*(3^(k+1)*p) := by
  by_contra! hq
  have ht : 3 ≤ 3^(k+1) := by rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have hh := Nat.mul_le_mul_right p ht
  have ho := central_odd_right hp (by omega) hadj
  obtain ⟨y,hy,hyp,hpy,hpar⟩ := central_upper h3 hp hadj hq he
  rcases Nat.even_or_odd p with h|h
  · have hyo : Odd y := Nat.not_even_iff_odd.mp (fun h' => hpar (iff_of_true h' h))
    have hd : 2*y ∣ p*q := (Nat.coprime_two_left.mpr hyo).mul_dvd_of_dvd_of_dvd
      (dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _) hy
    exact hpy.not_ge (hadj _ hd (by omega))
  have hyo : Odd y := by
    obtain ⟨v,hv⟩ := hy
    exact (Nat.odd_mul.mp (hv ▸ h.mul ho : Odd (y*v))).1
  exact hpar (iff_of_false (Nat.not_even_iff_odd.mpr hyo) (Nat.not_even_iff_odd.mpr h))
#print axioms central_ratio

theorem central_four {p q k : ℕ} (h3 : ¬3 ∣ p*q) (hp : 0 < p)
    (hadj : ∀ x : ℕ, x ∣ p*q → x < q → x ≤ p)
    (h4 : 4 ∣ p*q) (he : a (3^k*(p*q))=1) : q < 3^(k+1)*p := by
  rcases lt_trichotomy q (3^(k+1)*p) with h|h|h
  · exact h
  · have hq3 : 3 ∣ q := by rw [h];exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : k+1 ≠ 0)) _
    exact (h3 (dvd_mul_of_dvd_right hq3 _)).elim
  have ht : 3 ≤ 3^(k+1) := by rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have hh := Nat.mul_le_mul_right p ht
  have ho := central_odd_right hp (by omega) hadj
  have hc : Nat.Coprime 4 q := (Nat.coprime_two_left.mpr ho).pow_left 2
  obtain ⟨d,rfl⟩ := hc.dvd_of_dvd_mul_right h4
  obtain ⟨y,hy,hyo,hy',hy''⟩ := central_even_four h3 (by omega) h hadj he
  have hc' : Nat.Coprime 4 y := (Nat.coprime_two_left.mpr hyo).pow_left 2
  have hd : 4*y ∣ 4*d*q := hc'.mul_dvd_of_dvd_of_dvd h4 hy
  have hx := hadj (2*y) (dvd_trans (by exact ⟨2,by ring⟩ : 2*y ∣ 4*y) hd) (by omega)
  have hx' := hadj (4*y) hd (by omega)
  omega
#print axioms central_four
