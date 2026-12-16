import PQFourth
open Finset OMA.S_oeis_a268298
namespace A268298

lemma pq_even_algebra {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h18 : 18 ≤ q) (hqp : q<p)
    (h8 : q^2 < 8*p) (h : 3*p<q^2)
    (h2 : (q:ℤ)^2 ∣ (↑p+1)*(4*↑q-↑p*(↑p-4))) : False := by
  have hh := Nat.prime_iff_prime_int.mp hq
  have hn : ¬(q:ℤ) ∣ (p:ℤ) := by
    exact_mod_cast (mt (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp.ne)
  have hq4 : (q:ℤ) ∣ 4*↑q := dvd_mul_left _ _
  have hd : (q:ℤ) ∣ (p:ℤ)-4 := by
    by_contra h'
    have hu : ¬(q:ℤ) ∣ 4*↑q-↑p*(↑p-4) := by
      rw [dvd_sub_right hq4,hh.dvd_mul]
      simp [hn,h']
    have hv := hh.pow_dvd_of_dvd_mul_right 2 hu h2
    have hw : q^2 ∣ p+1 := by exact_mod_cast hv
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hw
  have he : ¬(q:ℤ) ∣ (p:ℤ)+1 := by
    intro he'
    have h5 : (q:ℤ) ∣ 5 := by convert! dvd_sub he' hd using 1;ring
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0<5) (by omega : 5<q) (by exact_mod_cast h5)
  have hy := hh.pow_dvd_of_dvd_mul_left 2 he h2
  have hz : (q:ℤ)^2 ∣ 4*((p:ℤ)-4-q) := by
    convert! dvd_neg.mpr (dvd_add hy (pow_dvd_pow_of_dvd hd 2)) using 1
    ring
  have hu : ¬(q:ℤ) ∣ 4 := by exact_mod_cast Nat.not_dvd_of_pos_of_lt (by decide : 0<4) (by omega : 4<q)
  have hw := hh.pow_dvd_of_dvd_mul_left 2 hu hz
  have hl : q+4<p := by nlinarith
  have hv : q^2 ∣ p-4-q := by
    rw [← Nat.cast_ofNat (R:=ℤ) (n:=4),← Nat.cast_sub (by omega : 4≤p),
      ← Nat.cast_sub (by omega : q≤p-4)] at hw
    exact_mod_cast hw
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hv
