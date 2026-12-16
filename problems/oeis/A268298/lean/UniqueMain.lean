import UniqueFlip
open Finset OMA.S_oeis_a268298
namespace A268298


theorem sign_large_prime {p r k L u v : ℕ} (hp : p.Prime) (ho : Odd p)
    (hc : L.Coprime p) (hr : 0 < r) (h3 : ¬3 ∣ L*p^r)
    (he : a (3^k*(L*p^r))=1) (hu : 0 < u) (hv : 1 < v)
    (h : u*v=3^(k+1)*L) (hb : 2*(u*v)<p^r*(p^r-1))
    (hs : p^r ∣ v-1 ∨ p^r ∣ v+1) (hd : v ∣ L ∨ 3^(k+1) ∣ v) :
    (p:ℤ) ∣ reducedG (p^r) u v := by
  have hp2 := hp.two_le
  have hodd := Nat.odd_iff.mp ho
  have hq : 2<p^r := lt_of_lt_of_le (by omega : 2<p) (Nat.le_self_pow hr.ne' p)
  have ht3 := dvd_pow_self 3 (by omega : k+1≠0)
  have ht : 0 < 3^(k+1) := by positivity
  have hL : 0 < L := Nat.pos_of_ne_zero (fun hz => h3 (by rw [hz,zero_mul];simp))
  have h3' : ¬3 ∣ L := fun h => h3 (dvd_mul_of_dvd_left h _)
  have hh := lucas_obstruction hp ho hc hL h3 hr he
  rw [h] at hb
  rcases hd with ⟨y,rfl⟩|⟨x,rfl⟩
  · have hy : 0 < y := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hL;omega)
    have h3v : ¬3 ∣ v := fun h => h3' (dvd_mul_of_dvd_left h _)
    rw [sign_test hq ht hv hy h3v ht3 hb hs] at hh
    rw [Nat.eq_of_mul_eq_mul_right (by omega : 0<v) (show u*v=3^(k+1)*y*v by rw [h];ring)]
    exact hh
  · have hx : 0 < x := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hv;omega)
    rw [mul_left_comm] at h
    have hLx := Nat.eq_of_mul_eq_mul_left ht h
    rw [← hLx] at hb hh h3'
    rw [sign_flip hq ht hv hu h3' ht3 hb hs,dvd_neg] at hh
    exact hh

