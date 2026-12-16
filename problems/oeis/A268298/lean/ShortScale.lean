import TableDensity
open Finset OMA.S_oeis_a268298
namespace A268298

lemma short_good {t g y n c : ℕ} (hc1 : c ∣ 81) (hc2 : c ∣ 9*n) (hy : 1 < y) (hu : y+1 < t*g)
    (hz : F (t*g-1) (y-1) ≡ 1 [ZMOD 9])
    (hgeom : (∑ i ∈ range n, (y:ℤ)^i) ≡ n*y [ZMOD 81]) :
    ((y:ℤ)^n-1)*G (t*g) y ≡ -(t:ℤ)*g*y*n [ZMOD (c:ℤ)*t] := by
  have hh : G (t*g) y*((y:ℤ)-1) = -((t:ℤ)*g*F (t*g-1) (y-1)) := by
    simpa only [F,show y-1-1=y-2 by omega,Nat.cast_mul] using (front_shift hy hu)
  rw [← geom_sum_mul,mul_assoc,mul_comm _ (G _ _),hh]
  have he0 : (n:ℤ)*F (t*g-1) (y-1) ≡ n [ZMOD (c:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    rw [show (n:ℤ)-n*F (t*g-1) (y-1)= (1-F (t*g-1) (y-1))*n by ring]
    exact dvd_trans (by exact_mod_cast hc2 : (c:ℤ) ∣ 9*n) (mul_dvd_mul_right hz.dvd _)
  have he := (((hgeom.of_dvd (by exact_mod_cast hc1 : (c:ℤ) ∣ 81)).mul_right
    (F (t*g-1) (y-1))).trans (by simpa only [mul_right_comm _ (y:ℤ)] using he0.mul_right (y:ℤ) :
    (n:ℤ)*y*F (t*g-1) (y-1) ≡ n*y [ZMOD (c:ℤ)])).mul_left (-(g:ℤ))
  obtain ⟨z,hz'⟩ := he.dvd
  rw [Int.modEq_iff_dvd]
  refine ⟨z,?_⟩
  linear_combination (t:ℤ)*hz'

lemma short_weight {p k u l r n c : ℕ} (hc1 : c ∣ 81) (hc2 : c ∣ 9*n) (hp : 1 < p) (ho : Odd p) (hu : 0 < u)
    (hd : 3 ∣ p^u-1) (hl : 0 < l) (hr : u*l ≤ r) (hn : l*n=harmonicBase)
    (ht : 3*p^(u*l) ≤ 3^(k+1)) :
    ((p:ℤ)^(u*harmonicBase)-1)*G (3^(k+1)*p^(r-u*l)) (p^(u*l)) ≡
      -(↑(3^(k+1) : ℕ):ℤ)*p^r*n [ZMOD (c:ℤ)*↑(3^(k+1):ℕ)] := by
  have hp0 : 0 < p := by omega
  have hx := one_lt_pow₀ hp (show u*l ≠ 0 by positivity)
  have hh : p^(u*l)+1<3^(k+1)*p^(r-u*l) :=
    (odd_step ho.pow ((by decide : Odd 3).pow) (by omega)).trans_le (Nat.le_mul_of_pos_right _ (by positivity))
  have hc : (3:ℤ) ∣ (p:ℤ)^u-1 := by
    rw [← Nat.cast_pow,← Nat.cast_one (R:=ℤ),← Nat.cast_sub (Nat.one_le_pow _ p hp0)]
    exact_mod_cast hd
  have hgeom := geom_harmonic hc hn
  rw [← pow_mul] at hgeom
  have hz : F (3^(k+1)*p^(r-u*l)-1) (p^(u*l)-1) ≡ 1 [ZMOD 9] := by
    have hk : 1 ≤ k+1 := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : k+1 ≤ 0)
      omega
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hk
    have hh' : 3^(k+1)=3*3^m := by rw [hm,pow_add];rfl
    rw [hh'] at ht
    have hl' := (Nat.mul_le_mul_left_iff (by decide : 0 < 3)).mp ht
    rw [F]
    exact alt_many (b:=m) (m:=1) Nat.prime_three
      (by rw [Nat.sub_add_cancel (by positivity : 0 < 3^(k+1)*p^(r-u*l)),add_comm m,← hm]
          exact dvd_mul_right _ _) (by omega)
  have hs := short_good hc1 hc2 hx hh hz (n:=n) (by simpa only [Nat.cast_pow] using hgeom)
  rw [Nat.cast_pow p (u*l),← pow_mul,mul_assoc u,hn,Nat.cast_pow p,
    mul_assoc _ ((p:ℤ)^(r-u*l)),← pow_add,Nat.sub_add_cancel hr] at hs
  exact hs
