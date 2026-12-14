import Kronecker
import Checked1800

namespace PiPrefix
open Polynomial OMA.S_oeis_a175799

namespace Coeffs

noncomputable def asPoly : List ℤ → ℤ[X]
  | [] => 0
  | a :: xs => C a + X*asPoly xs

theorem asPoly_value (l : List ℤ) (z : ℂ) :
    ((asPoly l).map (Int.castRingHom ℂ)).eval z = value z l := by
  induction l with
  | nil => simp [asPoly, value]
  | cons x xs ih => simp [asPoly, value, ih]

theorem asPoly_coeff (l : List ℤ) (k : ℕ) : (asPoly l).coeff k = l[k]?.getD 0 := by
  induction l generalizing k with
  | nil => simp [asPoly]
  | cons x xs ih =>
    cases k with
    | zero => simp [asPoly]
    | succ k => simp only [asPoly, coeff_add, coeff_C, Nat.succ_ne_zero, if_false, coeff_X_mul, ih,
        zero_add, List.getElem?_cons_succ]

theorem packed_mul_eq {b : ℕ} (A U C : List ℤ)
    (hb : mass A * mass U + mass C < b)
    (hc : atInt b A * atInt b U = atInt b C) : asPoly A * asPoly U = asPoly C := by
  apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  apply Polynomial.funext
  intro z
  simp only [Polynomial.map_mul, eval_mul, asPoly_value]
  have h := packed_identity (b := b) A [] U [] C (by simpa [mass] using hb)
    (by simpa [atInt] using hc) z
  simpa only [value, zero_mul, add_zero] using h

def spread : List ℤ → List ℤ
  | [] => []
  | x::xs => x::0::spread xs

theorem asPoly_spread (l : List ℤ) :
    asPoly (spread l) = Polynomial.expand ℤ 2 (asPoly l) := by
  induction l with
  | nil => simp [asPoly, spread]
  | cons x xs ih => simp [asPoly, spread, ih, pow_two, mul_assoc]
end Coeffs

theorem mul_coeff_congr_below {F G : ℤ[X]} (L : ℤ[X]) {t : ℕ}
    (hf : ∀ i ≤ t, F.coeff i = G.coeff i) :
    ∀ k ≤ t, (L*F).coeff k = (L*G).coeff k := by
  intro k hk
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have e : p.1 + p.2 = k := by simpa using hp
  rw [hf _ (by omega : p.2 ≤ t)]

theorem odd_coeff_square (p : (ZMod 2)[X]) (t : ℕ) :
    (p^2).coeff (2*t+1) = 0 := by
  rw [← ZMod.expand_card, coeff_expand (by decide : 0 < 2), if_neg (by omega)]

theorem binary_cofactor_gap {F H J L : ℤ[X]} (hF : F=H*H*J)
    (hJ : ((J.coeff 0 : ℤ) : ZMod 2) = 1) (t D : ℕ)
    (hgap : ∀ i ≤ 2*t+1, 2*t+1-D ≤ i →
      ((((Polynomial.expand ℤ 2 L)*F).coeff i : ℤ) : ZMod 2) = if i=2*t+1 then 1 else 0) :
    D < J.natDegree := by
  let ι := Int.castRingHom (ZMod 2)
  let T := ((Polynomial.expand ℤ 2 L)*F).map ι
  let J' := J.map ι
  have he : T*J' = ((L.map ι) * (H.map ι) * J')^2 := by
    dsimp [T,J']
    rw [hF]
    simp only [Polynomial.map_mul, Polynomial.map_expand, ZMod.expand_card]
    ring
  have hzero : (T*J').coeff (2*t+1) = 0 := by rw [he, odd_coeff_square]
  by_contra! hsmall
  rw [coeff_mul] at hzero
  rw [Finset.sum_eq_single (2*t+1,0)] at hzero
  · have ht : T.coeff (2*t+1) = 1 := by simpa only [T, ι, coeff_map, Int.coe_castRingHom, if_pos rfl, if_true] using hgap (2*t+1) le_rfl (by omega)
    have hJ' : J'.coeff 0 = 1 := by simpa only [J', coeff_map, Int.coe_castRingHom, ι] using hJ
    simp [ht,hJ'] at hzero
  · intro p hp hpne
    have e : p.1 + p.2 = 2*t+1 := by simpa using hp
    by_cases hx : p.2 ≤ D
    · have hlt : p.1 ≠ 2*t+1 := by
        intro ee; apply hpne; apply Prod.ext ee; omega
      have ht : T.coeff p.1 = 0 := by
        simpa only [T, coeff_map, ι, Int.coe_castRingHom, if_neg hlt] using
          hgap p.1 (by omega) (by omega)
      simp [ht]
    · have hzero' := coeff_eq_zero_of_natDegree_lt (p := J) (by omega : J.natDegree < p.2)
      simp [J', coeff_map, hzero']
  · simp

end PiPrefix
