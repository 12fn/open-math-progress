import FiveResidues
open Finset OMA.S_oeis_a268298
namespace A268298

lemma five_mod_end {q t k : ℕ} (h5 : 5<q) (h3 : ¬3 ∣ q) (ht : t=3^(k+1))
    (hbig : 2000 ≤ min q t)
    (hl : 12*min q t<5*max q t) (hu : 2*max q t<5*min q t)
    (he : F (t*q) 5+F (t*5) q-F (5*q) t=0) : False := by
  obtain ⟨h0,h1,h2⟩ := fiveR_test ⟨q%81,by omega⟩ (by dsimp;omega)
  have hk : 3<3^k := by rw [pow_succ] at ht;omega
  by_cases h : q<t
  · have hy : (q-2)/3^(k+1)=0 := Nat.div_eq_of_lt (by omega)
    have hz : (5*q+1)/3^(k+1)=2 := Nat.div_eq_of_lt_le (by omega) (by omega)
    apply h0
    apply fiveR_reduce (by decide)
    intro m hx hy' hz'
    exact five_residue (b:=k+1) (j:=0) h5 ht (by omega)
      (by rw [hy];decide +kernel) (by rw [hz];decide +kernel) he hx hy' hz'
  rw [pow_succ] at ht
  have hy : (q-2)/3^k=7 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have hz : (5*q+1)/3^k=36 ∨ (5*q+1)/3^k=37 := by
    have h36 := (Nat.le_div_iff_mul_le (by omega : 0<3^k)).mpr (by omega : 36*3^k ≤ 5*q+1)
    have h38 := (Nat.div_lt_iff_lt_mul (by omega : 0<3^k)).mpr (by omega : 5*q+1 < 38*3^k)
    omega
  rw [← pow_succ] at ht
  rcases hz with hz|hz
  · apply h1
    apply fiveR_reduce (by decide)
    intro m hx hy' hz'
    exact five_residue (b:=k) (j:=1) h5 ht hk
      (by rw [hy];decide +kernel) (by rw [hz];decide +kernel) he hx hy' hz'
  apply h2
  apply fiveR_reduce (by decide)
  intro m hx hy' hz'
  exact five_residue (b:=k) (j:=1) h5 ht hk
    (by rw [hy];decide +kernel) (by rw [hz];decide +kernel) he hx hy' hz'
