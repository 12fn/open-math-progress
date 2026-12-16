import FiveFinish
open Finset OMA.S_oeis_a268298
namespace A268298

lemma eleven_test : ∀ i : Fin 81, ¬3 ∣ i.val → ∃ j : Fin 4,
    let q := i.val
    let X := 2*q*(q-1)*(11*q+1)
    let Y := 11*10^2*9*(11*q+1)
    let Z := 2*10*(q-1)*96
    3^j.val ∣ X ∧ 3^j.val ∣ Y ∧ 3^j.val ∣ Z ∧ ¬3^(j.val+1) ∣ X+Y+Z := by
  decide +kernel

lemma eleven_fail {q : ℕ} (h3 : ¬3 ∣ q) : ¬middleTest 11 q 96 := by
  let i : Fin 81 := ⟨q%81,by omega⟩
  obtain ⟨j,hx,hy,hz,hn⟩ := eleven_test i (by dsimp [i];omega)
  have hq : q ≡ i.val [MOD 81] := by simp [i,Nat.ModEq]
  have hq1 : q-1 ≡ i.val-1 [MOD 81] := by dsimp [i,Nat.ModEq];omega
  have h := (hq.mul_left 11).add_right 1
  have x := ((hq.mul_left 2).mul hq1).mul h
  have y := h.mul_left (11*10^2*9)
  have z := ((hq1.mul_left (2*10)).mul_right 96)
  have hd : 3^j.val ∣ 81 := pow_dvd_pow 3 (by omega : j.val≤4)
  have hd' : 3^(j.val+1) ∣ 81 := pow_dvd_pow 3 (by omega : j.val+1≤4)
  intro hh
  exact hn ((((x.add y).add z).dvd_iff hd').mp
    (hh _ ((x.dvd_iff hd).mpr hx) ((y.dvd_iff hd).mpr hy) ((z.dvd_iff hd).mpr hz)))
