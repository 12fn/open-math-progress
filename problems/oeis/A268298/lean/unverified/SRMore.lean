import SixRows
open Finset OMA.S_oeis_a268298
namespace A268298

set_option maxHeartbeats 20000000 in
lemma sr_more_table : ∀ i : Fin 81, i.val%9=5 → ∀ j : Fin 81, j.val%3≠0 →
    ∀ u : Fin 81, (u.val%27=9 ∨ u.val%27=18) → ∃ m : Fin 4,
    let p := i.val
    let q := j.val
    let X := 2*q*(q-1)*(p*q+1)
    let Y := p*(p-1)^2*(p-2)*(p*q+1)
    let Z := 2*(p-1)*(q-1)*u.val
    3^m.val ∣ X ∧ 3^m.val ∣ Y ∧ 3^m.val ∣ Z ∧ ¬3^(m.val+1) ∣ X+Y+Z := by
  decide +kernel


lemma middle_no_nine {p q J : ℕ} (hp : p%9=5) (hq : ¬3 ∣ q)
    (h : middleTest p q J) : ¬(J%27=9 ∨ J%27=18) := by
  let i : Fin 81 := ⟨p%81,by omega⟩
  let j : Fin 81 := ⟨q%81,by omega⟩
  let u : Fin 81 := ⟨J%81,by omega⟩
  intro hn
  obtain ⟨m,hx,hy,hz,hf⟩ := sr_more_table i (by dsimp [i];omega) j (by dsimp [j];omega)
    u (by dsimp [u];omega)
  have hp0 : p ≡ i.val [MOD 81] := by simp [i,Nat.ModEq]
  have hq0 : q ≡ j.val [MOD 81] := by simp [j,Nat.ModEq]
  have hu : J ≡ u.val [MOD 81] := by simp [u,Nat.ModEq]
  have hp1 : p-1 ≡ i.val-1 [MOD 81] := by dsimp [i,Nat.ModEq];omega
  have hp2 : p-2 ≡ i.val-2 [MOD 81] := by dsimp [i,Nat.ModEq];omega
  have hq1 : q-1 ≡ j.val-1 [MOD 81] := by dsimp [j,Nat.ModEq];omega
  have hv := (hp0.mul hq0).add_right 1
  have x := ((hq0.mul_left 2).mul hq1).mul hv
  have y := ((hp0.mul (hp1.pow 2)).mul hp2).mul hv
  have z := ((hp1.mul_left 2).mul hq1).mul hu
  have hd : 3^m.val ∣ 81 := pow_dvd_pow 3 (by omega : m.val≤4)
  have hd' : 3^(m.val+1) ∣ 81 := pow_dvd_pow 3 (by omega : m.val+1≤4)
  exact hf ((((x.add y).add z).dvd_iff hd').mp
    (h _ ((x.dvd_iff hd).mpr hx) ((y.dvd_iff hd).mpr hy) ((z.dvd_iff hd).mpr hz)))

