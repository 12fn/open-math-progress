import RelTable
open Finset OMA.S_oeis_a268298
namespace A268298


lemma rel_middle_row {p q J : ℕ} (hp : p ≡ 2 [MOD 3]) (hq : q%9=4 ∨ q%9=7)
    (h : middleTest p q J) : J%9=relRow p q := by
  let i : Fin 27 := ⟨p%27,by omega⟩
  let j : Fin 27 := ⟨q%27,by omega⟩
  let u : Fin 27 := ⟨J%27,by omega⟩
  change p%3=2 at hp
  by_contra hn
  obtain ⟨m,hx,hy,hz,hf⟩ := rel_table i (by dsimp [i];omega) j (by dsimp [j];omega)
    u (by dsimp [i,j,u,relRow];rw [Nat.mod_mod_of_dvd J (by decide : 9∣27),
      Nat.mod_mod_of_dvd p (by decide : 9∣27),Nat.mod_mod_of_dvd q (by decide : 9∣27)];exact hn)
  have hp0 : p ≡ i.val [MOD 27] := by simp [i,Nat.ModEq]
  have hq0 : q ≡ j.val [MOD 27] := by simp [j,Nat.ModEq]
  have hu : J ≡ u.val [MOD 27] := by simp [u,Nat.ModEq]
  have hp1 : p-1 ≡ i.val-1 [MOD 27] := by dsimp [i,Nat.ModEq];omega
  have hp2 : p-2 ≡ i.val-2 [MOD 27] := by dsimp [i,Nat.ModEq];omega
  have hq1 : q-1 ≡ j.val-1 [MOD 27] := by dsimp [j,Nat.ModEq];omega
  have hv := (hp0.mul hq0).add_right 1
  have x := ((hq0.mul_left 2).mul hq1).mul hv
  have y := ((hp0.mul (hp1.pow 2)).mul hp2).mul hv
  have z := ((hp1.mul_left 2).mul hq1).mul hu
  have hd : 3^m.val ∣ 27 := pow_dvd_pow 3 (by omega : m.val≤3)
  have hd' : 3^(m.val+1) ∣ 27 := pow_dvd_pow 3 (by omega : m.val+1≤3)
  exact hf ((((x.add y).add z).dvd_iff hd').mp
    (h _ ((x.dvd_iff hd).mpr hx) ((y.dvd_iff hd).mpr hy) ((z.dvd_iff hd).mpr hz)))

theorem rel_middle_rows {p q J : ℕ} (hp5 : 5 ≤ p) (hp : ¬3 ∣ p) (hq : q%9=4 ∨ q%9=7)
    (h : middleTest p q J) : p ≡ 2 [MOD 3] ∧ J%9=relRow p q := by
  have hp2 : p ≡ 2 [MOD 3] := by
    by_contra hn
    have hp1 : p ≡ 1 [MOD 3] := by rw [Nat.ModEq] at hn ⊢;omega
    have hq1 : q ≡ 1 [MOD 3] := by rw [Nat.ModEq];omega
    have hd : 3 ∣ p-1 := by rw [Nat.ModEq] at hp1;omega
    have hd' : 9 ∣ (p-1)^2 := pow_dvd_pow_of_dvd hd 2
    have hh : 9 ∣ q-1 := (Nat.dvd_add_left hd').mp
      (rel_middle_one hp5 hp1 hq1 h 0 (.inl (by rw [pow_one];omega)))
    omega
  exact ⟨hp2,rel_middle_row hp2 hq h⟩

