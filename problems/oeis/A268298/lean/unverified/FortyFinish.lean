import FortyWindow
open Finset OMA.S_oeis_a268298
namespace A268298

theorem forty_main {p k r : ℕ} (hp : p.Prime) (hp' : 41 ≤ p) (hr : 7 ≤ r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    6561 ≤ p ∧ ((r=16 ∧ (p%19683=275 ∨ p%19683=13826)) ∨
      (r=423 ∧ (p%729=155 ∨ p%729=359))) := by
  by_cases hbig : 256 ≤ p
  · exact upper_residues hp hbig hr hl he
  obtain ⟨hc,h⟩ := forty_seven hp hp' hr hl he
  exfalso
  have h2 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h3 : p%3=2 := hc
  have hi : 6*(p/6)+5=p := by omega
  let i : Fin 43 := ⟨p/6,by omega⟩
  have hh := check_forty_windows i (by dsimp [i];omega)
  dsimp only [i] at hh
  rw [hi] at hh
  rcases h with rfl|h
  · have hh := (even_restriction (s:=8) hp (by omega) (by decide) he).2.1
    omega
  apply forty_window_fail hp (by omega) hr _ hl he
  · obtain ⟨ha,hb,hc,hd,hf,hh'⟩ := hh
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact hf
    exact hh'
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
#print axioms forty_main
