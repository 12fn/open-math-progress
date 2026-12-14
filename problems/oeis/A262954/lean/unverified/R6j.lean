import R6i
open OMA.S_oeis_a262954
namespace A262954
namespace SquareSlice
open Finset DivSum
open scoped Classical
noncomputable section
variable {n H i j p q k m r a b x y z u v d w s t : ℕ}

def sevens (u : ℕ) := ∀ p : ℕ, p.Prime → p ∣ u → p%8=7
def thin (u : ℕ) := ∃ d v : ℕ, u=d*v ∧ (d=1 ∨ d.Prime ∧ d%8=5) ∧ sevens v

theorem necessary (hu : 3 < u) (he : 8*n+1=u^2) (hf : ¬extra n) : thin u := by
  have pp (p : ℕ) (hp : p.Prime) (hd : p ∣ u) : p%8=5 ∨ p%8=7 := by
    have ht := Nat.odd_iff.mp (Odd.of_dvd_nat (Nat.odd_iff.mpr (parity he)) hd)
    have hh : p%8 ≠ 1 := fun h => hf (one he hp hd h)
    have hl : p%8 ≠ 3 := fun h => hf (three hu he hp hd h)
    omega
  by_cases hs : sevens u
  · exact ⟨1,u,by simp,.inl rfl,hs⟩
  unfold sevens at hs
  push Not at hs
  obtain ⟨p,hp,hd,hm⟩ := hs
  have ht := (pp p hp hd).resolve_right hm
  obtain ⟨v,hv⟩ := hd
  refine ⟨p,v,hv,.inr ⟨hp,ht⟩,fun q hq hd => ?_⟩
  have hh : p*q ∣ u := hv ▸ Nat.mul_dvd_mul_left p hd
  exact (pp q hq ((dvd_mul_left q p).trans hh)).resolve_left fun h =>
    hf (fives he hp hq hh ht h)

theorem bad2 (hp : p.Prime) (hm : p%8=5 ∨ p%8=7) : ¬IsSquare (-(↑(2:ℕ) : ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  push_cast
  rw [ZMod.exists_sq_eq_neg_two_iff (by omega)]
  omega

theorem bad1 (hp : p.Prime) (hm : p%8=7) : ¬IsSquare (-(↑(1:ℕ) : ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  push_cast
  rw [ZMod.exists_sq_eq_neg_one_iff]
  omega

theorem cancel (hp : p.Prime) (hm : p%8=7) (ht : t=8 ∨ t=64)
    (he : (p*u)^2=a^2+t*b^2) : p ∣ a ∧ p ∣ b := by
  have hd : p ∣ a^2+t*b^2 := by rw [← he];exact dvd_pow (dvd_mul_right ..) (by decide)
  rcases ht with rfl|rfl
  · rw [show a^2+8*b^2=a^2+2*(2*b)^2 by ring] at hd
    obtain ⟨hh,h⟩ := inert_dvd hp (bad2 hp (.inr hm)) hd
    exact ⟨hh,(hp.dvd_mul.mp h).resolve_left (fun ha => by
      have := Nat.le_of_dvd (by decide : 0 < 2) ha;omega)⟩
  rw [show a^2+64*b^2=a^2+1*(8*b)^2 by ring] at hd
  obtain ⟨hh,h⟩ := inert_dvd hp (bad1 hp hm) hd
  exact ⟨hh,(hp.dvd_mul.mp h).resolve_left (fun ha => by
    have := hp.dvd_of_dvd_pow (by norm_num;exact ha : p ∣ 2^3)
    have := Nat.le_of_dvd (by decide : 0 < 2) this;omega)⟩


theorem terminal (hd : d=1 ∨ d.Prime ∧ d%8=5) (ht : t=8 ∨ t=64)
    (he : d^2=a^2+t*b^2) : b=0 := by
  rcases hd with rfl|⟨hp,hm⟩
  · rcases ht with rfl|rfl <;> nlinarith
  rcases ht with rfl|rfl
  · have hh : d ∣ a^2+2*(2*b)^2 := by
      rw [show a^2+2*(2*b)^2=d^2 by nlinarith]
      exact dvd_pow_self d (by decide)
    have hv := (inert_dvd hp (bad2 hp (.inl hm)) hh).2
    by_contra! hl
    have hle := Nat.le_of_dvd (by omega : 0 < 2*b) hv
    nlinarith [Nat.pow_le_pow_left hle 2, hp.pos]
  exact no_leg hp hm he

theorem strip (hd : d=1 ∨ d.Prime ∧ d%8=5) (hs : sevens v) (ht : t=8 ∨ t=64)
    (he : (d*v)^2=a^2+t*b^2) : b=0 := by
  induction v using Nat.strong_induction_on generalizing a b with
  | h v ih =>
    by_cases hv : v=0
    · subst v;rcases ht with rfl|rfl <;> simp at he <;> nlinarith
    by_cases ho : v=1
    · rw [ho,mul_one] at he;exact terminal hd ht he
    obtain ⟨p,hp,hv'⟩ := Nat.exists_prime_and_dvd ho
    have hm := hs p hp hv'
    obtain ⟨q,rfl⟩ := hv'
    rw [mul_left_comm] at he
    obtain ⟨⟨A,rfl⟩,⟨B,rfl⟩⟩ := cancel hp hm ht he
    have hh : (d*q)^2=A^2+t*B^2 := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
      linear_combination he
    have hq : 0 < q := Nat.pos_of_mul_pos_left (Nat.pos_of_ne_zero hv)
    have hu : q < p*q := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hq
    rw [ih q hu (fun r hr hh => hs _ hr (dvd_mul_of_dvd_right hh p)) hh,mul_zero]

theorem zero_z (hs : thin u) (ht : t=8 ∨ t=64) (he : u^2=a^2+t*b^2) : b=0 := by
  obtain ⟨d,v,rfl,hd,hv⟩ := hs
  exact strip hd hv ht he

theorem same (he : 8*n+1=u^2) (hs : thin u) (hp : P n 0 y) : y=u/2 := by
  obtain ⟨_,z,hz⟩ := hp
  have hh := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self y)
  have ht : u^2=(2*y+1)^2+8*z^2 ∨ u^2=(2*y+1)^2+64*z^2 := by
    rcases hz with h|h
    · left;nlinarith
    · right;nlinarith
  have : z=0 := ht.elim (fun h => zero_z hs (.inl rfl) h) (fun h => zero_z hs (.inr rfl) h)
  subst z
  have : u=2*y+1 := Nat.pow_left_injective (by decide : 2 ≠ 0) (by simpa using ht)
  omega

theorem unique_zero (hu : 3 < u) (he : 8*n+1=u^2) : ¬extra n ↔ thin u := by
  refine ⟨necessary hu he,fun hs h => ?_⟩
  obtain ⟨a,ha,b,hb,hh⟩ := (Set.one_lt_ncard (atX_fin n 0)).mp h
  exact hh ((same he hs ha).trans (same he hs hb).symm)

end
end SquareSlice


end A262954
