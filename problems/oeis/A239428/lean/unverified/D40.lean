import D39
namespace A239428.Moment
open Finset Filter OMA.S_oeis_a239428 A239428.Sift
open Triple (unitFactor base unit_pos base_pos base_log)
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N Y v p d K r : ℕ}

def line (p v x : ℕ) := (2*x+(v-1))%p

theorem avoid (g : Gate A N Y v) (hp : p.Prime) (hl : 2 < p) (hu : p ≤ Y)
    {x : ℕ} (hx : x ∈ A) : line p v x ≠ 0 ∧ line p v x ≠ v := by
  have hv := g.hv
  have h := (mem_Ioc.mp (mem_filter.mp (g.small hx)).1).1
  have hy := g.hy
  obtain ⟨h₁,h₂⟩ := g.prime x hx
  unfold line
  constructor
  · intro he
    have hs : p ∣ 2*x+v-1 := by
      rw [show 2*x+v-1=2*x+(v-1) by omega]
      exact Nat.dvd_iff_mod_eq_zero.mpr he
    rcases h₂ with h₂|⟨t,ht,hpr,heq⟩
    · exact Nat.not_prime_of_dvd_of_lt hs hp.two_le (by omega) h₂
    rw [← heq] at hs
    have ht' := (hp.dvd_mul.mp hs).resolve_left (fun hd => hl.not_ge (Nat.le_of_dvd (by decide) hd))
    exact Nat.not_prime_of_dvd_of_lt ht' hp.two_le (by omega) hpr
  · intro he
    have hh : 2*x-1+v ≡ 0+v [MOD p] := by
      rw [show 2*x-1+v=2*x+(v-1) by omega,zero_add]
      exact he.trans (by rw [← he,Nat.mod_mod])
    have ht : (2*x-1)%p=0 := by simpa [Nat.ModEq] using Nat.ModEq.add_right_cancel' v hh
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_iff_mod_eq_zero.mpr ht) hp.two_le (by omega) h₁

def rows (A : Finset ℕ) (d : ℕ) := A.filter fun x => x+d ∈ A

theorem line_count (A : Finset ℕ) (v : ℕ) (hp : p.Prime) (hl : 2 < p) :
    (support A p).card ≤ (A.image (line p v)).card := by
  apply card_le_card_of_injOn (line p v)
  · intro r hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    refine mem_image.mpr ⟨x,hx,?_⟩
    rw [line,line,Nat.add_mod,Nat.add_mod (2*(x%p)),Nat.mul_mod_mod]
  · intro r hr s hs he
    have ht : 2*r+(v-1) ≡ 2*s+(v-1) [MOD p] := he
    have hc := hp.coprime_iff_not_dvd.mpr (show ¬p ∣ 2 by
      intro h;exact hl.not_ge (Nat.le_of_dvd (by decide) h))
    have hh := Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_right_cancel' _ ht)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
    unfold Nat.ModEq at hh
    rwa [Nat.mod_mod,Nat.mod_mod] at hh

end A239428.Moment
