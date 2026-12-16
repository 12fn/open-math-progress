import D45
namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


def differences (A : Finset ℕ) (t : ZMod P) :=
  (A ×ˢ A).filter fun z => (z.1:ZMod P) - z.2 = t
def sums (A : Finset ℕ) (t : ZMod P) :=
  (A ×ˢ A).filter fun z => (z.1:ZMod P) + z.2 = t
def corr (A : Finset ℕ) (Y : ℕ) (t : ZMod P) : ℝ :=
  log Y^4/P*(differences A t).card
def counts (A : Finset ℕ) (Y : ℕ) (t : ZMod P) : ℝ :=
  log Y^4/P*(sums A t).card

theorem pairs_small (g : Gate A N Y v) {x : ℕ} (hx : x ∈ A) :
    N < x ∧ x ≤ 2*N := mem_Ioc.mp (mem_filter.mp (g.small hx)).1

theorem forward (g : Gate A N Y v) (hp : P=5*N) {t : ZMod P} (ht : t.val ≤ 2*N)
    {x y : ℕ} (h : (x,y) ∈ differences A t) : x=y+t.val ∧ y ∈ rows A t.val := by
  obtain ⟨h,he⟩ := mem_filter.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp h
  have h₁ := pairs_small g hx
  have h₂ := pairs_small g hy
  have hh : (x:ZMod P)=↑(y+t.val) := by
    rw [Nat.cast_add,ZMod.natCast_zmod_val,add_comm]
    exact sub_eq_iff_eq_add.mp he
  have hw := congrArg ZMod.val hh
  rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at hw
  exact ⟨hw,mem_filter.mpr ⟨hy,by rwa [← hw]⟩⟩

theorem small_side (g : Gate A N Y v) (hp : P=5*N) {t : ZMod P} (ht : t.val ≤ 2*N) :
    (differences A t).card ≤ (rows A t.val).card := by
  apply card_le_card_of_injOn Prod.snd
  · rintro ⟨x,y⟩ h
    exact (forward g hp ht h).2
  · rintro ⟨x,y⟩ h ⟨x',y'⟩ h' he
    exact Prod.ext (by
      have := (forward g hp ht h).1
      have := (forward g hp ht h').1
      change y=y' at he
      change x=x'
      omega) he

end

end A239428.Spectrum
