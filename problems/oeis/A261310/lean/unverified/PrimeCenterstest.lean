import ApproxPair
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Stripe
variable {p q r A a b c d e f h j k x y z u v w m n : ℕ} {l s : List ℕ}

def Plain (p q r : ℕ) (l : List ℕ) := ∀ y ∈ l, y=p ∨ y=q ∨ y=r

theorem Plain.flip (H : Plain p q r l) : Plain p r q l := by
  intro y hy
  have := H y hy
  tauto

theorem Plain.tail (H : Plain p q r (x::l)) : Plain p q r l :=
  fun y hy => H y (List.mem_cons_of_mem _ hy)

structure Fixed (p q r c : ℕ) (l : List ℕ) : Prop where
  word : Word c (q::l)
  rest : Plain p q r l

theorem Fixed.big (H : Fixed p q r c l) (hp : 1 < p) : AtBig p q r p c 1 l := by
  have hh : Coeff p p 1 := ⟨le_rfl,hp.le,.inl rfl⟩
  refine ⟨hh,by simpa using H.word,?_⟩
  intro y hy
  rcases H.rest y hy with h|h|h
  · exact .inl ⟨by rw [h],by omega⟩
  · exact .inr ⟨1,hh,.inl (by simpa using h)⟩
  exact .inr ⟨1,hh,.inr (by simpa using h)⟩

theorem Fixed.step (H : Fixed p q r c l) (hp : 1 < p) (hq : p < q) (hn : p < waitSum l) :
    ∃ u s d, waitSum l ≤ p+r+waitSum s ∧ Hop p q 1 1 c u d ∧ Fixed p r q u s := by
  have hw := H.word
  have hf := H.rest
  have h0 := Nat.minFac_le_of_dvd hp (dvd_refl p)
  match l with
  | [] => simp at hn
  | z::l =>
    rcases hf z (by simp) with h|h|h
    · subst z
      match l with
      | [] => simp at hn;omega
      | w::l =>
        have h2 := hw.next.next.first
        have h3 := Nat.minFac_le_of_dvd h2 (dvd_refl w)
        rcases hf.tail w (by simp) with h|h|h
        · exact (hw.next.different h.symm).elim
        · subst w
          have := hw.congruent_two (dvd_refl _) (dvd_refl _)
          have := hw.next.first_odd
          have := Nat.le_of_dvd (show 0 < p-2 by omega) (hw.congruent_two (dvd_refl _) (dvd_refl _))
          omega
        subst w
        have hv : p ≠ 5 := by
          intro he
          have := (Trio.incoming hw.next).2.2.1
          rw [he] at this
          exact absurd this (by decide)
        exact ⟨_,l,p-1,by simp only [waitSum_cons];omega,
          ⟨by simp,by omega,by omega,by simp,by simp,.inl rfl⟩,hw.next.next,hf.tail.tail.flip⟩
    · exact (hw.different h.symm).elim
    subst z
    have := Nat.minFac_le_of_dvd hw.next.first (dvd_refl r)
    exact ⟨_,l,0,by simp only [waitSum_cons];omega,
      ⟨by simp,by omega,by decide,by simp,by simp,.inl rfl⟩,hw.next,hf.tail.flip⟩
end Stripe
end ZeroSpacing

