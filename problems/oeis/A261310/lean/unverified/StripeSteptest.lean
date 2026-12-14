import CenterChain
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Stripe
variable {p q r A a b c d e f h j k x y z u v w m n : ℕ} {l s : List ℕ}

structure Hop (A q x y c u d : ℕ) : Prop where
  shift : u=c+10*(q*x-1)+10*d
  limit : d ≤ A
  bad : d ≠ 4
  left : x ≠ 1 → d=0
  right : y ≠ 1 → d=0
  either : x=1 ∨ y=1

theorem AtBig.step (H : AtBig p q r A c x l) (hp : 1 < p)
    (hq : A+1 < q) (hn : 2 ≤ l.length) :
    ∃ u y s d, l.length ≤ s.length+2 ∧ Hop A q x y c u d ∧ AtBig p r q A u y s := by
  have hw := H.word
  have hf := H.rest
  have hg := H.coeff
  match l with
  | [] | [_] => simp at hn
  | z::w::s =>
    rcases hf z (by simp) with hz|⟨y,hy,hz⟩
    · have hh := (hf w (by simp)).resolve_left (fun hw' => separate hp hw.next hz.1 hw'.1)
      have ho := hw.next.first_odd
      have ht := hw.next.first
      have hu := hz.2
      have hv : z ≠ 5 := by
        intro he
        have := (Trio.incoming hw.next).2.2.1
        rw [he] at this
        exact absurd this (by decide)
      have hx : x=1 := by
        by_contra hn
        exact separate hp hw (hg.mult hn _) hz.1
      obtain ⟨y,hy,h|h⟩ := hh
      · subst w
        have hd := hw.congruent_two (dvd_mul_right q x) (dvd_mul_right q y)
        have := Nat.le_of_dvd (show 0 < z-2 by omega) hd
        omega
      subst w
      have hy' : y=1 := by
        by_contra hn
        exact separate hp hw.next hz.1 (hy.mult hn _)
      exact ⟨_,y,s,z-1,by simp,⟨rfl,by omega,by omega,by simp [hx],by simp [hy'],.inl hx⟩,
        hy,hw.next.next,fun a ha => (hf a (by simp [ha])).flip⟩
    rcases hz with h|h
    · subst z
      exact (separate (by omega : 1 < q) hw (dvd_mul_right _ _) (dvd_mul_right _ _)).elim
    subst z
    have he : x=1 ∨ y=1 := by
      by_contra! he
      exact separate hp hw (hg.mult he.1 _) (hy.mult he.2 _)
    exact ⟨_,y,w::s,0,by simp,⟨by simp,by omega,by decide,fun _ => rfl,fun _ => rfl,he⟩,
      hy,hw.next,fun a ha => (hf a (by simp [ha])).flip⟩

theorem center_of (H : AtBig p r q A c x l) (I : AtBig p q r A u y s)
    {t : List ℕ} (J : AtBig p r q A v z t) (h : Hop A r x y c u d) (i : Hop A q y z u v e) :
    Center q r A y d e := by
  refine ⟨I.coeff.1,I.coeff.2.1,h.limit,i.limit,h.bad,i.bad,
    fun he => ⟨h.right he,i.left he⟩,?_⟩
  obtain ⟨h0,_,hc,hd⟩ := Trio.incoming H.word
  have hh := (dvd_mul_right r x).trans hd
  have hi := (dvd_mul_right r z).trans (Trio.incoming J.word).2.1
  have he := Nat.dvd_sub hi hh
  have ha := h.shift
  have hb := i.shift
  have hy := I.word.first
  rw [show v-10-(c+10*(r*x-1))=10*(q*y+d+e-2) by omega] at he
  exact (hc.of_dvd_left (dvd_mul_right _ _)).dvd_of_dvd_mul_left he
end Stripe
end ZeroSpacing

