import Centers
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Stripe
variable {p q r A a b c d e f h j k x y z u v w m n : ℕ} {l s : List ℕ}

theorem no_four (hq : 4*A+10 < q) (hr : q+2 ≤ r)
    (H : Center q r A x d e) (I : Center r q A y e f) (J : Center q r A z f h)
    (K : Center r q A w h j) (h1 : x=1 ∨ y=1) (h2 : y=1 ∨ z=1) (h3 : z=1 ∨ w=1) :
    False := by
  by_cases hx : x=1
  · subst x
    have hy : y ≠ 1 := by rintro rfl;exact no_pure hq hr H I
    have hz := h2.resolve_left hy
    subst z
    have hw : w ≠ 1 := by rintro rfl;exact no_pure hq hr J K
    exact no_mixed_other hq hr J (I.mixed hy).2 (K.mixed hw).1
  have hy := h1.resolve_left hx
  subst y
  have hz : z ≠ 1 := by rintro rfl;exact no_pure hq hr J.flip I.flip
  exact no_mixed hq hr H I hx (J.mixed hz).1

def Coeff (p A w : ℕ) := 1 ≤ w ∧ w ≤ A ∧ (w=1 ∨ p ∣ w)
def Light (p A x : ℕ) := p ∣ x ∧ x ≤ A
def Regular (p q r A x : ℕ) := Light p A x ∨
  ∃ w, Coeff p A w ∧ (x=q*w ∨ x=r*w)

theorem Regular.flip (H : Regular p q r A x) : Regular p r q A x := by
  rcases H with h|⟨w,hw,h⟩
  · exact .inl h
  exact .inr ⟨w,hw,h.symm⟩

theorem Coeff.mult (H : Coeff p A w) (hw : w ≠ 1) (q : ℕ) : p ∣ q*w :=
  dvd_mul_of_dvd_right (H.2.2.resolve_left hw) _

theorem separate (hp : 1 < p) (h : Word c (x::y::l)) (hx : p ∣ x) (hy : p ∣ y) :
    False := hp.ne' ((Nat.coprime_self _).mp ((h.coprime.of_dvd_left hx).of_dvd_right hy))

structure AtBig (p q r A c x : ℕ) (l : List ℕ) : Prop where
  coeff : Coeff p A x
  word : Word c (q*x::l)
  rest : ∀ y ∈ l, Regular p q r A y

theorem begin_big (hp : 1 < p) (hw : Word c l) (hlen : 2 ≤ l.length)
    (hf : ∀ y ∈ l, Regular p q r A y) :
    ∃ u x s, l.length ≤ s.length+2 ∧
      (AtBig p q r A u x s ∨ AtBig p r q A u x s) := by
  have aux {c y : ℕ} {l : List ℕ} (h : Word c (y::l)) (hh : ∀ z ∈ l, Regular p q r A z)
      (hb : ∃ w, Coeff p A w ∧ (y=q*w ∨ y=r*w)) :
      ∃ x, AtBig p q r A c x l ∨ AtBig p r q A c x l := by
    obtain ⟨w,hw,rfl|rfl⟩ := hb
    · exact ⟨w,.inl ⟨hw,h,hh⟩⟩
    exact ⟨w,.inr ⟨hw,h,fun z hz => (hh z hz).flip⟩⟩
  match l with
  | [] | [_] => simp at hlen
  | y::z::l =>
    rcases hf y (by simp) with hy|hy
    · have hz := (hf z (by simp)).resolve_left (fun hz => separate hp hw hy.1 hz.1)
      obtain ⟨x,hx⟩ := aux hw.next (fun a ha => hf a (by simp [ha])) hz
      exact ⟨_,x,l,by simp,hx⟩
    obtain ⟨x,hx⟩ := aux hw (fun a ha => hf a (by simp [ha])) hy
    exact ⟨_,x,z::l,by simp;omega,hx⟩

end Stripe
end ZeroSpacing

