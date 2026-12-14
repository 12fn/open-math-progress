import PrimeCenters
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Stripe
variable {p q r A a b c d e f h j k x y z u v w m n : ℕ} {l s : List ℕ}

theorem Fixed.bound (H : Fixed p q r c l) (hp : 1 < p) (hq : q ≤ m) (hr : r ≤ m)
    (hh : (4*p+10 < q ∧ q+2 ≤ r) ∨ (4*p+10 < r ∧ r+2 ≤ q)) :
    waitSum l ≤ 2*m+3*p := by
  by_contra! he
  obtain ⟨_,_,_,h1,hx,I⟩ := H.step hp (by omega) (by omega)
  obtain ⟨_,_,_,h2,hy,J⟩ := I.step hp (by omega) (by omega)
  obtain ⟨_,_,_,h3,hz,K⟩ := J.step hp (by omega) (by omega)
  have ha := center_of (H.big hp) (I.big hp) (J.big hp) hx hy
  have hb := center_of (I.big hp) (J.big hp) (K.big hp) hy hz
  rcases hh with ⟨h,h'⟩|⟨h,h'⟩
  · exact no_pure h h' hb.flip ha.flip
  exact no_pure h h' ha hb

theorem plain_bound (hw : Word c l) (hf : Plain p q r l)
    (hp : 1 < p) (hq : 4*p+10 < q) (hr : q+2 ≤ r) : waitSum l ≤ 3*r+4*p := by
  have hx {c x : ℕ} {l : List ℕ} (h : Word c (x::l)) (hh : Plain p q r (x::l)) (he : x ≠ p) :
      waitSum (x::l) ≤ 3*r+3*p := by
    have := Nat.minFac_le_of_dvd h.first (dvd_refl x)
    rw [waitSum_cons]
    rcases (hh x (by simp)).resolve_left he with h1|h1
    · subst x
      have := (Fixed.mk h hh.tail).bound hp (show q ≤ r by omega) le_rfl (.inl ⟨hq,hr⟩)
      omega
    subst x
    have := (Fixed.mk h hh.tail.flip).bound hp le_rfl (show q ≤ r by omega) (.inr ⟨hq,hr⟩)
    omega
  match l with
  | [] => simp
  | x::l =>
    by_cases h : x=p
    · subst x
      have := Nat.minFac_le_of_dvd hp (dvd_refl p)
      match l with
      | [] => simp;omega
      | y::l =>
        have := hx hw.next hf.tail hw.different.symm
        rw [waitSum_cons]
        omega
    have := hx hw hf h
    omega
end Stripe
end ZeroSpacing

