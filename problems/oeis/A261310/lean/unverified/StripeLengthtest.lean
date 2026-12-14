import StripeStep
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Stripe
variable {p q r A a b c d e f h j k x y z u v w m n : ℕ} {l s : List ℕ}

theorem AtBig.short (H : AtBig p q r A c x l) (hp : 1 < p)
    (hh : (4*A+10 < q ∧ q+2 ≤ r) ∨ (4*A+10 < r ∧ r+2 ≤ q)) :
    l.length < 10 := by
  by_contra! hn
  obtain ⟨_,_,_,_,h1,hx,I⟩ := H.step hp (by omega) (by omega)
  obtain ⟨_,_,_,_,h2,hy,J⟩ := I.step hp (by omega) (by omega)
  obtain ⟨_,_,_,_,h3,hz,K⟩ := J.step hp (by omega) (by omega)
  obtain ⟨_,_,_,_,h4,hw,L⟩ := K.step hp (by omega) (by omega)
  obtain ⟨_,_,_,_,_,hv,M⟩ := L.step hp (by omega) (by omega)
  have ha := center_of H I J hx hy
  have hb := center_of I J K hy hz
  have hc := center_of J K L hz hw
  have hd := center_of K L M hw hv
  rcases hh with ⟨hq,hr⟩|⟨hr,hq⟩
  · exact no_four hq hr hd.flip hc.flip hb.flip ha.flip
      hw.either.symm hz.either.symm hy.either.symm
  exact no_four hr hq ha hb hc hd hy.either hz.either hw.either

theorem short (hp : 1 < p) (hq : 4*A+10 < q) (hr : q+2 ≤ r)
    (hw : Word c l) (hf : ∀ y ∈ l, Regular p q r A y) : l.length < 12 := by
  by_contra! hl
  obtain ⟨u,x,s,hs,h|h⟩ := begin_big hp hw (by omega) hf
  · have := h.short hp (.inl ⟨hq,hr⟩)
    omega
  have := h.short hp (.inr ⟨hq,hr⟩)
  omega
end Stripe
end ZeroSpacing
#check Nat.dvd_prime_pow
#check Nat.dvd_of_mul_dvd_mul_left
#check Nat.Prime.eq_of_dvd_of_natAbs_lt_natAbs
#check Nat.dvd_prime
#check Nat.dvd_iff_prime_pow_dvd_dvd
