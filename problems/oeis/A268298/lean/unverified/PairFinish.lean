import PairFront
open Finset OMA.S_oeis_a268298
namespace A268298

lemma pair_exact {p k r W : ℕ} (hp : p.Prime) (hp' : 6561 ≤ p) (hr : 2 ≤ r)
    (hw : ∀ i, 0 < i → i < r → i ∣ W) (hd : 2*r ∣ W)
    (hv : (3:ℤ)^3 ∣ geoWeight p W (r-1) ∧ (3:ℤ)^3 ∣ geoLast p W r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    geoOddExact p W r ≡ 0 [ZMOD (3:ℤ)^11] := by
  have hu := strict_top_gap hp hp' hr hl he
  obtain ⟨b,hb,hs,_⟩ := tall_fine (j:=7) hp (by omega) hr (by decide) hp' hl he
  have hb0 : 0 < b := by
    have h1 := Nat.le_self_pow (by omega : r-1 ≠ 0) p
    by_contra! h
    rw [show b=0 by omega,pow_zero] at hs
    omega
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0.ne'
  have hf := pair_front hp' hr hw hv.1 hb hs
  have hi := inner_endpoint (r:=r-2) hp (by omega) (by omega) (k:=k)
    (by rwa [Nat.sub_add_cancel hr])
  rw [Nat.sub_add_cancel hr] at hi
  rw [hi.2] at hf
  have hg := big_end_shift hb (hi.1.le.trans (Nat.le_succ _)) hu
  rw [Nat.cast_pow p] at hg
  apply stride_cancel (by positivity) hf
  obtain ⟨w,hw⟩ := hv.2
  obtain ⟨u,hu'⟩ := hg.dvd
  rw [Int.modEq_iff_dvd,← geoLast_eq (p:=p) hd,hw]
  exact ⟨u*w,by linear_combination 27*w*hu'⟩

theorem upper_residues {p k r : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hr : 7 ≤ r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    6561 ≤ p ∧ ((r=16 ∧ (p%19683=275 ∨ p%19683=13826)) ∨
      (r=423 ∧ (p%729=155 ∨ p%729=359))) := by
  obtain ⟨hc,hbig,h⟩ := upper_pair hp hp' hr hl he
  refine ⟨hbig,?_⟩
  rcases h with rfl|rfl
  · exact .inl ⟨rfl,lift_residue_16 hc (pair_exact hp hbig (by decide)
      (fun i hi hu => lift_factor_16 ⟨i,hu⟩ hi) (by decide) (pair_16_weights hc) hl he)⟩
  exact .inr ⟨rfl,lift_residue_423 hc (pair_exact hp hbig (by decide)
    (fun i hi hu => lift_factor_423 ⟨i,hu⟩ hi) (by decide) (pair_423_weights hc) hl he)⟩
#print axioms upper_residues
