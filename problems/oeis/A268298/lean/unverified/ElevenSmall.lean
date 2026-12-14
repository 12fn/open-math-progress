import FiveFinish
open Finset OMA.S_oeis_a268298
namespace A268298

def elevenMod (q t l : ℕ) : ℤ :=
  lucasG l (t*q) 11 + lucasG l (t*11) q + lucasG l t (11*q)

def elevenCheck (q t : ℕ) : Bool :=
  elevenMod q t 47 % 47 != 0 || elevenMod q t 37 % 37 != 0 ||
  elevenMod q t 41 % 41 != 0 || elevenMod q t 17 % 17 != 0

set_option maxRecDepth 13000 in
set_option maxHeartbeats 10000000 in
lemma elevenCheck_all : ∀ i : Fin 1350, ∀ a : Fin 2, ∀ b : Fin 5,
    let q := 6*i.val+4*a.val+1
    let t := 3^(b.val+2)
    11<q → q<11*t+60 → t<q → t<2187 → elevenCheck q t=true := by
  decide +kernel

lemma elevenCheck_large {k q t : ℕ} (hq : q.Prime) (h5 : 11<q) (ht : t=3^(k+1)) (hk : 1 ≤ k)
    (hl : q<11*t+60) (hu : t<q) (he : a (3^k*(11*q))=1) : 2187 ≤ t := by
  by_contra! h
  have hk' : k<6 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 7 ≤ k+1)
    omega
  have ht' : t≤729 := by
    rw [ht]
    exact Nat.pow_le_pow_right (by decide : 0<3) (by omega : k+1≤6)
  have hq' : q<8100 := by omega
  have h2 := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have h3 : ¬3 ∣ q := by intro h;have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h;omega
  obtain ⟨a,ha,ha'⟩ : ∃ a : ℕ, a<2 ∧ 6*(q/6)+4*a+1=q := by
    by_cases h' : q%6=1
    · exact ⟨0,by decide,by omega⟩
    exact ⟨1,by decide,by omega⟩
  have hx := elevenCheck_all ⟨q/6,by omega⟩ ⟨a,ha⟩ ⟨k-1,by omega⟩
  dsimp only at hx
  rw [ha',show k-1+2=k+1 by omega,← ht] at hx
  specialize hx h5 hl hu h
  have hv := semi_variable (k:=k) (by decide : Nat.Prime 11) hq (by decide) (by omega) h5
  rw [he,sub_self,← ht] at hv
  have hmod {l : ℕ} (hh : l.Prime) : elevenMod q t l % (l:ℤ)=0 := by
    have hd := ((lucasG_mod hh (t*q) 11).add (lucasG_mod hh (t*11) q)).add (lucasG_mod hh t (11*q))
    rw [← hv] at hd
    simpa only [elevenMod,Int.ModEq,Int.zero_emod] using hd.symm
  have h47 := hmod (by decide : Nat.Prime 47)
  have h37 := hmod (by decide : Nat.Prime 37)
  have h41 := hmod (by decide : Nat.Prime 41)
  have h17 := hmod (by decide : Nat.Prime 17)
  push_cast at h47 h37 h41 h17
  rw [elevenCheck,h47,h37,h41,h17] at hx
  contradiction
