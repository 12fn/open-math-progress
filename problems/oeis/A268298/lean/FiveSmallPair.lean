import RelClasses
open Finset OMA.S_oeis_a268298
namespace A268298

def fiveMod (q t l : ℕ) : ℤ :=
  lucasG l (t*q) 5 + lucasG l (t*5) q + lucasG l t (5*q)

def fiveCheck (q t : ℕ) : Bool :=
  fiveMod q t 31 % 31 != 0 || fiveMod q t 29 % 29 != 0 ||
  fiveMod q t 23 % 23 != 0 || fiveMod q t 19 % 19 != 0

set_option maxRecDepth 13000 in
set_option maxHeartbeats 8000000 in
lemma fiveCheck_all : ∀ i : Fin 1667, ∀ a : Fin 2, ∀ b : Fin 7,
    let q := 6*i.val+4*a.val+1
    let t := 3^(b.val+2)
    5<q → q<5*t → t<5*q → min q t<2000 → fiveCheck q t=true := by
  decide +kernel

lemma fiveCheck_large {k q t : ℕ} (hq : q.Prime) (h5 : 5<q) (ht : t=3^(k+1)) (hk : 1 ≤ k)
    (hl : q<5*t) (hu : t<5*q) (he : a (3^k*(5*q))=1) : 2000 ≤ min q t := by
  by_contra! h
  have hq' : q<10000 := by omega
  have ht' : t<10000 := by omega
  have hk' : k<8 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 9 ≤ k+1)
    omega
  have h2 := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have h3 : ¬3 ∣ q := by intro h;have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h;omega
  obtain ⟨a,ha,ha'⟩ : ∃ a : ℕ, a<2 ∧ 6*(q/6)+4*a+1=q := by
    by_cases h' : q%6=1
    · exact ⟨0,by decide,by omega⟩
    exact ⟨1,by decide,by omega⟩
  have hx := fiveCheck_all ⟨q/6,by omega⟩ ⟨a,ha⟩ ⟨k-1,by omega⟩
  dsimp only at hx
  rw [ha',show k-1+2=k+1 by omega,← ht] at hx
  specialize hx h5 hl hu h
  have hv := semi_variable (k:=k) (by decide : Nat.Prime 5) hq (by decide) (by omega) h5
  rw [he,sub_self,← ht] at hv
  have hmod {l : ℕ} (hh : l.Prime) : fiveMod q t l % (l:ℤ)=0 := by
    have hd := ((lucasG_mod hh (t*q) 5).add (lucasG_mod hh (t*5) q)).add (lucasG_mod hh t (5*q))
    rw [← hv] at hd
    simpa only [fiveMod,Int.ModEq,Int.zero_emod] using hd.symm
  have h31 := hmod (by decide : Nat.Prime 31)
  have h29 := hmod (by decide : Nat.Prime 29)
  have h23 := hmod (by decide : Nat.Prime 23)
  have h19 := hmod (by decide : Nat.Prime 19)
  push_cast at h31 h29 h23 h19
  rw [fiveCheck,h31,h29,h23,h19] at hx
  contradiction
