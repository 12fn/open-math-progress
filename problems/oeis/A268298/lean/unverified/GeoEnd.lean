import GeoPeriod
open Finset OMA.S_oeis_a268298
namespace A268298

lemma geo_end {M t b : ℕ} (ht : t=3^(b+2)) (hm : t ≤ M+1) (hh : 9*(M+1-t) ≤ t) :
    F M t * ((M:ℤ)+1) ≡ (t:ℤ) [ZMOD (t:ℤ)*9] := by
  let e := M+1-t
  have ho : Odd t := by rw [ht];exact (by decide : Odd 3).pow
  have he : t+e=M+1 := Nat.add_sub_of_le hm
  have he' : e ≤ 3^b := by
    rw [ht,pow_add] at hh
    unfold e;rw [ht,pow_add];omega
  have h1 := choose_shift_pow (x:=t) (n:=e) (a:=2) Nat.prime_three
    (by rw [ht,add_comm 2]) he' (by decide)
  rw [Nat.choose_self,Nat.cast_one,← Nat.choose_symm_add] at h1
  rw [he] at h1
  have h2 := Nat.add_one_mul_choose_eq M (t-1)
  rw [Nat.sub_add_cancel ho.pos] at h2
  rw [F_odd _ ho,mul_comm _ ((M:ℤ)+1),← Nat.cast_one (R:=ℤ),← Nat.cast_add,← Nat.cast_mul,h2,Nat.cast_mul,mul_comm _ (t:ℤ)]
  simpa using h1.mul_left' (c:=(t:ℤ))

lemma geo_end_mod {M t b p W : ℕ} (ht : t=3^(b+2)) (hm : t ≤ M+1) (hh : 9*(M+1-t) ≤ t)
    (hp : ¬3 ∣ p) (hw : 18 ∣ W) :
    F M t * ((M:ℤ)+1) * ((p:ℤ)^W-1) ≡ (t:ℤ)*((p:ℤ)^W-1) [ZMOD (t:ℤ)*243] := by
  have htest : ∀ i : Fin 27, i.val%3 ≠ 0 → i.val^18 ≡ 1 [MOD 27] := by decide +kernel
  have h1 : p^18 ≡ 1 [MOD 27] :=
    ((show p ≡ p%27 [MOD 27] by unfold Nat.ModEq;omega).pow 18).trans
      (htest ⟨p%27,by omega⟩ (by dsimp;omega))
  have h2 : (p:ℤ)^W ≡ 1 [ZMOD 27] := by
    obtain ⟨v,rfl⟩ := hw
    rw [pow_mul]
    have h' : (p:ℤ)^18 ≡ 1 [ZMOD 27] := by exact_mod_cast h1
    simpa using h'.pow v
  obtain ⟨w,hw'⟩ := (Int.modEq_iff_dvd.mp h2.symm)
  have he := geo_end ht hm hh
  obtain ⟨v,hv⟩ := he.dvd
  rw [Int.modEq_iff_dvd,hw']
  exact ⟨v*w,by linear_combination 27*w*hv⟩
