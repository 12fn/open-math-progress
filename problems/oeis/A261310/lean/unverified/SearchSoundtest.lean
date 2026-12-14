import SearchThree
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Route
variable {b n i j k s t u v p q r d e x y c : ℕ} {l : List ℕ}

theorem covered (hx : 0 < x) (hv : x ∣ v) (hb : x < 3^(k+1))
    (hs : ∀ a, Nat.Prime a → a ∣ x → a ∈ [p,q,r] ∧ d ≤ a ∧ 3 ≤ a) :
    x ∈ sizesAt p q r d k v := by
  induction k generalizing x v with
  | zero =>
    by_cases h : x=1
    · simp [sizesAt,h]
    have ha := Nat.minFac_prime h
    have hd := Nat.minFac_dvd x
    have := (hs _ ha hd).2.2
    have := Nat.le_of_dvd hx hd
    omega
  | succ k ih =>
    rw [sizesAt,List.mem_cons]
    by_cases h : x=1
    · exact .inl h
    let a := x.minFac
    have ha : a.Prime := Nat.minFac_prime h
    have hd : a ∣ x := Nat.minFac_dvd x
    obtain ⟨he,hf,hg⟩ := hs _ ha hd
    right
    apply List.mem_flatMap.mpr
    refine ⟨a,he,?_⟩
    rw [if_pos ⟨hf,Nat.mod_eq_zero_of_dvd (hd.trans hv)⟩]
    apply List.mem_map.mpr
    refine ⟨x/a,?_,Nat.mul_div_cancel' hd⟩
    apply ih
    · exact Nat.div_pos (Nat.le_of_dvd hx hd) ha.pos
    · apply Nat.dvd_div_of_mul_dvd
      rwa [Nat.mul_div_cancel' hd]
    · rw [pow_succ _ (k+1)] at hb
      exact (Nat.div_lt_iff_lt_mul ha.pos).mpr (hb.trans_le (Nat.mul_le_mul_left _ hg))
    intro b hp hd'
    exact hs b hp (hd'.trans (Nat.div_dvd_of_dvd hd))

theorem agree_step (hc : 10 ≤ c+10*d) (hx : x ∣ c) (hy : y ∣ c+10*d-10)
    (hp : y.Coprime 10) : d ≡ 1 [MOD x.gcd y] := by
  let m := x.gcd y
  have hd : m ∣ c+10*d-10 := (Nat.gcd_dvd_right _ _).trans hy
  have hh : m ∣ c := (Nat.gcd_dvd_left _ _).trans hx
  have he : 10 ≡ c+10*d [MOD m] := (Nat.modEq_iff_dvd' hc).mpr hd
  have hu : 10 ≡ 10*d [MOD m] := by simpa using he.trans ((Nat.modEq_zero_iff_dvd.mpr hh).add_right (10*d))
  apply Nat.ModEq.cancel_left_of_coprime (hp.of_dvd_left (Nat.gcd_dvd_right x y))
  simpa using hu.symm

theorem compatible (hx : x ∣ c) (hw : Word (c+10*d) l) :
    agrees x d l = true := by
  induction l generalizing d with
  | nil => rfl
  | cons y l ih =>
    obtain ⟨h0,hd,hp,_⟩ := Trio.incoming hw
    have he := agree_step h0 hx hd hp
    rw [agrees,Bool.and_eq_true,beq_iff_eq]
    exact ⟨he,ih (d:=d+(y-1)) (by rw [Nat.mul_add,←add_assoc];exact hw.next)⟩

end Route
end ZeroSpacing


