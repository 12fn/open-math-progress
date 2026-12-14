import Inert35
namespace FourSquareRefinement.Aux35
variable {n H q : ℕ} {r s : ℤ}

lemma split5 (hs : Squarefree n) (hn : (n:ℤ)=6*s^2-r^2)
    (h5 : (n:ZMod 5)=1 ∨ (n:ZMod 5)=4)
    (hh : (H:ℤ)=aux r s) (hq : q.Prime) (hd : q ∣ H) (hu : ¬IsSquare (q:ZMod 7)) :
    (q:ZMod 5)=1 ∨ (q:ZMod 5)=4 := by
  have ho := (Seven.inert hq hu).1
  have h7 := (Seven.inert hq hu).2.1
  have he := congrArg (fun z : ℤ => (z:ZMod q)) hh
  unfold aux at he
  push_cast at he
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd] at he
  have hq5 : q≠5 := by
    rintro rfl
    have h := congrArg (fun z : ℤ => (z:ZMod 5)) hn
    push_cast at h
    rw [h] at h5
    exact (show ∀ x y : ZMod 5, 0=(7*y+x)^2-20*x^2 →
      ¬(6*y^2-x^2=1 ∨ 6*y^2-x^2=4) by decide) r s he h5
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have nz (p : ℕ) (hp : p.Prime) (h : q≠p) : (p:ZMod q)≠0 :=
    fun h0 => h ((Nat.prime_dvd_prime_iff_eq hq hp).mp ((ZMod.natCast_eq_zero_iff _ _).mp h0))
  have h7' : (7:ZMod q)≠0 := by simpa using nz 7 (by decide) h7
  have h2 : (2:ZMod q)≠0 := by simpa using nz 2 (by decide) ho
  have hr : (r:ZMod q)≠0 := by
    intro h
    have h' : (7:ZMod q)*s=0 := by
      apply sq_eq_zero_iff.mp
      simpa [h] using he.symm
    exact Triple.notBoth hs hn hq h ((mul_eq_zero.mp h').resolve_left h7')
  have hc : IsSquare (5:ZMod q) := by
    refine ⟨(7*(s:ZMod q)+r)/(2*r),?_⟩
    rw [← sq,div_pow,eq_div_iff (pow_ne_zero _ (mul_ne_zero h2 hr))]
    linear_combination he
  have hsq : IsSquare (q:ZMod 5) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=5) (by decide) ho).mpr (by simpa using hc)
  have hne : (q:ZMod 5)≠0 := by
    intro h
    exact hq5 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp h)).symm
  exact (show ∀ a : ZMod 5, IsSquare a → a≠0 → a=1 ∨ a=4 by decide) _ hsq hne

end FourSquareRefinement.Aux35
