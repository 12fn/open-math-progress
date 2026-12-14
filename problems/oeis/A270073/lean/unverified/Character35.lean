import SevenAux3
namespace FourSquareRefinement.Aux35
variable {n : ℕ} {r s M l k : ℤ}

lemma clean (hs : Squarefree n) (hn : (n:ℤ)=6*s^2-r^2) (hk : 2*(7*s+r)-M=5*k) :
    Seven.Clean k (2*(7*s+r)+M) (4*r) l := by
  intro q hq hns h1 h2 h3 _
  obtain ⟨ho,h7,_⟩ := Seven.inert hq hns
  have hu : ¬(q:ℤ) ∣ 4 := by
    rw [show (4:ℤ)=2^2 by decide]
    intro h
    have hd : q ∣ 2 := by exact_mod_cast (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow h
    exact ho ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hd)
  have hv : ¬(q:ℤ) ∣ 7 := fun h => h7
    ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp (by exact_mod_cast h))
  have hpr := Nat.prime_iff_prime_int.mp hq
  have hr := (hpr.dvd_or_dvd h3).resolve_left hu
  have h4 : (q:ℤ) ∣ 4*(7*s+r) := by
    rw [show 4*(7*s+r)=2*(7*s+r)+M+5*k by linarith]
    exact dvd_add h2 (dvd_mul_of_dvd_right h1 _)
  have h5 := (hpr.dvd_or_dvd h4).resolve_left hu
  have h6 := (hpr.dvd_or_dvd ((dvd_add_left hr).mp h5)).resolve_left hv
  exact Triple.notBoth hs hn hq ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hr)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h6)

lemma character (hs : Squarefree n) (hn : (n:ℤ)=6*s^2-r^2) (hu : 0<7*s+r)
    (he : M^2+35*l^2=4*aux r s) (hk : 2*(7*s+r)-M=5*k) :
    IsSquare (k:ZMod 7) := by
  unfold aux at he
  have hk' : 0 ≤ k := by
    by_contra! h
    nlinarith [sq_nonneg l,sq_nonneg r]
  refine Seven.normSquare k (2*(7*s+r)+M) (4*r) l hk' ?_ (clean hs hn hk)
  apply mul_left_cancel₀ (by decide : (5:ℤ)≠0)
  linear_combination -(2*(7*s+r)+M)*hk-he

end FourSquareRefinement.Aux35
