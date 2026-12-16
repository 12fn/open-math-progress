import ResTotal6
namespace FourSquareRefinement.Residue
open Finset Real Weight
open scoped ArithmeticFunction
variable {N M i d : ℕ} {k : Fin 7}

open Transfer
variable {X p q : ℕ} [Fact p.Prime]

def extra (p X : ℕ) := ∀ q≤X, Nat.Prime q → q%24=7 → IsSquare (q:ZMod p)

lemma pow7 (hx : X<p) (h : extra p X) (hd : d≤X)
    (hh : IsPrimePow d) (hr : d%24=7 ∨ d%24=15) :
    probe p false d=1 := by
  obtain ⟨q,k,hq,hk,rfl⟩ := (isPrimePow_nat_iff d).mp hh
  have hl : q≤X := (Nat.le_self_pow hk.ne' q).trans hd
  have hs := h q hl hq (residue _ _ hq hr)
  have hn : (q:ZMod p)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hq.pos (hl.trans_lt hx)
  have hh' := (quadraticChar_one_iff_isSquare hn).mpr hs
  change phase4 false (q^k) * (quadraticChar (ZMod p) ((q^k:ℕ):ZMod p):ℝ)=1
  rw [Nat.cast_pow,map_pow,hh'];simp [phase4]

lemma even (hd : d%2=0) : chi d=0 := by
  obtain ⟨u,rfl⟩ := (Nat.dvd_iff_mod_eq_zero).mpr hd
  rw [chi_mul,chi_two,zero_mul]

lemma local_bound (hx : X<p) (h : extra p X) (he : excludes p X) (hd : d≤X) :
    Λ d*bonus d≤4*diff p false d := by
  have hr := (pair hx he hd).1 false
  by_cases hm : Λ d=0
  · rw [hm,zero_mul];linarith
  have hh := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hm
  rcases bonus_cases d with ht|⟨ht,hv⟩|ht|⟨ht,hv⟩
  · rw [ht,mul_zero];linarith
  · have hc : chi d= -1 := by
      simp [chi,ZMod.χ₄_nat_three_mod_four (by omega : d%4=3)]
    rw [diff_val,pow7 hx h hd hh (.inl ht),hc,hv];ring_nf;exact le_rfl
  · obtain ⟨q,k,hq,hk,hv⟩ := (isPrimePow_nat_iff d).mp hh
    have hr := residue q k hq (.inr (hv.symm ▸ ht))
    have hp : ∀ x : ZMod 24, x.val=7 → ∀ y : ZMod 24, (y=1 ∨ y=x ∨ y=x^2 ∨ y=x^3 ∨ y=x^4) → y.val≠15 := by decide +kernel
    have hh : ((q:ZMod 24)^k).val=15 := by rw [← Nat.cast_pow,hv,ZMod.val_natCast,ht]
    exact (hp (q:ZMod 24) (by rwa [ZMod.val_natCast]) _ (powers _ k) hh).elim
  have hc := even ht
  have hv' := (at_power hx he hh hd).resolve_right (by simp [hc])
  rw [diff_val,hv',hc]
  nlinarith only [hv,ArithmeticFunction.vonMangoldt_nonneg (n:=d)]

end FourSquareRefinement.Residue
