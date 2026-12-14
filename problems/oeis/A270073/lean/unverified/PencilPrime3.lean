import PencilBound3
namespace FourSquareRefinement.Pencil
variable {n K q : ℕ} {a b u : ℤ}

lemma split (hs : Squarefree n) (hn : (n:ℤ)=4*u^2+3*b^2)
    (hk : (K:ℤ)=2*u^2-b^2) (hq : q.Prime) (hd : q ∣ K) (h₄ : q%4=3) :
    q%8=7 ∧ (n:ZMod q)=5*b^2 := by
  let : Fact q.Prime := ⟨hq⟩
  have he := congrArg (fun z : ℤ => (z:ZMod q)) hk
  have ht := congrArg (fun z : ℤ => (z:ZMod q)) hn
  push_cast at he ht
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd] at he
  have hu : (u:ZMod q)≠0 := by
    intro h
    have hb : (b:ZMod q)=0 := sq_eq_zero_iff.mp (by simpa [h] using he.symm)
    obtain ⟨x,hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
    obtain ⟨y,hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb
    apply hq.not_isUnit
    apply hs q
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_mul,hn,hx,hy]
    exact ⟨4*x^2+3*y^2,by ring⟩
  have h2 : IsSquare (2:ZMod q) := by
    refine ⟨(b:ZMod q)/u,?_⟩
    rw [← sq,div_pow,eq_div_iff (pow_ne_zero _ hu)]
    linear_combination -he
  rw [ZMod.exists_sq_eq_two_iff (by omega : q≠2)] at h2
  exact ⟨by omega,by linear_combination ht-2*he⟩

theorem obstruction (hs : Squarefree n) (hn : (n:ℤ)=4*u^2+3*b^2)
    (h₈ : n%8=7) (hk : (K:ℤ)=2*u^2-b^2) (hf : ¬Good n) :
    ∃ q : ℕ, q.Prime ∧ q%8=7 ∧ q ∣ K ∧ q^2 ≤ K ∧
      ¬Even (padicValNat q K) ∧ (n:ZMod q)=5*b^2 := by
  have h := residue hn h₈ hk
  obtain ⟨q,hq,h₄,hd,hl,hv⟩ := Triple.smallInert (by omega : K%4=1)
    (fun ht => hf (ofHalf hn hk ht))
  obtain ⟨h8,he⟩ := split hs hn hk hq hd h₄
  exact ⟨q,hq,h8,hd,hl,hv,he⟩

end FourSquareRefinement.Pencil
#print axioms FourSquareRefinement.Pencil.obstruction
