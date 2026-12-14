import LeastEdge
namespace FourSquareRefinement.Sieve
variable {p : ℕ} [Fact p.Prime]

lemma edgeBound (h₄ : p%4=3) {a b : ℕ} (hf : edge p a b) (hd : a^2+4*b^2 < p) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 2*(a^2+4*b^2) ∧ ZeroCross (p*m) := by
  obtain ⟨ha,hs,ht⟩ := hf
  let A := a^2+b^2
  let D := a^2+4*b^2
  have ha' : A ≤ D := by unfold A D; omega
  have hp := (Fact.out : p.Prime).pos
  have hd' : 0 < D := lt_of_lt_of_le ha ha'
  have hns : ¬IsSquare (-1 : ZMod p) := by rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  have hr := rootAD ha (ha'.trans_lt hd) hs ((Fractions.sqSign hns _).resolve_left ht)
  obtain ⟨x,y,m,hm,hbs,hms⟩ := shortLattice (A := A) (D := D) hp
    (by exact_mod_cast ha) (by exact_mod_cast hd') (by push_cast; simpa [A,D] using hr)
  refine ⟨m.toNat,by omega,?_,zeroVector (x:=x) (y:=y) (a:=a) (b:=b) ?_⟩
  · have h₁ : (A:ℤ) ≤ D := by omega
    have h₂ : m ≤ 2*(D:ℤ) := by nlinarith [Int.natCast_nonneg D]
    change m.toNat ≤ 2*D
    omega
  · rw [Nat.cast_mul,Int.toNat_of_nonneg hm.le]
    exact hms

theorem powerSaving (h₈ : p%8=7) {s : ℕ} (hs : 2 ≤ s) (hp : 2^(300*s) ≤ p) :
    ∃ m : ℕ, 0 < m ∧ m*2^s ≤ 4*p ∧ ZeroCross (p*m) := by
  have h₄ : p%4=3 := by omega
  obtain ⟨q,hq,hl⟩ := smallPrime h₄ (by omega : 0<s) hp
  have h₂ := (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mpr (.inr h₈)
  obtain ⟨a,b,he,hb⟩ := leastEdge h₂ hq
  have hpow : 4 ≤ 2^s := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hs
  have hpos := hq.1.pos
  have hq' : q<p := by nlinarith
  obtain ⟨m,hm,hm',hz⟩ := edgeBound h₄ he (hb.trans_lt hq')
  exact ⟨m,hm,by nlinarith [Nat.mul_le_mul_right (2^s) (show m ≤ 2*q by omega)],hz⟩

end FourSquareRefinement.Sieve
#print axioms FourSquareRefinement.Sieve.powerSaving
