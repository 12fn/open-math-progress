import TenCert6
namespace FourSquareRefinement.TenSieve
variable {p q l m n k x y : ℕ}

def smooth (q x y a b : ℕ) :=
  x.Coprime y ∧ 0<D x y ∧ D x y<12*q^2 ∧ D x y=q*(a*b) ∧ a<q ∧ b<q

lemma drop_smooth {a b : ℕ} (h : MinimalFailure p m) (hp : p.Prime)
    (hq : eligible p q) (hm : 35*q≤ m) (ht : smooth q x y a b) :
    ∃ l, eligible p l ∧ l<q := by
  have : Fact p.Prime := ⟨hp⟩
  have ho : p%8=7 := by have := h.residual.prime_case hp;omega
  have hh : 12*q<p := by have := h.small;have := hq.1.pos;omega
  obtain ⟨hc,hpos,hu,he,ha,hb⟩ := ht
  have hk : 100*D x y< m^2 := by nlinarith
  have hs : IsSquare (D x y:ZMod p) := by
    unfold D at hk ⊢
    simpa using Oriented.ten_square h hp x y (by exact_mod_cast hk)
  rw [he] at hu hpos hs
  have hq' := hq.1.pos
  have hn : a*b<12*q := by apply lt_of_mul_lt_mul_left _ hq'.le;nlinarith
  have hn' : 0<a*b := Nat.pos_of_mul_pos_left hpos
  have hz : ((a*b:ℕ):ZMod p)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hn' (hn.trans hh)
  have hn'' : ¬IsSquare ((a*b:ℕ):ZMod p) := by
    intro h'
    rw [Nat.cast_mul] at hs
    exact hq.2.2.2 (by simpa only [mul_div_cancel_right₀ _ hz] using hs.div h')
  obtain ⟨l,hl,hd,hn'⟩ := Sieve.factor hn''
  have hl' : l<q := by
    rcases hl.dvd_mul.mp hd with hd|hd
    · exact (Nat.le_of_dvd (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left hpos)) hd).trans_lt ha
    exact (Nat.le_of_dvd (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hpos)) hd).trans_lt hb
  by_cases hw : l%4=3
  · exact ⟨l,⟨hl,hw,divisor hc hl (he ▸ dvd_mul_of_dvd_right hd _),hn'⟩,hl'⟩
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨r,hr,ht,hg⟩ := QuarticEdge.by_split ho (show 7*q<p by omega)
    (show Sieve.Eligible p l from ⟨hl,ZMod.exists_sq_eq_neg_one_iff.mpr hw,hn'⟩) (by omega)
  have := h.least.least r hr hg
  omega
end FourSquareRefinement.TenSieve
