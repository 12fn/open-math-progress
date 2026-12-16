import TenBase6
namespace FourSquareRefinement.TenSieve
variable {p q l m n k x y : ℕ}

lemma mod_product (hq : q%4=3) (hl : l%4=3) (k : ℕ) : q*(l*k)%4=k%4 := by
  rw [← mul_assoc,Nat.mul_mod,Nat.mul_mod q l,hq,hl]
  norm_num

lemma tiny (hq : q%4=3) (hl : l%4=3) (h : small q x y) (he : D x y=q*(l*k)) : l<q := by
  obtain ⟨hc,_,hp,hu,ht⟩ := h
  have hk : 0<k := by rw [he] at hp;exact Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hp)
  by_contra! hh
  have hm : q^2*k≤D x y := by
    rw [he,← mul_assoc,sq]
    gcongr
  have h₁ : k<7 := by
    by_contra! h'
    nlinarith [Nat.mul_le_mul_left (q^2) h']
  have h₂ : D x y%4=k%4 := he ▸ mod_product hq hl k
  rcases ht with hf|⟨hf,ha⟩|⟨ha,hb⟩
  · nlinarith [Nat.mul_le_mul_left (q^2) hk]
  · have he : k=1 := by
      by_contra h
      nlinarith [Nat.mul_le_mul_left (q^2) (show 2≤k by omega)]
    have := (residues x y).1 ha
    omega
  have := (residues x y).2 ha hb
  have hk' : k=3 := by omega
  apply no_three hc
  rw [he,hk']
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

lemma get_prime [Fact p.Prime] (h : MinimalFailure p m)
    (hq : eligible p q) (hm : 27*q≤ m) (ht : small q x y) :
    ∃ l, l.Prime ∧ l ∣ D x y ∧ l<7*q ∧ ¬IsSquare (l:ZMod p) ∧
      ∃ k : ℕ, D x y=q*(l*k) := by
  have hp := (Fact.out : p.Prime)
  have hh : 7*q<p := by have := h.small;have := hq.1.pos;omega
  obtain ⟨_,⟨n,he⟩,hpos,hu,_⟩ := ht
  have hk : 100*D x y< m^2 := by nlinarith
  have hs : IsSquare (D x y:ZMod p) := by
    unfold D at hk ⊢
    simpa using Oriented.ten_square h hp x y (by exact_mod_cast hk)
  rw [he] at hu hpos hs
  have hq' := hq.1.pos
  have hn : n<7*q := by apply lt_of_mul_lt_mul_left _ hq'.le;nlinarith
  have hn' : 0<n := Nat.pos_of_mul_pos_left hpos
  have hz : (n:ZMod p)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hn' (hn.trans hh)
  have hn'' : ¬IsSquare (n:ZMod p) := by
    intro h'
    rw [Nat.cast_mul] at hs
    exact hq.2.2.2 (by simpa [mul_div_cancel_right₀ _ hz] using hs.div h')
  obtain ⟨l,hl,hd,hl'⟩ := Sieve.factor hn''
  refine ⟨l,hl,he ▸ dvd_mul_of_dvd_right hd _,(Nat.le_of_dvd hn' hd).trans_lt hn,hl',?_⟩
  obtain ⟨k,hk⟩ := hd
  exact ⟨k,by rw [he,hk]⟩
end FourSquareRefinement.TenSieve
