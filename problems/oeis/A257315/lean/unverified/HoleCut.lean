import PrimeInterval
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}
variable {F G H₁ J₁ : ℕ → ℕ} {R₁ : ℕ}
variable {Q T : ℕ → ℕ} {P : ℕ → ℕ → Prop}
variable {S : Finset ℕ} {H₂ : ℕ → ℕ}
variable {f g : ℕ → ℕ} {t₁ t₂ : ℕ → ℕ} {marks : ℕ → ℕ → ℕ}
variable {I : Finset (ℕ × ℕ)} {Z₁ : ℕ × ℕ → ℕ → ℕ} {P₁ : ℕ → ℕ → ℕ}
variable {E T₁ : Finset ℕ} {a₁ a₂ a₃ a₄ : ℕ}
variable {P₂ Q₂ X₂ Y₂ : ℕ → ℕ}

lemma CutResult.edge (ha : A ≤ V) (h : CutResult A R₁ V U W K d) :
    ∃ p r s : ℕ, PureEdge A R₁ p r ∧ V < p ∧ p ≤ U ∧ U < r ∧ r ≤ W ∧
      s.Prime ∧ s ≠ p ∧ (r*s-32).Prime ∧ A < s ∧ s ≤ R₁ := by
  rcases h with ⟨S,f,g,Q,hc,hh,_⟩|⟨S,f,g,Q,T,w,h⟩
  · obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have he := hh i hi
    exact ⟨_,_,_,he.first,he.start,he.low,he.high,he.stop,he.second.target,
      he.distinct.symm,he.second.product,he.second.dst,he.second.top⟩
  obtain ⟨i,hi⟩ := h.positive
  have he := h.hit i hi
  refine ⟨_,_,_,he.clean,he.lower.1,he.lower.2.1,he.upper.1,he.upper.2.1,he.loPrime,
    he.distinct.1.symm,he.middle,?_,?_⟩
  · have hh := he.lower.2.2.1
    exact ha.trans_lt hh
  exact he.lower.2.2.2.trans (he.upper.1.le.trans he.clean.top)

structure HolePair (k p r s : ℕ) : Prop where
  left : p.Prime
  right : r.Prime
  third : s.Prime
  increasing : p < r
  separate : s ≠ p
  first : (p*r-32).Prime
  second : (r*s-32).Prime
  wide : p < 4^(r-p)
  narrow : r^k < p^(k+1)
  lower : r^k < s^(k+1)
  upper : s^k < p^(k+1)
  test : ∀ c ≥ 2, c ≤ r → (p*c-32).Prime → c.Prime ∧ r^k < c^(k+1)

lemma CutBand.hole (h : CutBand k d b m n A L Z R₁ K F) (hb : 3 ≤ b)
    (hm : 6*b ≤ m) (hl : 648^(2*b) ≤ L) :
    ∃ p > L, ∃ r s, HolePair k p r s := by
  have ha := h.base.trans h.lower
  have hv := h.grows L
  obtain ⟨U,hu,hup,hole⟩ := even_hole (show 4 ≤ F L by omega)
  have hz := h.fit_multiple hb hm (by decide : 1 ≤ 18) hl hup
  obtain ⟨p,r,s,he,hp,hpu,hr,_,hs,hne,hrs,hs',hs''⟩ :=
    CutResult.edge h.lower (h.cuts L le_rfl U hu hz)
  have hh (x y : ℕ) (hx : x ≤ R₁) (hy : A < y) : x^k < y^(k+1) :=
    ((Nat.pow_le_pow_left hx k).trans h.narrow).trans_lt
      (Nat.pow_lt_pow_left hy (Nat.succ_ne_zero _))
  exact ⟨p,hp,r,s,he.source,he.target,hs,hpu.trans_lt hr,hne,he.product,hrs,
    (hpu.trans_lt (hole r hr he.target)).trans_le (Nat.pow_le_pow_right (by decide) (by omega)),
    hh _ _ he.top he.lo,hh _ _ he.top hs',hh _ _ hs'' he.lo,
    fun c hc hcr hpr => ⟨(he.test c hc hcr hpr).2,hh _ _ he.top (he.test c hc hcr hpr).1⟩⟩
#print axioms CutBand.hole

def HoleTest (k : ℕ) : Prop := ∀ D, ∃ p > D, ∃ r s, HolePair k p r s

lemma OneCut.holes (h : OneCut k) : HoleTest k := by
  obtain ⟨b,hb,ht⟩ := h
  intro D
  obtain ⟨m,hm,A,ha,L,Z,R₁,F,hc,_⟩ := ht (6*b) (max D (648^(2*b)))
  obtain ⟨p,hp,r,s,hh⟩ := hc.hole hb hm (by have := hc.lower; omega)
  exact ⟨p,by have := hc.lower; omega,r,s,hh⟩

lemma GradedCuts.holes (h : GradedCuts k d) : HoleTest k := by
  obtain ⟨b,hb,ht⟩ := h
  intro D
  obtain ⟨m,hm,A,ha,L,Z,R₁,K,F,_,hc⟩ := ht (6*b) 0 (max D (648^(2*b)))
  obtain ⟨p,hp,r,s,hh⟩ := hc.hole hb hm (by have := hc.lower; omega)
  exact ⟨p,by have := hc.lower; omega,r,s,hh⟩

theorem hole_alternative (hnp : ¬Perm) :
    ControlFailure ∨ ∀ k ≥ 4, HoleTest k := by
  rcases cut_alternative hnp with h|h
  · exact .inl h
  refine .inr (fun k hk => ?_)
  rcases h k hk with ⟨h,_⟩|h
  · exact h.holes
  exact (h 1).holes
#print axioms hole_alternative
