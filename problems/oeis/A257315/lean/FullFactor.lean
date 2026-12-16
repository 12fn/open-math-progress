import Fourth
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

def GapThrough (b s x e : ℕ) : Prop :=
  ∀ z : ℕ, z.Prime → s ∣ z+32 → Small b (z+32) → s^x < (z+32)^e

def LinkedGap (L b n p s : ℕ) : Prop :=
  s.Prime ∧ b < s ∧ Odd s ∧ s < p ∧ p < s^(2*L) ∧ GapThrough b s (4*L+1) (2*L) ∧
  ∃ c, SquareFault p c ∧ s ∣ c ∧ p*c < s^(2*L) ∧ MissingSmall b n (p*c) s ∧
    ((s=c ∧ GapThrough b s (3*n) (n+1)) ∨
      (¬c.Prime ∧ GapThrough b c.minFac (4*n) (n+1)))

lemma ExcludedFault.link (h : ExcludedFault l b n p c)
    (hL : 2 ≤ L) (hm : ∀ x ≥ 35, Majorizes 3 x (x^L)) (hb : 35 ≤ b)
    (hn : 2*L ≤ n) (hs : s.Prime) (hd : s ∣ c) : LinkedGap L b n p s := by
  have hg := h.hit.1
  have he := h.factor_bound hm hb (by omega) hs hd
  obtain ⟨hb',hm'⟩ := h.avoid hs hd
  refine ⟨hs,hb',hs.odd_of_ne_two (by omega),
    (Nat.le_of_dvd (by omega) hd).trans_lt (h.hit.lt h.reach.1),
    (Nat.le_mul_of_pos_right _ (by omega)).trans_lt he,
    fun _ hz hdz hsm => h.long_gap hL hm hb hn hs hd hz hdz hsm,
    c,h.hit,hd,he,hm',?_⟩
  by_cases hpr : c.Prime
  · have heq := (Nat.prime_dvd_prime_iff_eq hs hpr).mp hd
    have hsq := h.hit.2.2.2.resolve_left (not_not.mpr hpr)
    refine Or.inl ⟨heq,fun z hz hd' hsm => ?_⟩
    have h3 : s^3 ≤ p*c := by rw [heq,pow_succ]; exact Nat.mul_le_mul_right _ hsq
    rw [pow_mul]
    exact (Nat.pow_le_pow_left h3 n).trans_lt (hm' z hz hd' hsm)
  exact Or.inr ⟨hpr,fun _ hz hd' hsm => h.quartic hpr hz hd' hsm⟩

open scoped Classical in
noncomputable def squareFaults (p : ℕ) :=
  (Finset.range (p+1)).filter (SquareFault p)

lemma mem_squareFaults : c ∈ squareFaults p ↔ SquareFault p c := by
  classical
  rw [squareFaults,Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h.2.1),h⟩⟩

lemma factor_collection (hL : 2 ≤ L) (hm : ∀ x ≥ 35, Majorizes 3 x (x^L))
    (hr : SquareReach l b p) (hb : 35 ≤ b) (hn : 2*L ≤ n) :
    ∃ E : Finset ℕ, (∀ s ∈ E, LinkedGap L b n p s) ∧
      (squareFaults p).card ≤ (paidFaults b n p).card + (E.card+1)^(2*L) := by
  classical
  let T := squareFaults p \ paidFaults b n p
  let E := T.biUnion Nat.primeFactors
  have hf (c : ℕ) (hc : c ∈ T) (s : ℕ) (hs : s.Prime) (hd : s ∣ c) :
      LinkedGap L b n p s := by
    obtain ⟨hc,hnc⟩ := Finset.mem_sdiff.mp hc
    have he : ExcludedFault l b n p c :=
      ⟨hr,mem_squareFaults.mp hc,fun he => hnc (paid_iff.mpr he)⟩
    exact he.link hL hm hb hn hs hd
  refine ⟨E,?_,?_⟩
  · intro s hs
    obtain ⟨c,hc,hsc⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hsc
    exact hf c hc s hpr hd
  have hsub : squareFaults p ⊆ paidFaults b n p ∪ factorWords E (2*L) := by
    intro c hc
    by_cases hreg : c ∈ paidFaults b n p
    · exact Finset.mem_union_left _ hreg
    have hct : c ∈ T := Finset.mem_sdiff.mpr ⟨hc,hreg⟩
    have hh := mem_squareFaults.mp hc
    have hc' := hh.1
    apply Finset.mem_union_right
    apply word_of_bound E hr.1.pos (by omega : 0 < 2*L) (by omega)
    · intro s hs hd
      exact ⟨Finset.mem_biUnion.mpr ⟨c,hct,Nat.mem_primeFactors.mpr ⟨hs,hd,by omega⟩⟩,
        (hf c hct s hs hd).2.2.2.2.1⟩
    exact Nat.pow_le_pow_left hh.2.1 _
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (factor_size E (2*L)) _))

#print axioms factor_collection


def FullCases (l L b n k p : ℕ) : Prop :=
  (squareFaults p).card^k < p ∨
  (∃ S : Finset ℕ, p ≤ S.card^(2*k) ∧ ∀ q ∈ S, SquareFriend l b p q) ∨
  (∃ E : Finset ℕ, p ≤ E.card^(2*k*(2*L)) ∧ ∀ s ∈ E, LinkedGap L b n p s)

lemma FullConclusion.cases (h : FullConclusion l b n (2*k) p)
    (hl : 2 ≤ l) (hL : 2 ≤ L) (hm : ∀ x ≥ 35, Majorizes 3 x (x^L))
    (hb : 35 ≤ b) (hn : 2*L ≤ n) (hp : (2*divisions l n + 2^(2*L))^(2*k) < p) :
    FullCases l L b n k p := by
  classical
  obtain ⟨hr,h⟩ := h
  obtain ⟨E,hE,hf⟩ := factor_collection hL hm hr hb hn
  by_cases he : p ≤ E.card^(2*k*(2*L))
  · exact Or.inr (Or.inr ⟨E,he,hE⟩)
  rcases h with hu|⟨S,hS,hu⟩
  · exact Or.inl (neighbor_power hr.1.one_lt (divisions_pos hl n) hp (x := 1)
      (by simpa using hr.1.one_lt) (lt_of_not_ge he) (Or.inl hu) hf)
  by_cases hs : p ≤ S.card^(2*k)
  · exact Or.inr (Or.inl ⟨S,hs,hS⟩)
  exact Or.inl (neighbor_power hr.1.one_lt (divisions_pos hl n) hp
    (lt_of_not_ge hs) (lt_of_not_ge he) (Or.inr hu) hf)

theorem uniform_full_cases (hnp : ¬Perm) :
    ∃ l ≥ 2, ∃ L ≥ 2, ∀ k ≥ 1, ∀ n ≥ max l (2*L), ∀ b ≥ 35,
      ∃ T, ∀ A ≥ T, ∃ p > A, p ≤ A^(rootWidth l (2*k)) ∧
        SquareReach l b p ∧ FullCases l L b n k p := by
  obtain ⟨l,hl,h⟩ := uniform_full_obstruction hnp
  obtain ⟨L,hL,hm⟩ := enlarge_power
  refine ⟨l,hl,L,hL,fun k hk n hn b hb => ?_⟩
  obtain ⟨T,hT⟩ := h (2*k) (by omega) n (by omega) b
  refine ⟨max T ((2*divisions l n + 2^(2*L))^(2*k)),fun A ha => ?_⟩
  obtain ⟨p,hp,hu,hr⟩ := hT A (by omega)
  exact ⟨p,hp,hu,hr.1,hr.cases hl hL hm hb (by omega) (by omega)⟩

#print axioms uniform_full_cases
