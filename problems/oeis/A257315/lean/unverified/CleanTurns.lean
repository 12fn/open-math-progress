import CellPack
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

lemma pure_by_usage (h : AllUsedPure A R₁ p) (hi : Shared p i)
    (hr : r.Prime) (hne : p ≠ r) (he : a (i+1) = p*r)
    (hp : A < p) (hb : p ≤ R₁) (hu : A < r) (hv : r ≤ R₁) :
    PureEdge A R₁ p r := by
  refine ⟨hi.2.1,hr,hne,?_,hp,hb,hu,hv,?_⟩
  · rw [← he]
    exact sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos _))
  intro c hc hcr hpr
  have heq : p*c-32+32 = p*c := by have := hpr.two_le; omega
  obtain ⟨k,hk,hke⟩ := saturated_incl hi.1 hi.2.1 hi.2.2.1 hpr
    (by rw [heq]; exact dvd_mul_right _ _) (by rw [heq,he]; exact Nat.mul_le_mul_left _ hcr)
  exact h c hc (hcr.trans hv) ⟨k,hk,hke.trans heq⟩

lemma SweepBand.clean_change (h : SweepBand F C A X Y R₁ K) (w : Ramp joint F C)
    (he : 1 ≤ e) (hp : ∀ x, F x ^ e ≤ x^(e+1))
    (s : CutWalk X Y U t u) (hi : t < i) (hi' : i < u)
    (hne : joint i ≠ joint (i+1)) (hc : joint i ∉ badPrimes F A X Y R₁) :
    PureEdge A R₁ (joint i) (joint (i+1)) := by
  have hj := joint_spec (s.start.trans hi.le)
  obtain ⟨hl,hu⟩ := s.mid _ hi hi'
  obtain ⟨_,ha,hxy,hy⟩ := h.ax w
  have hd := (h.simple w he hp s.toSweep hi hi').product ⟨hj.1,hne⟩
  have hca := (Nat.le_self_pow (by decide : 4 ≠ 0) C).trans h.base
  have hh := w.bound Y (hca.trans (ha.trans hxy))
    i hj.1 _ hj.2.1 hj.2.2.1 hu
  rw [hd] at hh
  exact pure_by_usage (h.all_pure w he hp hl hu hj.2.1 hc) hj
    (joint_spec (Nat.le_succ_of_le hj.1)).2.1 hne hd (ha.trans_lt hl) (hu.trans hy)
    (ha.trans_lt (s.toSweep.above hxy (by omega) hi'))
    ((Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hh)).trans h.ceiling)

structure CleanPair (A R₁ V U W q r s : ℕ) : Prop where
  first : PureEdge A R₁ q r
  second : PureEdge A R₁ r s
  distinct : q ≠ s
  start : V < q
  low : q ≤ U
  high : U < r
  stop : r ≤ W

def DirectSet (A R₁ V U W K : ℕ) : Prop :=
  ∃ (S : Finset ℕ) (f g Q : ℕ → ℕ), K < 4*S.card ∧
    (∀ z ∈ S, CleanPair A R₁ V U W (f z) (g z) (Q z)) ∧
    ∀ i ∈ S, ∀ j ∈ S, i < j →
      f i*g i ≠ f j*g j ∧ f i*g i ≠ g j*Q j ∧
      g i*Q i ≠ f j*g j ∧ g i*Q i ≠ g j*Q j

#print axioms SweepBand.clean_change

lemma Turns.project (h : Turns X Y U (badPrimes F A X Y R₁) S t₁ t₂ f)
    (hb : SweepBand F C A X Y R₁ K) (w : Ramp joint F C)
    (he : 1 ≤ e) (hp : ∀ x, F x ^ e ≤ x^(e+1))
    (w' : Ramp joint H₁ B) (hv : B ≤ V) (hv' : H₁ V ≤ U)
    (hc : K < 4*S.card) : DirectSet A R₁ V U (H₁ U) K := by
  have hn (z : ℕ) (hz : z ∈ S) := (h.walk z hz).next (h.step z hz).1
    (h.step z hz).2.1 (h.step z hz).2.2.up
  choose! m hm using hn
  have hw (z : ℕ) (hz : z ∈ S) :
      a (f z+1) = joint (f z)*joint (f z+1) ∧
      a (m z+1) = joint (f z+1)*joint (m z+1) := by
    obtain ⟨hi,_,hu⟩ := h.step z hz
    obtain ⟨hlt,hstop,hj,hne⟩ := hm z hz
    exact ⟨hu.up.2.2.2,by rw [← hj]; exact (h.walk z hz).prod _ (hi.trans hlt).le hstop hne⟩
  refine ⟨S,fun z => joint (f z),fun z => joint (f z+1),fun z => joint (m z+1),hc,?_,?_⟩
  · intro z hz
    dsimp only
    obtain ⟨hi,hi',hu⟩ := h.step z hz
    obtain ⟨hlt,hstop,hj,hne⟩ := hm z hz
    obtain ⟨h1,h2,_⟩ := hu.up.range w' hv hv'
    refine ⟨hb.clean_change w he hp (h.walk _ hz) hi hi'
      (hu.up.2.1.trans_lt hu.up.2.2.1).ne hu.source,?_,?_,h1,hu.up.2.1,hu.up.2.2.1,h2⟩
    · rw [← hj]
      exact hb.clean_change w he hp (h.walk _ hz) (hi.trans hlt) hstop hne
        (by rw [hj]; exact hu.dest)
    intro heq
    apply a_ne_of_lt (Nat.succ_pos (f z)) (Nat.succ_lt_succ hlt)
    rw [(hw z hz).1,(hw z hz).2,heq,mul_comm]
  intro i hi j hj hij
  dsimp only
  obtain ⟨hi1,hi2,_,_⟩ := hm i hi
  obtain ⟨hj1,_,_,_⟩ := hm j hj
  have hj2 := (h.step _ hj).1
  have hsep := h.sep _ hi _ hj hij
  rw [← (hw i hi).1,← (hw i hi).2,← (hw j hj).1,← (hw j hj).2]
  exact ⟨a_ne_of_lt (Nat.succ_pos _) (by omega),a_ne_of_lt (Nat.succ_pos _) (by omega),
    a_ne_of_lt (Nat.succ_pos _) (by omega),a_ne_of_lt (Nat.succ_pos _) (by omega)⟩

#print axioms Turns.project
