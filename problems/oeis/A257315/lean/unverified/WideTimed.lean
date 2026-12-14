import Chrono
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

def spanPower (l n d : ℕ) := l^(blockCount l n d*n+1)
def outerCut (l W A : ℕ) := ((A^l)^W)^l

structure PaidTime (hnp : ¬Perm) (l A W n d : ℕ) (I : Finset (ℕ × ℕ))
    (Z₁ : ℕ × ℕ → ℕ → ℕ) : Prop extends
    Timed ((outerCut l W A)^l) (((outerCut l W A)^l)^W) n I Z₁ where
  large : jumps W (A^l) < I.card
  dense : ∀ i ∈ I, ∀ j < n, ∀ p ∈ tags Z₁ i j,
    d*fees hnp l W (A^l) p.2 < (I.filter fun x => p ∈ tags Z₁ x j).card

lemma outer_ge (hr : Regime l B) (hw : W ≠ 0) (A : ℕ) :
    A ≤ outerCut l W A := by
  have hl := hr.1
  exact ((Nat.le_self_pow (by omega : l ≠ 0) _).trans
    (Nat.le_self_pow hw _)).trans (Nat.le_self_pow (by omega : l ≠ 0) _)

lemma span_pos (hl : 2 ≤ l) (n d : ℕ) : spanPower l n d ≠ 0 :=
  pow_ne_zero _ (by omega : l ≠ 0)

lemma paid_time (hnp : ¬Perm) (hr : Regime l B) (n d M : ℕ) :
    ∃ A ≥ M, B ≤ A ∧ ∃ I Z₁, PaidTime hnp l A (spanPower l n d) n d I Z₁ := by
  let L := blockCount l n d
  let W := spanPower l n d
  have hw : W ≠ 0 := span_pos hr.1 n d
  obtain ⟨A,hA,hmin⟩ := jumps_min W l (max M (max B (joint 2)))
  obtain ⟨ha,hb,hint⟩ := (show M ≤ A ∧ B ≤ A ∧ joint 2 ≤ A by simpa using hA)
  let Z := outerCut l W A
  let X := Z^l
  have hz : A ≤ Z := outer_ge hr hw A
  have hx : A ≤ X := hz.trans (hr.2.2.1 _ (hb.trans hz)).1
  obtain ⟨S,t₁,t₂,hs,hsize,hsw,hsep⟩ := jump_sweeps hnp (hint.trans hx) hw
  have hchoose (i : ℕ) (hi : i ∈ S) :
      ∃ f, ChronoPath X (X^W) (t₁ i) (t₂ i) (L*n) f :=
    (hsw i hi).chrono hr (hb.trans hx)
  choose! P₁ hpath using hchoose
  obtain ⟨I,hI,hc,hgood⟩ := tag_prune hnp l W (A^l) n d (chunk P₁ n)
    (Finset.card_pos.mpr hs) ((hmin Z hz).trans hsize)
  exact ⟨A,ha,hb,I,chunk P₁ n,timed_blocks hpath hsep hI,
    ((hmin Z hz).trans hsize).trans_lt hc,hgood⟩

#print axioms paid_time

lemma PaidTime.ne (h : PaidTime hnp l A W n d I Z₁) : I.Nonempty :=
  Finset.card_pos.mp ((Nat.zero_le _).trans_lt h.large)

lemma PaidTime.many (h : PaidTime hnp l A W n d I Z₁)
    {x : ℕ × ℕ} (hx : x ∈ I) (hj : j < n) :
    d*fees hnp l W (A^l) (joint (Z₁ x j)) <
      (I.filter fun z => joint (Z₁ z j) = joint (Z₁ x j)).card := by
  have hs := h.dense _ hx j hj (false,joint (Z₁ x j)) ((source_tag _).mpr rfl)
  simpa only [source_tag] using hs

lemma PaidTime.many_factor (h : PaidTime hnp l A W n d I Z₁)
    {x : ℕ × ℕ} (hx : x ∈ I) (hj : j < n) (hp : p.Prime) (hd : p ∣ a (Z₁ x j+1)) :
    d*fees hnp l W (A^l) p < (I.filter fun z => p ∣ a (Z₁ z j+1)).card := by
  have hi := (h.high x hx j hj).1.1.1
  have hg := (a_odd_and_ge_35 (Nat.le_succ_of_le hi)).2
  have hs := h.dense _ hx j hj (true,p) ((divisor_tag _).mpr
    (Nat.mem_primeFactors.mpr ⟨hp,hd,((by decide : 0 < 35).trans_le hg).ne'⟩))
  refine hs.trans_le (Finset.card_le_card ?_)
  intro z hz
  obtain ⟨hz,he⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hz,(Nat.mem_primeFactors.mp ((divisor_tag _).mp he)).2.1⟩

#print axioms PaidTime.many_factor
