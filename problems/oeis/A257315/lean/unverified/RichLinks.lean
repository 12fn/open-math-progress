import WideTimed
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
variable {P₂ E₂ D₂ : ℕ × ℕ → ℕ → ℕ}
variable {hnp : ¬Perm}

structure RichLinks (l b A W n d : ℕ) (I : Finset (ℕ × ℕ))
    (Z₁ P₂ E₂ D₂ : ℕ × ℕ → ℕ → ℕ) (f : ℕ → ℕ) : Prop where
  pos : I.Nonempty
  simple : ∀ x ∈ I, Set.InjOn (P₂ x) (Set.Iic n)
  vertex : ∀ x ∈ I, ∀ j ≤ n, (outerCut l W A)^l < P₂ x j ∧
    P₂ x j ≤ ((outerCut l W A)^l)^W
  time : ∀ x ∈ I, ∀ j < n, Z₁ x j < Z₁ x (j+1)
  unique : ∀ x ∈ I, ∀ y ∈ I, ∀ i < n, ∀ j < n, Z₁ x i = Z₁ y j → x = y ∧ i = j
  order : ∀ x ∈ I, ∀ y ∈ I, ∀ i < n, ∀ j < n, Z₁ x i < Z₁ y j →
    JointOrder (P₂ x i) (E₂ x i) (D₂ x i) (E₂ y j) (D₂ y j)
  edge : ∀ x ∈ I, ∀ j < n,
    JointLink l b (outerCut l W A) (P₂ x j) (P₂ x (j+1)) (E₂ x j) (D₂ x j)
  bound : ∀ x ∈ I, ∀ j < n, max (E₂ x j) (D₂ x j) ≤ ((outerCut l W A)^l)^W
  fee : ∀ x ∈ I, ∀ j < n, (smallSet A (P₂ x j) (max (E₂ x j) (D₂ x j))).card ≤ f (P₂ x j)
  factors : ∀ x ∈ I, ∀ j < n, ∀ p : ℕ, p.Prime → p ∣ E₂ x j →
    (smallSet A p (D₂ x j)).card ≤ f p
  many : ∀ x ∈ I, ∀ j < n, d*f (P₂ x j) < (I.filter fun z => P₂ z j = P₂ x j).card
  divisors : ∀ x ∈ I, ∀ j < n, ∀ p : ℕ, p.Prime → p ∣ E₂ x j →
    d*f p < (I.filter fun z => p ∣ E₂ z j).card

lemma PaidTime.rich (h : PaidTime hnp l A W n d I Z₁)
    (hr : Regime l B) (ha : B ≤ A) (hw : W ≠ 0)
    (hs : Sealed b D) (hd : D ≤ A) :
    RichLinks l b A W n d I Z₁ (fun x => joint ∘ Z₁ x)
      (fun x j => a (Z₁ x j+1)) (fun x j => a (Z₁ x j+2)) (fees hnp l W (A^l)) := by
  have hz := outer_ge hr hw A
  have he (x) (hx : x ∈ I) (j) (hj : j < n) :=
    (h.high x hx j hj).1.link hr (ha.trans hz) hs (hd.trans hz)
  refine ⟨h.ne,h.simple,h.vertex,fun x hx j hj => (h.step x hx j hj).1,h.unique,
    fun x hx _ _ i hi _ _ hlt => joint_order (h.high x hx i hi).1.1.1 hlt,?_,
    fun x hx j hj => (h.high x hx j hj).2.2,?_,?_,
    fun _ hx _ hj => h.many hx hj,fun _ hx _ hj _ hp hd => h.many_factor hx hj hp hd⟩
  · intro x hx j hj
    simp only [Function.comp_apply,← (h.step x hx j hj).2]
    exact he x hx j hj
  · intro x hx j hj
    have hhi := (h.high x hx j hj).1
    exact pair_fee hnp hr ha hw (joint_spec hhi.1.1)
      ((hr.2.2.1 _ (ha.trans hz)).1.trans_lt hhi.2.1)
  · intro x hx j hj p hp hpd
    exact small_fee hnp hr ha hw (Nat.le_succ_of_le (h.high x hx j hj).1.1.1)
      hp hpd ((he x hx j hj).factors p hp hpd).1

def LinkFamilies (l : ℕ) : Prop :=
  ∀ b n d M : ℕ, ∃ A ≥ M, ∃ I Z₁ P₂ E₂ D₂ f, RichLinks l b A (spanPower l n d) n d I Z₁ P₂ E₂ D₂ f

lemma link_families (hnp : ¬Perm) (hr : Regime l B) : LinkFamilies l := by
  intro b n d M
  obtain ⟨D,hs⟩ := seal_exists hnp b
  obtain ⟨A,ha,hb,I,Z₁,h⟩ := paid_time hnp hr n d (max M D)
  exact ⟨A,(max_le_iff.mp ha).1,_,_,_,_,_,_,h.rich hr hb (span_pos hr.1 _ _) hs
    (max_le_iff.mp ha).2⟩

#print axioms link_families
