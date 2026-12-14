import BranchSum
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

structure BranchEdge (l K b X p r : ℕ) : Prop where
  link : ∃ v w, JointLink l b X p r v w
  size : p ≤ r^(branchPower l K)
  dry : Desert (branchPower l K) r

inductive BranchReach (l K b X p : ℕ) : ℕ → Prop
  | base : BranchReach l K b X p p
  | step {q r : ℕ} : BranchReach l K b X p q → BranchEdge l K b X q r →
      BranchReach l K b X p r

structure BranchSetup (l B K b D X : ℕ) : Prop where
  regime : Regime l B
  sealing : Sealed b D
  big : D ≤ X
  power : B^(branchPower l K) ≤ X
  init : joint 2 ≤ X

lemma BranchSetup.bounds (h : BranchSetup l B K b D X) :
    B ≤ X ∧ X ≤ X^l ∧ X^l ≤ (X^l)^l := by
  have hl := h.regime.1
  have he := branch_le hl K
  exact ⟨(Nat.le_self_pow (by omega) B).trans h.power,
    Nat.le_self_pow (by omega) _,Nat.le_self_pow (by omega) _⟩

def Anchored (l K b X N r : ℕ) : Prop :=
  ∃ p > X^l, p.Prime ∧ (p ≤ (X^l)^l ∨ RootPayment l K N p) ∧ BranchReach l K b X p r

lemma BranchSetup.stop (_h : BranchSetup l B K b D X) (hi : 2 ≤ i)
    (hg : X^l < joint i) (hp : joint i ≤ (X^l)^l ∨ RootPayment l K N (joint i)) :
    Anchored l K b X N (joint i) :=
  ⟨_,hg,(joint_spec hi).2.1,hp,.base⟩

lemma Anchored.extend (h : Anchored l K b X N p) (he : BranchEdge l K b X p r) :
    Anchored l K b X N r := by
  obtain ⟨s,hs,hpr,hh,hr⟩ := h
  exact ⟨s,hs,hpr,hh,.step hr he⟩

lemma BranchSetup.back (h : BranchSetup l B K b D X)
    (hi : 2 ≤ i) (hn : i < N) (hg : X^l < joint i)
    (hd : Desert (branchPower l K) (joint i)) :
    Anchored l K b X N (joint i) := by
  induction i, hi using Nat.le_induction with
  | base => exact (hg.not_ge (h.init.trans h.bounds.2.1)).elim
  | succ i hi ih =>
    have hq := joint_spec (Nat.le_succ_of_le hi)
    have hp := joint_spec hi
    have hb := h.bounds.1.trans h.bounds.2.1
    have hx := (a_odd_and_ge_35 hq.1).2
    have hle := Nat.le_of_dvd ((by decide : 0 < 35).trans_le hx) hq.2.2.1
    by_cases hne : joint i = joint (i+1)
    · rw [← hne] at hg hd ⊢
      exact ih (by omega) hg hd
    have hj : JChange i := ⟨hi,hne⟩
    by_cases hgt : X^l < joint i
    · rcases le_or_gt (joint i) (joint (i+1)^(branchPower l K)) with hsize|hsize
      · have high : JHigh (X^l) i := ⟨hj,hgt,hg⟩
        have he : BranchEdge l K b X (joint i) (joint (i+1)) :=
          ⟨⟨_,_,high.link h.regime h.bounds.1 h.sealing h.big⟩,hsize,hd⟩
        refine Anchored.extend ?_ he
        by_cases hprev : Desert (branchPower l K) (joint i)
        · exact ih (by omega) hgt hprev
        unfold Desert at hprev
        push Not at hprev
        obtain ⟨c,hc,hc',hpr⟩ := hprev
        have hl := h.regime.1
        have he' := branch_le hl K
        have hcl := (Nat.pow_le_pow_iff_left (by omega : branchPower l K ≠ 0)).mp
          (hc'.trans hsize)
        have hprod := (Nat.mul_le_mul_left (joint i) hcl).trans
          (Nat.le_of_dvd ((by decide : 0 < 35).trans_le hx) hj.product)
        exact h.stop hi hgt (Or.inr (root_by_success h.regime hi hp.2.1 hp.2.2.1
          ((h.power.trans h.bounds.2.1).trans_lt hgt) hc hpr hc' hprod hn))
      exact h.stop hq.1 hg (Or.inr (root_by_drop h.regime hj (hb.trans hg.le) hn hsize))
    exact h.stop hq.1 hg (Or.inl (hle.trans ((h.regime.2.2.1 _ hb).2 i hi _
      hp.2.1 hp.2.2.1 (le_of_not_gt hgt))))

#print axioms BranchSetup.back

lemma BranchSetup.anchor (h : BranchSetup l B K b D X)
    (hi : 3 ≤ i) (hn : i+1 < N) (hg : X^l < joint i)
    (hgain : 0 < gain i) : Anchored l K b X N (joint i) := by
  by_cases hd : Desert (branchPower l K) (joint i)
  · exact h.back (by omega) (by omega) hg hd
  exact h.stop (by omega) hg (Or.inr (root_by_gain h.regime hi hn
    ((h.power.trans h.bounds.2.1).trans_lt hg) hgain hd))

def BranchBound (l K b X : ℕ) := ∀ p > X^l, p.Prime → ∀ S : Finset ℕ,
  (∀ r ∈ S, BranchReach l K b X p r) → S.card ≤ K

lemma BranchBound.sum (h : BranchBound l K b X)
    (hs : ∀ r ∈ S, Anchored l K b X N r) :
    (∑ _r ∈ S, lg l) ≤ ((X^l)^l+1:ℕ)*(K*lg l) + ∑ k ∈ Finset.range N, loss k := by
  choose! f hf using hs
  let T := S.image f
  let g := fun p => ∑ _r ∈ S.filter (fun r => f r = p), lg l
  have ht (p) (hp : p ∈ T) : X^l < p ∧ p.Prime ∧ (p ≤ (X^l)^l ∨ RootPayment l K N p) := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨(hf i hi).1,(hf i hi).2.1,(hf i hi).2.2.1⟩
  have hg : ∀ p ∈ T, g p ≤ K*lg l := by
    intro p hp
    have hsize := h p (ht p hp).1 (ht p hp).2.1 (S.filter fun r => f r = p) (by
      intro r hr
      obtain ⟨hr',he⟩ := Finset.mem_filter.mp hr
      exact he ▸ (hf r hr').2.2.2)
    unfold g
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) (Real.log_natCast_nonneg _)
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := T) (g := f)
    (fun i hi => Finset.mem_image_of_mem f hi) (fun _ => lg l)]
  exact sum_roots (fun p hp => (ht p hp).2.2) hg

#print axioms BranchBound.sum

lemma BranchSetup.impossible (h : BranchSetup l B K b D X) (hnp : ¬Perm)
    (hbound : BranchBound l K b X) : False := by
  classical
  obtain ⟨M,hM,ht⟩ := tail hnp (X^l)
  let L := M+1
  let C := height (adjusted 0) + (∑ i ∈ Finset.range L, gain i) +
    ((X^l)^l+1:ℕ)*(K*lg l) + Real.log l
  obtain ⟨N,hN,hg⟩ := escapes_height hnp L C
  let S := (Finset.range N).filter fun i => L ≤ i ∧ 0 < gain i
  have hx : B ≤ X^l := h.bounds.1.trans h.bounds.2.1
  have hs : ∀ i ∈ S, 3 ≤ i ∧ X^l < joint i ∧ 0 < gain i := by
    intro i hi
    obtain ⟨_,hi,hgi⟩ := Finset.mem_filter.mp hi
    unfold L at hi
    have hp := joint_spec (by omega : 2 ≤ i)
    exact ⟨by omega,(ht i (by omega)).trans_le
      (Nat.minFac_le_of_dvd hp.2.1.two_le hp.2.2.1),hgi⟩
  have hsum := sum_joint_image h.regime (S := S)
    (fun i hi => ⟨(hs i hi).1,hx.trans (hs i hi).2.1.le,(hs i hi).2.2⟩)
  have htot := hsum.trans (hbound.sum (N := N+1) (by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    have hin := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    obtain ⟨hi3,hg',hg''⟩ := hs _ hi
    exact h.anchor hi3 (by omega) hg' hg''))
  have he : ∑ i ∈ (Finset.range N).filter (fun i => ¬(L ≤ i ∧ 0 < gain i)), gain i ≤
      ∑ i ∈ Finset.range L, gain i := by
    rw [Finset.sum_filter]
    apply le_trans (b := ∑ i ∈ (Finset.range N).filter (fun i => i < L), gain i)
    · rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro i hi
      have h := gain_nonneg i
      split_ifs <;> grind
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun i _ _ => gain_nonneg i)
  have hmn : M ≤ N := (Nat.le_succ _).trans hN
  have hend := gain_cap h.regime (by unfold L at hN; omega : 3 ≤ N) (hx.trans (ht N hmn).le)
  have hh := height_telescope (N+1)
  rw [Finset.sum_range_succ _ N,← Finset.sum_filter_add_sum_filter_not (Finset.range N)
    (fun i => L ≤ i ∧ 0 < gain i) gain] at hh
  unfold C at hg
  linarith

def BranchTest (l : ℕ) := ∀ K b : ℕ, ∃ U, ∀ X ≥ U,
  ∃ p > X^l, p.Prime ∧ ∃ S : Finset ℕ, K < S.card ∧ ∀ r ∈ S, BranchReach l K b X p r

theorem branch_test (hnp : ¬Perm) (hr : Regime l B) : BranchTest l := by
  intro K b
  obtain ⟨D,hs⟩ := seal_exists hnp b
  refine ⟨max D (max (B^(branchPower l K)) (joint 2)),fun X hx => ?_⟩
  have hh : BranchSetup l B K b D X := ⟨hr,hs,by omega,by omega,by omega⟩
  by_contra! hn
  exact hh.impossible hnp (fun p hp hpr S hS => le_of_not_gt fun hgt =>
    by obtain ⟨r,hr',hn'⟩ := hn p hp hpr S hgt; exact hn' (hS r hr'))

#print axioms branch_test
