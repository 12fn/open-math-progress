import FixedHits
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

def LowPrice (l B K p v : ℕ) : Prop :=
  ∑ c ∈ paidBefore l p v, hitWeight l B p c < 2*K*lg l

lemma price_before (hr : Regime l B) (hp : p.Prime) (hg : B^l < p)
    (hi : 2 ≤ i) (hd : p ∣ a i) (hn : i < N) (hu : ¬Funded l K N p) :
    LowPrice l B K p (a (i+1)) :=
  (account_bounds hr hp hg hi hd hn (fun _ hc => mem_paidBefore.mp hc)).trans_lt
    (lt_of_not_ge (fun he => hu ⟨hp,he⟩))

lemma price_both (hr : Regime l B) (hs : Shared p i)
    (hg : B^l < p) (hn : i+1 < N) (hu : ¬Funded l K N p) :
    LowPrice l B K p (max (a (i+1)) (a (i+2))) := by
  rcases le_total (a (i+1)) (a (i+2)) with he|he
  · rw [max_eq_right he]
    exact price_before hr hs.2.1 hg (Nat.le_succ_of_le hs.1) hs.2.2.2 hn hu
  rw [max_eq_left he]
  exact price_before hr hs.2.1 hg hs.1 hs.2.2.1 (by omega) hu

structure FixedArc (l B K b X u p r : ℕ) : Prop where
  link : ∃ v w, JointLink l b X p r v w ∧ LowPrice l B K r w ∧
    (p = u ∨ LowPrice l B K p (max v w))
  size : p ≤ r^(branchPower l K)
  dry : Desert (branchPower l K) r

inductive FixedTrace (l B K b X u : ℕ) : ℕ → Prop
  | base : FixedTrace l B K b X u u
  | step {p r : ℕ} : FixedTrace l B K b X u p → FixedArc l B K b X u p r →
      FixedTrace l B K b X u r

def FixedRoot (l B K b X N r : ℕ) : Prop :=
  ∃ p > X^l, p.Prime ∧ (p ≤ (X^l)^l ∨ Funded l K N p) ∧ FixedTrace l B K b X p r

lemma FixedRoot.self (hp : p.Prime) (hg : X^l < p)
    (h : p ≤ (X^l)^l ∨ Funded l K N p) : FixedRoot l B K b X N p :=
  ⟨_,hg,hp,h,.base⟩

lemma BranchSetup.big_joint (h : BranchSetup l B K b D X) (hg : X^l < p) :
    B^l < p := by
  have hb := h.regime.2.1
  exact (Nat.pow_le_pow_right (by omega : 0 < B) (branch_le h.regime.1 K)).trans_lt
    ((h.power.trans h.bounds.2.1).trans_lt hg)

lemma BranchSetup.move (h : BranchSetup l B K b D X)
    (hi : JHigh (X^l) i) (hn : i+1 < N)
    (hd : Desert (branchPower l K) (joint (i+1)))
    (hu : ¬Funded l K N (joint (i+1)))
    (hback : Desert (branchPower l K) (joint i) → ¬Funded l K N (joint i) →
      FixedRoot l B K b X N (joint i)) : FixedRoot l B K b X N (joint (i+1)) := by
  have hp := joint_spec hi.1.1
  have hq := joint_spec (Nat.le_succ_of_le hi.1.1)
  have hg := (h.bounds.1.trans h.bounds.2.1).trans hi.2.2.le
  have hsize : joint i ≤ joint (i+1)^(branchPower l K) := le_of_not_gt fun hgt =>
    hu (root_by_drop h.regime hi.1 hg hn hgt).funded
  have hl := hi.link h.regime h.bounds.1 h.sealing h.big
  have he := price_before h.regime hq.2.1 (h.big_joint hi.2.2) hq.1 hq.2.2.1 hn hu
  by_cases hf : Funded l K N (joint i)
  · exact ⟨_,hi.2.1,hp.2.1,Or.inr hf,.step .base ⟨⟨_,_,hl,he,Or.inl rfl⟩,hsize,hd⟩⟩
  have hprev : Desert (branchPower l K) (joint i) := by
    intro c hc hc' hpr
    have hcl := (Nat.pow_le_pow_iff_left (by have := branch_lt h.regime.1 K; omega :
      branchPower l K ≠ 0)).mp (hc'.trans hsize)
    have hx := (a_odd_and_ge_35 hq.1).2
    have hprod := (Nat.mul_le_mul_left (joint i) hcl).trans
      (Nat.le_of_dvd ((by decide : 0 < 35).trans_le hx) hi.1.product)
    exact hf (root_by_success h.regime hp.1 hp.2.1 hp.2.2.1
      ((h.power.trans h.bounds.2.1).trans_lt hi.2.1) hc hpr hc' hprod hn).funded
  obtain ⟨p,hp',hppr,hstop,hpback⟩ := hback hprev hf
  have hh := price_both h.regime hp (h.big_joint hi.2.1) hn hf
  exact ⟨p,hp',hppr,hstop,.step hpback ⟨⟨_,_,hl,he,Or.inr hh⟩,hsize,hd⟩⟩
#print axioms BranchSetup.move

lemma BranchSetup.route (h : BranchSetup l B K b D X)
    (hi : 2 ≤ i) (hn : i < N) (hg : X^l < joint i)
    (hd : Desert (branchPower l K) (joint i)) (hu : ¬Funded l K N (joint i)) :
    FixedRoot l B K b X N (joint i) := by
  induction i, hi using Nat.le_induction with
  | base => exact (hg.not_ge (h.init.trans h.bounds.2.1)).elim
  | succ i hi ih =>
    have hq := joint_spec (Nat.le_succ_of_le hi)
    have hp := joint_spec hi
    by_cases hne : joint i = joint (i+1)
    · rw [← hne] at hg hd hu ⊢
      exact ih (by omega) hg hd hu
    by_cases hgt : X^l < joint i
    · exact h.move ⟨⟨hi,hne⟩,hgt,hg⟩ hn hd hu (ih (by omega) hgt)
    have hb := h.bounds.1.trans h.bounds.2.1
    have hx := (a_odd_and_ge_35 hq.1).2
    have hle := Nat.le_of_dvd ((by decide : 0 < 35).trans_le hx) hq.2.2.1
    exact FixedRoot.self hq.2.1 hg (Or.inl (hle.trans ((h.regime.2.2.1 _ hb).2 i hi _
      hp.2.1 hp.2.2.1 (le_of_not_gt hgt))))

def FixedTarget (l B K b X p r : ℕ) : Prop :=
  FixedTrace l B K b X p r ∧ (p = r ∨ ScarceTerminal l B K r)

def FixedCover (l B K b X N r : ℕ) : Prop :=
  ∃ p > X^l, p.Prime ∧ (p ≤ (X^l)^l ∨ Funded l K N p) ∧ FixedTarget l B K b X p r

lemma BranchSetup.cover (h : BranchSetup l B K b D X)
    (hi : 3 ≤ i) (hn : i+1 < N) (hg : X^l < joint i)
    (hgain : 0 < gain i) : FixedCover l B K b X N (joint i) := by
  by_cases hf : Funded l K N (joint i)
  · exact ⟨_,hg,hf.1,Or.inr hf,.base,Or.inl rfl⟩
  have hh := scarce_gain h.regime hi ((h.power.trans h.bounds.2.1).trans_lt hg) hgain hn hf
  obtain ⟨p,hp,hpr,hfund,htrace⟩ := h.route (by omega : 2 ≤ i) (by omega) hg hh.desert hf
  exact ⟨p,hp,hpr,hfund,htrace,Or.inr hh⟩

#print axioms BranchSetup.cover

def FixedBound (l B K b X : ℕ) := ∀ p > X^l, p.Prime → ∀ S : Finset ℕ,
  (∀ r ∈ S, FixedTarget l B K b X p r) → S.card ≤ K

lemma FixedBound.sum (h : FixedBound l B K b X)
    (hs : ∀ r ∈ S, FixedCover l B K b X N r) :
    (∑ _r ∈ S, lg l) ≤ ((X^l)^l+1:ℕ)*(K*lg l) + ∑ k ∈ Finset.range N, loss k := by
  choose! f hf using hs
  let T := S.image f
  let g := fun p => ∑ _r ∈ S.filter (fun r => f r = p), lg l
  have ht (p) (hp : p ∈ T) : X^l < p ∧ p.Prime ∧ (p ≤ (X^l)^l ∨ Funded l K N p) := by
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
  exact funded_roots (fun p hp => (ht p hp).2.2) hg

#print axioms FixedBound.sum

lemma BranchSetup.fixed_impossible (h : BranchSetup l B K b D X) (hnp : ¬Perm)
    (hbound : FixedBound l B K b X) : False := by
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
    exact h.cover hi3 (by omega) hg' hg''))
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

def FixedTest (l B : ℕ) := ∀ K b : ℕ, ∃ U, ∀ X ≥ U,
  ∃ p > X^l, p.Prime ∧ ∃ S : Finset ℕ, K < S.card ∧ ∀ r ∈ S, FixedTarget l B K b X p r

theorem fixed_test (hnp : ¬Perm) (hr : Regime l B) : FixedTest l B := by
  intro K b
  obtain ⟨D,hs⟩ := seal_exists hnp b
  refine ⟨max D (max (B^(branchPower l K)) (joint 2)),fun X hx => ?_⟩
  have hh : BranchSetup l B K b D X := ⟨hr,hs,by omega,by omega,by omega⟩
  by_contra! hn
  exact hh.fixed_impossible hnp (fun p hp hpr S hS => le_of_not_gt fun hgt =>
    by obtain ⟨r,hr',hn'⟩ := hn p hp hpr S hgt; exact hn' (hS r hr'))

#print axioms fixed_test
