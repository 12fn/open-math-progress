import PhaseWalk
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
variable {w : ℕ → ℝ}

lemma marker_sum (hl : 2 ≤ l) (hk : 1 ≤ K)
    (h : S ⊆ markers l K N) (hw : ∀ p ∈ S, w p ≤ K*lg l) :
    4*∑ p ∈ S, w p ≤ variationTo N := by
  have hh := (Finset.card_le_card h).trans (markers_size hl hk _)
  have hb := Finset.sum_le_sum hw
  rw [Finset.sum_const,nsmul_eq_mul] at hb
  have hp := width_pos hl hk
  calc
    _ ≤ 4*(S.card*(K*lg l)) := by linarith
    _ = S.card * phaseWidth l K := by unfold phaseWidth; ring
    _ ≤ (phaseNo l K N : ℝ) * phaseWidth l K :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hh) hp.le
    _ ≤ _ := (phase_bounds hl hk _).1

lemma stop_sum (hl : 2 ≤ l) (hk : 1 ≤ K)
    (h : ∀ p ∈ S, StopHere l K X N p)
    (hw : ∀ p ∈ S, w p ≤ K*lg l) :
    4*∑ p ∈ S, w p ≤ ((X^l)^l+1:ℕ)*phaseWidth l K +
      (∑ k ∈ Finset.range (N+1), loss k) + variationTo N := by
  have hm := marker_sum hl hk (w := w) (S := S.filter fun p => p ∈ markers l K N)
    (fun _ hp => (Finset.mem_filter.mp hp).2) (fun p hp => hw p (Finset.mem_filter.mp hp).1)
  let T := S.filter fun p => p ∉ markers l K N
  have hh : ∀ p ∈ T, p ≤ (X^l)^l ∨ Funded l (4*K) (N+1) p := by
    intro p hp
    obtain ⟨hp,hne⟩ := Finset.mem_filter.mp hp
    exact (h p hp).imp_right fun hh => hh.resolve_left hne
  have hb := funded_roots hh (w := fun p => 4*w p) (by
    intro p hp
    have ht := hw p (Finset.mem_filter.mp hp).1
    push_cast; linarith)
  rw [← Finset.mul_sum] at hb
  have he : (↑(4*K:ℕ):ℝ)*lg l = phaseWidth l K := by unfold phaseWidth;push_cast;rfl
  rw [he] at hb
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p ∈ markers l K N) w]
  unfold T at hb
  linarith

#print axioms stop_sum

def PhaseBound (l B K b X : ℕ) := ∀ p > X^l, p.Prime → ∀ S : Finset ℕ,
  (∀ r ∈ S, PhaseTarget l B K b X p r) → S.card ≤ K

lemma PhaseBound.sum (h : PhaseBound l B K b X) (hl : 2 ≤ l) (hk : 1 ≤ K)
    (hs : ∀ r ∈ S, PhaseCover l B K b X N r) :
    4*(∑ _r ∈ S, lg l) ≤ ((X^l)^l+1:ℕ)*phaseWidth l K +
      (∑ k ∈ Finset.range (N+1), loss k) + variationTo N := by
  choose! f hf using hs
  let T := S.image f
  let g := fun p => ∑ _r ∈ S.filter (fun r => f r = p), lg l
  have ht (p) (hp : p ∈ T) : X^l < p ∧ p.Prime ∧ StopHere l K X N p := by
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
  exact stop_sum hl hk (fun p hp => (ht p hp).2.2) hg

#print axioms PhaseBound.sum

lemma BranchSetup.phase_impossible (h : BranchSetup l B (4*K) b D X) (hnp : ¬Perm)
    (hk : 1 ≤ K) (hbound : PhaseBound l B K b X) : False := by
  classical
  obtain ⟨M,hM,ht⟩ := tail hnp (X^l)
  let L := M+1
  let C := height (adjusted 0) + (4*(∑ i ∈ Finset.range L, gain i) +
    ((X^l)^l+1:ℕ)*phaseWidth l K + 4*Real.log l)/3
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
  have htot := (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 4)).trans (hbound.sum h.regime.1 hk (N := N) (by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    have hin := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    obtain ⟨hi3,hg',hg''⟩ := hs _ hi
    exact h.phase_cover hk hi3 hin hg' hg''))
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
  unfold variationTo at htot
  have hL := Finset.sum_nonneg (s := Finset.range (N+1)) (fun i _ => loss_nonneg i)
  rw [Finset.sum_range_succ gain N,← Finset.sum_filter_add_sum_filter_not (Finset.range N)
    (fun i => L ≤ i ∧ 0 < gain i) gain] at hh htot
  unfold C at hg
  linarith

def PhaseTest (l B : ℕ) := ∀ K b : ℕ, 1 ≤ K → ∃ U, ∀ X ≥ U,
  ∃ p > X^l, p.Prime ∧ ∃ S : Finset ℕ, K < S.card ∧ ∀ r ∈ S, PhaseTarget l B K b X p r

theorem phase_test (hnp : ¬Perm) (hr : Regime l B) : PhaseTest l B := by
  intro K b hk
  obtain ⟨D,hs⟩ := seal_exists hnp b
  refine ⟨max D (max (B^(branchPower l (4*K))) (joint 2)),fun X hx => ?_⟩
  have hh : BranchSetup l B (4*K) b D X := ⟨hr,hs,by omega,by omega,by omega⟩
  by_contra! hn
  exact hh.phase_impossible hnp hk (fun p hp hpr S hS => le_of_not_gt fun hgt =>
    by obtain ⟨r,hr',hn'⟩ := hn p hp hpr S hgt; exact hn' (hS r hr'))

#print axioms phase_test
