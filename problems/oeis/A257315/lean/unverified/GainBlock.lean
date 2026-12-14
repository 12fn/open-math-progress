import HitLoss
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

def MajorGain (p i : ℕ) : Prop :=
  3 ≤ i ∧ 0 < gain i ∧ ¬ (a i).Prime ∧ (a i).minFac = p

lemma MajorGain.spec (h : MajorGain p i) :
    p.Prime ∧ p ∣ a i ∧ p^2 ≤ a i ∧ a i < a (i+1) ∧
    gain i = height (a (i+1)) - height (a i) := by
  obtain ⟨hi,hg,hc,rfl⟩ := h
  have ha := (a_odd_and_ge_35 (by omega : 2 ≤ i)).2
  obtain ⟨hlt,_,he⟩ := gain_spec hi hg
  rw [adjusted_eq hc] at hlt he
  exact ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,
    Nat.minFac_sq_le_self (by omega) hc,hlt,he⟩

lemma MajorGain.before (hi : MajorGain p i) (hj : MajorGain p j) (hij : i < j) :
    a (i+1) ≤ a j := by
  have := hi.1
  exact later_ge (by omega) hij hi.spec.1 hi.spec.2.1 hj.spec.2.1

lemma MajorGain.power (hi : MajorGain p i) (hr : Regime l B) (hb : B^l < p) :
    a (i+1) ≤ p^l := by
  have hp := ((hr.2.2.1 _ le_rfl).1.trans hb.le)
  have := hi.1
  exact (hr.2.2.1 _ hp).2 i (by omega) _ hi.spec.1 hi.spec.2.1 le_rfl

lemma MajorGain.sum (_hp : p.Prime) (hx : 1 < X) (hxy : X ≤ Y)
    (hs : ∀ i ∈ S, MajorGain p i ∧ X ≤ a i ∧ a (i+1) ≤ Y) :
    ∑ i ∈ S, gain i ≤ height Y - height X := by
  induction S using Finset.strongInductionOn generalizing Y with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h0|hn
    · rw [h0,Finset.sum_empty]; exact sub_nonneg.mpr (height_mono hx hxy)
    let j := S.max' hn
    have hj : j ∈ S := S.max'_mem _
    obtain ⟨hj',ha,hb⟩ := hs _ hj
    have hsum := ih (S.erase j) (Finset.erase_ssubset hj) ha (by
      intro i hi
      obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hi
      have hij := lt_of_le_of_ne (show i ≤ j from S.le_max' i hm) hne
      exact ⟨(hs _ hm).1,(hs _ hm).2.1,(hs _ hm).1.before hj' hij⟩)
    rw [← Finset.sum_erase_add _ _ hj,hj'.spec.2.2.2.2]
    have hh := height_mono ((hx.trans_le ha).trans hj'.spec.2.2.2.1) hb
    linarith

def Underpaid (l B p : ℕ) : Prop :=
  ∃ i j : ℕ, MajorGain p i ∧ MajorGain p j ∧ i ≤ j ∧
    hitTotal l B p < height (a (j+1)) - height (a i)

lemma block_paid (hp : p.Prime) (hs : ∀ i ∈ S, MajorGain p i)
    (hh : ¬Underpaid l B p) :
    ∑ i ∈ S, gain i ≤ hitTotal l B p := by
  rcases S.eq_empty_or_nonempty with h0|hn
  · rw [h0,Finset.sum_empty]; exact hitTotal_nonneg _ _ _
  let i := S.min' hn
  let j := S.max' hn
  have hi : i ∈ S := S.min'_mem _
  have hj : j ∈ S := S.max'_mem _
  have hh' (k) (hk : k ∈ S) : MajorGain p k ∧ a i ≤ a k ∧ a (k+1) ≤ a (j+1) := by
    have h := hs k hk
    refine ⟨h,?_,?_⟩
    · rcases (show i ≤ k from S.min'_le _ hk).eq_or_lt with he|hlt
      · rw [he]
      exact ((hs i hi).spec.2.2.2.1.trans_le ((hs i hi).before h hlt)).le
    rcases (show k ≤ j from S.le_max' _ hk).eq_or_lt with he|hlt
    · rw [he]
    exact (h.before (hs j hj) hlt).trans (hs j hj).spec.2.2.2.1.le
  have hx := (hs i hi).1
  have h1 := (a_odd_and_ge_35 (by omega : 2 ≤ i)).2
  refine (MajorGain.sum hp (by omega : 1 < a i)
    ((hh' j hj).2.1.trans (hs j hj).spec.2.2.2.1.le) hh').trans ?_
  exact le_of_not_gt fun he => hh ⟨i,j,hs i hi,hs j hj,S.min'_le _ hj,he⟩

#print axioms block_paid

lemma blocks_paid (hr : Regime l B) (hS : S ⊆ Finset.range N)
    (hs : ∀ i ∈ S, MajorGain (a i).minFac i ∧ B^l < (a i).minFac ∧
      ¬Underpaid l B (a i).minFac) : ∑ i ∈ S, gain i ≤ ∑ k ∈ Finset.range N, loss k := by
  let P (i : ℕ) := (a i).minFac
  let T := S.image P
  have hh p (hp : p ∈ T) : GainReach l B N p ∧ ¬Underpaid l B p := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hm,hg,hn⟩ := hs _ hi
    obtain ⟨hpr,hd,hx,hy,_⟩ := hm.spec
    exact ⟨⟨hpr,hg,i,Finset.mem_range.mp (hS hi),hm.1,hd,hx.trans hy.le⟩,hn⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := T) (g := P)
    (fun i hi => Finset.mem_image_of_mem P hi) gain]
  refine le_trans (Finset.sum_le_sum fun p hp =>
    block_paid (hh p hp).1.1 (S := S.filter fun i => P i = p) ?_ (hh p hp).2)
    (sum_hitTotal hr (fun p hp => (hh p hp).1))
  intro i hi
  obtain ⟨hmem,rfl⟩ := Finset.mem_filter.mp hi
  exact (hs _ hmem).1

def PrimeGain (p i : ℕ) := 3 ≤ i ∧ 0 < gain i ∧ (a i).Prime ∧ a i = p

lemma gain_cases (hnp : ¬Perm) (hr : Regime l B) (M : ℕ) :
    ∃ p, M < p ∧ B^l < p ∧ ((∃ i, PrimeGain p i) ∨ Underpaid l B p) := by
  classical
  by_contra! hn
  obtain ⟨K,hK,ht⟩ := tail hnp (max M (B^l))
  let L := K+3
  let D := height (adjusted 0) + ∑ i ∈ Finset.range L, gain i
  obtain ⟨N,hN,hg⟩ := escapes_height hnp L D
  let S := (Finset.range (N+1)).filter fun i => L ≤ i ∧ 0 < gain i
  have hs : ∀ i ∈ S, MajorGain (a i).minFac i ∧ B^l < (a i).minFac ∧
      ¬Underpaid l B (a i).minFac := by
    intro i hi
    obtain ⟨_,hi,hgi⟩ := Finset.mem_filter.mp hi
    unfold L at hi
    have hh := ht i (by omega)
    have h1 := hn _ (show M < (a i).minFac by omega) (by omega)
    have hc : ¬(a i).Prime := fun hp => h1.1 i ⟨by omega,hgi,hp,hp.minFac_eq.symm⟩
    exact ⟨⟨by omega,hgi,hc,rfl⟩,by omega,h1.2⟩
  have hl := blocks_paid hr (Finset.filter_subset _ _) hs
  have he : ∑ i ∈ (Finset.range (N+1)).filter (fun i => ¬(L ≤ i ∧ 0 < gain i)), gain i ≤
      ∑ i ∈ Finset.range L, gain i := by
    rw [Finset.sum_filter]
    apply le_trans (b := ∑ i ∈ (Finset.range (N+1)).filter (fun i => i < L), gain i)
    · rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro i hi
      have h := gain_nonneg i
      split_ifs <;> grind
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun i _ _ => gain_nonneg i)
  have hh := height_telescope (N+1)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N+1))
    (fun i => L ≤ i ∧ 0 < gain i) gain] at hh
  unfold D at hg
  linarith
#print axioms gain_cases
