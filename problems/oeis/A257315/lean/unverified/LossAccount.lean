import BranchWalk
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

def PaysAt (p k : ℕ) := 3 ≤ k ∧ ((p ∣ a k ∧ a k < p^2) ∨ joint k = p)

open scoped Classical in
noncomputable def accountSet (N p : ℕ) := (Finset.range N).filter (PaysAt p)

noncomputable def account (N p : ℕ) : ℝ := ∑ k ∈ accountSet N p, loss k

def Funded (l K N p : ℕ) := p.Prime ∧ 2*K*lg l ≤ account N p

lemma mem_accountSet : k ∈ accountSet N p ↔ k < N ∧ PaysAt p k := by
  classical
  simp only [accountSet,Finset.mem_filter,Finset.mem_range]

lemma RootPayment.funded (h : RootPayment l K N p) : Funded l K N p := by
  obtain ⟨hp,k,hk,hk3,hbig,ho⟩ := h
  exact ⟨hp,hbig.trans (Finset.single_le_sum (f := loss) (fun j _ => loss_nonneg j)
    (mem_accountSet.mpr ⟨hk,hk3,ho⟩))⟩

lemma total_account (N : ℕ) (hs : ∀ p ∈ S, Nat.Prime p) :
    ∑ p ∈ S, account N p ≤ 2*∑ k ∈ Finset.range N, loss k := by
  classical
  have he (p : ℕ) : account N p = ∑ k ∈ Finset.range N, if PaysAt p k then loss k else 0 := by
    unfold account accountSet
    rw [Finset.sum_filter]
  simp_rw [he]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (loss_nonneg k)
  suffices (S.filter fun p => PaysAt p k).card ≤ 2 by exact_mod_cast this
  by_cases h3 : 3 ≤ k
  · exact RootPayment.fiber h3 fun p hp =>
      ⟨hs _ (Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2.2⟩
  simp [PaysAt,h3]

lemma sum_funded {w : ℕ → ℝ} (h : ∀ p ∈ S, Funded l K N p)
    (hw : ∀ p ∈ S, w p ≤ K*lg l) :
    ∑ p ∈ S, w p ≤ ∑ k ∈ Finset.range N, loss k := by
  have hs := total_account N (fun p hp => (h _ hp).1)
  have hh : 2*∑ p ∈ S, w p ≤ ∑ p ∈ S, account N p := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p hp => by linarith [(h _ hp).2,hw p hp]
  linarith

#print axioms sum_funded

lemma funded_roots {w : ℕ → ℝ} (h : ∀ p ∈ S, p ≤ M ∨ Funded l K N p)
    (hw : ∀ p ∈ S, w p ≤ K*lg l) :
    ∑ p ∈ S, w p ≤ (M+1:ℕ)*(K*lg l) + ∑ k ∈ Finset.range N, loss k := by
  have hlg : 0 ≤ lg l := Real.log_natCast_nonneg _
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p ≤ M)]
  refine add_le_add ?_ (sum_funded (fun p hp =>
    (h _ (Finset.mem_filter.mp hp).1).resolve_left (Finset.mem_filter.mp hp).2)
    (fun p hp => hw _ (Finset.mem_filter.mp hp).1))
  have h1 := Finset.sum_le_sum (s := S.filter (fun p => p ≤ M))
    (fun p hp => hw p (Finset.mem_filter.mp hp).1)
  rw [Finset.sum_const,nsmul_eq_mul] at h1
  have h2 : S.filter (fun p => p ≤ M) ⊆ Finset.range (M+1) :=
    fun p hp => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2)
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) hlg))
  exact_mod_cast (Finset.card_le_card h2).trans_eq (Finset.card_range _)


lemma WeightedHit.accounted (h : WeightedHit l p c) (hr : Regime l B)
    (hp : p.Prime) (hg : B^l < p) (hi : 2 ≤ i) (hd : p ∣ a i)
    (hle : p*c < a (i+1)) (hn : i < N) :
    ∃ k ∈ accountSet N p, a k = p*c ∧ hitWeight l B p c ≤ loss k := by
  have hpr := h.success
  have hm := hpr.two_le
  have he : p*c-32+32 = p*c := by omega
  obtain ⟨k,hk,hki,hke⟩ := saturated hi hp hd hpr
    (by rw [he]; exact dvd_mul_right _ _) (by rwa [he])
  rw [he] at hke
  have hk' : 3 ≤ k := by
    have hh := hr.past hg
    have hb := Nat.le_mul_of_pos_right p (by have := h.two; omega : 0 < c)
    by_contra! hne
    rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
    · have : a 1 = 34 := rfl; omega
    have : a 2 = 35 := rfl; omega
  refine ⟨k,mem_accountSet.mpr ⟨by omega,hk',Or.inl ?_⟩,hke,h.loss_bound hr hp hg hk' hke⟩
  rw [hke,sq]
  exact ⟨dvd_mul_right _ _,Nat.mul_lt_mul_of_pos_left h.lt hp.pos⟩

lemma account_bounds (hr : Regime l B) (hp : p.Prime) (hg : B^l < p)
    (hi : 2 ≤ i) (hd : p ∣ a i) (hn : i < N)
    (hs : ∀ c ∈ S, WeightedHit l p c ∧ p*c < a (i+1)) :
    ∑ c ∈ S, hitWeight l B p c ≤ account N p := by
  choose! f hf using fun c hc =>
    (hs c hc).1.accounted hr hp hg hi hd (hs c hc).2 hn
  have hin : Set.InjOn f S := fun c hc d hd' he => Nat.eq_of_mul_eq_mul_left hp.pos
    (((hf c hc).2.1.symm.trans (congrArg a he)).trans (hf d hd').2.1)
  have hsub : S.image f ⊆ accountSet N p := by
    intro k hk
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hk
    exact (hf _ hc).1
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => loss_nonneg k))
  rw [Finset.sum_image hin]
  exact Finset.sum_le_sum fun c hc => (hf c hc).2.2

noncomputable def activeHits (l p : ℕ) :=
  (weightedHits l p).filter fun c => c^l < p*c

noncomputable def paidBefore (l p v : ℕ) :=
  (weightedHits l p).filter fun c => p*c < v

lemma mem_activeHits : c ∈ activeHits l p ↔ WeightedHit l p c ∧ c^l < p*c := by
  simp only [activeHits,Finset.mem_filter,mem_weightedHits]

lemma mem_paidBefore : c ∈ paidBefore l p v ↔ WeightedHit l p c ∧ p*c < v := by
  simp only [paidBefore,Finset.mem_filter,mem_weightedHits]

#print axioms account_bounds

lemma active_before_gain (hr : Regime l B)
    (hi : 3 ≤ i) (hg : B^l < joint i) (hgain : 0 < gain i)
    (hc : c ∈ activeHits l (joint i)) : joint i*c < a (i+1) := by
  obtain ⟨hh,ht⟩ := mem_activeHits.mp hc
  have hp := joint_spec (by omega : 2 ≤ i)
  have hlt := (adjusted_bounds hi).1.trans_lt (gain_spec hi hgain).1
  have hgt := (Nat.le_of_dvd ((by decide : 0 < 35).trans_le (a_odd_and_ge_35 hp.1).2)
    hp.2.2.1).trans_lt hlt
  by_cases ha : (a i).Prime
  · have hpg : PrimeGain (joint i) i :=
      ⟨hi,hgain,ha,((Nat.prime_dvd_prime_iff_eq hp.2.1 ha).mp hp.2.2.1).symm⟩
    exact (ht.not_ge (hpg.desert hr hg hh.two hh.success)).elim
  obtain ⟨v,hv⟩ := hp.2.2.1
  have hv' : 2 ≤ v := by
    have hx := (a_odd_and_ge_35 hp.1).2
    by_contra! hne
    interval_cases v
    · simp at hv; omega
    apply ha; rw [hv,mul_one]; exact hp.2.1
  have hy := hr.at_divisor hp.1 hv' (by rw [hv]; exact dvd_mul_left _ _)
  have hb : B ≤ v := le_of_not_gt fun h =>
    (hgt.trans_le (by rwa [max_eq_left h.le] at hy : a (i+1) ≤ B^l)).not_ge hg.le
  rw [max_eq_right hb] at hy
  have hx := hv.ge.trans_lt (hlt.trans_le hy)
  have hl := hr.1
  rw [show l = l-1+1 by omega,pow_succ] at ht hx
  have h1 := Nat.lt_of_mul_lt_mul_right ht
  have h2 := Nat.lt_of_mul_lt_mul_right hx
  have hcv : c < v := lt_of_not_ge fun hle =>
    (h1.trans h2).not_ge (Nat.pow_le_pow_left hle _)
  exact (Nat.mul_lt_mul_of_pos_left hcv hp.2.1.pos).trans (hv.ge.trans_lt hlt)

lemma gain_account (hr : Regime l B)
    (hi : 3 ≤ i) (hg : B^l < joint i) (hgain : 0 < gain i) (hn : i < N) :
    ∑ c ∈ activeHits l (joint i), hitWeight l B (joint i) c ≤ account N (joint i) := by
  have hp := joint_spec (by omega : 2 ≤ i)
  exact account_bounds hr hp.2.1 hg hp.1 hp.2.2.1 hn fun _ hc =>
    ⟨(mem_activeHits.mp hc).1,active_before_gain hr hi hg hgain hc⟩
#print axioms gain_account
