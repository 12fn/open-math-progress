import RunDrop
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}

def HighBudget (l m K M : ℕ) : Prop :=
  ∀ i ≥ 2, M < joint i →
    (hotSet m (joint i) (a (i+1))).card ≤
      K * (dirty (runDepth l K) (joint i) (a (i+1))).card

structure RunBudget (l m K B M N : ℕ) (P : Finset ℕ) (Y : ℕ → ℕ) : Prop where
  large : ∀ p ∈ P, B^(runDepth l K) < p ∧ Reaches N p (Y p) ∧ Y p ≤ p^l
  tall : ∀ p ∈ P, (hotSet m p (Y p)).card ≤ K * (dirty (runDepth l K) p (Y p)).card
  contains : ∀ i, 2 ≤ i → i < N → M < joint i → joint i ∈ P ∧ a (i+1) ≤ Y (joint i)

variable {M : ℕ} {P : Finset ℕ} {Yf : ℕ → ℕ}

lemma make_run_budget (hr : Regime l B) (hm : B^(runDepth l K) ≤ M)
    (hh : HighBudget l m K M) (N : ℕ) :
    ∃ P Y, RunBudget l m K B M N P Y := by
  classical
  let S := (Finset.range N).filter fun i => 2 ≤ i ∧ M < joint i
  let P := S.image joint
  let T (p : ℕ) := S.filter fun i => joint i = p
  have hs (p : ℕ) (hp : p ∈ P) : ∃ j ∈ T p, ∀ i ∈ T p, a (i+1) ≤ a (j+1) := by
    apply Finset.exists_max_image (T p) (fun i => a (i+1))
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hp
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩
  choose! f hf using hs
  have hx (p : ℕ) (hp : p ∈ P) :
      2 ≤ f p ∧ f p < N ∧ M < joint (f p) ∧ joint (f p) = p := by
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp (hf _ hp).1
    obtain ⟨hN,hi2,hl⟩ := Finset.mem_filter.mp hi
    exact ⟨hi2,Finset.mem_range.mp hN,hl,he⟩
  refine ⟨P,fun p => a (f p+1),?_,?_,?_⟩
  · intro p hp
    obtain ⟨hi,hiN,hl,he⟩ := hx p hp
    have hs := joint_spec hi
    have hb := hm.trans_lt hl
    have hb' := (Nat.le_self_pow (by have := runDepth_large (K := K) hr.1; omega :
      runDepth l K ≠ 0) _).trans hb.le
    have hc := (hr.2.2.1 _ hb').2 _ hi _ hs.2.1 hs.2.2.1 le_rfl
    rw [he] at hs hb hc
    exact ⟨hb,⟨hs.2.1,_,hiN,hi,hs.2.2.1,rfl⟩,hc⟩
  · intro p hp
    obtain ⟨hi,_,hl,he⟩ := hx p hp
    have ht := hh _ hi hl
    rwa [he] at ht
  intro i hi hin hbig
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin,hi,hbig⟩
  have hp : joint i ∈ P := Finset.mem_image_of_mem joint hiS
  exact ⟨hp,(hf _ hp).2 _ (Finset.mem_filter.mpr ⟨hiS,rfl⟩)⟩

noncomputable def charge (e : ℕ) (P : Finset ℕ) (Yf : ℕ → ℕ) : ℝ :=
  ∑ p ∈ P, ((dirty e p (Yf p)).card : ℝ)


lemma RunBudget.high_count (hb : RunBudget l m K B M N P Yf)
    (T : Finset ℕ) (ht : ∀ j ∈ T, ToHigh m j ∧ j < N ∧ M < joint j) :
    (T.card : ℝ) ≤ K * charge (runDepth l K) P Yf := by
  classical
  have hx (j : ℕ) (hj : j ∈ T) := hb.contains j (ht j hj).1.1 (ht j hj).2.1 (ht j hj).2.2
  have he := Finset.sum_fiberwise_of_maps_to (s := T) (t := P) (g := joint)
    (fun j hj => (hx j hj).1) (fun _ => (1:ℝ))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at he
  rw [← he]
  unfold charge
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  let f (j : ℕ) := a (j+1)
  have hinj : Function.Injective f := fun i j he => Nat.succ.inj
    (a_injOn (Set.mem_Ici.mpr (Nat.succ_pos i)) (Set.mem_Ici.mpr (Nat.succ_pos j)) he)
  have hsub : (T.filter fun j => joint j = p).image f ⊆ hotSet m p (Yf p) := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hjT,he⟩ := Finset.mem_filter.mp hj
    rw [← he]
    exact (ht j hjT).1.member (hx j hjT).2
  have hc := (Finset.card_le_card hsub).trans (hb.tall p hp)
  rw [Finset.card_image_of_injective _ hinj] at hc
  exact_mod_cast hc

lemma RunBudget.expensive (hl : 2 ≤ l) (hb : RunBudget l m K B M N P Yf)
    (S : Finset ℕ) (f : ℕ → ℕ) (hf : Set.InjOn f (↑S : Set ℕ))
    (hs : ∀ i ∈ S, RunRise l i ∧ ToHigh m (f i) ∧ f i < N ∧ M < joint (f i)) :
    ∑ i ∈ S, rise l i ≤ K * charge (runDepth l K) P Yf * Real.log l := by
  have ht := hb.high_count (S.image f) (by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact (hs _ hi).2)
  rw [Finset.card_image_of_injOn hf] at ht
  apply le_trans _ (mul_le_mul_of_nonneg_right ht
    (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ l) : (1:ℝ) ≤ l)))
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum (fun i hi => (hs _ hi).1.cap hl)

