import DownCost
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}

def HighCap (e m K M : ℕ) : Prop :=
  ∀ i ≥ 2, M < joint i →
    (hotSet m (joint i) (a (i+1))).card ≤
      K * (dirty e (joint i) (a (i+1))).card

structure DownBudget (l m K e M V N : ℕ) (P : Finset ℕ) (Y : ℕ → ℕ) : Prop where
  large : ∀ p ∈ P, M < p ∧ p ≤ V ∧ Reaches N p (Y p) ∧ Y p ≤ p^l
  tall : ∀ p ∈ P, (hotSet m p (Y p)).card ≤ K * (dirty e p (Y p)).card
  contains : ∀ i, 2 ≤ i → i < N → M < joint i → joint i ≤ V → joint i ∈ P ∧ a (i+1) ≤ Y (joint i)

variable {M : ℕ} {P : Finset ℕ} {Yf : ℕ → ℕ}

lemma make_down_budget (hr : Regime l B) (hm : B ≤ M)
    (hh : HighCap e m K M) (N V : ℕ) :
    ∃ P Y, DownBudget l m K e M V N P Y := by
  classical
  let S := (Finset.range N).filter fun i => 2 ≤ i ∧ M < joint i ∧ joint i ≤ V
  let P := S.image joint
  let T (p : ℕ) := S.filter fun i => joint i = p
  have hs (p : ℕ) (hp : p ∈ P) : ∃ j ∈ T p, ∀ i ∈ T p, a (i+1) ≤ a (j+1) := by
    apply Finset.exists_max_image (T p) (fun i => a (i+1))
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hp
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩
  choose! f hf using hs
  have hx (p : ℕ) (hp : p ∈ P) :
      2 ≤ f p ∧ f p < N ∧ M < joint (f p) ∧ joint (f p) ≤ V ∧ joint (f p) = p := by
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp (hf _ hp).1
    obtain ⟨hN,hi2,hl,hv⟩ := Finset.mem_filter.mp hi
    exact ⟨hi2,Finset.mem_range.mp hN,hl,hv,he⟩
  refine ⟨P,fun p => a (f p+1),?_,?_,?_⟩
  · intro p hp
    obtain ⟨hi,hiN,hl,hv,he⟩ := hx p hp
    have hs := joint_spec hi
    have hb := hm.trans_lt hl
    have hb' := hb.le
    have hc := (hr.2.2.1 _ hb').2 _ hi _ hs.2.1 hs.2.2.1 le_rfl
    rw [he] at hs hl hv hc
    exact ⟨hl,hv,⟨hs.2.1,_,hiN,hi,hs.2.2.1,rfl⟩,hc⟩
  · intro p hp
    obtain ⟨hi,_,hl,_,he⟩ := hx p hp
    have ht := hh _ hi hl
    rwa [he] at ht
  intro i hi hin hbig hv
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin,hi,hbig,hv⟩
  have hp : joint i ∈ P := Finset.mem_image_of_mem joint hiS
  exact ⟨hp,(hf _ hp).2 _ (Finset.mem_filter.mpr ⟨hiS,rfl⟩)⟩

lemma DownBudget.high_count (hb : DownBudget l m K e M V N P Yf)
    (T : Finset ℕ) (ht : ∀ j ∈ T, ToHigh m j ∧ j < N ∧ M < joint j ∧ joint j ≤ V) :
    T.card ≤ K * ∑ p ∈ P, (dirty e p (Yf p)).card := by
  classical
  have hx (j : ℕ) (hj : j ∈ T) := hb.contains j (ht j hj).1.1 (ht j hj).2.1 (ht j hj).2.2.1 (ht j hj).2.2.2
  have he := Finset.sum_fiberwise_of_maps_to (s := T) (t := P) (g := joint)
    (fun j hj => (hx j hj).1) (fun _ => (1:ℕ))
  simp at he
  rw [← he]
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
  exact hc


lemma DownBudget.low_count (hb : DownBudget l m K e M V N P Yf)
    (T : Finset ℕ) (hinj : Set.InjOn joint (↑T : Set ℕ))
    (ht : ∀ i ∈ T, 2 ≤ i ∧ i < N ∧ M < joint i ∧ joint i ≤ V ∧
      (dirty e (joint i) (a (i+1))).card ≠ 0) :
    T.card ≤ ∑ p ∈ P, (dirty e p (Yf p)).card := by
  classical
  have hx (p : ℕ) (hp : p ∈ T.image joint) :
      p ∈ P ∧ 1 ≤ (dirty e p (Yf p)).card := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hi2,hiN,hj,hj',hne⟩ := ht i hi
    obtain ⟨hp,hY⟩ := hb.contains _ hi2 hiN hj hj'
    exact ⟨hp,(Nat.one_le_iff_ne_zero.mpr hne).trans (Finset.card_le_card (dirty_mono hY))⟩
  rw [← Finset.card_image_of_injOn hinj,show (T.image joint).card = ∑ _ ∈ T.image joint, (1:ℕ) by simp]
  have hsub : T.image joint ⊆ P := fun p hp => (hx _ hp).1
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Nat.zero_le _))
  exact Finset.sum_le_sum (fun p hp => (hx _ hp).2)

