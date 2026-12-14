import Passage
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {H J : ℝ}

def SquarePure (p : ℕ) : Prop :=
  ∀ c ≥ 2, c ≤ p → (p*c-32).Prime → c.Prime ∧ p < c^2

def Straddles (H : ℝ) (p : ℕ) : Prop :=
  p.Prime ∧ 17*H < 24*lg p ∧ lg p ≤ H ∧ SquarePure p ∧
  ((p-32).Prime ∨ ∃ q : ℕ, q.Prime ∧ 17*H < 24*lg q ∧ lg q ≤ H ∧ (p*q-32).Prime) ∧
  ∃ r : ℕ, r.Prime ∧ H < lg r ∧ 17 * lg r ≤ 24 * lg p ∧ (p*r-32).Prime

lemma MarkUp.straddles (h : MarkUp H i) (w : LogWindow B J H) (hf : FastControl B)
    (hr : r.Prime) (hr' : H < lg r) (he : a (i+1) = joint i * r)
    (hc : SquarePure (joint i)) : Straddles H (joint i) := by
  have hi := h.1
  have hs := joint_spec (by omega : 2 ≤ i)
  have hb := w.base_lt.1.trans (h.high w hf).1
  have hh := hf.2 i hs.1 _ hs.2.1.two_le hs.2.2.1
  rw [max_eq_right hb.le,he,lg_prod hs.2.1.pos hr.pos] at hh
  refine ⟨hs.2.1,(h.high w hf).2,h.log_floor.1,hc,?_,r,hr,hr',by linarith,?_⟩
  · have hx : (a i - 32).Prime := sub_32_mapsTo (Set.mem_Ici.mpr (by omega : 1 ≤ i))
    rcases (h.small_term w hf).2 with he|⟨q,hq,hql,hqu,he⟩
    · exact Or.inl (by rwa [he] at hx)
    exact Or.inr ⟨q,hq,hql,hqu,by rwa [he] at hx⟩
  rw [← he]
  exact sub_32_mapsTo (Set.mem_Ici.mpr (by omega : 1 ≤ i+1))

def LargestAt (p k : ℕ) : Prop :=
  p.Prime ∧ p ∣ a k ∧ ∀ q : ℕ, q.Prime → q ∣ a k → q ≤ p

lemma LargestAt.unique (h : LargestAt p k) (h' : LargestAt q k) : p = q :=
  le_antisymm (h'.2.2 p h.1 h.2.1) (h.2.2 q h'.1 h'.2.1)

lemma BadTerm.largest (h : BadTerm p i c) (hc : c ≤ p) : LargestAt p i := by
  refine ⟨h.prime,by rw [h.eq]; exact dvd_mul_right _ _,fun q hq hd => ?_⟩
  by_cases he : q = p
  · exact he.le
  have := h.big
  exact (Nat.le_of_dvd (by omega) (h.div hq hd he)).trans hc

lemma MarkUp.spoil (h : MarkUp H i) (w : LogWindow B J H) (hf : FastControl B)
    (hc : ¬SquarePure (joint i)) :
    ∃ k, MarkDown J k ∧ ¬Mark H k ∧ LargestAt (joint i) k := by
  have hi := h.1
  have hs := joint_spec (by omega : 2 ≤ i)
  have hp := hs.2.1
  obtain ⟨hl,hf'⟩ := h.log_floor
  have hp' := (h.high w hf).1
  have hb : B^10 ≤ joint i := by
    apply le_of_lg hp.pos
    rw [lg_pow]; norm_num; exact w.base.trans hp'.le
  have hb' := hf.1
  have h35 : 35 < joint i := by
    have hh := (Nat.pow_lt_pow_right (by omega : 1 < B) (by decide : 1 < 10))
    rw [pow_one] at hh
    omega
  unfold SquarePure at hc
  push Not at hc
  obtain ⟨c,hc,hcp,hpr,hbad⟩ := hc
  have hy : joint i*c < a (i+1) := by
    have := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
    apply lt_of_lg (by omega)
    rw [lg_prod hp.pos (by omega)]
    linarith [lg_le (by omega : 0 < c) hcp]
  have he : joint i*c-32+32 = joint i*c := by
    have := hpr.two_le
    omega
  obtain ⟨k,hk,hki,hke⟩ := saturated hs.1 hp hs.2.2.1 hpr
    (by rw [he]; exact dvd_mul_right _ _) (by rwa [he])
  rw [he] at hke
  have hk3 : 3 ≤ k := by
    have := Nat.le_mul_of_pos_right (joint i) (by omega : 0 < c)
    by_contra! hle
    rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
    · have : a 1 = 34 := rfl
      omega
    have : a 2 = 35 := rfl
    omega
  have ht : BadTerm (joint i) k c := by
    refine ⟨hp,hk3,hke,hc,(Nat.pow_le_pow_left hcp _).trans
      (Nat.pow_le_pow_right hp.pos (by decide)),?_⟩
    by_cases hpc : c.Prime
    · exact Or.inr (hbad hpc)
    exact Or.inl hpc
  have hg := ht.largest hcp
  refine ⟨k,w.bad_down hf ht hp' hl hcp,?_,hg⟩
  rintro ⟨q,hq,hd,hlq⟩
  exact hlq.not_ge ((lg_le hq.pos (hg.2.2 q hq hd)).trans hl)


def MarkCost (H : ℝ) (i k : ℕ) : Prop :=
  (k = i+1 ∧ Mark H k) ∨ (¬Mark H k ∧ LargestAt (joint i) k)

lemma MarkUp.cost (h : MarkUp H i) (w : LogWindow B J H) (hf : FastControl B)
    (hn : ¬Straddles H (joint i)) : ∃ k, MarkDown J k ∧ MarkCost H i k := by
  obtain ⟨r,t,hr,hr',ht,he⟩ := h.pair
  by_cases ht1 : t = 1
  · rw [ht1,mul_one] at he
    obtain ⟨k,hk,hk',hg⟩ := h.spoil w hf
      (fun hc => hn (h.straddles w hf hr hr' he hc))
    exact ⟨k,hk,Or.inr ⟨hk',hg⟩⟩
  exact ⟨_,h.triple w hf hr hr' (by omega) he,Or.inl ⟨rfl,h.2.2⟩⟩

lemma MarkCost.unique (h : MarkCost H i k) (h' : MarkCost H j k)
    (hi : MarkUp H i) (hj : MarkUp H j) (w : LogWindow B J H) (hf : FastControl B) :
    i = j := by
  rcases h with ⟨he,hm⟩|⟨hm,hl⟩ <;> rcases h' with ⟨he',hm'⟩|⟨hm',hl'⟩
  · omega
  · contradiction
  · contradiction
  have he := hl.unique hl'
  rcases lt_trichotomy i j with h1|h1|h1
  · exact (hi.distinct hj w hf h1 he).elim
  · exact h1
  exact (hj.distinct hi w hf h1 he.symm).elim

lemma mark_cost_bound (hn : ¬Perm) (w : LogWindow B J H) (hf : FastControl B)
    (S : Finset ℕ) (hS : ∀ i ∈ S, MarkUp H i ∧ ¬Straddles H (joint i)) :
    S.card ≤ markCount J := by
  classical
  have he (i : ℕ) (hi : i ∈ S) := (hS i hi).1.cost w hf (hS i hi).2
  choose! g hg using he
  have hd := marks_finite hn J
  have hinj : Set.InjOn g ↑S := by
    intro i hi j hj hij
    have h1 := (hg i hi).2
    rw [hij] at h1
    exact h1.unique (hg j hj).2 (hS i hi).1 (hS j hj).1 w hf
  have hs : S.image g ⊆ hd.toFinset := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
    exact hd.mem_toFinset.mpr (hg i hi).1
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card hs).trans_eq (Set.ncard_eq_toFinset_card _ hd).symm

lemma mark_excess (hn : ¬Perm) (w : LogWindow B J H) (hf : FastControl B) :
    ∃ P : Finset ℕ, markCount H + 1 ≤ markCount J + P.card ∧ ∀ p ∈ P, Straddles H p := by
  classical
  obtain ⟨S,hcard,hs⟩ := mark_up_set hn w.init
  let T := S.filter (fun i => Straddles H (joint i))
  have ht : Set.InjOn joint ↑T := by
    intro i hi j hj he
    have hi' := hs i (Finset.mem_filter.mp hi).1
    have hj' := hs j (Finset.mem_filter.mp hj).1
    rcases lt_trichotomy i j with h|h|h
    · exact (hi'.distinct hj' w hf h he).elim
    · exact h
    exact (hj'.distinct hi' w hf h he.symm).elim
  refine ⟨T.image joint,?_,?_⟩
  · rw [Finset.card_image_of_injOn ht]
    have hh := mark_cost_bound hn w hf (S.filter (fun i => ¬Straddles H (joint i)))
      (fun i hi => ⟨hs i (Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩)
    have he := Finset.card_filter_add_card_filter_not (s := S) (fun i => Straddles H (joint i))
    unfold T
    omega
  intro p hp
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
  exact (Finset.mem_filter.mp hi).2

#print axioms mark_excess

