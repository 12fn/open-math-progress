import ReadySample
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

noncomputable def topPair (i : ℕ) := max (a (i+1)) (a (i+2))

lemma pair_reached (hi : 2 ≤ i) (hp : Shared p i) :
    ∃ j ≥ 2, p ∣ a j ∧ topPair i = a (j+1) := by
  rcases le_total (a (i+1)) (a (i+2)) with h|h
  · exact ⟨i+1,by omega,hp.2.2.2,max_eq_right h⟩
  exact ⟨i,hi,hp.2.2.1,max_eq_left h⟩

lemma pair_upper (hr : Regime l B) (hb : B ≤ p) (hp : Shared p i) :
    topPair i ≤ p^l := by
  obtain ⟨j,hj,hd,he⟩ := pair_reached hp.1 hp
  rw [he]
  exact (hr.2.2.1 p hb).2 j hj p hp.2.1 hd le_rfl

lemma pair_cost (hr : Regime l B) (hx : B ≤ X) (hp : Shared p i)
    (hbig : X^(l^3) < p) (hm : m ∈ smallSet X p (topPair i)) :
    Blemish (X^l) ((X^l)^l) l (m,p) := by
  classical
  obtain ⟨hm',hdiv,hpr,hsm⟩ := Finset.mem_filter.mp hm
  have hmy := Nat.le_of_lt_succ (Finset.mem_range.mp hm')
  have := hpr.two_le
  have he : m-32+32 = m := by omega
  obtain ⟨j,hj,hjd,hje⟩ := pair_reached hp.1 hp
  obtain ⟨k,hk,hke⟩ := saturated_incl hj hp.2.1 hjd hpr (by rwa [he]) (by rwa [he,← hje])
  rw [he] at hke
  have hh : X^(l^3) < a k := by
    rw [hke]
    exact hbig.trans_le (Nat.le_of_dvd (by omega) hdiv)
  have hl := hr.1
  have hs := power_scale (hr.2.1.trans hx) (fun n hn => hr.2.2.1 _ (hx.trans hn))
  obtain ⟨u,hu⟩ := return_of_dirty hs hk hh (hke.symm ▸ hsm)
  have hb := (hx.trans (Nat.le_self_pow (by positivity : l^3 ≠ 0) X)).trans hbig.le
  exact ⟨⟨u,hu.trans hke⟩,hp.2.1,hdiv,hmy.trans (pair_upper hr hb hp)⟩

def Overloaded (l X W d : ℕ) : Prop :=
  ∃ p ≤ X^W, ∃ S : Finset ℕ, ∃ i ∈ S, d*(smallSet X p (topPair i)).card < S.card ∧
    ∀ j ∈ S, JHigh (X^(l^3)) j ∧ joint j = p ∧ topPair j ≤ topPair i ∧ ¬ClearTo X p (topPair j)

lemma pair_budget (hnp : ¬Perm) (hr : Regime l B) (hx : B ≤ X)
    (hno : ¬Overloaded l X W d) (S : Finset ℕ)
    (hS : ∀ i ∈ S, JHigh (X^(l^3)) i ∧ joint i ≤ X^W ∧ ¬ClearTo X (joint i) (topPair i)) :
    S.card ≤ d*(l*jCount (X^l)) := by
  classical
  let P := S.image joint
  have hex (p : ℕ) (hp : p ∈ P) : ∃ i ∈ S, joint i = p ∧
      ∀ j ∈ S, joint j = p → topPair j ≤ topPair i := by
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hp
    have ht : (S.filter fun i => joint i = p).Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩
    obtain ⟨v,hv,hh⟩ := Finset.exists_max_image _ topPair ht
    obtain ⟨hv',he'⟩ := Finset.mem_filter.mp hv
    exact ⟨v,hv',he',fun j hj hj' => hh j (Finset.mem_filter.mpr ⟨hj,hj'⟩)⟩
  choose! f hf using hex
  let Y (p : ℕ) := topPair (f p)
  have hb (p : ℕ) (hp : p ∈ P) (m : ℕ) (hm : m ∈ smallSet X p (Y p)) :
      Blemish (X^l) ((X^l)^l) l (m,p) := by
    have hg := (hS _ (hf p hp).1).1
    have hsh := joint_spec hg.1.1
    have hbig := hg.2.1
    rw [(hf p hp).2.1] at hsh hbig
    exact pair_cost hr hx hsh hbig hm
  have htot := (count_small_sum P Y hb).trans (Nat.mul_le_mul_left _ (returns_le_joint hnp hr hx))
  have he : (∑ p ∈ P, (S.filter fun i => joint i = p).card) = S.card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter,Finset.filter_true_of_mem]
    exact fun i hi => Finset.mem_image_of_mem joint hi
  apply le_trans _ (Nat.mul_le_mul_left d htot)
  rw [← he,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hmem,heq,hmax⟩ := hf p hp
  by_contra! h
  have hup := (hS _ hmem).2.1
  rw [heq] at hup
  apply hno
  refine ⟨p,hup,_,f p,Finset.mem_filter.mpr ⟨hmem,heq⟩,h,fun j hj => ?_⟩
  obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
  exact ⟨(hS _ hj).1,hj',hmax j hj hj',by rw [← hj']; exact (hS _ hj).2.2⟩

#print axioms pair_budget
