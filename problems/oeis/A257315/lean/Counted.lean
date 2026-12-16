import PeakSource
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}

lemma FromUp.mesh_pay (hp : FromUp l H p) (hnp : ¬Perm) (hrg : Regime l B) (hh : 0 < H)
    (hn : l ≤ n) (hs : Sealed b D) (hbase : B^(2*l) ≤ D) (hb : D < p) (h3 : a 3 ≤ D) :
    ∃ T : Finset ℕ, T ⊆ meshSet hnp H l n ∧ (paySet H b n p).card ≤ T.card+1 ∧
      ∀ k ∈ T, 3 ≤ k ∧ p ∣ a k ∧ a k < p^2 := by
  classical
  have hl := hrg.1
  obtain ⟨i,hi,heq⟩ := hp.step
  let S := paySet H b n p
  have he (c : ℕ) (hc : c ∈ S) := hp.used (hs.1.trans_lt hb) (h3.trans_lt hb) hi heq (mem_paySet.mp hc).1
  choose! g hg using he
  let V := S.image g
  let T := V.filter (fun k => a (k+1) ≠ p)
  have hinj : Set.InjOn g ↑S := by
    intro x hx y hy hxy
    apply Nat.eq_of_mul_eq_mul_left hp.prime.pos
    rw [← (hg x hx).2.2,← (hg y hy).2.2,hxy]
  have hcard : V.card = S.card := Finset.card_image_of_injOn hinj
  have hsmall : (V.filter (fun k => ¬a (k+1) ≠ p)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hi' := of_not_not (Finset.mem_filter.mp hi).2
    have hj' := of_not_not (Finset.mem_filter.mp hj).2
    exact Nat.succ.inj (a_injOn (Set.mem_Ici.mpr (Nat.succ_pos i))
      (Set.mem_Ici.mpr (Nat.succ_pos j)) (hi'.trans hj'.symm))

  have data (k : ℕ) (hk : k ∈ T) :
      k ∈ meshSet hnp H l n ∧ 3 ≤ k ∧ p ∣ a k ∧ a k < p^2 := by
    obtain ⟨hk,hne⟩ := Finset.mem_filter.mp hk
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hk4,hki,hg'⟩ := hg c hc
    have hr := mem_paySet.mp hc
    obtain ⟨j,hj,ht⟩ := hp.counted_down hrg hh hn hs hbase hb hi heq hr hk4 hki hg' hne
    exact ⟨Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr hj,
        (cap_finite hnp _).mem_toFinset.mpr ht⟩,by omega,
      by rw [hg']; exact dvd_mul_right _ _,by
        rw [hg',pow_two]; exact Nat.mul_lt_mul_of_pos_left hr.1.2.1 hp.prime.pos⟩
  refine ⟨T,fun k hk => (data k hk).1,?_,fun k hk => (data k hk).2⟩
  have := Finset.card_filter_add_card_filter_not (s := V) (fun k => a (k+1) ≠ p)
  change S.card ≤ (V.filter (fun k => a (k+1) ≠ p)).card+1
  omega


lemma counted_total (hnp : ¬Perm) (hrg : Regime l B) (hh : 0 < H) (hn : l ≤ n)
    (hs : Sealed b D) (hbase : B^(2*l) ≤ D) (hd : l*lg D ≤ H) (h3 : a 3 ≤ D)
    (hc : ∀ J ≤ H, capCount J ≤ M)
    (P : Finset ℕ) (hP : ∀ p ∈ P, FromUp l H p) :
    ∑ p ∈ P, ((paySet H b n p).card - 1) ≤ divisions l n * M := by
  classical
  have hl := hrg.1
  choose! T hT using fun p hp => (hP p hp).mesh_pay hnp hrg hh hn hs hbase ((hP p hp).large hl hd) h3
  have hdis : (↑P : Set ℕ).PairwiseDisjoint T := by
    intro p hp q hq hne
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    obtain ⟨hk3,h1,h2⟩ := (hT _ hp).2.2 k hk
    obtain ⟨_,h3,h4⟩ := (hT _ hq).2.2 k hk'
    have := (a_odd_and_ge_35 (by omega : 2 ≤ k)).2
    exact hne (unique_great_prime (hP p hp).prime (hP q hq).prime h1 h3 (by omega) h2 h4)
  have hsub : P.biUnion T ⊆ meshSet hnp H l n := by
    intro k hk
    obtain ⟨p,hp,hk⟩ := Finset.mem_biUnion.mp hk
    exact (hT p hp).1 hk
  apply le_trans _ ((Finset.card_le_card hsub).trans (mesh_upper hnp hl hh hc))
  rw [Finset.card_biUnion hdis]
  apply Finset.sum_le_sum
  intro p hp
  have := (hT p hp).2.1
  omega

lemma FromUp.mesh_cap (hp : FromUp l H p) (hnp : ¬Perm) (hrg : Regime l B)
    (hh : 0 < H) (hn : l ≤ n) (hs : Sealed b D) (hbase : B^(2*l) ≤ D) (hd : l*lg D ≤ H) (h3 : a 3 ≤ D)
    (hc : ∀ J ≤ H, capCount J ≤ M) :
    (paySet H b n p).card ≤ divisions l n * M + 1 := by
  have h := counted_total hnp hrg hh hn hs hbase hd h3 hc {p} (by simpa)
  rw [Finset.sum_singleton] at h
  omega

#print axioms counted_total

