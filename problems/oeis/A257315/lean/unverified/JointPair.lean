import LastJoint
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

def TestThrough (b k X p Y : ℕ) : Prop :=
  ClearTo b p Y ∧ (allThrough p Y).card^k < X

lemma count_through (hi : 2 ≤ i) (hp : p.Prime) (hd : p ∣ a i)
    (hx : X ≤ p) (hY : a (i+1) ≤ X^W) :
    (allThrough p (a (i+1))).card ≤ (termSet W X).card := by
  classical
  have hex (c : ℕ) (hc : c ∈ allThrough p (a (i+1))) :
      ∃ j ∈ termSet W X, a j = p*c := by
    obtain ⟨h2,hle,hpr⟩ := (mem_allThrough hp).mp hc
    have he : p*c-32+32 = p*c := by have := hpr.two_le; omega
    have hj : ∃ j, a j = p*c := by
      rcases hle.eq_or_lt with heq|hlt
      · exact ⟨_,heq.symm⟩
      obtain ⟨j,_,_,hj⟩ := saturated hi hp hd hpr (by rw [he]; exact dvd_mul_right _ _) (by rwa [he])
      exact ⟨j,hj.trans he⟩
    obtain ⟨j,hj⟩ := hj
    refine ⟨j,mem_termSet.mpr ?_,hj⟩
    rw [hj]
    exact ⟨hx.trans_lt (by simpa using Nat.mul_lt_mul_of_pos_left (show 1 < c by omega) hp.pos),hle.trans hY⟩
  choose! f hf using hex
  apply Finset.card_le_card_of_injOn f (fun c hc => (hf c hc).1)
  intro c hc d hd' he
  apply Nat.eq_of_mul_eq_mul_left hp.pos
  rw [← (hf c hc).2,← (hf d hd').2,he]

lemma test_through (hs : Sealed b D) (hd : D ≤ X) (hi : 2 ≤ i) (hp : p.Prime)
    (hdp : p ∣ a i) (hx : X < p) (hY : a (i+1) ≤ X^W)
    (hc : (termSet W X).card^k < X) : TestThrough b k X p (a (i+1)) := by
  have ha := (a_odd_and_ge_35 hi).2
  have hh := hd.trans_lt (hx.trans_le (Nat.le_of_dvd (by omega) hdp))
  exact ⟨hs.2 i hi hh p hp hdp,
    (Nat.pow_le_pow_left (count_through hi hp hdp hx.le hY) _).trans_lt hc⟩

structure JointPair (l b k X p r Y Z : ℕ) : Prop where
  excess : ExcessGap b k X p Y
  other : r.Prime
  larger : p < r
  grow : ∃ n ≥ 1, n^k < X ∧ p^(n+1) < r^n
  prod : p*r ∣ Y
  upper : Y ≤ p^l
  shift : (Z-32).Prime
  out : r ∣ Z
  leave : ¬ p ∣ Z
  bound : Z ≤ p^l
  rough : ¬ Small X Z
  factors : ∀ s : ℕ, s.Prime → s ∣ Y → X < s ∧ TestThrough b k X s Z

lemma LastShared.growth (h : LastShared H i) (hr : Regime l B)
    (hx : B ≤ X) (hh : lg (X^l) ≤ H) (hu : H ≤ 4*lg (X^l))
    (hg : (n+1:ℝ)*lg (joint i) < n*lg (joint (i+1))) :
    HighWitness l n (joint i) (a (i+1)) := by
  have hp := joint_spec h.1
  have hr' := joint_spec (Nat.le_succ_of_le h.1)
  have hlt := lt_of_lg hr'.2.1.pos (h.2.1.trans_lt (h.2.2 _ (Nat.lt_succ_self _)))
  have hd := ((Nat.coprime_primes hp.2.1 hr'.2.1).mpr hlt.ne).mul_dvd_of_dvd_of_dvd
    hp.2.2.2 hr'.2.2.1
  have hpos := (a_odd_and_ge_35 hr'.1).2
  have hlog := lg_le (Nat.mul_pos hp.2.1.pos hr'.2.1.pos) (Nat.le_of_dvd ((by decide : 0 < 35).trans_le hpos) hd)
  rw [lg_prod hp.2.1.pos hr'.2.1.pos] at hlog
  refine ⟨hp.2.1,hp.2.2.2,sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos i)),?_,
    (h.bounds hr hx hh hu).1,i,h.1,hp.2.2.1,le_rfl⟩
  linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) n)]

#print axioms LastShared.growth

lemma LastShared.pair (h : LastShared H i) (hr : Regime l B)
    (hx : B ≤ X) (hh : lg (X^l) ≤ H) (hu : H ≤ 4*lg (X^l))
    (hg : (n+1:ℝ)*lg (joint i) < n*lg (joint (i+1)))
    (hs : Sealed b D) (hd : D ≤ X) (hn : 1 ≤ n) (hn' : n^k < X)
    (hc : (termSet (4*l^2) X).card^k < X) :
    JointPair l b k X (joint i) (joint (i+1)) (a (i+1)) (a (i+1+1)) := by
  have hp := joint_spec h.1
  have hr' := joint_spec (Nat.le_succ_of_le h.1)
  have hlt := lt_of_lg hr'.2.1.pos (h.2.1.trans_lt (h.2.2 _ (Nat.lt_succ_self _)))
  have hpr := ((Nat.coprime_primes hp.2.1 hr'.2.1).mpr hlt.ne).mul_dvd_of_dvd_of_dvd
    hp.2.2.2 hr'.2.2.1
  have hy := h.growth hr hx hh hu hg
  have hx' := h.rough hr hx hh le_rfl hp.2.1 hp.2.2.1
  obtain ⟨h1,h2,h3⟩ := h.bounds hr hx hh hu
  refine ⟨hy.excess hs hd hx' (h1.trans h3) hn hn' hc,hr'.2.1,hlt,⟨n,hn,hn',?_⟩,
    hpr,h1,sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos (i+1))),hr'.2.2.2,?_,h2,?_,?_⟩
  · apply lt_of_lg (pow_pos hr'.2.1.pos _)
    rw [lg_pow,lg_pow,Nat.cast_add,Nat.cast_one]
    exact hg
  · intro he
    exact (Nat.lt_succ_self _).not_ge (h.final.2 _ ⟨hr'.1,hp.2.1,hp.2.2.2,he⟩)
  · rintro ⟨s,hsp,hsx,hsd⟩
    exact (h.rough hr hx hh (by omega : i ≤ i+1+1) hsp hsd).not_ge hsx
  intro s hsp hsd
  have hgt := h.rough hr hx hh (Nat.le_succ i) hsp hsd
  exact ⟨hgt,test_through hs hd hr'.1 hsp hsd hgt (h2.trans h3) hc⟩

#print axioms LastShared.pair
