import JointCounts
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

lemma initial_iff : c ∈ initialHits p X ↔ c ≤ X ∧ 2 ≤ c ∧ (p*c-32).Prime := by
  rw [initialHits,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]

lemma initial_pos : 0 < (initialHits p X).card ↔ Hit X p := by
  rw [Finset.card_pos,Finset.Nonempty,Hit.iff_prime]
  simp only [initial_iff]

lemma JHigh.used (h : JHigh (X^l) i) (hl : 2 ≤ l)
    (hc : c ∈ initialHits (joint i) X) :
    ∃ k ≥ 1, a k = joint i*c := by
  obtain ⟨hcx,_,hpr⟩ := initial_iff.mp hc
  have hp := joint_spec h.1.1
  have hge := (a_odd_and_ge_35 (Nat.le_succ_of_le h.1.1)).2
  have he : joint i*c-32+32 = joint i*c := by have := hpr.two_le; omega
  have hlt := (hcx.trans (Nat.le_self_pow (by omega : l ≠ 0) X)).trans_lt h.2.2
  have hhi := (Nat.mul_lt_mul_of_pos_left hlt hp.2.1.pos).trans_le
    (Nat.le_of_dvd ((by decide : 0 < 35).trans_le hge) h.1.product)
  obtain ⟨k,hk,_,he'⟩ := saturated h.1.1 hp.2.1 hp.2.2.1 hpr
    (by rw [he]; exact dvd_mul_right _ _) (by rwa [he])
  exact ⟨k,hk,he'.trans he⟩

lemma hit_joint_down (hr : Regime l B) (hx : B ≤ X) (hp : p.Prime)
    (hxp : X^l < p) (hc : c ∈ initialHits p X) (hk : 1 ≤ k)
    (he : a k = p*c) : JDown (X^l) (k-1) ∧ joint (k-1) = p := by
  have hl := hr.1
  have hb := hr.2.1
  have hle := Nat.le_self_pow (by omega : l ≠ 0) X
  obtain ⟨hcx,hc2,_⟩ := initial_iff.mp hc
  have hh := hxp.trans_le (Nat.le_mul_of_pos_right p (by omega : 0 < c))
  have hk' : 3 ≤ k := by
    rw [← he] at hh
    by_contra! hlt
    interval_cases k
    · have : a 1 = 34 := rfl
      omega
    have : a 2 = 35 := rfl
    omega
  have hs := joint_spec (by omega : 2 ≤ k-1)
  have hd := hs.2.2.2
  rw [Nat.sub_add_cancel hk,he] at hd
  have hj : joint (k-1) = p := by
    rcases hs.2.1.dvd_mul.mp hd with h|h
    · exact (Nat.prime_dvd_prime_iff_eq hs.2.1 hp).mp h
    have hu := (hr.2.2.1 X hx).2 _ hs.1 _ hs.2.1 hs.2.2.1
      ((Nat.le_of_dvd (by omega) h).trans hcx)
    rw [Nat.sub_add_cancel hk,he] at hu
    exact (hh.not_ge hu).elim
  refine ⟨⟨hs.1,by rwa [hj],?_⟩,hj⟩
  rw [Nat.sub_add_cancel hk]
  have hg := (a_odd_and_ge_35 (by omega : 2 ≤ k+1)).2
  have hv := hr.at_divisor (by omega : 2 ≤ k) hc2 (by rw [he]; exact dvd_mul_left _ _)
  exact (Nat.le_of_dvd (by omega : 0 < a (k+1))
    (joint_spec (by omega : 2 ≤ k)).2.2.2).trans
      (hv.trans (Nat.pow_le_pow_left (max_le hx hcx) l))

#print axioms hit_joint_down

lemma joint_fees (hnp : ¬Perm) (hr : Regime l B) (hx : B ≤ X)
    (P : Finset ℕ) (hp : ∀ p ∈ P, ∃ i, JHigh (X^l) i ∧ joint i = p) :
    ∑ p ∈ P, (initialHits p X).card ≤ jCount (X^l) := by
  classical
  let S := P.sigma (fun p => initialHits p X)
  have hex (z : (p : ℕ) × ℕ) (hz : z ∈ S) :
      ∃ j, JDown (X^l) j ∧ joint j = z.1 ∧ a (j+1) = z.1*z.2 := by
    obtain ⟨p,c⟩ := z
    obtain ⟨hp',hc⟩ := Finset.mem_sigma.mp hz
    obtain ⟨i,hi,rfl⟩ := hp p hp'
    obtain ⟨j,hj,he⟩ := hi.used hr.1 hc
    obtain ⟨hd,he'⟩ := hit_joint_down hr hx (joint_spec hi.1.1).2.1 hi.2.1 hc hj he
    exact ⟨j-1,hd,he',by rw [Nat.sub_add_cancel hj,he]⟩
  choose! f hf using hex
  have ht := j_finite hnp (X^l)
  rw [← Finset.card_sigma,jCount,Set.ncard_eq_toFinset_card _ ht]
  apply Finset.card_le_card_of_injOn f (fun z hz => ht.mem_toFinset.mpr (hf z hz).1)
  rintro ⟨p,c⟩ hpc ⟨q,d⟩ hqd he
  obtain ⟨hd,hp',hc⟩ := hf _ hpc
  obtain ⟨_,hq',hd'⟩ := hf _ hqd
  have heq : p = q := hp'.symm.trans ((congrArg joint he).trans hq')
  subst q
  change joint (f ⟨p,c⟩) = p at hp'
  have hpr : p.Prime := hp' ▸ (joint_spec hd.1).2.1
  have hcd : c = d := Nat.eq_of_mul_eq_mul_left hpr.pos
    (hc.symm.trans ((congrArg (fun i => a (i+1)) he).trans hd'))
  rw [hcd]

lemma j_down_count (hnp : ¬Perm) (S : Finset ℕ) (hs : ∀ i ∈ S, JDown V i) :
    S.card ≤ jCount V := by
  have hf := j_finite hnp V
  rw [jCount,Set.ncard_eq_toFinset_card _ hf]
  exact Finset.card_le_card fun i hi => hf.mem_toFinset.mpr (hs i hi)

lemma joint_weighted (hnp : ¬Perm) (hr : Regime l B) (hx : B ≤ X)
    (S : Finset ℕ) (hs : ∀ i ∈ S, JHigh (X^l) i)
    (h : ∀ p ∈ S.image joint,
      (S.filter (fun i => joint i = p)).card ≤ d*(initialHits p X).card) :
    S.card ≤ d*jCount (X^l) := by
  classical
  have hex (p : ℕ) (hp : p ∈ S.image joint) : ∃ i, JHigh (X^l) i ∧ joint i = p := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨i,hs i hi,rfl⟩
  have he := Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image joint) (g := joint)
    (fun _ hi => Finset.mem_image_of_mem _ hi) (fun _ => (1:ℕ))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at he
  apply le_trans _ (Nat.mul_le_mul_left _ (joint_fees hnp hr hx _ hex))
  rw [← he,Finset.mul_sum]
  exact Finset.sum_le_sum h

#print axioms joint_weighted
