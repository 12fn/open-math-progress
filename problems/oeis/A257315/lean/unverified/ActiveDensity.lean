import PowerExcess
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

lemma active_abundance (h : ¬Few (activeCount m t)) :
    ∃ W ≥ 2, ∀ M, ∃ A ≥ M, A^2 ≤ activeCount m t (A^W) := by
  unfold Few at h
  push Not at h
  obtain ⟨k,hk,h⟩ := h
  refine ⟨2^(2*k+1),by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ 2*k+1 by omega),fun M => ?_⟩
  obtain ⟨X,hX,hcnt⟩ := h ((max 35 M)^(2^(2*k)))
  obtain ⟨A,ha,_,hlo,hhi⟩ := root_cut (by decide : 2 ≤ 2)
    (le_max_left 35 M) (by omega : 1 ≤ 2*k) hX
  have hu : activeCount m t X ≤ activeCount m t (A^(2^(2*k+1))) := by
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hp',hh⟩ := mem_active.mp hp
    exact mem_active.mpr ⟨hp'.trans hhi,hh⟩
  refine ⟨A,by omega,le_trans ?_ hu⟩
  apply (Nat.pow_le_pow_iff_left (by omega : k ≠ 0)).mp
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by omega : 0 < A) Nat.lt_two_pow_self.le).trans
    (hlo.trans hcnt)

lemma fall_to_wide_mesh (hnp : ¬Perm) (hl : 2 ≤ l) (hw : 2 ≤ W) (hm : 1 ≤ m) (ht : t ≤ l*m)
    (hx : 1 < X) (he : X < p) (hhi : p ≤ X^W) (hp : p.Prime)
    (h : ¬ClearFall m t p) :
    ∃ i ∈ meshSet hnp (2*((l*W:ℕ):ℝ)*lg X) (l*W) (t+1), p ∣ a i ∧ 0 < a i ∧ a i ≤ X^(2*(l*W)) := by
  unfold ClearFall at h
  push Not at h
  obtain ⟨c,hc,i,hi,heq,hdrop⟩ := h
  have hlow := hc.positive
  have h2 := hc.1
  have hb : p*c ≤ X^(2*(l*W)) := (hc.bound hm ht hp).trans
    ((Nat.pow_le_pow_left hhi _).trans (by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by nlinarith)))
  have hlog := lg_le (by omega : 0 < p*c) hb
  rw [lg_pow,Nat.cast_mul,Nat.cast_ofNat] at hlog
  have hnp' : ¬(a i).Prime := by rw [heq]; exact Nat.not_prime_mul hp.ne_one (by omega)
  have hlt := lg_lt (by omega : 0 < X) (he.trans_le
    (Nat.le_mul_of_pos_right p (by omega : 0 < c)))
  have hd : ((t+1:ℕ)+1:ℝ)*lg (capped (i+1)) ≤ (t+1:ℕ)*lg (p*c) := by
    push_cast; linarith
  have hx' := lg_pos hx
  obtain ⟨j,hj,hj',hj''⟩ := tick_between (by nlinarith : 2 ≤ l*W) (by positivity) hlog
    (mul_lt_mul_of_pos_left hlt (by positivity)) hd (Real.log_natCast_nonneg _)
  have hcd : CapDown (tick (2*((l*W:ℕ):ℝ)*lg X) (l*W) (t+1) j) i :=
    ⟨hi,by rwa [capped_eq hnp',heq],hj'⟩
  exact ⟨i,Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr hj,
    (cap_finite hnp _).mem_toFinset.mpr hcd⟩,by rw [heq]; exact dvd_mul_right _ _,
      by omega,by omega⟩


noncomputable def waste (l W t A : ℕ) :=
  divisions (l*W) (t+1) * peakSize (A^(2*(l*W))) * (2*(l*W))

lemma waste_few (hl : 2 ≤ l) (hw : 2 ≤ W) (h : Few peakSize) (t : ℕ) :
    Few (waste l W t) :=
  ((Few.const _).mul (h.compose_power (by nlinarith))).mul (Few.const _)

#print axioms active_abundance
#print axioms fall_to_wide_mesh

lemma large_retained (hnp : ¬Perm) (hr : Regime l B) (hm : l ≤ m)
    (hf : 2*m ≤ t+1) (ht : t ≤ l*m) (hw : 2 ≤ W) (ha : B ≤ A)
    (hcnt : A^2 ≤ activeCount m t (A^W)) (hloss : waste l W t A < A) :
    ∃ P : Finset ℕ, A < P.card ∧ ∀ p ∈ P, A < p ∧ p ≤ A^W ∧ Retained l m t p := by
  classical
  have hl := hr.1
  have hb := hr.2.1
  have hx : 1 < A := by omega
  have hx' := lg_pos hx
  let U := activeSet m t (A^W)
  let S := U.filter (fun p => A < p)
  have hcnt' : A^2 ≤ U.card := hcnt
  have hsmall : (U.filter (fun p => ¬ A < p)).card ≤ A+1 := by
    apply le_trans _ (Finset.card_range _).le
    apply Finset.card_le_card
    exact fun p hp => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hp).2; omega)
  have htot := Finset.card_filter_add_card_filter_not (s := U) (fun p => A < p)
  have hS : A^2 ≤ S.card+(A+1) := hcnt'.trans (htot.symm.le.trans (Nat.add_le_add_left hsmall _))
  let T := meshSet hnp (2*((l*W:ℕ):ℝ)*lg A) (l*W) (t+1)
  have htop := (peakSize_spec hnp hr
    (ha.trans (Nat.le_self_pow (by nlinarith : 2*(l*W) ≠ 0) A))).1
  rw [lg_pow,Nat.cast_mul,Nat.cast_ofNat] at htop
  have ht' : T.card ≤ divisions (l*W) (t+1)*peakSize (A^(2*(l*W))) :=
    mesh_upper hnp (by nlinarith) (by positivity) htop
  have hbad : (S.filter (fun p => ¬ClearFall m t p)).card ≤ waste l W t A := by
    apply le_trans _ (Nat.mul_le_mul_right _ ht')
    apply charge_many T _ hx
    intro p hp
    obtain ⟨hp,hc⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp,hl'⟩ := Finset.mem_filter.mp hp
    obtain ⟨hh,ha'⟩ := mem_active.mp hp
    exact ⟨hl',ha'.1,fall_to_wide_mesh hnp hl hw (by omega) ht hx hl' hh ha'.1 hc⟩
  have hc := Finset.card_filter_add_card_filter_not (s := S) (ClearFall m t)
  have hlarge : 3*A+1 < A^2 := by nlinarith
  refine ⟨S.filter (ClearFall m t),by omega,fun p hp => ?_⟩
  obtain ⟨hp,hgood⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp,hl'⟩ := Finset.mem_filter.mp hp
  obtain ⟨hh,hact⟩ := mem_active.mp hp
  exact ⟨hl',hh,⟨hact.1,hact,hgood,ht,hf,hm⟩⟩

#print axioms large_retained
