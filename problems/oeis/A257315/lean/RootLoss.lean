import LocalBand
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}

def Sealed (b D : ℕ) : Prop := 35 ≤ D ∧ ∀ i ≥ 2, D < a i →
    ∀ s : ℕ, s.Prime → s ∣ a i → ClearTo b s (a (i+1))

lemma seal_exists (hn : ¬Perm) (b : ℕ) : ∃ D, Sealed b D := by
  obtain ⟨M,hM⟩ := small_factor_bound hn b
  obtain ⟨N,hN⟩ := small_factor_bound hn M
  refine ⟨max 35 N,le_max_left _ _,fun i hi hgi s hs hd => clear_departure hM hi hs hd ?_⟩
  exact lt_of_not_ge (fun hle => hgi.not_ge
    ((hN i (by omega) s hs hle hd).trans (le_max_right _ _)))

def RootHit (p c : ℕ) : Prop := 2 ≤ c ∧ c^2 ≤ p ∧ (p*c-32).Prime

def RootRegular (b n p c : ℕ) : Prop :=
  RootHit p c ∧ ∃ s : ℕ, s.Prime ∧ s ∣ c ∧ ∃ z : ℕ,
    z.Prime ∧ s ∣ z+32 ∧ Small b (z+32) ∧ (z+32)^(n+1) ≤ (p*c)^n

open scoped Classical in
noncomputable def rootHits (p : ℕ) := (Finset.range (p+1)).filter (RootHit p)
open scoped Classical in
noncomputable def regularHits (b n p : ℕ) :=
  (Finset.range (p+1)).filter (RootRegular b n p)

lemma RootHit.lt (h : RootHit p c) : c < p :=
  lt_of_lt_of_le (by simpa using Nat.pow_lt_pow_right h.1 (by decide : 1 < 2)) h.2.1

lemma mem_rootHits : c ∈ rootHits p ↔ RootHit p c := by
  classical
  rw [rootHits,Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨Finset.mem_range.mpr (by have := h.lt; omega),h⟩⟩

lemma mem_regularHits : c ∈ regularHits b n p ↔ RootRegular b n p c := by
  classical
  rw [regularHits,Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨Finset.mem_range.mpr (by have := h.1.lt; omega),h⟩⟩

def ActiveRoot (N p : ℕ) : Prop :=
  p.Prime ∧ ∃ i < N, 2 ≤ i ∧ p ∣ a i ∧ p^3 ≤ a (i+1)^2

lemma ActiveRoot.used (h : ActiveRoot N p) (hp : 35 < p) (hc : RootHit p c) :
    ∃ k ≥ 3, k ≤ N ∧ a k = p*c := by
  obtain ⟨hpp,i,hiN,hi,hd,hy⟩ := h
  have hl : p*c ≤ a (i+1) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow]
    exact (Nat.mul_le_mul_left _ hc.2.1).trans (by rwa [← pow_succ])
  have hg := hc.2.2.two_le
  have he : p*c-32+32 = p*c := by omega
  obtain ⟨k,hk,hki,hke⟩ : ∃ k ≥ 1, k ≤ N ∧ a k = p*c := by
    rcases hl.eq_or_lt with heq|hlt
    · exact ⟨i+1,by omega,by omega,heq.symm⟩
    obtain ⟨k,hk,hki,hke⟩ := saturated hi hpp hd hc.2.2
      (by rw [he]; exact dvd_mul_right _ _) (by rwa [he])
    exact ⟨k,hk,by omega,hke.trans he⟩
  refine ⟨k,?_,hki,hke⟩
  have hlow := Nat.le_mul_of_pos_right p (by have := hc.1; omega : 0 < c)
  by_contra! hle
  rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
  · have : a 1 = 34 := rfl
    omega
  have : a 2 = 35 := rfl
  omega


lemma RootHit.ratio (hc : RootHit p c) (hn : 2 ≤ n) :
    (c^2)^(n+1) ≤ (p*c)^n := by
  rw [pow_succ,mul_pow]
  have := hc.1
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hc.2.1 n) (Nat.pow_le_pow_right (by omega) hn)

lemma RootRegular.fall (hc : RootRegular b n p c) (hn : 2 ≤ n)
    (hs : Sealed b D) (hp : p.Prime) (hb : D < p)
    (hk : 3 ≤ k) (he : a k = p*c) (hx : a (k+1) ≠ p) :
    logStep n ≤ loss k := by
  obtain ⟨h,r,hr,hd,z,hz,hzd,hsm,hpow⟩ := hc
  have h2 := h.1
  have hbig : D < a k := by rw [he]; exact hb.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  have hclear := hs.2 k (by omega) hbig _ hr (hd.trans (by rw [he]; exact dvd_mul_left _ _))
  have hlt := lt_of_not_ge (fun hle => hclear _ hz hzd hle hsm)
  have hnp : ¬(a k).Prime := by rw [he]; exact Nat.not_prime_mul hp.ne_one (by omega)
  have hka := (a_odd_and_ge_35 (by omega : 2 ≤ k)).2
  apply le_max_of_le_left
  rw [adjusted_eq hnp]
  apply height_gap (by omega) (adjusted_ge (by omega : 3 ≤ k+1)) (by omega : 1 ≤ n)
  rw [he]
  by_cases hpr : (a (k+1)).Prime
  · have hd' := (prime_neighbors (by omega) hpr).1
    rw [Nat.add_sub_cancel,he] at hd'
    have hd'' := (hpr.dvd_mul.mp hd').resolve_left (fun hh =>
      hx ((Nat.prime_dvd_prime_iff_eq hpr hp).mp hh))
    have hle := (adjusted_bounds (by omega : 3 ≤ k+1)).2.trans
      (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) hd'') 2)
    exact (Nat.pow_le_pow_left hle _).trans (h.ratio hn)
  rw [adjusted_eq hpr]
  exact (Nat.pow_le_pow_left hlt.le _).trans hpow

lemma root_tally (h : ActiveRoot N p) (hn : 2 ≤ n)
    (hs : Sealed b D) (hb : D < p) :
    ∃ T : Finset ℕ, T ⊆ Finset.range (N+1) ∧ (regularHits b n p).card ≤ T.card+1 ∧
      ∀ k ∈ T, 3 ≤ k ∧ p ∣ a k ∧ a k < p^2 ∧ logStep n ≤ loss k := by
  classical
  let S := regularHits b n p
  have he (c : ℕ) (hc : c ∈ S) := h.used (hs.1.trans_lt hb) (mem_regularHits.mp hc).1
  choose! g hg using he
  let V := S.image g
  let T := V.filter (fun k => a (k+1) ≠ p)
  have hinj : Set.InjOn g ↑S := by
    intro x hx y hy hxy
    apply Nat.eq_of_mul_eq_mul_left h.1.pos
    rw [← (hg x hx).2.2,← (hg y hy).2.2,hxy]
  have hcard : V.card = S.card := Finset.card_image_of_injOn hinj
  have hsmall : (V.filter (fun k => ¬a (k+1) ≠ p)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hi' := of_not_not (Finset.mem_filter.mp hi).2
    have hj' := of_not_not (Finset.mem_filter.mp hj).2
    exact Nat.succ.inj (a_injOn (Set.mem_Ici.mpr (Nat.succ_pos i))
      (Set.mem_Ici.mpr (Nat.succ_pos j)) (hi'.trans hj'.symm))
  refine ⟨T,?_,?_,?_⟩
  · intro k hk
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hk).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hg c hc).2.1)
  · have := Finset.card_filter_add_card_filter_not (s := V) (fun k => a (k+1) ≠ p)
    change S.card ≤ (V.filter (fun k => a (k+1) ≠ p)).card+1
    omega
  intro k hk
  obtain ⟨hk,hne⟩ := Finset.mem_filter.mp hk
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨hk3,_,heq⟩ := hg c hc
  have hr := mem_regularHits.mp hc
  exact ⟨hk3,by rw [heq]; exact dvd_mul_right _ _,by
    rw [heq,pow_two]; exact Nat.mul_lt_mul_of_pos_left hr.1.lt h.1.pos,
    hr.fall hn hs h.1 hb hk3 heq hne⟩

#print axioms root_tally


noncomputable def rootCredit (b n p : ℕ) :=
  (((regularHits b n p).card : ℝ) - 1) * logStep n

lemma root_total_loss (hn : 2 ≤ n) (hs : Sealed b D) (P : Finset ℕ)
    (hh : ∀ p ∈ P, ActiveRoot N p ∧ D < p) :
    ∑ p ∈ P, rootCredit b n p ≤ ∑ i ∈ Finset.range (N+1), loss i := by
  classical
  choose! T hT using fun p hp => root_tally (hh p hp).1 hn hs (hh p hp).2
  have hd : (↑P : Set ℕ).PairwiseDisjoint T := by
    intro p hp q hq hne
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    obtain ⟨hk3,h1,h2,_⟩ := (hT _ hp).2.2 k hk
    obtain ⟨_,h3,h4,_⟩ := (hT _ hq).2.2 k hk'
    have := (a_odd_and_ge_35 (by omega : 2 ≤ k)).2
    exact hne (unique_great_prime (hh p hp).1.1 (hh q hq).1.1 h1 h3 (by omega) h2 h4)
  have hsub : P.biUnion T ⊆ Finset.range (N+1) := by
    intro k hk
    obtain ⟨p,hp,hk⟩ := Finset.mem_biUnion.mp hk
    exact (hT p hp).1 hk
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => loss_nonneg i))
  rw [Finset.sum_biUnion hd]
  apply Finset.sum_le_sum
  intro p hp
  have hc : ((regularHits b n p).card : ℝ) ≤ (T p).card + (1:ℝ) := by
    exact_mod_cast (hT p hp).2.1
  have hl := Finset.sum_le_sum (s := T p)
    (fun i hi => ((hT p hp).2.2 i hi).2.2.2)
  rw [Finset.sum_const,nsmul_eq_mul] at hl
  exact le_trans (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr hc)
    (logStep_pos (by omega : 1 ≤ n)).le) hl

#print axioms root_total_loss

