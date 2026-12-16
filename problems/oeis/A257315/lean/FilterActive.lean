import MaxActivity
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

def Tested (m t p c : ℕ) : Prop :=
  2 ≤ c ∧ (p*c-32).Prime ∧ (m:ℝ)*lg (p*c) ≤ t*lg p

lemma Tested.positive (h : Tested m t p c) : 32 < p*c := by
  have := h.2.1.two_le
  omega

lemma Tested.bound (h : Tested m t p c) (hm : 1 ≤ m) (ht : t ≤ l*m)
    (hp : p.Prime) : p*c ≤ p^l := by
  have hv : (t:ℝ) ≤ l*m := by exact_mod_cast ht
  apply le_of_lg (pow_pos hp.pos _)
  rw [lg_pow]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < m)
  linarith [mul_le_mul_of_nonneg_right hv (lg_pos hp.one_lt).le,h.2.2]

lemma ActiveAt.use (h : ActiveAt m t p) (hm : 1 ≤ m) (hc : Tested m t p c)
    (hb : 35 < p) (h3 : a 3 < p) :
    ∃ i ≥ 4, a i = p*c := by
  obtain ⟨hp,i,hi,hd,hh⟩ := h
  have hy := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
  have hle : p*c ≤ a (i+1) :=
    le_of_lg (by omega) (le_of_mul_le_mul_left (hc.2.2.trans hh) (by positivity))
  have he : p*c-32+32 = p*c := by have := hc.positive; omega
  obtain ⟨k,hk,hke⟩ : ∃ k ≥ 1, a k = p*c := by
    rcases hle.eq_or_lt with heq | hlt
    · exact ⟨i+1,by omega,heq.symm⟩
    obtain ⟨k,hk,_,hke⟩ := saturated hi hp hd hc.2.1
      (by rw [he]; exact dvd_mul_right _ _) (by rwa [he])
    exact ⟨k,hk,hke.trans he⟩
  refine ⟨k,?_,hke⟩
  have hle' := Nat.le_mul_of_pos_right p (by have := hc.1; omega : 0 < c)
  by_contra! hlt
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl|rfl|rfl
  · have : a 1 = 34 := rfl
    omega
  · have : a 2 = 35 := rfl
    omega
  omega

def ClearFall (m t p : ℕ) : Prop :=
  ∀ c, Tested m t p c → ∀ i ≥ 4, a i = p*c →
    (t+1:ℝ)*lg (p*c) < (t+2:ℝ)*lg (capped (i+1))

lemma fall_to_mesh (hnp : ¬Perm) (hl : 2 ≤ l) (hm : 1 ≤ m) (ht : t ≤ l*m)
    (hx : 1 < X) (he : X < p) (hhi : p ≤ X^2) (hp : p.Prime)
    (h : ¬ClearFall m t p) :
    ∃ i ∈ meshSet hnp (2*l*lg X) l (t+1), p ∣ a i ∧ 0 < a i ∧ a i ≤ X^(2*l) := by
  unfold ClearFall at h
  push Not at h
  obtain ⟨c,hc,i,hi,heq,hdrop⟩ := h
  have hlow := hc.positive
  have h2 := hc.1
  have hb : p*c ≤ X^(2*l) := (hc.bound hm ht hp).trans
    ((Nat.pow_le_pow_left hhi _).trans_eq (pow_mul _ _ _).symm)
  have hlog := lg_le (by omega : 0 < p*c) hb
  rw [lg_pow,Nat.cast_mul,Nat.cast_ofNat] at hlog
  have hnp' : ¬(a i).Prime := by rw [heq]; exact Nat.not_prime_mul hp.ne_one (by omega)
  have hlt := lg_lt (by omega : 0 < X) (he.trans_le
    (Nat.le_mul_of_pos_right p (by omega : 0 < c)))
  have hd : ((t+1:ℕ)+1:ℝ)*lg (capped (i+1)) ≤ (t+1:ℕ)*lg (p*c) := by
    push_cast; linarith
  have hx' := lg_pos hx
  obtain ⟨j,hj,hj',hj''⟩ := tick_between hl (by positivity) hlog
    (mul_lt_mul_of_pos_left hlt (by positivity)) hd (Real.log_natCast_nonneg _)
  have hcd : CapDown (tick (2*l*lg X) l (t+1) j) i :=
    ⟨hi,by rwa [capped_eq hnp',heq],hj'⟩
  exact ⟨i,Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr hj,
    (cap_finite hnp _).mem_toFinset.mpr hcd⟩,by rw [heq]; exact dvd_mul_right _ _,
      by omega,by omega⟩


lemma large_parts (hX : 1 < X) (ha : 0 < y) (hb : y ≤ X^d)
    (P : Finset ℕ) (hp : ∀ p ∈ P, X < p ∧ p.Prime ∧ p ∣ y) : P.card ≤ d := by
  have hsub : P ⊆ y.primeFactors := fun p h => Nat.mem_primeFactors.mpr
    ⟨(hp _ h).2.1,(hp _ h).2.2,ha.ne'⟩
  have he : X^P.card ≤ ∏ p ∈ P, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' (fun p h => (hp p h).1.le)
  exact (Nat.pow_le_pow_iff_right hX).mp (he.trans
    ((Nat.le_of_dvd ha ((Finset.prod_dvd_prod_of_subset P _ id hsub).trans
      (Nat.prod_primeFactors_dvd y))).trans hb))

lemma charge_many (T P : Finset ℕ) (hx : 1 < X)
    (h : ∀ p ∈ P, X < p ∧ p.Prime ∧
      ∃ i ∈ T, p ∣ a i ∧ 0 < a i ∧ a i ≤ X^d) : P.card ≤ T.card * d := by
  classical
  choose! f hf using fun p hp => (h p hp).2.2
  have he := Finset.sum_fiberwise_of_maps_to (s := P) (t := T) (g := f)
    (fun p hp => (hf p hp).1) (fun _ => (1:ℕ))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at he
  rw [← he,← smul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  let Q := P.filter fun p => f p = i
  rcases Q.eq_empty_or_nonempty with hQ|hQ
  · change Q.card ≤ d
    simp [hQ]
  obtain ⟨p,hp⟩ := hQ
  obtain ⟨hp₁,hi⟩ := Finset.mem_filter.mp hp
  obtain ⟨_,_,ha,hb⟩ := hf p hp₁
  rw [hi] at ha hb
  apply large_parts hx ha hb
  intro q hq
  obtain ⟨hq,heq⟩ := Finset.mem_filter.mp hq
  exact ⟨(h q hq).1,(h q hq).2.1,by rw [← heq]; exact (hf q hq).2.1⟩

lemma clear_collection (hnp : ¬Perm) (hl : 2 ≤ l) (hm : 1 ≤ m)
    (ht : t ≤ l*m) (hcap : ∀ J, capCount J ≤ C) (h : ¬Scattered m t)
    (K D : ℕ) : ∃ X ≥ D, ∃ P : Finset ℕ, K < P.card ∧ ∀ p ∈ P,
      X < p ∧ p ≤ X^2 ∧ ActiveAt m t p ∧ ClearFall m t p := by
  classical
  obtain ⟨X,hX,S,hS,hs⟩ := not_scattered h
    (K+divisions l (t+1)*C*(2*l)) (max D 2)
  have hx : 1 < X := by omega
  have hx' := lg_pos hx
  let T := meshSet hnp (2*l*lg X) l (t+1)
  have ht' : T.card ≤ divisions l (t+1)*C :=
    mesh_upper hnp hl (by positivity) (fun J _ => hcap J)
  have hbad : (S.filter (fun p => ¬ClearFall m t p)).card ≤ divisions l (t+1)*C*(2*l) := by
    apply le_trans _ (Nat.mul_le_mul_right _ ht')
    apply charge_many T _ hx
    intro p hp
    obtain ⟨hp,hc⟩ := Finset.mem_filter.mp hp
    obtain ⟨hl',hh,ha⟩ := hs p hp
    exact ⟨hl',ha.1,fall_to_mesh hnp hl hm ht hx hl' hh ha.1 hc⟩
  have hc := Finset.card_filter_add_card_filter_not (s := S) (ClearFall m t)
  refine ⟨X,by omega,S.filter (ClearFall m t),by omega,fun p hp => ?_⟩
  obtain ⟨hp,hf⟩ := Finset.mem_filter.mp hp
  obtain ⟨h1,h2,h3⟩ := hs p hp
  exact ⟨h1,h2,h3,hf⟩

#print axioms clear_collection

