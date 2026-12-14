import ActiveFactors
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

open scoped Classical in
noncomputable def nearPool (l m p : ℕ) :=
  (Finset.range (p^2+1)).filter (NearFactor l m p)

lemma mem_nearPool : s ∈ nearPool l m p ↔ NearFactor l m p s := by
  classical
  rw [nearPool,Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h.2.2),h⟩⟩

open scoped Classical in
noncomputable def wideHits (n p : ℕ) :=
  (Finset.range (p^2+1)).filter (fun c => WithinTop n p c ∧ (p*c-32).Prime)

lemma WithinTop.le_square (hc : WithinTop n p c) (hn : 1 ≤ n) (hp : p.Prime) :
    c ≤ p^2 := by
  apply le_of_lg (pow_pos hp.pos _)
  rw [lg_pow]; norm_num
  exact (hc.logs hn hp.one_lt).2.1

lemma mem_wideHits (hn : 1 ≤ n) (hp : p.Prime) :
    c ∈ wideHits n p ↔ WithinTop n p c ∧ (p*c-32).Prime := by
  classical
  rw [wideHits,Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (h.1.le_square hn hp)),h⟩⟩

lemma WithinTop.word (hc : WithinTop n p c) (hr : Regime l B) (hm : l ≤ m)
    (hn : 4*m ≤ n) (hp : p.Prime) (hb : B^(4*l) < p) (hi : 4 ≤ i)
    (he : a i = p*c) (hne : a (i+1) ≠ p)
    (hy : (n:ℝ)*lg (p*c) ≤ (n+1:ℝ)*lg (capped (i+1))) :
    c ∈ factorWords (nearPool l m p) (4*l) := by
  have hl := hr.1
  apply word_of_bound _ hp.pos (by omega : 0 < 2*l) (by have := hc.1; omega)
  · intro s hs hd
    have hh := hc.all_active hr hm hn hp hb hi he hne hy s hs hd
    exact ⟨mem_nearPool.mpr hh,hh.2.1⟩
  exact (Nat.pow_le_pow_left (hc.le_square (by omega) hp) _).trans
    (by rw [← pow_mul,show 2*(2*l) = 4*l by omega])

def WideStep (n p : ℕ) : Prop :=
  p.Prime ∧ ∃ i ≥ 2, p ∣ a i ∧ (2*n+1:ℝ)*lg p < n*lg (a (i+1))

lemma WideStep.used (h : WideStep n p) (hn : 1 ≤ n) (hp : 35 < p)
    (h3 : a 3 < p) (hc : c ∈ wideHits n p) : ∃ k ≥ 4, a k = p*c := by
  obtain ⟨hp',i,hi,hd,hgt⟩ := h
  obtain ⟨hsize,hpr⟩ := (mem_wideHits hn hp').mp hc
  have hge := hpr.two_le
  have he : p*c-32+32 = p*c := by omega
  have h2 := hsize.1
  have hlt : p*c-32+32 < a (i+1) := by
    rw [he]
    apply lt_of_lg (by have := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2; omega)
    rw [lg_prod hp'.pos (by omega)]
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) n)
    linarith [hsize.2]
  obtain ⟨k,hk,_,he'⟩ := saturated hi hp' hd hpr
    (by rw [he]; exact dvd_mul_right _ _) hlt
  rw [he] at he'
  refine ⟨k,?_,he'⟩
  have hle := Nat.le_mul_of_pos_right p (by omega : 0 < c)
  by_contra! hle'
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl|rfl|rfl
  · have : a 1 = 34 := rfl
    omega
  · have : a 2 = 35 := rfl
    omega
  omega


def wideLimit (l n K C : ℕ) := (K+1)^(4*l) + (divisions l n*C+1)

lemma WideStep.few_to (h : WideStep n p) (hnp : ¬Perm) (hr : Regime l B)
    (hm : l ≤ m) (hn : 4*m ≤ n)
    (hb : B^(4*l) < p) (h3 : a 3 < p)
    (hcap : ∀ J ≤ 3*lg p, capCount J ≤ C) (hpool : (nearPool l m p).card ≤ K) :
    (wideHits n p).card ≤ wideLimit l n K C := by
  classical
  have hl := hr.1
  have hp := h.1
  have hn' : 1 ≤ n := by omega
  have hbp := hr.2.1.trans_lt ((Nat.le_self_pow (by omega : 4*l ≠ 0) B).trans_lt hb)
  let W := factorWords (nearPool l m p) (4*l)
  let T := wideHits n p \ W
  have he (c : ℕ) (hc : c ∈ T) := h.used hn' hbp h3 (Finset.mem_sdiff.mp hc).1
  choose! g hg using he
  have hinj : Set.InjOn g ↑T := by
    intro c hc d hd heq
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [← (hg c hc).2,← (hg d hd).2,heq]
  let V := T.image g
  have h1 : (V.filter (fun i => ¬a (i+1) ≠ p)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hi' := of_not_not (Finset.mem_filter.mp hi).2
    have hj' := of_not_not (Finset.mem_filter.mp hj).2
    exact Nat.succ.inj (a_injOn (Set.mem_Ici.mpr (Nat.succ_pos i))
      (Set.mem_Ici.mpr (Nat.succ_pos j)) (hi'.trans hj'.symm))
  have h2 : (V.filter (fun i => a (i+1) ≠ p)).card ≤ divisions l n*C := by
    have hpos := lg_pos hp.one_lt
    apply le_trans _ (mesh_upper hnp hl (by positivity : 0 < 3*lg p) (l := l) (n := n)
      hcap)
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hi,hne⟩ := Finset.mem_filter.mp hi
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hk,hke⟩ := hg c hc
    obtain ⟨hw,hnot⟩ := Finset.mem_sdiff.mp hc
    have ht := ((mem_wideHits hn' hp).mp hw).1
    have hlt : (n+1:ℝ)*lg (capped (g c+1)) < n*lg (p*c) :=
      lt_of_not_ge (fun hle => hnot (ht.word hr hm hn hp hb hk hke hne hle))
    obtain ⟨j,hj,hj'⟩ := ht.mesh hl hn' hp hk hke hlt.le
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr hj,
      (cap_finite hnp _).mem_toFinset.mpr hj'⟩
  have hV : V.card = T.card := Finset.card_image_of_injOn hinj
  have ht := Finset.card_filter_add_card_filter_not (s := V) (fun i => a (i+1) ≠ p)
  have hw : W.card ≤ (K+1)^(4*l) := (factor_size _ _).trans
    (Nat.pow_le_pow_left (by omega) _)
  have hsub : wideHits n p ⊆ W ∪ T := by
    intro c hc
    by_cases hd : c ∈ W
    · exact Finset.mem_union_left _ hd
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hc,hd⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add hw (by omega)))

lemma WideStep.few (h : WideStep n p) (hnp : ¬Perm) (hr : Regime l B)
    (hm : l ≤ m) (hn : 4*m ≤ n)
    (hb : B^(4*l) < p) (h3 : a 3 < p)
    (hcap : ∀ J, capCount J ≤ C) (hpool : (nearPool l m p).card ≤ K) :
    (wideHits n p).card ≤ wideLimit l n K C :=
  h.few_to hnp hr hm hn hb h3 (fun J _ => hcap J) hpool

#print axioms WideStep.few_to
#print axioms WideStep.few
