import TwoBounds
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}
variable {F G H₁ J₁ : ℕ → ℕ} {R₁ : ℕ}
variable {Q T : ℕ → ℕ} {P : ℕ → ℕ → Prop}
variable {S : Finset ℕ} {H₂ : ℕ → ℕ}
variable {f g : ℕ → ℕ} {t₁ t₂ : ℕ → ℕ} {marks : ℕ → ℕ → ℕ}
variable {I : Finset (ℕ × ℕ)} {Z₁ : ℕ × ℕ → ℕ → ℕ} {P₁ : ℕ → ℕ → ℕ}

def RootBill (l x m : ℕ) : Prop :=
  (m-32).Prime ∧ m ≤ x ∧ ∃ p c : ℕ, p.Prime ∧ p ∣ x ∧ m = p*c ∧ c^2 ≤ p ∧
    ∃ t : ℕ, t.Prime ∧ t ∣ c ∧ t^l < p

open scoped Classical in
noncomputable def rootBills (l x : ℕ) :=
  (Finset.range (x+1)).filter (RootBill l x)

lemma mem_rootBills : m ∈ rootBills l x ↔ RootBill l x m := by
  classical
  exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h.2.1),h⟩⟩

lemma RootBill.bound (h : RootBill l x m) :
    ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p ∣ m ∧ m ≤ p^2 := by
  obtain ⟨_,_,p,c,hp,hd,rfl,hc,_⟩ := h
  exact ⟨p,hp,hd,dvd_mul_right _ _,by rw [sq]; exact Nat.mul_le_mul_left _ ((Nat.le_self_pow (by decide : 2 ≠ 0) c).trans hc)⟩

lemma SeparatedSources.roots (h : SeparatedSources S) (l : ℕ) :
    Set.PairwiseDisjoint (↑S : Set ℕ) (fun i => rootBills l (a i)) := by
  intro i hi j hj hne
  apply Finset.disjoint_left.mpr
  intro m h1 h2
  obtain ⟨p,hp,hd,hpm,hb⟩ := (mem_rootBills.mp h1).bound
  obtain ⟨q,hq,hd',hqm,hb'⟩ := (mem_rootBills.mp h2).bound
  have := (mem_rootBills.mp h1).1.two_le
  obtain rfl := large_factor_eq (by omega) hp hq hpm hqm hb hb'
  exact hne (h i hi j hj p hp hd hd')

lemma root_cap (hr : Regime l B) (hm : B ≤ M) (hk : 4 ≤ k)
    (hp : p.Prime) (hgt : M^(2*l^3) < p)
    (he : a k = p*c) (hc : c^2 ≤ p)
    (ht : t.Prime) (hd : t ∣ c) (hlt : t^l < p) :
    (2*(l:ℝ)+1)*lg (capped (k+1)) ≤ 2*l*lg (p*c) := by
  have hl := hr.1
  have hb := hr.2.1
  have hv := (a_odd_and_ge_35 (by omega : 2 ≤ k)).2
  have hv' := (a_odd_and_ge_35 (by omega : 2 ≤ k+1)).2
  have hpc : 0 < p*c := by omega
  have hc' : 0 < c := Nat.pos_of_mul_pos_left hpc
  have htc := Nat.le_of_dvd hc' hd
  have hex : 2*l+1 ≤ 2*l^3 := by nlinarith [show 4 ≤ l^2 by nlinarith]
  have hu : M^(2*l+1) < p := (Nat.pow_le_pow_right (by omega) hex).trans_lt hgt
  have hvu : a (k+1) ≤ (max M t)^l := (hr.2.2.1 _ (hm.trans (le_max_left _ t))).2
    k (by omega) t ht (hd.trans (by rw [he]; exact dvd_mul_left _ _)) (le_max_right _ _)
  have hvp : a (k+1) < p := by
    rcases le_total M t with h1|h1
    · rw [max_eq_right h1] at hvu
      exact hvu.trans_lt hlt
    rw [max_eq_left h1] at hvu
    exact hvu.trans_lt ((Nat.pow_le_pow_right (by omega) (by omega : l ≤ 2*l+1)).trans_lt hu)
  have hcap : capped (k+1) ≤ p ∧ capped (k+1) ≤ (max M c)^l := by
    by_cases hx : (a (k+1)).Prime
    · have hdiv := (prime_neighbors (by omega) hx).1
      rw [Nat.add_sub_cancel,he] at hdiv
      have hd' := (hx.dvd_mul.mp hdiv).resolve_left (fun hh =>
        hvp.ne ((Nat.prime_dvd_prime_iff_eq hx hp).mp hh))
      have hsq := (capped_bounds (by omega : 3 ≤ k+1)).2.trans
        (Nat.pow_le_pow_left (Nat.le_of_dvd hc' hd') 2)
      exact ⟨hsq.trans hc,hsq.trans ((Nat.pow_le_pow_right hc' hl).trans
        (Nat.pow_le_pow_left (le_max_right M c) l))⟩
    rw [capped_eq hx]
    exact ⟨hvp.le,hvu.trans (Nat.pow_le_pow_left (max_le_max_left _ htc) _)⟩
  have hpos := capped_pos (by omega : 3 ≤ k+1)
  have h1 := lg_le hpos hcap.1
  have h2 := lg_le hpos hcap.2
  rw [lg_pow] at h2
  rw [lg_prod hp.pos hc']
  have hl' : (2:ℝ) ≤ l := by exact_mod_cast hl
  have hc0 : 0 ≤ lg c := Real.log_natCast_nonneg _
  rcases le_total M c with ht|ht
  · rw [max_eq_right ht] at h2
    linarith [mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 2*l by positivity),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) l) hc0]
  rw [max_eq_left ht] at h2
  have h3 := lg_lt (pow_pos (by omega : 0 < M) _) hu
  rw [lg_pow] at h3
  push_cast at h3
  linarith [mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 2*l-1 by linarith),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) l) hc0,lg_pos (by omega : 1 < M)]

#print axioms root_cap

lemma Site.root_payment (h : Site l M H R i) (hr : Regime l B)
    (hm : B ≤ M) (hm' : a 3 ≤ M) (hd : RootBill l (a i) m) :
    ∃ k, PaidDrop H R l (2*l+1) m k := by
  obtain ⟨hpr,hmx,p,c,hp,hpx,rfl,hc,t,ht,htd,hpow⟩ := hd
  obtain ⟨hbig,hrp,hhp,hph,_⟩ := h.peaks p hp hpx
  have hi := h.index
  obtain ⟨J,hj,hceiling⟩ := h.crossing
  have hv := (a_odd_and_ge_35 (by omega : 2 ≤ i)).2
  have hv' := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
  have hxy := lt_of_lg (by omega : 0 < a (i+1)) (hj.sizes.1.trans_lt hj.sizes.2.1)
  have := hpr.two_le
  have heq : p*c-32+32 = p*c := by omega
  obtain ⟨k,hk,hke⟩ := saturated_incl (by omega : 2 ≤ i) hp hpx hpr
    (by rw [heq]; exact dvd_mul_right _ _) (by omega)
  rw [heq] at hke
  have hl := hr.1
  have hb := hr.2.1
  have hmp := (Nat.le_self_pow (by positivity : 2*l^3 ≠ 0) M).trans_lt hbig
  have hpm := Nat.le_of_dvd (by omega : 0 < p*c) (dvd_mul_right p c)
  have hk4 : 4 ≤ k := by
    by_contra! hn
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl|rfl|rfl
    · have : a 1 = 34 := rfl; omega
    · have : a 2 = 35 := rfl; omega
    omega
  have hle := lg_le hp.pos hpm
  have hmax := (lg_le (by omega : 0 < p*c) hmx).trans (hj.sizes.1.trans hceiling)
  refine ⟨k,hk4,hke,lg (p*c),hrp.trans_le hle,hhp.trans_le
    (mul_le_mul_of_nonneg_left hle (sq_nonneg _)),hmax,?_,?_⟩
  · exact lg_le (by omega) (hke.ge.trans (capped_bounds (by omega : 3 ≤ k)).1)
  push_cast
  exact root_cap hr hm hk4 hp hbig hke hc ht htd hpow

noncomputable def rootSize (l i : ℕ) := (rootBills l (a i)).card

lemma SiteFamily.root_sum (h : SiteFamily l M H R S) (hnp : ¬Perm) (hr : Regime l B)
    (hm : B ≤ M) (hm' : a 3 ≤ M) :
    ∑ i ∈ S, rootSize l i ≤ divisions (l^2) (2*l)*capCount H := by
  let F := fun i => rootBills l (a i)
  have hs : S.biUnion F ⊆ (topMesh hnp H l).image a := by
    intro m hmem
    obtain ⟨i,hi,hmi⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨k,hk⟩ := (h.site i hi).root_payment hr hm hm' (mem_rootBills.mp hmi)
    obtain ⟨j,hj,hj',hd⟩ := hk.mid hr.1 h.hi
    exact Finset.mem_image.mpr ⟨k,Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hj,hj'⟩,(cap_finite hnp _).mem_toFinset.mpr hd⟩,hk.val⟩
  have hc := (Finset.card_le_card hs).trans (Finset.card_image_le.trans (h.mesh hnp hr.1))
  rw [Finset.card_biUnion (h.sep.roots l)] at hc
  exact hc

#print axioms SiteFamily.root_sum
