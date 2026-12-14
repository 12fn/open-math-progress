import FeeMesh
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

def PassedAt (l M b p d : ℕ) : Prop :=
  ∀ v ≥ 2, v < d → (p*v-32).Prime →
    ∃ s > M, s.Prime ∧ s ∣ v ∧ p*v ≤ s^l ∧ ClearTo b s (p*v)

structure BelowSquare (l M b p y : ℕ) : Prop where
  prime : p.Prime
  via : ∃ c d, 2 ≤ c ∧ c < d ∧ d < p ∧ (p*c-32).Prime ∧ y = p*d ∧
    PassedAt l M b p d

lemma PassedAt.lower (h : PassedAt l M b p d) (hv : 2 ≤ v)
    (hd : v < d) (hpr : (p*v-32).Prime) : p*v ≤ v^l := by
  obtain ⟨s,_,_,hs,hb,_⟩ := h v hv hd hpr
  exact hb.trans (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) hs) _)

lemma BelowSquare.desert (h : BelowSquare l M b p y) (hl : 2 ≤ l)
    (hv : 2 ≤ v) (hpr : (p*v-32).Prime) : p*v ≤ v^l := by
  obtain ⟨c,d,hc,hcd,_,hpc,_,hh⟩ := h.via
  rcases lt_or_ge v d with hlt|hge
  · exact hh.lower hv hlt hpr
  have le := hh.lower hc hcd hpc
  rw [show l = l-1+1 by omega,pow_succ] at le ⊢
  exact Nat.mul_le_mul_right _ ((Nat.le_of_mul_le_mul_right le (by omega)).trans
    (Nat.pow_le_pow_left (by omega : c ≤ v) _))

lemma Site.passed (h : Site l M H R i) (hr : Regime l B) (hm : B ≤ M)
    (hs : Sealed b D) (hd : D ≤ M) (hp : (a i).Prime) (hy : a (i+1) = a i*d) :
    PassedAt l M b (a i) d := by
  have hi := h.index
  have hl := hr.1
  have hb := hr.2.1.trans hm
  have hpow : l ≤ 2*l^3 := by nlinarith [show 4 ≤ l^2 by nlinarith]
  have hgt := (Nat.pow_le_pow_right (by omega : 0 < M) hpow).trans_lt
    (h.peaks _ hp (dvd_refl _)).1
  have hx := hb.trans_lt ((Nat.le_self_pow (by omega : l ≠ 0) M).trans_lt hgt)
  intro v hv hvd hvp
  obtain ⟨s,hsm,hsp,hsd,hbd,j,hj,hje⟩ := prior_multipliers hb hgt hx
    (fun n hn => (hr.2.2.1 _ (hm.trans hn)).2) hp (by omega : 2 ≤ i) rfl hy hv hvd hvp
  have hj' := (a_odd_and_ge_35 hj.1).2
  have hjm := (hd.trans_lt hsm).trans_le (Nat.le_of_dvd (by omega) hj.2.2.1)
  exact ⟨s,hsm,hsp,hsd,hbd,hje ▸ hs.2 _ hj.1 hjm s hsp hj.2.2.1⟩

#print axioms Site.passed

lemma Site.below (h : Site l M H R i) (hr : Regime l B) (hm : B ≤ M)
    (hs : Sealed b D) (hd : D ≤ M) (hy : a (i+1) < (a i).minFac^2) :
    BelowSquare l M b (a i) (a (i+1)) := by
  obtain ⟨J,hj,_⟩ := h.crossing
  have hi := h.index
  have hx := (a_odd_and_ge_35 (by omega : 2 ≤ i)).2
  have hy' := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
  have hh : ¬FullUp J i := by
    have he := (hj.sizes.2.1.trans_le (lg_le (by omega) hy.le))
    rw [lg_pow] at he
    norm_num at he
    exact he.not_ge
  obtain ⟨hp,_,hle,c,hc,_,hce⟩ := hj.full_indirect hh
  have hlt := lt_of_lg (by omega : 0 < a (i+1)) (hle.trans_lt hj.sizes.2.1)
  rw [hce] at hlt
  obtain ⟨d,hde⟩ := (prime_neighbors (by omega) hp).2
  have hcd := Nat.lt_of_mul_lt_mul_left (hlt.trans_eq hde)
  have hpr : (a (i-1)-32).Prime := sub_32_mapsTo (Set.mem_Ici.mpr (by omega : 1 ≤ i-1))
  rw [hce] at hpr
  rw [hp.minFac_eq,sq,hde] at hy
  have he := Nat.lt_of_mul_lt_mul_left hy
  exact ⟨hp,c,d,hc,hcd,he,hpr,hde,h.passed hr hm hs hd hp hde⟩

#print axioms Site.below

structure DualCross (l M b x y : ℕ) : Prop where
  left : (x-32).Prime
  right : (y-32).Prime
  lt : x < y
  shared : ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p ∣ y
  factors : ∀ p : ℕ, p.Prime → p ∣ x → M^(2*l^3) < p ∧ y ≤ p^l ∧ ClearTo b p y
  low : dues (2*l^3) x y = ∅
  mid : (dues (2*l+1) x y).card < 2*divisions (l^2) (2*l)
  square : x.minFac^2 ≤ y ∨ BelowSquare l M b x y

lemma dual_cross (hnp : ¬Perm) (hr : Regime l B) (b N : ℕ) :
    ∃ M ≥ N, ∃ x y, DualCross l M b x y := by
  obtain ⟨D,hs⟩ := seal_exists hnp b
  let M := max (max N B) (max D (a 3))
  have hm : B ≤ M := le_trans (le_max_right _ B) (le_max_left _ _)
  have hd : D ≤ M := le_trans (le_max_left D _) (le_max_right _ _)
  have h3 : a 3 ≤ M := le_trans (le_max_right _ (a 3)) (le_max_right _ _)
  obtain ⟨H,R,S,hf⟩ := sites hnp hr hm
  obtain ⟨i,hi,h0,h1⟩ := hf.selected hnp hr hm h3
  have h := hf.site i hi
  obtain ⟨J,hj,_⟩ := h.crossing
  have hi' := h.index
  have hu := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
  have hv := (a_odd_and_ge_35 (by omega : 2 ≤ i)).2
  obtain ⟨p,_,hpp,hpx,hpy⟩ := has_shared i (by omega)
  refine ⟨M,(le_max_left N B).trans (le_max_left _ _),a i,a (i+1),
    sub_32_mapsTo (Set.mem_Ici.mpr (by omega : 1 ≤ i)),
    sub_32_mapsTo (Set.mem_Ici.mpr (by omega : 1 ≤ i+1)),
    lt_of_lg (by omega) (hj.sizes.1.trans_lt hj.sizes.2.1),⟨p,hpp,hpx,hpy⟩,?_,
    Finset.card_eq_zero.mp h0,h1,or_iff_not_imp_left.mpr
      (fun hlt => h.below hr hm hs hd (lt_of_not_ge hlt))⟩
  intro p hp hpx
  obtain ⟨hgt,_,_,_,hb⟩ := h.peaks p hp hpx
  have hl := hr.1
  have hD := ((hd.trans (Nat.le_self_pow (by positivity : 2*l^3 ≠ 0) M)).trans_lt
    hgt).trans_le (Nat.le_of_dvd (by omega) hpx)
  exact ⟨hgt,hb,hs.2 i (by omega) hD p hp hpx⟩

#print axioms dual_cross
