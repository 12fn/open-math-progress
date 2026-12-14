import ShortTax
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

def ModHit (l p c : ℕ) : Prop :=
  2 ≤ c ∧ (p*c-32).Prime ∧ c^2 ≤ p ∧ c^l < p*c ∧ ∃ t : ℕ, t.Prime ∧ t ∣ c ∧ t^l < p

open scoped Classical in
noncomputable def modHits (l p : ℕ) := (Finset.range (p+1)).filter (ModHit l p)

lemma mem_modHits : c ∈ modHits l p ↔ ModHit l p c := by
  classical
  exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_self_pow (by decide : 2 ≠ 0) c).trans h.2.2.1)),h⟩⟩

lemma hit_small (hl : 2 ≤ l) (hc : 2 ≤ c) (hp : (p*c-32).Prime)
    (hpc : c^l < p) : ModHit l p c := by
  have hmin := Nat.minFac_prime (by omega : c ≠ 1)
  exact ⟨hc,hp,(Nat.pow_le_pow_right (by omega) hl).trans hpc.le,
    hpc.trans_le (Nat.le_mul_of_pos_right _ (by omega)),_,hmin,Nat.minFac_dvd _,
    (Nat.pow_le_pow_left (Nat.minFac_le (by omega : 0 < c)) l).trans_lt hpc⟩

lemma Site.composite (h : Site l M H R i) (hr : Regime l B) (hm : B ≤ M)
    (hp : (a i).minFac = p) (hh : ModHit l p c) : ¬ (a i).Prime := by
  intro hx
  rw [hx.minFac_eq] at hp
  subst p
  have hi := h.index
  have hs : Sealed 0 35 := by
    refine ⟨by decide,fun i hi _ p _ _ z _ _ _ hz => ?_⟩
    obtain ⟨s,hsp,hs,_⟩ := hz
    have := hsp.two_le
    omega
  obtain ⟨hc,hpr,hc2,hlt,_⟩ := hh
  have hd := hr.2.1.trans hm
  rcases lt_or_ge (a (i+1)) ((a i).minFac^2) with hy|hy
  · exact hlt.not_ge ((h.below hr hm hs hd hy).desert hr.1 hc hpr)
  rw [hx.minFac_eq,sq] at hy
  obtain ⟨d,he⟩ := (prime_neighbors (by omega) hx).2
  rw [he] at hy
  have hcd := Nat.le_of_mul_le_mul_left hy hx.pos
  have hca : c < a i := (by nlinarith : c < c^2).trans_le hc2
  exact hlt.not_ge ((h.passed hr hm hs hd hx he).lower hc (hca.trans_le hcd) hpr)

lemma Site.root_hit (h : Site l M H R i) (hr : Regime l B) (hm : B ≤ M)
    (hp : (a i).minFac = p) (hh : ModHit l p c) :
    p*c ∈ rootBills l (a i) := by
  have hi := h.index
  have hx := (a_odd_and_ge_35 (by omega : 2 ≤ i)).2
  have hco := h.composite hr hm hp hh
  have hb := Nat.minFac_sq_le_self (by omega : 0 < a i) hco
  have hd := Nat.minFac_dvd (a i)
  have hpr := Nat.minFac_prime (by omega : a i ≠ 1)
  rw [hp,sq] at hb
  rw [hp] at hd hpr
  obtain ⟨_,hpc,hc,_,ht⟩ := hh
  exact mem_rootBills.mpr ⟨hpc,(Nat.mul_le_mul_left p
    ((Nat.le_self_pow (by decide : 2 ≠ 0) c).trans hc)).trans hb,p,c,hpr,hd,rfl,hc,ht⟩

lemma Site.mod_count (h : Site l M H R i) (hr : Regime l B) (hm : B ≤ M)
    (hp : (a i).minFac = p) : (modHits l p).card ≤ rootSize l i := by
  have hi := h.index
  have hx := (a_odd_and_ge_35 (by omega : 2 ≤ i)).2
  have hpr := Nat.minFac_prime (by omega : a i ≠ 1)
  rw [hp] at hpr
  apply Finset.card_le_card_of_injOn (fun c => p*c)
  · exact fun c hc => h.root_hit hr hm hp (mem_modHits.mp hc)
  exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hpr.pos he

lemma Site.no_short (h : Site l M H R i) (hr : Regime l B) (hm : B ≤ M)
    (hp : (a i).minFac = p) (hzero : dueSize (2*l^3) i = 0)
    (hc : 2 ≤ c) (hpc : (p*c-32).Prime) (hsmall : c^(2*l^3) ≤ p) : False := by
  have hl := hr.1
  have he : l < 2*l^3 := by nlinarith [show 4 ≤ l^2 by nlinarith]
  have hh := hit_small hl hc hpc
    ((Nat.pow_lt_pow_right (by omega : 1 < c) he).trans_le hsmall)
  have hroot := mem_rootBills.mp (h.root_hit hr hm hp hh)
  obtain ⟨J,hj,_⟩ := h.crossing
  have hi := h.index
  have hx := (a_odd_and_ge_35 (by omega : 2 ≤ i)).2
  have hv := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
  have hxy := lt_of_lg (by omega : 0 < a (i+1)) (hj.sizes.1.trans_lt hj.sizes.2.1)
  obtain ⟨q,hq,hd,hpd,hb⟩ := hroot.bound
  have hd' : c.minFac ∣ p*c := (Nat.minFac_dvd _).trans (dvd_mul_left _ _)
  have hpr := Nat.minFac_prime (by omega : a i ≠ 1)
  rw [hp] at hpr
  have heq := large_factor_eq (Nat.mul_pos hpr.pos (by omega)) hq hpr hpd
    (dvd_mul_right p c) hb (by rw [sq]; exact Nat.mul_le_mul_left _ ((Nat.le_self_pow (by decide : 2 ≠ 0) c).trans hh.2.2.1))
  have hmem : p*c ∈ dues (2*l^3) (a i) (a (i+1)) := mem_dues.mpr
    ⟨hpc,hroot.2.1.trans hxy.le,q,hq,hd,hpd,hb,_,Nat.minFac_prime (by omega : c ≠ 1),
      hd',((Nat.pow_le_pow_left (Nat.minFac_le (by omega : 0 < c)) _).trans hsmall).trans_eq heq.symm⟩
  exact (Finset.card_pos.mpr ⟨_,hmem⟩).ne' hzero

#print axioms Site.no_short

lemma SiteFamily.all_three (h : SiteFamily l M H R S) (hnp : ¬Perm) (hr : Regime l B)
    (hm : B ≤ M) (hm' : a 3 ≤ M) :
    ∃ i ∈ S, dueSize (2*l^3) i = 0 ∧
      dueSize (2*l+1) i + rootSize l i < 4*divisions (l^2) (2*l) := by
  have hl := hr.1
  have hmid := h.mid_sum hnp hr hm hm'
  have hroot := h.root_sum hnp hr hm hm'
  have hc : 0 < 2*divisions (l^2) (2*l) :=
    Nat.mul_pos (by decide) (divisions_pos (by nlinarith) _)
  have hs : ∑ i ∈ S, (dueSize (2*l+1) i + rootSize l i) ≤
      2*divisions (l^2) (2*l)*capCount H := by
    rw [Finset.sum_add_distrib,mul_assoc]; omega
  rw [show 4*divisions (l^2) (2*l) = 2*(2*divisions (l^2) (2*l)) by ring]
  exact both_small h.many hc (h.low_sum hnp hr hm hm') hs

def Scarce (l p : ℕ) := p.Prime ∧
  (∀ c ≥ 2, (p*c-32).Prime → p < c^(2*l^3)) ∧
  (modHits l p).card < 4*divisions (l^2) (2*l)

lemma Site.scarce (h : Site l M H R i) (hr : Regime l B) (hm : B ≤ M)
    (h0 : dueSize (2*l^3) i = 0)
    (h1 : rootSize l i < 4*divisions (l^2) (2*l)) :
    Scarce l (a i).minFac := by
  have hi := h.index
  have hx := (a_odd_and_ge_35 (by omega : 2 ≤ i)).2
  exact ⟨Nat.minFac_prime (by omega : a i ≠ 1),
    fun c hc hpc => lt_of_not_ge (h.no_short hr hm rfl h0 hc hpc),
    (h.mod_count hr hm rfl).trans_lt h1⟩

#print axioms Site.scarce
