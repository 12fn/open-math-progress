import Sites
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

def Due (e x y m : ℕ) : Prop :=
  (m-32).Prime ∧ m ≤ y ∧ ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p ∣ m ∧ m ≤ p^2 ∧
    ∃ t : ℕ, t.Prime ∧ t ∣ m ∧ t^e ≤ p

open scoped Classical in
noncomputable def dues (e x y : ℕ) :=
  (Finset.range (y+1)).filter (Due e x y)

lemma mem_dues : m ∈ dues e x y ↔ Due e x y m := by
  classical
  exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h.2.1),h⟩⟩

lemma large_factor_eq (hm : 0 < m) (hp : p.Prime) (hq : q.Prime)
    (hd : p ∣ m) (hd' : q ∣ m) (hb : m ≤ p^2) (hb' : m ≤ q^2) : p = q := by
  by_contra hne
  have hu := Nat.le_of_dvd hm (((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd hd hd')
  rw [sq] at hb hb'
  rcases lt_or_gt_of_ne hne with hh|hh
  · exact (Nat.mul_lt_mul_of_pos_left hh hp.pos).not_ge (hu.trans hb)
  rw [mul_comm] at hu
  exact (Nat.mul_lt_mul_of_pos_left hh hq.pos).not_ge (hu.trans hb')

lemma SeparatedSources.dues (h : SeparatedSources S) (e : ℕ) :
    Set.PairwiseDisjoint (↑S : Set ℕ) (fun i => Shift32.dues e (a i) (a (i+1))) := by
  intro i hi j hj hne
  apply Finset.disjoint_left.mpr
  intro m h1 h2
  obtain ⟨hm,_,p,hp,hd,hpm,hb,_⟩ := mem_dues.mp h1
  obtain ⟨_,_,q,hq,hd',hqm,hb',_⟩ := mem_dues.mp h2
  have := hm.two_le
  obtain rfl := large_factor_eq (by omega) hp hq hpm hqm hb hb'
  exact hne (h i hi j hj p hp hd hd')

structure PaidDrop (H R : ℝ) (l e m k : ℕ) : Prop where
  index : 4 ≤ k
  val : a k = m
  log : ∃ V, R < V ∧ H < (l:ℝ)^2*V ∧ V ≤ H ∧ V ≤ lg (capped k) ∧
    (e:ℝ)*lg (capped (k+1)) ≤ 2*l*V

lemma Site.payment (h : Site l M H R i) (hr : Regime l B)
    (hm : B ≤ M) (hm' : a 3 ≤ M) (he : e ≤ 2*l^3) (hd : Due e (a i) (a (i+1)) m) :
    ∃ k, PaidDrop H R l e m k := by
  obtain ⟨hpr,hmy,p,hp,hpx,hpm,_,t,ht,htd,hpow⟩ := hd
  obtain ⟨hbig,hrp,hhp,hph,_⟩ := h.peaks p hp hpx
  have hx := h.index
  have := hpr.two_le
  have heq : m-32+32 = m := by omega
  obtain ⟨k,hk,hke⟩ := saturated_incl (by omega : 2 ≤ i) hp hpx hpr (by rwa [heq]) (by rwa [heq])
  rw [heq] at hke
  have hl := hr.1
  have hb := hr.2.1
  have hmp := (Nat.le_self_pow (by positivity : 2*l^3 ≠ 0) M).trans_lt hbig
  have hpm' := Nat.le_of_dvd (by omega : 0 < m) hpm
  have hk4 : 4 ≤ k := by
    by_contra! hn
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl|rfl|rfl
    · have : a 1 = 34 := rfl; omega
    · have : a 2 = 35 := rfl; omega
    omega
  have hprev := lg_le hp.pos ((hpm'.trans_eq hke.symm).trans (capped_bounds (by omega)).1)
  refine ⟨k,hk4,hke,lg p,hrp,hhp,hph,hprev,?_⟩
  let u := max M t
  have hu : u^e ≤ p := by
    rcases le_total M t with h1|h1
    · simpa [u,max_eq_right h1] using hpow
    rw [show u = M from max_eq_left h1]
    exact (Nat.pow_le_pow_right (by omega) he).trans hbig.le
  have hbu : B ≤ u := hm.trans (le_max_left _ _)
  have hv := (hr.2.2.1 u hbu).2 k (by omega) t ht (by rwa [hke]) (le_max_right M t)
  have hw := (capped_bounds (by omega : 3 ≤ k+1)).2.trans (Nat.pow_le_pow_left hv 2)
  have hcap := lg_le (capped_pos (by omega : 3 ≤ k+1)) hw
  rw [lg_pow,lg_pow] at hcap
  have hup := lg_le (pow_pos (by omega : 0 < u) e) hu
  rw [lg_pow] at hup
  push_cast at hcap
  linarith [mul_le_mul_of_nonneg_left hcap (Nat.cast_nonneg (α := ℝ) e),
    mul_le_mul_of_nonneg_left hup (show (0:ℝ) ≤ 2*l by positivity)]

#print axioms Site.payment
