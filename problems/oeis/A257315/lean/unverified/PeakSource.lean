import FullFactor
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

def SeenAt (H : ℝ) (p c : ℕ) : Prop :=
  2 ≤ c ∧ c < p ∧ (p*c-32).Prime ∧ lg (p*c) ≤ H

def ChargedAt (H : ℝ) (b n p c : ℕ) : Prop :=
  SeenAt H p c ∧ (H < 2 * lg p ∨ RegularFault b n p c)

open scoped Classical in
noncomputable def paySet (H : ℝ) (b n p : ℕ) :=
  (Finset.range p).filter (ChargedAt H b n p)

lemma mem_paySet : c ∈ paySet H b n p ↔ ChargedAt H b n p c := by
  classical
  rw [paySet,Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨Finset.mem_range.mpr h.1.2.1,h⟩⟩

structure FromUp (l : ℕ) (H : ℝ) (p : ℕ) : Prop where
  prime : p.Prime
  step : ∃ i, CapUp H i ∧ (a i).minFac = p
  lo : H < l*lg p
  hi : lg p ≤ H

lemma CapUp.from_min (h : CapUp H i) (hr : Regime l B) (ht : HighEnough l B H) :
    FromUp l H (a i).minFac := by
  have hi := h.1
  have hx := (a_odd_and_ge_35 (by omega : 2 ≤ i)).2
  have hp := Nat.minFac_prime (by omega : a i ≠ 1)
  have hy := h.sizes.2.1
  have hv := (ht.lift hr (by omega : 2 ≤ i) hp (Nat.minFac_dvd _) (by
    linarith [ht.positive])).2.2
  have ha := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
  have hb := lg_le (by omega : 0 < a (i+1)) hv
  rw [lg_pow] at hb
  exact ⟨hp,⟨i,h,rfl⟩,hy.trans_le hb,
    (lg_le hp.pos (Nat.minFac_le (by omega))).trans h.sizes.1⟩

lemma min_up_family (hnp : ¬Perm) (hr : Regime l B) (ht : HighEnough l B H) :
    ∃ P : Finset ℕ, P.card = capCount H + 1 ∧ ∀ p ∈ P, FromUp l H p := by
  classical
  obtain ⟨T,hT,h⟩ := cap_up_set hnp ht.start
  let f (i : ℕ) := (a i).minFac
  refine ⟨T.image f,?_,?_⟩
  · apply Eq.trans _ hT
    apply Finset.card_image_of_injOn
    intro i hi j hj he
    have hp := ((h _ hi).from_min hr ht).prime
    have hdi := Nat.minFac_dvd (a i)
    have hdj : (a i).minFac ∣ a j := by change f i ∣ a j; rw [he]; exact Nat.minFac_dvd _
    rcases lt_trichotomy i j with h1|h1|h1
    · exact ((h _ hi).no_repeat (h _ hj) h1 hp hdi hdj).elim
    · exact h1
    exact ((h _ hj).no_repeat (h _ hi) h1 hp hdj hdi).elim
  intro p hp
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
  exact (h i hi).from_min hr ht

lemma FromUp.large (h : FromUp l H p) (hl : 2 ≤ l) (hh : l*lg D ≤ H) : D < p := by
  apply lt_of_lg h.prime.pos
  exact lt_of_mul_lt_mul_left (hh.trans_lt h.lo) (by positivity)

lemma FromUp.used (h : FromUp l H p) (hp : 35 < p) (h3 : a 3 < p)
    (hi : CapUp H i) (he : (a i).minFac = p) (hc : SeenAt H p c) :
    ∃ k ≥ 4, k ≤ i ∧ a k = p*c := by
  have hd : p ∣ a i := he ▸ Nat.minFac_dvd _
  have hi4 := hi.1
  have hv := hc.2.2.1
  have hge := hv.two_le
  have heq : p*c-32+32 = p*c := by omega
  have hh : p*c-32+32 < a (i+1) := by
    rw [heq]
    exact lt_of_lg (by have := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2; omega)
      (hc.2.2.2.trans_lt hi.sizes.2.1)
  obtain ⟨k,hk,hki,hke⟩ := saturated (by omega) h.prime hd hv
    (by rw [heq]; exact dvd_mul_right _ _) hh
  rw [heq] at hke
  refine ⟨k,?_,hki,hke⟩
  have hle := Nat.le_mul_of_pos_right p (by have := hc.1; omega : 0 < c)
  by_contra! hle'
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl|rfl|rfl
  · have : a 1 = 34 := rfl
    omega
  · have : a 2 = 35 := rfl
    omega
  omega


lemma seen_prime_cap (_hl : 2 ≤ l) (hn : l ≤ n)
    (hs : s.Prime) (hp : p.Prime) (hc : SeenAt H p c)
    (hd : s ∣ c) (hbound : p*c ≤ s^l)
    (hj : Shared s j) (he : a (j+1) = p*c)
    (hu : a (j+1+1) < p) :
    capped (j+1+1)^(n+1) ≤ (p*c)^n := by
  have hj2 := hj.1
  have hc2 := hc.1
  have hsc := Nat.le_of_dvd (by omega) hd
  have hbound' := hbound.trans (Nat.pow_le_pow_right hs.pos hn)
  by_cases hu' : (a (j+1+1)).Prime
  · have hun : a (j+1+1) ≠ s := by
      intro hq
      have hd' : s ∣ a (j+1+1) := by rw [hq]
      have ht := later_ge hj.1 (by omega : j+1 ≤ j+1+1) hs hj.2.2.1 hd'
      have hg : p ≤ a (j+1) := by rw [he]; exact Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hud := (prime_neighbors (by omega : 3 ≤ j+1+1) hu').1
    rw [Nat.add_sub_cancel,he] at hud
    have hud' := (hu'.dvd_mul.mp hud).resolve_left (fun hh =>
      hu.ne ((Nat.prime_dvd_prime_iff_eq hu' hp).mp hh))
    have hup := Nat.le_of_dvd (by omega : 0 < c)
      (((Nat.coprime_primes hu' hs).mpr hun).mul_dvd_of_dvd_of_dvd hud' hd)
    exact (Nat.pow_le_pow_left (capped_bounds (by omega : 3 ≤ j+1+1)).2 _).trans
      (compressed_loss_bound hup hc.2.1.le hs.pos hbound')
  rw [capped_eq hu']
  have hpc : p ≤ c^n := (Nat.le_mul_of_pos_right p (by omega : 0 < c)).trans
    (hbound'.trans (Nat.pow_le_pow_left hsc _))
  apply (Nat.pow_le_pow_left hu.le _).trans
  rw [pow_succ,mul_pow]
  exact Nat.mul_le_mul_left _ hpc

lemma FromUp.tall_prime (_h : FromUp l H p) (hi : CapUp H i)
    (he : (a i).minFac = p) (ht : H < 2 * lg p) :
    a i = p ∧ lg (a (i-1)) ≤ H ∧
      ∃ d, 2 ≤ d ∧ d < p ∧ a (i-1) = p*d := by
  have hn : ¬FullUp H i := by unfold FullUp; rw [he]; exact ht.not_ge
  obtain ⟨hp,_,hl,hd⟩ := hi.full_indirect hn
  rw [hp.minFac_eq] at he
  exact ⟨he,hl,by rwa [← he]⟩

lemma FromUp.prime_drop (h : FromUp l H p) (hr : Regime l B)
    (hn : l ≤ n) (hb : B^l < p) (hi : CapUp H i)
    (he : (a i).minFac = p) (ht : H < 2*lg p)
    (hc : SeenAt H p c) (hk : 4 ≤ k) (hki : k ≤ i)
    (heq : a k = p*c) (hne : a (k+1) ≠ p) :
    (n+1:ℝ) * lg (capped (k+1)) ≤ n * lg (p*c) := by
  have hp := hr.2.1.trans_lt ((hr.2.2.1 B le_rfl).1.trans_lt hb)
  have hai := (h.tall_prime hi he ht).1
  obtain ⟨s,_,hs,hd,hb',j,hj,hje⟩ := entered_before hr.2.1 hb hp
    (fun x hx => (hr.2.2.1 x hx).2) h.prime hai (by omega) hki hc.1 heq
  have hlt : k < i := lt_of_le_of_ne hki (by
    intro he'
    have hv := lt_mul_of_one_lt_right h.prime.pos hc.1
    rw [he'] at heq
    omega)
  have hu : a (k+1) < p := lt_of_le_of_ne ((later_ge (by omega : 2 ≤ k) hlt h.prime
    (by rw [heq]; exact dvd_mul_right _ _) (by rw [hai])).trans_eq hai) hne
  have hidx : k = j+1 := a_injOn (Set.mem_Ici.mpr (by omega : 1 ≤ k))
    (Set.mem_Ici.mpr (Nat.succ_pos _)) (heq.trans hje.symm)
  rw [← Nat.cast_one (R := ℝ),← Nat.cast_add]
  apply lg_pow_le (capped_pos (by omega))
  rw [hidx] at hu ⊢
  exact seen_prime_cap hr.1 hn hs h.prime hc hd hb' hj hje hu

#print axioms FromUp.prime_drop


lemma FromUp.counted_down (hp : FromUp l H p) (hr : Regime l B) (hh : 0 < H)
    (hn : l ≤ n) (hs : Sealed b D) (hb : B^(2*l) ≤ D) (hd : D < p)
    (hi : CapUp H i) (he : (a i).minFac = p) (hc : ChargedAt H b n p c)
    (hk : 4 ≤ k) (hki : k ≤ i) (heq : a k = p*c) (hne : a (k+1) ≠ p) :
    ∃ j < divisions l n, CapDown (tick H l n j) k := by
  have h2 := hc.1.1
  have hnp : ¬(a k).Prime := by rw [heq]; exact Nat.not_prime_mul hp.prime.ne_one (by omega)
  have hdrop : (n+1:ℝ)*lg (capped (k+1)) ≤ n*lg (p*c) := by
    rcases hc.2 with ht | hreg
    · have hB := hr.2.1
      have hlow := (Nat.pow_le_pow_right (by omega : 0 < B)
        (show l ≤ 2*l by omega)).trans_lt (hb.trans_lt hd)
      exact hp.prime_drop hr hn hlow hi he ht hc.1 hk hki heq hne
    exact hreg.drop_cap hr hn (hb.trans hd.le) hs hp.prime hd (by omega) heq hne
  have hle := lg_le hp.prime.pos (Nat.le_mul_of_pos_right p (by omega : 0 < c))
  have ht : H < 2*l*lg (p*c) := by
    linarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) l), hp.lo]
  obtain ⟨j,hj,hj',hj''⟩ := tick_between hr.1 hh hc.1.2.2.2 ht hdrop (Real.log_natCast_nonneg _)
  exact ⟨j,hj,hk,by rwa [capped_eq hnp,heq],hj'⟩

#print axioms FromUp.counted_down
