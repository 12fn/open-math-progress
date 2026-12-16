import TwinLevels
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

def AvoidSmall (e p d : ℕ) : Prop :=
  ∀ v ≥ 2, v ≤ d → (p*v-32).Prime →
    ∀ s : ℕ, s.Prime → s ∣ v → p < s^e

def FullPattern (l b n e K p : ℕ) : Prop :=
  SquareReach l b p ∧ AvoidSmall e p p ∧ (paidFaults b n p).card ≤ K

def initialHits (p d : ℕ) : Finset ℕ :=
  (Finset.range (d+1)).filter fun v => 2 ≤ v ∧ (p*v-32).Prime

def TermPattern (l b e K p : ℕ) : Prop :=
  p.Prime ∧ (p-32).Prime ∧ ∃ d r, 2 ≤ d ∧ d < p ∧ d < r ∧ p*r ≤ p^l ∧
    (p*d-32).Prime ∧ (p*r-32).Prime ∧ ClearTo b p (p*r) ∧
    AvoidSmall e p d ∧ (initialHits p d).card ≤ K ∧
    ∀ v ≥ 2, v ≤ d → (p*v-32).Prime → ∃ s : ℕ,
      s.Prime ∧ s ∣ v ∧ s^2 < p*v ∧ p*v ≤ s^l ∧ ClearTo b s (p*v)

lemma Unmarked.avoid (h : Unmarked l H p) (hp : p.Prime)
    (hl : 2 ≤ l) (hdp : d ≤ p) (hh : lg (p*d) ≤ H) : AvoidSmall (2*l^3) p d := by
  intro v hv hvd hpr s hs hsd
  rcases (hvd.trans hdp).eq_or_lt with he|hlt
  · rw [he] at hsd
    rw [(Nat.prime_dvd_prime_iff_eq hs hp).mp hsd]
    have h2 : 1 ≤ l^3 := Nat.one_le_pow _ _ (by omega)
    simpa using Nat.pow_lt_pow_right hp.one_lt (show 1 < 2*l^3 by omega)
  have hlg := lg_le (Nat.mul_pos hp.pos (by omega : 0 < v)) (Nat.mul_le_mul_left p hvd)
  exact h v ⟨hv,hlt,hpr,hlg.trans hh⟩ s hs hsd

lemma FromUp.full_pattern (h : FromUp l H p) (hr : Regime l B) (ht : HighEnough l B H)
    (hs : Sealed b D) (hb : B ≤ D) (hD : 2*l*lg D ≤ H)
    (hm : Unmarked l H p) (hk : (paySet H b n p).card ≤ K) (hh : 2*lg p ≤ H) :
    FullPattern l b n (2*l^3) K p := by
  classical
  obtain ⟨i,hi,he⟩ := h.step
  have hfull : FullUp H i := by unfold FullUp; rwa [he]
  have hreach := hi.square_reach hr ht hs hb hD
  unfold squareSource at hreach
  rw [if_pos hfull,he] at hreach
  have hq : lg (p*p) ≤ H := by rw [lg_prod h.prime.pos h.prime.pos]; linarith
  refine ⟨hreach,hm.avoid h.prime hr.1 le_rfl hq,le_trans ?_ hk⟩
  apply Finset.card_le_card
  intro c hc
  have hf := paid_iff.mp hc
  have hl := hf.1.1
  exact mem_paySet.mpr ⟨⟨hl,hf.1.lt h.prime,hf.1.2.2.1,
    (lg_le (Nat.mul_pos h.prime.pos (by omega)) (Nat.mul_le_mul_left _ hf.1.2.1)).trans hq⟩,
    Or.inr hf⟩


lemma FromUp.term_pattern (h : FromUp l H p) (hr : Regime l B)
    (hs : Sealed b D) (hb : B ≤ D) (hD : 2*l*lg D ≤ H) (h3 : a 3 ≤ D)
    (hm : Unmarked l H p) (hk : (paySet H b n p).card ≤ K) (hh : H < 2*lg p) :
    TermPattern l b (2*l^3) K p := by
  have hle : D^l < p := by
    apply lt_of_lg h.prime.pos
    rw [lg_pow]
    linarith
  have hl := hr.1
  have hdp := (Nat.le_self_pow (by omega : l ≠ 0) D).trans_lt hle
  have hgp := hs.1.trans_lt hdp
  obtain ⟨i,hi,he⟩ := h.step
  have hi4 := hi.1
  obtain ⟨heq,hlo,d,hd,hdp',hde⟩ := h.tall_prime hi he hh
  rw [hde] at hlo
  have hdv := (prime_neighbors (by omega : 3 ≤ i) (show (a i).Prime by rw [heq]; exact h.prime)).2
  rw [heq] at hdv
  obtain ⟨r,hr'⟩ := hdv
  have hv : p*d < a (i+1) := lt_of_lg (by
    have := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2; omega)
    (hlo.trans_lt hi.sizes.2.1)
  have hdr : d < r := by
    rw [hr'] at hv
    exact Nat.lt_of_mul_lt_mul_left hv
  have hdiv : p ∣ a i := by rw [heq]
  have hyl := (hr.2.2.1 p (hb.trans hdp.le)).2 i (by omega) p h.prime hdiv le_rfl
  have hclear := hs.2 i (by omega) (by rwa [heq]) p h.prime hdiv
  have hz (j : ℕ) (hj : 1 ≤ j) : (a j-32).Prime :=
    sub_32_mapsTo (Set.mem_Ici.mpr hj)
  have hhits (v : ℕ) (hv : 2 ≤ v) (hvd : v ≤ d) (hpr : (p*v-32).Prime) :
      SeenAt H p v :=
    ⟨hv,hvd.trans_lt hdp',hpr,(lg_le (Nat.mul_pos h.prime.pos (by omega))
      (Nat.mul_le_mul_left _ hvd)).trans hlo⟩
  refine ⟨h.prime,by rw [← heq]; exact hz _ (by omega),d,r,hd,hdp',hdr,
    by rwa [← hr'],by rw [← hde]; exact hz _ (by omega),by rw [← hr']; exact hz _ (by omega),
    by rwa [← hr'],hm.avoid h.prime hl hdp'.le hlo,?_,?_⟩
  · apply le_trans _ hk
    apply Finset.card_le_card
    intro v hv
    obtain ⟨hvd,hv,hpr⟩ := Finset.mem_filter.mp hv
    exact mem_paySet.mpr ⟨hhits v hv (Nat.le_of_lt_succ (Finset.mem_range.mp hvd)) hpr,Or.inl hh⟩
  intro v hv hvd hpr
  obtain ⟨k,hk',hki,hke⟩ := h.used hgp (h3.trans_lt hdp) hi he (hhits v hv hvd hpr)
  obtain ⟨s,hsD,hsp,hsd,hsb,j,hj,hje⟩ := entered_before hs.1 hle hgp
    (fun x hx => (hr.2.2.1 x (hb.trans hx)).2) h.prime heq (by omega) hki hv hke
  have hsv := Nat.le_of_dvd (by omega) hsd
  have ht := (a_odd_and_ge_35 hj.1).2
  have hc := hs.2 _ hj.1 (hsD.trans_le (Nat.le_of_dvd (by omega) hj.2.2.1)) _ hsp hj.2.2.1
  refine ⟨s,hsp,hsd,?_,hsb,by rwa [hje] at hc⟩
  rw [pow_two]
  exact Nat.mul_lt_mul_of_lt_of_le ((hsv.trans hvd).trans_lt hdp') hsv (by omega)

#print axioms FromUp.term_pattern


def AtPeak (l b n p : ℕ) : Prop :=
  FullPattern l b n (2*l^3) (6*divisions l n) p ∨
  TermPattern l b (2*l^3) (6*divisions l n) p

lemma peak_arithmetic (hnp : ¬Perm) (hr : Regime l B) (hn : l ≤ n)
    (hs : Sealed b D) (h3 : a 3 ≤ D) (hBD : B^(2*l) ≤ D) (hJ : 2*l*lg D ≤ J)
    (ht : HighEnough l B J) (hh : H = l*(l*J))
    (hmax : ∀ R ≤ H, capCount R ≤ capCount H) :
    ∃ S : Finset ℕ, capCount H+1 ≤ 6*S.card ∧
      ∀ p ∈ S, J < lg p ∧ lg p ≤ H ∧ AtPeak l b n p := by
  obtain ⟨U,hu,hhu,S,hS,hs'⟩ := counted_family hnp hr hn hs h3 hBD hJ ht hh hmax
  have hl := hr.1
  have hl' : (2:ℝ) ≤ l := by exact_mod_cast hl
  have hle : J ≤ U := le_trans (by nlinarith [ht.positive] : J ≤ l*J) hu
  have hb := (Nat.le_self_pow (by omega : 2*l ≠ 0) B).trans hBD
  refine ⟨S,hS,fun p h => ?_⟩
  obtain ⟨hp,hm,hk⟩ := hs' p h
  refine ⟨lt_of_mul_lt_mul_left (hu.trans_lt hp.lo) (by positivity),hp.hi.trans hhu,?_⟩
  rcases le_or_gt (2 * lg p) U with h1|h1
  · exact Or.inl (hp.full_pattern hr (ht.up hle) hs hb (hJ.trans hle) hm hk h1)
  exact Or.inr (hp.term_pattern hr hs hb (hJ.trans hle) h3 hm hk h1)

#print axioms peak_arithmetic
