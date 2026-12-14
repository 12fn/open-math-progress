import ProductRange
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
variable {E T₁ : Finset ℕ} {a₁ a₂ a₃ a₄ : ℕ}
variable {P₂ Q₂ X₂ Y₂ : ℕ → ℕ}

noncomputable def bonus (l : ℕ) : ℝ := lg l - lg (l-1)
noncomputable def raised (l i : ℕ) : ℝ :=
  height (a i) + if (a i).Prime then bonus l else 0
noncomputable def riseAmt (l i : ℕ) := max (raised l (i+1) - raised l i) 0
noncomputable def fallAmt (l i : ℕ) := max (raised l i - raised l (i+1)) 0

lemma bonus_bounds (hl : 2 ≤ l) : 0 ≤ bonus l ∧ bonus l ≤ Real.log 2 := by
  have hpos : 0 < ((l-1:ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < l-1)
  have h1 := Real.log_le_log hpos (show ((l-1:ℕ):ℝ) ≤ (l:ℝ) by
    exact_mod_cast (by omega : l-1 ≤ l))
  have h2 := Real.log_le_log (by positivity : 0 < (l:ℝ))
    (show (l:ℝ) ≤ 2*((l-1:ℕ):ℝ) by exact_mod_cast (by omega : l ≤ 2*(l-1)))
  rw [Real.log_mul (by norm_num) hpos.ne'] at h2
  unfold bonus lg
  constructor <;> linarith

lemma raised_bounds (hl : 2 ≤ l) (i : ℕ) :
    height (a i) ≤ raised l i ∧ raised l i ≤ height (a i) + bonus l := by
  unfold raised
  have := (bonus_bounds hl).1
  split <;> constructor <;> linarith

lemma raised_composite (hh : ¬(a i).Prime) : raised l i = height (a i) := by
  simp [raised,hh]

lemma raised_prime (hp : (a i).Prime) : raised l i = height (a i) + bonus l := by
  simp [raised,hp]

lemma cofactor_iff (hl : 2 ≤ l) (hp : 1 < p) (hc : 2 ≤ c) :
    p*c ≤ c^l ↔ height p + bonus l ≤ height (p*c) := by
  have hpc := hp.trans_le (Nat.le_mul_of_pos_right p (by omega : 0 < c))
  have hle : p*c ≤ c^l ↔ p^l ≤ (p*c)^(l-1) := by
    rw [mul_pow,show p^l = p^(l-1)*p by
      rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ l)],
      show c^l = c^(l-1)*c by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ l)]]
    exact (Nat.mul_le_mul_right_iff (by omega : 0 < c)).trans
      (Nat.mul_le_mul_left_iff (by positivity : 0 < p^(l-1))).symm
  rw [hle]
  have h1 := height_power hp (by omega : 1 ≤ l)
  have h2 := height_power hpc (by omega : 1 ≤ l-1)
  unfold bonus lg
  constructor
  · intro h
    have := height_mono (one_lt_pow₀ hp (by omega : l ≠ 0)) h
    linarith
  intro h
  by_contra! hlt
  have ha := one_lt_pow₀ hpc (by omega : l-1 ≠ 0)
  have hh : height ((p*c)^(l-1)) < height (p^l) := by
    unfold height
    exact Real.log_lt_log (Real.log_pos (by exact_mod_cast ha))
      (Real.log_lt_log (by exact_mod_cast (by omega : 0 < (p*c)^(l-1))) (by exact_mod_cast hlt))
  linarith
#print axioms cofactor_iff

lemma prime_predecessor_cost (hr : Regime l B) (hi : 3 ≤ i) (hp : (a (i+1)).Prime)
    (hg : B^l < (a i).minFac) : raised l (i+1) ≤ raised l i := by
  obtain ⟨d,hd⟩ := (prime_neighbors (by omega) hp).1
  rw [Nat.add_sub_cancel] at hd
  have h2 : 2 ≤ d := by
    have hh := (a_odd_and_ge_35 (by omega : 2 ≤ i)).2
    by_contra! hlt
    rcases (show d = 0 ∨ d = 1 by omega) with rfl|rfl
    · rw [mul_zero] at hd; omega
    rw [mul_one] at hd
    exact a_ne_of_lt (by omega : 1 ≤ i) (Nat.lt_succ_self _) hd
  have hh := hg.trans_le (Nat.minFac_le_of_dvd hp.two_le (show a (i+1) ∣ a i from ⟨d,hd⟩))
  obtain ⟨s,_,_,hs,hbs,_⟩ := entered_before hr.2.1 hh (hr.past hh)
    (fun n hn => (hr.2.2.1 _ hn).2) hp rfl (by omega : 1 ≤ i) (by omega) h2 hd
  apply le_trans _ (raised_bounds hr.1 i).1
  rw [raised_prime hp,hd]
  exact (cofactor_iff hr.1 hp.one_lt h2).mp
    (hbs.trans (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) hs) _))

structure LiftGain (l B p i : ℕ) : Prop where
  time : 3 ≤ i
  factor : (a i).minFac = p
  large : B^l < p
  pos : 0 < riseAmt l i

lemma LiftGain.fact (h : LiftGain l B p i) : p.Prime ∧ p ∣ a i ∧ p ≤ a i := by
  have hh := (a_odd_and_ge_35 (show 2 ≤ i by have := h.time; omega)).2
  rw [← h.factor]
  exact ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,Nat.minFac_le (by omega)⟩

lemma LiftGain.change (h : LiftGain l B p i) (hr : Regime l B) :
    raised l i < height (a (i+1)) ∧ riseAmt l i = height (a (i+1)) - raised l i := by
  have hg := h.pos
  unfold riseAmt at hg
  have hh := sub_pos.mp ((lt_max_iff.mp hg).resolve_right (lt_irrefl _))
  have hn : ¬(a (i+1)).Prime := fun hp =>
    hh.not_ge (prime_predecessor_cost hr h.time hp (h.factor.symm ▸ h.large))
  rw [raised_composite hn] at hh
  exact ⟨hh,by rw [riseAmt,raised_composite hn,max_eq_left (sub_nonneg.mpr hh.le)]⟩

lemma LiftGain.size (h : LiftGain l B p i) (hr : Regime l B) :
    a i < a (i+1) ∧ a (i+1) ≤ p^l := by
  have hi := h.time
  have hy := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
  have hb := (hr.2.2.1 B le_rfl).1.trans h.large.le
  exact ⟨lt_of_not_ge fun hle => (h.change hr).1.not_ge
    ((height_mono (by omega) hle).trans (raised_bounds hr.1 _).1),
    (hr.2.2.1 p hb).2 _ (by omega : 2 ≤ i) _ h.fact.1 h.fact.2.1 le_rfl⟩

lemma LiftGain.floor (h : LiftGain l B p i) (hr : Regime l B) :
    height p + bonus l ≤ raised l i := by
  by_cases hp : (a i).Prime
  · rw [raised_prime hp,← h.factor,hp.minFac_eq]
  have hx := (a_odd_and_ge_35 (by have := h.time; omega : 2 ≤ i)).2
  have hh : p^2 ≤ a i := by rw [← h.factor]; exact Nat.minFac_sq_le_self (by omega) hp
  have hb := height_mono (one_lt_pow₀ h.fact.1.one_lt (by decide : 2 ≠ 0)) hh
  rw [height_power h.fact.1.one_lt (by decide),Nat.cast_ofNat] at hb
  rw [raised_composite hp]
  linarith [(bonus_bounds hr.1).2]

lemma LiftGain.prime_gap (h : LiftGain l B p i) (hr : Regime l B) (hx : (a i).Prime)
    (hc : 2 ≤ c) (hpr : (p*c-32).Prime) : p*c ≤ c^l := by
  have hi := h.time
  have he := hx.minFac_eq.symm.trans h.factor
  rcases lt_or_ge (p*c) (a (i+1)) with hlt|hle
  · have hz := hpr.two_le
    have hh : p*c-32+32 = p*c := by omega
    obtain ⟨k,hk,hki,heq⟩ := saturated (by omega : 2 ≤ i) h.fact.1 h.fact.2.1
      hpr (by rw [hh]; exact dvd_mul_right _ _) (by rwa [hh])
    obtain ⟨s,_,_,hs,hbs,_⟩ := entered_before hr.2.1 h.large (hr.past h.large)
      (fun n hn => (hr.2.2.1 _ hn).2) h.fact.1 he hk hki hc (heq.trans hh)
    exact hbs.trans (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) hs) _)
  have hh := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
  exact (cofactor_iff hr.1 h.fact.1.one_lt hc).mpr
    ((h.floor hr).trans ((h.change hr).1.le.trans (height_mono (by omega) hle)))
#print axioms LiftGain.prime_gap
