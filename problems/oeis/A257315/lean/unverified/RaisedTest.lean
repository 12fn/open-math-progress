import RaisedRank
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

structure ShortEnd (l p Y e : ℕ) : Prop where
  value : Y = p*e
  low : 2 ≤ e
  high : e < p
  prime : (p*e-32).Prime
  power : p < e.minFac^l
  all : ∀ c ≥ 2, c ≤ e → (p*c-32).Prime → p*c < c.minFac^(2*l)
  prior : ∃ d, EarlyTest l p d e

lemma LiftGap.short_end (h : LiftGap l B p i j) (hr : Regime l B)
    (hg : B^(l^2) < p) (hy : a (j+1) < p^2) :
    a j = p ∧ ∃ e, ShortEnd l p (a (j+1)) e := by
  obtain ⟨_,hx,he⟩ := h.small_source hr hy
  have hj := h.last.time
  obtain ⟨e,he'⟩ := (prime_neighbors hj hx).2
  rw [he] at he'
  have he2 : 2 ≤ e := by
    have hh := (h.bounds hr).1
    rw [he'] at hh
    exact Nat.lt_of_mul_lt_mul_left (show p*1 < p*e by rwa [mul_one])
  have hlt := Nat.lt_of_mul_lt_mul_left (he'.ge.trans_lt (hy.trans_eq (sq p)))
  have hpr : (p*e-32).Prime := by rw [← he']; exact sub_32_mapsTo (show 1 ≤ j+1 by omega)
  refine ⟨he,e,he',he2,hlt,hpr,?_,?_,h.rank hr hy he'⟩
  · have hc : LiftBill p (a (j+1)) e := ⟨he2,hlt,hpr,he'.ge⟩
    have hh := h.rough hr hc
    rw [h.remove_B hr hg hc,he'] at hh
    have hs := (Nat.minFac_prime (by omega : e ≠ 1)).one_lt
    have hl := hr.1
    apply height_reflect (one_lt_pow₀ hs (by omega : l ≠ 0))
    rw [height_power hs (by omega)]
    unfold lg at hh
    linarith
  exact fun c hc hce hpc => h.below_power hr hg hy ⟨hc,hce.trans_lt hlt,hpc,
    (Nat.mul_le_mul_left _ hce).trans_eq he'.symm⟩

def LargeEnd (l B p Y : ℕ) : Prop :=
  p^2 < Y ∧ 2 < l ∧ (∀ c ≥ 2, (p*c-32).Prime → (p*c)^2 < c^(l^2)) ∧
  hitTotal l B p ≤ fullSum l B p Y ∧ fullSum l B p Y < Real.log l - Real.log 2 ∧
  ∀ c ≥ 2, c < p → (p*c-32).Prime → (p*c)^(2*(l-1)) < c.minFac^(l^3)

lemma LiftGap.large_end (h : LiftGap l B p i j) (hr : Regime l B)
    (hg : B^(l^2) < p) (hn : ¬(a i).Prime) : LargeEnd l B p (a (j+1)) := by
  obtain ⟨hy,h1,h2⟩ := h.pay_total hr hn
  have hh := h.old_gap hr hn
  exact ⟨hy,(hh.weight hr h.first.large).2.1,
    fun _ hc hpr => hh.gap hr hg hc hpr,h1,h2,fun c hc hlt hpr =>
      h.composite_power hr hg hn ⟨hc,hlt,hpr,
        (Nat.mul_le_mul_left _ hlt.le).trans (by rw [← sq]; exact hy.le)⟩⟩

structure RaisedTest (l B b p x Y : ℕ) : Prop where
  prime : p.Prime
  source : (x-32).Prime
  target : (Y-32).Prime
  least : x.minFac = p
  common : ∃ r : ℕ, r.Prime ∧ r ∣ x ∧ r ∣ Y
  clear : ∀ r : ℕ, r.Prime → r ∣ x → ClearTo b r Y
  growing : x < Y
  upper : Y ≤ p^l
  total : fullSum l B p Y < height Y - (height p + bonus l)
  bound : fullSum l B p Y < lg (l-1)
  through : ∀ c ≥ 2, c < p → p*c ≤ Y → (p*c-32).Prime →
    p*c < c.minFac^(l^2) ∧ height (p*c) + height p < height c.minFac + lg l + height Y
  gap : ∀ c ≥ 2, (p*c-32).Prime → (p*c)^2 ≤ c^(l^2)
  origin : ((p-32).Prime ∧ ∀ c ≥ 2, (p*c-32).Prime → p*c ≤ c^l) ∨ LargeEnd l B p Y
  endcase : p^2 ≤ Y ∨ (x = p ∧ ∃ e, ShortEnd l p Y e)
#print axioms LiftGap.large_end

lemma LiftGap.test (h : LiftGap l B p i j) (hr : Regime l B)
    (hg : B^(l^2) < p) (hs : Sealed b D) (hd : D < p) :
    RaisedTest l B b p (a j) (a (j+1)) := by
  have ht := h.last.time
  have hi := h.first.time
  have hp := h.first.fact.1
  have hj := joint_spec (by omega : 2 ≤ j)
  obtain ⟨_,h1,h2,h3⟩ := h.bounds hr
  have ho : ((p-32).Prime ∧ ∀ c ≥ 2, (p*c-32).Prime → p*c ≤ c^l) ∨
      LargeEnd l B p (a (j+1)) := by
    by_cases hx : (a i).Prime
    · have he := hx.minFac_eq.symm.trans h.first.factor
      exact .inl ⟨by rw [← he]; exact sub_32_mapsTo (show 1 ≤ i by omega),
        fun c hc hpr => h.first.prime_gap hr hx hc hpr⟩
    exact .inr (h.large_end hr hg hx)
  refine ⟨hp,sub_32_mapsTo (show 1 ≤ j by omega),sub_32_mapsTo (show 1 ≤ j+1 by omega),
    h.last.factor,⟨_,hj.2⟩,hs.2 j hj.1 (hd.trans_le h.last.fact.2.2),
    (h.last.size hr).1,h1,h2,h3,?_,?_,ho,?_⟩
  · intro c hc hlt hle hpr
    have hh : LiftBill p (a (j+1)) c := ⟨hc,hlt,hpr,hle⟩
    have h4 := h.all_power hr hh
    have h5 := h.rough hr hh
    rw [h.remove_B hr hg hh] at h4 h5
    exact ⟨h4,h5⟩
  · intro c hc hpr
    rcases ho with ho|ho
    · exact from_large_hit hr.1 hc (ho.2 _ hc hpr)
    exact (ho.2.2.1 _ hc hpr).le
  exact or_iff_not_imp_left.mpr (fun hn => h.short_end hr hg (lt_of_not_ge hn))

def RaisedTests (l B : ℕ) : Prop :=
  ∀ b M : ℕ, ∃ p > M, ∃ x Y, RaisedTest l B b p x Y

theorem raised_tests (hnp : ¬Perm) (hr : Regime l B) : RaisedTests l B := by
  intro b M
  obtain ⟨D,hs⟩ := seal_exists hnp b
  obtain ⟨p,hp,i,j,h⟩ := lift_gap hnp hr (max M (max D (B^(l^2))))
  exact ⟨p,by omega,_,_,h.test hr (by omega) hs (by omega)⟩

theorem perm_of_raised (h : ∀ l B : ℕ, 2 ≤ l → 35 ≤ B → ¬RaisedTests l B) : Perm := by
  by_contra hn
  obtain ⟨l,B,hr⟩ := exists_regime hn
  exact h l B hr.1 hr.2.1 (raised_tests hn hr)
#print axioms raised_tests
#print axioms perm_of_raised
