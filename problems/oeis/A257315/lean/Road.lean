import Prune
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

structure TimeArc (t u p r : ℕ) : Prop where
  witness : ∃ z, t < z ∧ z < u ∧ joint z = p ∧ joint (z+1) = r ∧ a (z+1) = p*r
  diff : p ≠ r

structure Road (X Y R₁ t u n : ℕ) (f : ℕ → ℕ) : Prop where
  simple : Set.InjOn f (Set.Iic n)
  vertex : ∀ j ≤ n, X < f j ∧ f j ≤ R₁ ∧ (f j).Prime
  bound : ∀ j < n, f j ≤ Y
  edge : ∀ j < n, TimeArc t u (f j) (f (j+1))

lemma Ramp.follow (w : Ramp joint H₁ B) (hb : B ≤ X) (hi : 2 ≤ i) (hle : joint i ≤ X) :
    joint (i+1) ≤ H₁ X := by
  by_cases h : X < joint (i+1)
  · have hp := joint_spec hi
    have hu := w.bound X hb i hi _ hp.2.1 hp.2.2.1 hle
    rw [w.cross X hb i hi hle h] at hu
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hu)
  exact (le_of_not_gt h).trans (w.grows X)

lemma Sweep.road (s : Sweep X Y t u) (h : SweepBand F C A X Y R₁ K)
    (w : Ramp joint F C) (he : 1 ≤ e) (hp : ∀ U, F U ^ e ≤ U^(e+1))
    (w' : Ramp joint H₁ B) (hb : B ≤ X) (hY : H₁^[n+1] X ≤ Y) :
    ∃ f, Road X Y R₁ t u n f := by
  have ht := s.start
  have htu := s.lt
  obtain ⟨hc,ha,hx,hy⟩ := h.ax w
  have hstep (j : ℕ) (hj : t+1 ≤ j) (hj' : j < u) (hne : joint j ≠ joint (j+1)) :
      TimeArc t u (joint j) (joint (j+1)) :=
    ⟨⟨j,hj,hj',rfl,rfl,(h.simple w he hp s hj hj').product ⟨by omega,hne⟩⟩,hne⟩
  obtain ⟨m,f,h0,hm,hinj,hedge,hv⟩ := loop_erase (show t+1 ≤ u from htu) hstep
  have hg (j : ℕ) (hj : j ≤ m) : f j ≤ H₁^[j+1] X := by
    induction j with
    | zero => rw [h0]; exact w'.follow hb ht s.low
    | succ j ih =>
      obtain ⟨z,hz,_,heq,heq',_⟩ := (hedge j hj).witness
      rw [Function.iterate_succ_apply' H₁ (j+1),← heq']
      exact w'.follow (hb.trans (w'.iter_le X (j+1))) (by omega) (heq.le.trans (ih (by omega)))
  have hmn : n < m := by
    by_contra! hle
    have hl := (hg m le_rfl).trans ((w'.iter_mono X (Nat.succ_le_succ hle)).trans hY)
    rw [hm] at hl
    exact s.high.not_ge hl
  have hle (j : ℕ) (hj : j ≤ n) : f j ≤ Y :=
    (hg j (by omega)).trans ((w'.iter_mono X (Nat.succ_le_succ hj)).trans hY)
  refine ⟨f,hinj.mono (Set.Iic_subset_Iic.mpr hmn.le),?_,fun j hj => hle j hj.le,
    fun j hj => hedge j (hj.trans hmn)⟩
  intro j hj
  obtain ⟨v,hv,hvu,heq⟩ := hv j (hj.trans hmn.le)
  exact ⟨(s.above hx hv hvu).trans_eq heq.symm,(hle j hj).trans hy,
    by rw [heq]; exact (joint_spec (by omega : 2 ≤ v)).2.1⟩

lemma Road.distinct (h : Road X Y R₁ t u n f) (hi : i < n) (hj : j < n)
    (he : f i*f (i+1) = f j*f (j+1)) : i = j := by
  have hd : f i ∣ f j*f (j+1) := he ▸ dvd_mul_right _ _
  have hp := (h.vertex i hi.le).2.2
  rcases hp.dvd_mul.mp hd with h1|h1
  · exact h.simple hi.le hj.le ((Nat.prime_dvd_prime_iff_eq hp (h.vertex j hj.le).2.2).mp h1)
  have hij := h.simple hi.le (show j+1 ≤ n from hj)
    ((Nat.prime_dvd_prime_iff_eq hp (h.vertex (j+1) hj).2.2).mp h1)
  rw [← hij,mul_comm (f j)] at he
  have hji := h.simple (show i+1 ≤ n from hi) hj.le (Nat.eq_of_mul_eq_mul_left hp.pos he)
  omega

#print axioms Sweep.road
#print axioms Road.distinct

