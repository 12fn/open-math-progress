import Layout
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option

noncomputable section
open Finset
namespace Centre
variable {b k v : ℕ} {D S : Layout b k v} {ρ : ℕ → ℝ} {L : ℝ}

theorem centralBound (hd : Saturated D) (hb : 2 ≤ b) (hρ : Antitone ρ)
    (hpos : PositiveDiff ρ k) (h : Bound D ρ L)
    {c : Fin k} (hc : Middle c) (z : Fin k → ℝ) (hz : ∑ i, z i = 0) :
    Q ρ z ≤ L * Free c z := by
  obtain ⟨p,q,s,t,hp,e⟩ := linked hd hb
  obtain ⟨w, hw, hn, ha, hf, hq⟩ := absStep hpos c z hz
  obtain ⟨x,hx,ex,fx,qx⟩ := move hρ s c hc w hn ha
  obtain ⟨y,hy,ey,fy,qy⟩ := move hρ t c hc w hn ha
  have u := h _ (pairBal p q (hx.trans hw) (hy.trans hw))
  rw [pairQ hp, pairNorm hd hp e x y (ex.trans ey.symm), fx, fy, hf] at u
  linarith only [hq,qx,qy,u]

theorem transfer (hd : Saturated D) (hb : 2 ≤ b) (hρ : Antitone ρ)
    (hpos : PositiveDiff ρ k) {c : Fin b → Fin k} {u : Fin v}
    (hs : Star S c u) (hc : ∀ p, Middle (c p)) (hL : 0 ≤ L)
    (h : Bound D ρ L) : Bound S ρ L := by
  intro x hx
  calc
    _ ≤ ∑ p, L * Free (c p) (x p) :=
      sum_le_sum fun p _ => centralBound hd hb hρ hpos h (hc p) _ (hx p)
    _ ≤ _ := by
      rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (starNorm hs x) hL

def EOptimal (S : Layout b k v) (ρ : ℕ → ℝ) :=
  Saturated S ∧ ∀ D : Layout b k v, Saturated D →
    ∀ L : ℝ, 0 ≤ L → Bound D ρ L → Bound S ρ L

theorem jin_morgan_ar1 (hb : 2 ≤ b) (size : b*k+1 = b+v)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    {c : Fin b → Fin k} {u : Fin v}
    (hs : Star S c u) (hc : ∀ p, Middle (c p)) :
    EOptimal S (fun n => r ^ n) :=
  ⟨starSat hs size, fun _ hd _ hL h =>
    transfer hd hb (arAnti hr hr'.le) (arPositive hr hr'.le) hs hc hL h⟩


theorem starExists (hk : 2 ≤ k) (size : b*k+1 = b+v) (c : Fin b → Fin k) :
    ∃ (S : Layout b k v) (u : Fin v), Star S c u := by
  let P := fun a : Fin b × Fin k => a.2 = c a.1
  let eqv : {a // P a} ≃ Fin b :=
    { toFun := fun a => a.val.1
      invFun := fun i => ⟨(i,c i),rfl⟩
      left_inv := by rintro ⟨⟨i,j⟩,h⟩; change j = c i at h; subst j; rfl
      right_inv := fun _ => rfl }
  have card : Fintype.card (Option {a // ¬ P a}) = Fintype.card (Fin v) := by
    rw [Fintype.card_option, Fintype.card_subtype_compl P, Fintype.card_congr eqv,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    have := Nat.mul_le_mul_left b (show 1 ≤ k by omega)
    omega
  let f := Fintype.equivOfCardEq card
  let d : Layout b k v := fun p i => if e : i = c p then f none else f (some ⟨(p,i),e⟩)
  refine ⟨d, f none, fun p => by simp [d], ?_⟩
  intro p i hi q j h
  by_cases hj : j = c q
  · simp [d,hi,hj] at h
  · simp [d,hi,hj] at h
    exact h

theorem exists_optimal (hb : 2 ≤ b) (hk : 2 ≤ k) (size : b*k+1 = b+v)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ (S : Layout b k v) (c : Fin b → Fin k) (u : Fin v),
      Star S c u ∧ (∀ p, Middle (c p)) ∧ EOptimal S (fun n => r ^ n) := by
  let c : Fin b → Fin k := fun _ => ⟨(k-1)/2, by omega⟩
  have hc : ∀ p, Middle (c p) := by intro p; unfold Middle c; simp only; omega
  obtain ⟨S,u,hs⟩ := starExists hk size c
  exact ⟨S,c,u,hs,hc,jin_morgan_ar1 hb size hr hr' hs hc⟩

theorem subadditive_case (hb : 2 ≤ b) (size : b*k+1 = b+v)
    (ha : Antitone ρ) (h0 : ρ 0 = 1)
    (hsub : ∀ a b : ℕ, a+b < k → 1 - ρ (a+b) ≤ (1 - ρ a) + (1 - ρ b))
    {c : Fin b → Fin k} {u : Fin v} (hs : Star S c u) (hc : ∀ p, Middle (c p)) :
    EOptimal S ρ := by
  have hpos : PositiveDiff ρ k := by
    intro t i j
    unfold K
    rw [Nat.dist_self,h0]
    have top (n) : ρ n ≤ 1 := h0 ▸ ha (Nat.zero_le n)
    by_cases e : Nat.dist i j ≤ Nat.dist i t
    · linarith only [ha e,top (Nat.dist t j)]
    by_cases f : Nat.dist i j ≤ Nat.dist t j
    · linarith only [ha f,top (Nat.dist i t)]
    have g : Nat.dist i j = Nat.dist i t + Nat.dist t j := by
      unfold Nat.dist at *; omega
    have gh : Nat.dist i j < k := by unfold Nat.dist; omega
    rw [g] at gh ⊢
    linarith only [hsub _ _ gh]
  exact ⟨starSat hs size, fun _ hd _ hL h => transfer hd hb ha hpos hs hc hL h⟩

#print axioms Centre.jin_morgan_ar1
#print axioms Centre.exists_optimal
#print axioms Centre.subadditive_case
#print axioms Centre.transfer
end Centre
