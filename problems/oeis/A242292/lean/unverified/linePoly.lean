import axis
import vdm
namespace PrimeCollision.RealGrid
open Finset Polynomial TranslateDet
noncomputable section
variable {U : Type} [Fintype U] {S T D X₀ : ℕ}

def linePoly (c : Fin S × Fin T → ℤ) (s : Fin S) : ℚ[X] :=
  ∑ a : Fin T, monomial a.val (c (s,a):ℚ)

theorem line_degree (c : Fin S × Fin T → ℤ) (s : Fin S) :
    (linePoly c s).natDegree ≤ T :=
  natDegree_sum_le_of_forall_le _ _ (fun a _ => (natDegree_monomial_le _).trans a.isLt.le)

theorem line_ne {c : Fin S × Fin T → ℤ} (hc : c ≠ 0) : ∃ s, linePoly c s ≠ 0 := by
  by_contra! h
  apply hc
  funext i
  have he : (linePoly c i.1).coeff i.2.val = (c i:ℚ) := by
    unfold linePoly
    rw [finsetSum_coeff,sum_eq_single i.2]
    · simp
    · intro j _ hj
      rw [coeff_monomial,if_neg (fun he => hj (Fin.ext he))]
    · simp
  rw [h,coeff_zero] at he
  exact_mod_cast he.symm

theorem sum_impossible (x y : U → ℕ) (hx : Function.Injective x)
    (hy : Function.Injective y) (hp : ∀ i, 0 < y i)
    (hbig : S*T < Fintype.card U) (ht : 0 < T)
    {c : Fin S × Fin T → ℤ} (hc : c ≠ 0)
    (he : ∀ i j, ∑ s : Fin S, (∑ a : Fin T, (c (s,a):ℚ)*((↑(x i+x j):ℚ))^a.val) *
      (↑(y i*y j):ℚ)^s.val = 0) : False := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin S) ≤ Fintype.card U by
      rw [Fintype.card_fin]; exact (Nat.le_mul_of_pos_right _ ht).trans hbig.le)
  let a (i : Fin S) : ℚ := x (f i)
  let b (i : Fin S) : ℚ := y (f i)
  have hb (i : Fin S) : b i ≠ 0 := by unfold b; exact_mod_cast (hp _).ne'
  have hbi : Function.Injective b := fun i j h =>
    f.injective (hy (by unfold b at h; exact_mod_cast h))
  let g := (column (linePoly c) a b).det
  have hg : g ≠ 0 := column_nonzero _ _ _ hb hbi
  have hdeg : g.natDegree ≤ S*T := det_degree _ fun i j => by
    rw [entry_degree _ _ _ hb]; exact line_degree _ _
  have hm : ∀ i ∈ (univ : Finset U), (x i:ℚ) ∈ g.roots.toFinset := by
    intro i _
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hg).mpr
    change eval (x i:ℚ) g = 0
    change eval₂ (RingHom.id ℚ) _ g = 0
    apply column_root (RingHom.id ℚ) _ _ _ _ (y i:ℚ) (by exact_mod_cast (hp i).ne') (line_ne hc)
    intro j
    simpa [linePoly,a,b,eval₂_eq_eval_map,eval_finsetSum,mul_comm (y i:ℚ)] using he i (f j)
  apply hbig.not_ge
  rw [← card_univ]
  apply le_trans _ ((Multiset.toFinset_card_le g.roots).trans ((card_roots' _).trans hdeg))
  apply card_le_card_of_injOn (fun i => (x i:ℚ)) hm
  intro i _ j _ h
  exact hx (by dsimp at h; exact_mod_cast h)


theorem orient_line [Nonempty U] (t : U → ℕ) (ht : Function.Injective t)
    (hX : ∀ i, t i ≤ X₀) (α β : ℝ) :
    ∃ (u : U → ℕ) (m c : ℝ) (lo hi : U), Function.Injective u ∧ 0 ≤ m ∧
      u lo = 0 ∧ u hi ≤ X₀ ∧ ∀ i, u i ≤ u hi ∧ α * t i + β = m * u i + c := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ t univ_nonempty
  obtain ⟨j,_,hj⟩ := exists_max_image univ t univ_nonempty
  have hmin (k : U) := hi k (mem_univ _)
  have hmax (k : U) := hj k (mem_univ _)
  rcases le_total 0 α with h | h
  · refine ⟨fun k => t k - t i, α, α * t i+β, i, j,?_,h,Nat.sub_self _,
      (Nat.sub_le _ _).trans (hX j), fun k => ⟨Nat.sub_le_sub_right (hmax k) _,?_⟩⟩
    · intro k l e
      have := hmin k
      have := hmin l
      apply ht; dsimp at e; omega
    · rw [Nat.cast_sub (hmin k)]; ring
  · refine ⟨fun k => t j - t k, -α, α * t j+β, j, i,?_,neg_nonneg.mpr h,Nat.sub_self _,
      (Nat.sub_le _ _).trans (hX j), fun k => ⟨Nat.sub_le_sub_left (hmin k) _,?_⟩⟩
    · intro k l e
      have := hmax k
      have := hmax l
      apply ht; dsimp at e; omega
    · rw [Nat.cast_sub (hmax k)]; ring

open Real

theorem line_forbidden (t y : U → ℕ) (r : U → ℝ) (α β : ℝ)
    (hin : Function.Injective t) (hy : Function.Injective y) (hp : ∀ i, 0 < y i)
    (hx : ∀ i, t i ≤ X₀) (hr : ∀ i, 0 ≤ r i) (he : ∀ i, r i = α*t i + β)
    (hb : ∀ i (s : Fin S), exp (s.val*(r i+r i)) ≤ (2:ℝ)^D)
    (hg : ∀ i j (s : Fin S), Good D (y i*y j) s.val (s.val*(r i+r j)))
    (hT : (2*X₀)^T ≤ 2^D) (hd : 0 < D) (hc : S*T ≤ 2^D)
    (hm : 12*(T+16*D) < S*T) (hbig : S*T < Fintype.card U) : False := by
  have ht : 0 < T := Nat.pos_of_ne_zero fun h => by simp [h] at hm
  have hst : 0 < S*T := by omega
  let : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u,m,c,l,k,hu,hp',hl,hk,h⟩ := orient_line t hin hx α β
  have he' (i : U) : r i = m*u i+c := (he i).trans (h i).2
  have hpos : 0 < u k := by
    by_contra! hn
    have hs : ∀ i ∈ (univ : Finset U), ∀ j ∈ (univ : Finset U), i = j := by
      intro i _ j _
      apply hu
      have h1 := (h i).1
      have h2 := (h j).1
      omega
    have := Finset.card_le_one.mpr hs
    rw [card_univ] at this; omega
  have hc' : 0 ≤ c := by simpa [he' l,hl] using hr l
  let θ (s : Fin S) : ℝ := s.val * m
  let γ (s : Fin S) : ℝ := s.val * (c+c)
  have h1 (s : Fin S) : exp (θ s*↑(2*u k)) ≤ (2:ℝ)^D := by
    apply le_trans _ (hb k s)
    apply exp_le_exp.mpr
    rw [he' k]
    unfold θ
    push_cast
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) s.val) hc']
  have h2 (s : Fin S) : exp (γ s) ≤ (2:ℝ)^D := by
    simpa [he' l,hl,γ] using hb l s
  obtain ⟨a,ha,heq⟩ := line_vanish θ γ (fun s => mul_nonneg (by positivity) hp') h1 h2
    (by positivity) ((Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hk) _).trans hT) hd hc hm
  apply sum_impossible u y hu hy hp hbig ht ha
  intro i j
  apply heq _ _ (by have := (h i).1; have := (h j).1; omega)
  intro s
  rw [show θ s * ↑(u i+u j)+γ s = (s.val:ℝ)*(r i+r j) by
    rw [he',he' j]; unfold θ γ; push_cast; ring]
  exact hg _ _ _

end
end PrimeCollision.RealGrid
