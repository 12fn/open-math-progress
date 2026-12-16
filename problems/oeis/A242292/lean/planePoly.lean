import linePoly
import smallpower
import shear
namespace PrimeCollision.Plane
open Polynomial Finset ZeroGrid TranslateDet RealGrid
open scoped Polynomial.Bivariate
noncomputable section
variable {U : Type} {T S D M N : ℕ}

theorem column_degX (F : Fin S → ℚ[X][Y]) (a b : Fin S → ℚ)
    (h : ∀ i, degX (F i) ≤ T) :
    degX (column F (fun i => C (a i)) (fun i => C (b i))).det ≤ S*T := by
  unfold degX
  rw [← AlgEquiv.coe_toAlgHom, AlgHom.map_det]
  apply det_degree
  intro i j
  change degX (column F _ _ i j) ≤ T
  rw [column,Matrix.of_apply,← map_pow]
  have hd : degX (nz (F j)) ≤ T := by
    unfold nz
    split
    · simp [degX]
    · exact h j
  have ht := degX_taylor (nz (F j)) (C (a i))
  rw [natDegree_C,mul_zero,add_zero] at ht
  unfold degX
  rw [map_mul,Bivariate.swap_C,map_C]
  exact (natDegree_C_mul_le _ _).trans (ht.trans hd)

theorem plane_eliminate {c : Fin S → Coef T T} (hc : c ≠ 0)
    (a b : Fin S → ℕ) (hb : ∀ i, 0 < b i) (hbi : Function.Injective b) :
    ∃ g : ℚ[X][Y], g ≠ 0 ∧ degX g ≤ S*T ∧ g.natDegree ≤ S*T ∧
      ∀ x z y : ℕ, 0 < y →
      (∀ i, ∑ s : Fin S, polyVal (c s) x (z+a i) * (↑(b i*y):ℤ)^s.val = 0) →
      g.evalEval (x:ℚ) (z:ℚ) = 0 := by
  let F (s : Fin S) := bpoly (c s)
  let A (i : Fin S) := C (a i:ℚ)
  let B (i : Fin S) := C (b i:ℚ)
  have hb' (i : Fin S) : B i ≠ 0 := by
    unfold B; exact C_ne_zero.mpr (by exact_mod_cast (hb i).ne')
  have hbi' : Function.Injective B := by
    intro i j e
    have h := C_injective e
    exact hbi (by exact_mod_cast h)
  have hne : ∃ s, F s ≠ 0 := by
    by_contra! hh
    apply hc
    funext i
    exact by_contra fun hn => bpoly_nonzero hn (hh i)
  refine ⟨_,column_nonzero F A B hb' hbi',column_degX F _ _ (fun i => bpoly_X _),
    det_degree _ (fun i j => (entry_degree F A B hb' i j).le.trans (bpoly_Y _)),?_⟩
  intro x z y hy he
  rw [← eval₂_evalRingHom]
  apply column_root _ F A B _ (y:ℚ) (by exact_mod_cast hy.ne') hne
  intro i
  simp only [A,B,F,coe_evalRingHom,eval_C,eval₂_evalRingHom,← Nat.cast_add,bpoly_eval]
  exact_mod_cast he i

def point (x z : U → ℕ) (i : U) : Point := (x i,z i)

def rate (θ μ : ℝ) (x z : U → ℕ) (i : U) := θ*x i + μ*z i

theorem line_param {s : Finset Point} (x z : s → ℕ) (θ μ : ℝ)
    (hs : Aligned s) (h : ∀ i, point x z i = i.val)
    (hx : ∀ i, x i ≤ M) (hz : ∀ i, z i ≤ N) :
    ∃ (t : s → ℕ) (α β : ℝ), Function.Injective t ∧
    (∀ i, t i ≤ max M N) ∧ ∀ i, rate θ μ x z i = α*t i + β := by
  have hi {i j : s} (h1 : (x i:ℚ) = x j) (h2 : (z i:ℚ) = z j) : i = j := by
    apply Subtype.ext
    rw [← h i,← h j]; exact Prod.ext h1 h2
  rcases hs with ⟨a,b,ha⟩ | ⟨b,hb⟩
  · have he (i : s) : (x i:ℚ) = a * z i + b := by
      have hh := ha i i.property
      rw [← h i] at hh; exact hh
    refine ⟨z,θ*a+μ,θ*b,?_,fun i => (hz i).trans (le_max_right _ _),?_⟩
    · intro i j e
      exact hi (by rw [he,he,e]) (by rw [e])
    intro i
    have hh : (x i:ℝ) = a * (z i:ℝ) + (b:ℝ) := by exact_mod_cast he i
    unfold rate
    rw [hh]; ring
  · have he (i : s) : (z i:ℚ) = b := by
      have hh := hb i i.property
      rw [← h i] at hh; exact hh
    refine ⟨x,θ,μ*b,?_,fun i => (hx i).trans (le_max_left _ _),?_⟩
    · intro i j e
      exact hi (by rw [e]) (by rw [he,he])
    intro i
    have hh : (z i:ℝ) = b := by exact_mod_cast he i
    unfold rate
    rw [hh]

open Real

structure Sizes (S T D M N : ℕ) : Prop where
  pos : 0 < D
  mpos : 0 < M
  npos : 0 < N
  mx : (2*M)^T ≤ 2^D
  nz : (2*N)^T ≤ 2^D
  count : S*(T*T) ≤ 2^D
  rank1 : 12*(T+16*D) < S*T
  rank2 : 12*((T+16*D)*(T+16*D)) < S*(T*T)

theorem no_line [Fintype U] (hsz : Sizes S T D M N) (x z y : U → ℕ) (θ μ : ℝ)
    (hx : ∀ i, x i ≤ M) (hz : ∀ i, z i ≤ N) (hy : Function.Injective y) (hp : ∀ i, 0 < y i)
    (hr : ∀ i, 0 ≤ rate θ μ x z i)
    (hb : ∀ i (s : Fin S), exp (s.val*(rate θ μ x z i+rate θ μ x z i)) ≤ (2:ℝ)^D)
    (hg : ∀ i j (s : Fin S), Good D (y i*y j) s.val (s.val*(rate θ μ x z i+rate θ μ x z j)))
    {s : Finset Point} (hs : s ⊆ univ.image (point x z)) (ha : Aligned s)
    (hbig : S*T < s.card) : False := by
  have hh (i : s) : ∃ j : U, point x z j = i.val := by
    obtain ⟨j,_,hj⟩ := mem_image.mp (hs i.property)
    exact ⟨j,hj⟩
  choose f hf using hh
  have hfi : Function.Injective f := by
    intro i j h
    apply Subtype.ext; rw [← hf,← hf,h]
  obtain ⟨t,α,β,hin,ht,he⟩ := line_param (x ∘ f) (z ∘ f) θ μ ha hf
    (fun i => hx _) (fun i => hz _)
  have hT : (2*max M N)^T ≤ 2^D := by
    rcases le_total M N with h|h
    · rw [max_eq_right h]; exact hsz.nz
    rw [max_eq_left h]; exact hsz.mx
  have h1 := hsz.rank1
  have ht' : 0 < T := Nat.pos_of_ne_zero fun h => by simp [h] at h1
  exact line_forbidden t (y ∘ f) (rate θ μ x z ∘ f) α β hin (hy.comp hfi)
    (fun i => hp _) ht (fun i => hr _) he (fun i => hb _) (fun i j => hg _ _) hT hsz.pos
    ((Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right T ht')).trans hsz.count) h1 (by simpa)

theorem grid_contra [Fintype U] (hsz : Sizes S T D M N) (x z y : U → ℕ)
    (a b : Fin S → ℕ) (θ μ : ℝ) (ht : 0 ≤ θ) (hu : 0 ≤ μ)
    (hx : ∀ i, x i ≤ M) (hz : ∀ i, z i ≤ N) (ha : ∀ i j, z i + a j ≤ N)
    (hy : Function.Injective y) (hp : ∀ i, 0 < y i) (hb : ∀ i, 0 < b i)
    (hbi : Function.Injective b)
    (hU : ∀ s : Fin S, exp (s.val*θ*M) ≤ (2:ℝ)^D)
    (hV : ∀ s : Fin S, exp (s.val*μ*N) ≤ (2:ℝ)^D)
    (hB : ∀ i (s : Fin S), exp (s.val*(rate θ μ x z i+rate θ μ x z i)) ≤ (2:ℝ)^D)
    (hg : ∀ i j (s : Fin S), Good D (y i*y j) s.val (s.val*(rate θ μ x z i+rate θ μ x z j)))
    (hg' : ∀ i j (s : Fin S), Good D (b j*y i) s.val
      (s.val*θ*x i + s.val*μ*↑(z i+a j)))
    (hfew : ((univ.image (point x z)).offDiag.image delta).card ≤ 8*(univ.image (point x z)).card)
    (hbig : 128*(4*(S*T))^2 ≤ (univ.image (point x z)).card) : False := by
  obtain ⟨c,hc,he⟩ := plane_vanish (fun s : Fin S => s.val*θ) (fun s => s.val*μ)
    (by intros; positivity) (by intros; positivity) hU hV hsz.mpos
    ((Nat.pow_le_pow_left (show M ≤ 2*M by omega) _).trans hsz.mx) hsz.npos
    ((Nat.pow_le_pow_left (show N ≤ 2*N by omega) _).trans hsz.nz) hsz.pos hsz.count hsz.rank2
  obtain ⟨g,hne,h1,h2,he'⟩ := plane_eliminate hc a b hb hbi
  have hst := hsz.rank1
  obtain ⟨s,hs,hbig',hal⟩ := aligned_points hfew hbig hne (by omega) (by
    intro t ht'
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht'
    exact he' _ _ _ (hp i) fun j => he _ _ _ (hx i) (ha i j) (hg' i j))
  exact no_line hsz x z y θ μ hx hz hy hp (by intro i; unfold rate; positivity)
    hB hg hs hal (by omega)

#print axioms grid_contra
end
end PrimeCollision.Plane
