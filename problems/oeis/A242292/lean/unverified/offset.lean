import weight
namespace PrimeCollision.Plane
open Polynomial Finset ZeroGrid TranslateDet RealGrid Real
noncomputable section
variable {U : Type} {T S D M N : ℕ}
theorem offset_line [Fintype U] (hsz : Sizes S T D M N) (x z y : U → ℕ) (θ μ γ : ℝ)
    (hx : ∀ i, x i ≤ M) (hz : ∀ i, z i ≤ N) (hy : Function.Injective y) (hp : ∀ i, 0 < y i)
    (hr : ∀ i, 0 ≤ (γ + rate θ μ x z i))
    (hb : ∀ i (s : Fin S), exp (s.val*((γ + rate θ μ x z i)+(γ + rate θ μ x z i))) ≤ (2:ℝ)^D)
    (hg : ∀ i j (s : Fin S), Good D (y i*y j) s.val (s.val*((γ + rate θ μ x z i)+(γ + rate θ μ x z j))))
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
  exact line_forbidden t (y ∘ f) (fun i => γ + rate θ μ x z (f i)) α (γ+β) hin (hy.comp hfi)
    (fun i => hp _) ht (fun i => hr _) (by
      intro i; change γ+rate θ μ (x ∘ f) (z ∘ f) i = _; rw [he]; ring) (fun i => hb _) (fun i j => hg _ _) hT hsz.pos
    ((Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right T ht')).trans hsz.count) h1 (by simpa)

theorem offset_contra [Fintype U] (hsz : Sizes S T D M N) (x z y : U → ℕ)
    (a b : Fin S → ℕ) (θ μ γ : ℝ) (hγ : 0 ≤ γ) (ht : 0 ≤ θ) (hu : 0 ≤ μ)
    (hx : ∀ i, x i ≤ M) (hz : ∀ i, z i ≤ N) (ha : ∀ i j, z i + a j ≤ N)
    (hy : Function.Injective y) (hp : ∀ i, 0 < y i) (hb : ∀ i, 0 < b i)
    (hbi : Function.Injective b)
    (hG : ∀ s : Fin S, exp (s.val*(γ+γ)) ≤ (2:ℝ)^D)
    (hU : ∀ s : Fin S, exp (s.val*θ*M) ≤ (2:ℝ)^D)
    (hV : ∀ s : Fin S, exp (s.val*μ*N) ≤ (2:ℝ)^D)
    (hB : ∀ i (s : Fin S), exp (s.val*((γ + rate θ μ x z i)+(γ + rate θ μ x z i))) ≤ (2:ℝ)^D)
    (hg : ∀ i j (s : Fin S), Good D (y i*y j) s.val (s.val*((γ + rate θ μ x z i)+(γ + rate θ μ x z j))))
    (hg' : ∀ i j (s : Fin S), Good D (b j*y i) s.val
      (s.val*(γ+γ)+(s.val*θ*x i + s.val*μ*↑(z i+a j))))
    (hfew : ((univ.image (point x z)).offDiag.image delta).card ≤ 8*(univ.image (point x z)).card)
    (hbig : 128*(4*(S*T))^2 ≤ (univ.image (point x z)).card) : False := by
  obtain ⟨c,hc,he⟩ := weighted_vanish (fun s : Fin S => s.val*θ) (fun s => s.val*μ)
    (fun s => s.val*(γ+γ)) hG
    (by intros; positivity) (by intros; positivity) hU hV hsz.mpos
    ((Nat.pow_le_pow_left (show M ≤ 2*M by omega) _).trans hsz.mx) hsz.npos
    ((Nat.pow_le_pow_left (show N ≤ 2*N by omega) _).trans hsz.nz) hsz.pos hsz.count hsz.rank2
  obtain ⟨g,hne,h1,h2,he'⟩ := plane_eliminate hc a b hb hbi
  have hst := hsz.rank1
  obtain ⟨s,hs,hbig',hal⟩ := aligned_points hfew hbig hne (by omega) (by
    intro t ht'
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht'
    exact he' _ _ _ (hp i) fun j => he _ _ _ (hx i) (ha i j) (hg' i j))
  exact offset_line hsz x z y θ μ γ hx hz hy hp (by intro i; unfold rate; positivity)
    hB hg hs hal (by omega)

#print axioms offset_contra
end
end PrimeCollision.Plane
