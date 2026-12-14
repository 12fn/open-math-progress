import FinishEight
open OMA.S_oeis_a262954
namespace A262954.Twist
open DivSum Finset
variable {m p : ℕ} {a b : ℤ}

open SquareSlice
variable {n x u : ℕ}

theorem square_card (hu : 3 < u) (he : 8*m+1=u^2) :
    weight m=4 ↔ thin u := by
  have hm : 0< m := by nlinarith
  have hh := weight_eq (by simpa using hm : (0:ℕ)^4< m)
  change weight m = 4*((atX m 0).ncard:ℤ) at hh
  have hp : 0 < (atX m 0).ncard :=
    (Set.ncard_pos (atX_fin m 0)).mpr ⟨_,trivial_pair (by omega) he⟩
  rw [← unique_zero hu he,extra]
  omega

theorem weight_one : weight 1=4 := by
  have hh := weight_eq (by decide : (0:ℕ)^4<1)
  have he : atX 1 0 = {1} := by
    ext y
    change P 1 0 y ↔ y=1
    constructor
    · rintro ⟨hy,z,hz⟩
      have : 2*y ≤ y*(y+1) := by nlinarith
      omega
    · rintro rfl; exact ⟨by decide,0,.inl rfl⟩
  simpa [he] using hh

open scoped Classical in
def singleton (m : ℕ) : Prop :=
  if ∃ v : ℕ, 8*m+1=v^2 then m=1 ∨ ∃ v, 8*m+1=v^2 ∧ thin v
  else if ∃ t : ℕ, m=t^2 then squareEdge (8*m+1)
  else if ∃ t : ℕ, m=8*t^2 then (8*m+1).Prime ∨ eightComposite (8*m+1)
  else ordinary (8*m+1)

theorem singleton_iff (hm : 0< m) : weight m=4 ↔ singleton m := by
  unfold singleton
  split
  · rename_i hu
    obtain ⟨u,he⟩ := hu
    by_cases ht : 3 < u
    · rw [square_card ht he]
      refine ⟨fun h => .inr ⟨u,he,h⟩,?_⟩
      rintro (rfl | ⟨v,hv,h⟩)
      · nlinarith
      rwa [Nat.pow_left_injective (by decide : 2 ≠ 0) (he.symm.trans hv)]
    · have : m=1 := by nlinarith
      subst m
      simp [weight_one]
  rename_i hn
  unfold weight
  split
  · rename_i h
    obtain ⟨t,rfl⟩ := h
    have he : edge (t^2)=1 := (edge_equiv _).mpr ⟨t,.inl (by simp)⟩
    rw [he, ← square_iff t hn]
    omega
  rename_i h₁
  split
  · rename_i h
    obtain ⟨t,rfl⟩ := h
    have he : edge (8*t^2)=1 := (edge_equiv _).mpr ⟨t,.inr (by simp)⟩
    rw [he, ← eight_iff' rfl hn]
    omega
  rename_i h₂
  have he : edge m=0 := by
    unfold edge
    rw [if_neg]
    exact fun h => h.elim (fun e => h₁ ⟨_,e⟩) (fun e => h₂ ⟨_,e⟩)
  rw [he,mul_zero,sub_zero]
  exact simple_iff (by omega) hn

theorem one_at (hx : x^4<n) : (atX n x).ncard = 1 ↔ singleton (n-x^4) := by
  rw [← singleton_iff (by omega),weight_eq hx]
  omega

theorem zero_at (hx : x^4<n) : (atX n x).ncard = 0 ↔ Remaining.obstruction n x := by
  rw [Remaining.obs hx,← not_iff_not,← ne_eq,← Nat.pos_iff_ne_zero,Set.ncard_pos (atX_fin n x),not_not]
  rfl
end A262954.Twist
