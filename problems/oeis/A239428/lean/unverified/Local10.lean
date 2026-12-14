import Local9
namespace A239428.Sift
open OMA.S_oeis_a239428 A239428.Residues
open Nat hiding log
open Finset Filter
open Real (log)

def collide (R : ℕ → Finset ℕ) (p : ℕ) :=
  (R p ×ˢ R p).image (fun z => (z.1+z.2)%p)

def lefts (A : Finset ℕ) (n : ℕ) :=
  A.filter fun x => x ≤ n ∧ n-x ∈ A

def Avoid (A : Finset ℕ) (R : ℕ → Finset ℕ) (p : ℕ) : Prop :=
  (R p).card = 2 ∧ R p ⊆ range p \ support A p

theorem choose_avoid {A P : Finset ℕ} (h : ∀ p ∈ P, (support A p).card+2 ≤ p) :
    ∃ R, ∀ p ∈ P, Avoid A R p := by
  have hh : ∀ p, ∃ D : Finset ℕ, p ∈ P → D.card=2 ∧ D ⊆ range p \ support A p := by
    intro p
    by_cases hp : p ∈ P
    · have hs : support A p ⊆ range p := by
        intro x hx
        obtain ⟨x,_,rfl⟩ := mem_image.mp hx
        exact mem_range.mpr (Nat.mod_lt _ (by have := h p hp; omega))
      obtain ⟨s,hs',he⟩ := Finset.exists_subset_card_eq
        (show 2 ≤ (range p \ support A p).card by
          rw [card_sdiff_of_subset hs,card_range]; have := h p hp;omega)
      exact ⟨s,fun _ => ⟨he,hs'⟩⟩
    · exact ⟨∅,by tauto⟩
  choose R hR using hh
  exact ⟨R,hR⟩

theorem four_roots {A : Finset ℕ} {R : ℕ → Finset ℕ} {p n : ℕ}
    (hp : 0 < p) (ha : Avoid A R p) (hn : n%p ∉ collide R p) :
    (support (lefts A n) p).card+4 ≤ p := by
  let r := n%p
  have hr := Nat.mod_lt n hp
  let D := (R p).image (back p r)
  have h₁ : R p ⊆ range p := ha.2.trans sdiff_subset
  have h₂ : D ⊆ range p := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (Nat.mod_lt _ hp)
  have he : D.card=2 := by
    refine (Finset.card_image_of_injOn ?_).trans ha.1
    intro x hx y hy he
    have hh := congrArg (back p r) he
    rwa [back_back hr (mem_range.mp (h₁ hx)),back_back hr (mem_range.mp (h₁ hy))] at hh
  have hd : Disjoint (R p) D := by
    rw [disjoint_left]
    intro y hy h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact hn (mem_image.mpr ⟨(x,back p r x),mem_product.mpr ⟨hx,hy⟩,
      back_add hr (mem_range.mp (h₁ hx))⟩)
  have hf : support (lefts A n) p ⊆ range p \ (R p ∪ D) := by
    intro a hh
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
    obtain ⟨hx,hxl,hy⟩ := mem_filter.mp hx
    refine mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),?_⟩
    rw [mem_union]
    rintro (h|h)
    · exact (mem_sdiff.mp (ha.2 h)).2 (mem_image.mpr ⟨x,hx,rfl⟩)
    obtain ⟨z,hz,h⟩ := mem_image.mp h
    have hh : z+x%p ≡ n-x+x%p [MOD p] := by
      unfold Nat.ModEq
      rw [Nat.add_mod_mod (n-x),Nat.sub_add_cancel hxl,← h]
      exact back_add hr (mem_range.mp (h₁ hz))
    have he' := Nat.ModEq.add_right_cancel' _ hh
    exact (mem_sdiff.mp (ha.2 hz)).2 (mem_image.mpr ⟨n-x,hy,
      (show (n-x)%p = z%p from he'.symm).trans (Nat.mod_eq_of_lt (mem_range.mp (h₁ hz)))⟩)
  have hu := union_subset h₁ h₂
  have hx := card_le_card hf
  have hh := card_le_card hu
  rw [card_sdiff_of_subset hu,card_range,card_union_of_disjoint hd,ha.1,he] at hx
  rw [card_range,card_union_of_disjoint hd,ha.1,he] at hh
  omega

theorem collide_fiber {A : Finset ℕ} {p : ℕ} (hp : 0 < p) (x r : ℕ) (hr : r < p) :
    (A.filter (fun y => (x+y)%p=r)) ⊆ bucket A p (back p r (x%p)) := by
  intro y hy
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  have ht : x%p+y ≡ x%p + back p r (x%p) [MOD p] := by
    unfold Nat.ModEq
    rw [Nat.mod_add_mod x p y,he,back_add hr (Nat.mod_lt _ hp)]
  exact mem_filter.mpr ⟨hy,(Nat.ModEq.add_left_cancel' _ ht).trans
    (Nat.mod_eq_of_lt (Nat.mod_lt _ hp))⟩

theorem collision_count {Y K N p : ℕ} {A : Finset ℕ} {R : ℕ → Finset ℕ}
    (hk : 8 ≤ K) (hy : K ≤ Y) (hn : Y^80 ≤ N)
    (hp : p ∈ primes K Y) (ha : A ⊆ range (3*N))
    (hs : ∀ q ∈ primes K Y, (support A q).card+2 ≤ q)
    (hr : Avoid A R p) (x : ℕ) :
    ((A.filter (fun y => (x+y)%p ∈ collide R p)).card : ℝ) * (factor K*log Y^2) ≤
      128*(N:ℝ)/p := by
  let B := fun r => bucket A p (back p r (x%p))
  have ht := (prime_info.mp hp).1.pos
  have hh : A.filter (fun y => (x+y)%p ∈ collide R p) ⊆ (collide R p).biUnion B := by
    intro y h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    exact mem_biUnion.mpr ⟨_,h',collide_fiber ht x _ (Nat.mod_lt _ ht) (mem_filter.mpr ⟨h,rfl⟩)⟩
  have hf := factor_pos K
  have he : (collide R p).card ≤ 4 := card_image_le.trans (by rw [card_product,hr.1])
  have hc : (A.filter (fun y => (x+y)%p ∈ collide R p)).card ≤
      ∑ r ∈ collide R p, (B r).card := (card_le_card hh).trans card_biUnion_le
  calc
    _ ≤ (∑ r ∈ collide R p, ((B r).card:ℝ))*(factor K*log Y^2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ ≤ ∑ _r ∈ collide R p, 32*(N:ℝ)/p := by
      rw [sum_mul]
      exact sum_le_sum fun r _ => spread hk hy hn hp ha hs _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have he' : ((collide R p).card:ℝ) ≤ 4 := by exact_mod_cast he
      rw [show 128*(N:ℝ)/p = 4*(32*(N:ℝ)/p) by ring]
      exact mul_le_mul_of_nonneg_right he' (by positivity)
end A239428.Sift
