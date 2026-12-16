import Local3
namespace A239428.Sift
open OMA.S_oeis_a239428 A239428.Edge A239428.Short A239428.Residues
open Nat hiding log
open Finset Filter
open Real (log)

theorem no_root {p x : ℕ} (hp : p.Prime) (h₁ : 2 < p) (h₂ : p < x)
    (hx : (2*x-1).Prime) : x%p ≠ (p+1)/2 := by
  intro he
  have ho := hp.eq_two_or_odd
  have ht := Nat.mod_add_div x p
  apply not_prime_of_dvd_of_lt _ hp.two_le (show p < 2*x-1 by omega) hx
  exact ⟨2*(x/p)+1,by rw [mul_add,mul_one,mul_left_comm]; omega⟩

theorem support_two {A : Finset ℕ} {p a b : ℕ}
    (ha : a < p) (hb : b < p) (hne : a ≠ b)
    (h : ∀ x ∈ A, x%p ≠ a ∧ x%p ≠ b) :
    (support A p).card + 2 ≤ p := by
  have he : a ∉ support A p ∧ b ∉ support A p := by
    constructor
    · intro hh
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
      exact (h x hx).1 rfl
    · intro hh
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
      exact (h x hx).2 rfl
  have hh : insert a (insert b (support A p)) ⊆ range p := by
    intro i hi
    simp only [mem_insert,support,mem_image] at hi
    rcases hi with rfl|rfl|⟨x,_,rfl⟩
    · exact mem_range.mpr ha
    · exact mem_range.mpr hb
    · exact mem_range.mpr (Nat.mod_lt _ (by omega))
  have ht := card_le_card hh
  rw [card_insert_of_notMem (by simp [hne,he.1]),card_insert_of_notMem he.2,card_range] at ht
  exact ht

def gateAt (j : ℕ) (b : Bool) (x : ℕ) : Prop :=
  if b then (2*(x+j)-1).Prime else (x+j).Prime

instance (j : ℕ) (b : Bool) (x : ℕ) : Decidable (gateAt j b x) := by
  unfold gateAt
  infer_instance

theorem two_roots {A : Finset ℕ} {j p : ℕ} {b : Bool}
    (hp : p.Prime) (hj : 0 < j) (hl : 2*j+5 < p)
    (ha : ∀ x ∈ A, p < x ∧ (2*x-1).Prime ∧ gateAt j b x) :
    (support A p).card + 2 ≤ p := by
  cases b
  · apply support_two (a := (p+1)/2) (b := p-j) (by omega) (by omega) (by omega)
    intro x hx
    obtain ⟨ht,h₁,h₂⟩ := ha x hx
    refine ⟨no_root hp (by omega) ht h₁,?_⟩
    intro he
    have hd : p ∣ x+j := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,he,Nat.mod_eq_of_lt (by omega : j < p),
        Nat.sub_add_cancel (by omega),Nat.mod_self]
    exact not_prime_of_dvd_of_lt hd hp.two_le (by omega) h₂
  · apply support_two (a := (p+1)/2) (b := (p+1)/2-j) (by omega) (by omega) (by omega)
    intro x hx
    obtain ⟨ht,h₁,h₂⟩ := ha x hx
    refine ⟨no_root hp (by omega) ht h₁,?_⟩
    intro he
    apply no_root hp (by omega) (by omega : p < x+j) h₂
    rw [Nat.add_mod,he,Nat.mod_eq_of_lt (by omega : j < p),Nat.sub_add_cancel (by omega),
      Nat.mod_eq_of_lt (by omega)]

def enters (N : ℕ) := (good N (2*N)).filter fun x => intervalCount (x-1)+1 = intervalCount x

theorem enter_bound (N : ℕ) :
    primeCounting (intervalCount (2*N)) ≤ primeCounting (intervalCount N) + (enters N).card := by
  rw [← primesLE_card_eq_primeCounting,← primesLE_card_eq_primeCounting]
  apply le_trans (b := ((intervalCount N).primesLE ∪ (enters N).image intervalCount).card)
  · apply card_le_card
    intro p hp
    obtain ⟨hle,hp⟩ := mem_primesLE.mp hp
    rcases le_or_gt p (intervalCount N) with h | h
    · exact mem_union_left _ (mem_primesLE.mpr ⟨h,hp⟩)
    obtain ⟨x,hx,h₁,h₂⟩ := first_in_level (by omega : N ≤ 2*N) h hle
    exact mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr
      ⟨mem_filter.mpr ⟨hx,h₁.symm ▸ hp⟩,h₂.trans h₁.symm⟩,h₁⟩)
  · exact (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)

theorem enter_many : ∀ᶠ N : ℕ in atTop, (N:ℝ)/2 ≤ (enters N).card * log N ^ 2 := by
  filter_upwards [level_difference (show 0 < 1 by decide)] with N hh
  simp only [one_mul,show 1+1=2 by rfl] at hh
  have ht : (primeCounting (intervalCount (2*N)) : ℝ) ≤ primeCounting (intervalCount N) +
      ((enters N).card : ℝ) := by exact_mod_cast enter_bound N
  linarith only [hh,mul_le_mul_of_nonneg_right ht (sq_nonneg (log N))]

theorem enter_info {N x : ℕ} (hN : 1 ≤ N) (hx : x ∈ enters N) :
    N < x ∧ x ≤ 2*N ∧ (intervalCount x).Prime ∧ (2*x-1).Prime := by
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  obtain ⟨hx,hp⟩ := mem_filter.mp hx
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
  have h := step_eq (x-1) (by omega)
  rw [Nat.sub_add_cancel (by omega), show 2*(x-1)+1 = 2*x-1 by omega] at h
  refine ⟨hl,hu,hp,?_⟩
  split_ifs at h <;> omega
end A239428.Sift
