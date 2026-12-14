import R99
namespace A239428.Search
open OMA.S_oeis_a239428
open Triple (order order_tends)
open Finset Filter

theorem interval_good :
    ∀ᶠ t : ℕ in atTop, ∃ x, t < x ∧ x ≤ 2*t ∧ (intervalCount x).Prime := by
  filter_upwards [Frequency.enough,eventually_gt_atTop 0] with t h ht
  have hc : 0 < (Sift.enters t).card := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,mul_zero] at h
    omega
  obtain ⟨x,hx⟩ := card_pos.mp hc
  obtain ⟨h₁,h₂,h₃,_⟩ := Sift.enter_info ht hx
  exact ⟨x,h₁,h₂,h₃⟩

theorem before {n : ℕ} (h : ∃ x, n/2 < x ∧ x ≤ 2*(n/2) ∧ (intervalCount x).Prime) :
    ∃ y, n/2 < y ∧ y ≤ n ∧ (intervalCount y).Prime ∧
      ∀ t, y < t → t ≤ n → ¬(intervalCount t).Prime := by
  obtain ⟨x,hl,hu,hx⟩ := h
  have ht : x ∈ good (n/2) n := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,by omega⟩,hx⟩
  obtain ⟨y,hy,he⟩ := exists_max_image (good (n/2) n) id ⟨x,ht⟩
  obtain ⟨hy,hg⟩ := mem_filter.mp hy
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hy
  refine ⟨y,h₁,h₂,hg,?_⟩
  intro t ht hu hh
  exact ht.not_ge (he t (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hu⟩,hh⟩))

def Least (t s : ℕ) := s ∈ reps t ∧ ∀ k ∈ reps t, s ≤ k

theorem least_of_gap {n y s : ℕ} (hy : (intervalCount y).Prime)
    (he : ∀ t, y < t → t ≤ n → ¬(intervalCount t).Prime)
    (hl : s ≤ y) (hu : y+s ≤ n) (hs : (intervalCount s).Prime) : Least (y+s) s := by
  have := pos_of_good hs
  constructor
  · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hs,by rwa [Nat.add_sub_cancel]⟩
  intro k hk
  by_contra! h
  exact he (y+s-k) (by omega) (by omega) (mem_filter.mp hk).2.2
end A239428.Search
