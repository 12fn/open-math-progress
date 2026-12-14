import Bundle2
namespace A239428.Four
open OMA.S_oeis_a239428
open Triple (order count order_tends)
open Filter Finset

def High (A : ℝ) (n : ℕ) : Prop := (n:ℝ) < A*(order n:ℝ)^2*count n

theorem plateau {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, High A n → ∀ h : ℕ, h^3 ≤ order n →
      (∀ d ≤ h, (n:ℝ) < 8*A*(order n:ℝ)^2*count (n-d)) ∨
      (∀ e ≤ h, (n:ℝ) < 8*A*(order n:ℝ)^2*count (n+e)) := by
  filter_upwards [sandwich (show 0 < 2*A by positivity)] with n hn
  intro hh h hl
  unfold High at hh
  by_contra! hc
  obtain ⟨⟨d,hd,hd'⟩,e,he,he'⟩ := hc
  linarith only [hn d e h hd he hl,hh,hd',he',
    show 0 ≤ A*(order n:ℝ)^2 by positivity]

theorem no_flanked {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, High A n → ∀ d e h : ℕ, d ≤ h → e ≤ h → h^3 ≤ order n →
      a (n-d) ≤ 1 → 1 < a (n+e) := by
  filter_upwards [sandwich ha] with n hn
  intro hh d e h hd he hl hc
  by_contra! hu
  have h₁ : count (n-d) ≤ 2 := by unfold count;exact_mod_cast ordered_small hc
  have h₂ : count (n+e) ≤ 2 := by unfold count;exact_mod_cast ordered_small hu
  apply (not_le.mpr hh)
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith)
    (by positivity : 0 ≤ A*(order n:ℝ)^2)) (hn d e h hd he hl)

open scoped Classical
noncomputable def drops (A : ℝ) (N : ℕ) :=
  (Ioc N (2*N)).filter fun n => High A n ∧ a (n+1) ≤ 1

theorem separated_drops {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∀ x ∈ drops A N, ∀ y ∈ drops A N, x < y →
      order N < (y-x)^3 := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (no_flanked ha)
  filter_upwards [eventually_ge_atTop B] with N hN
  intro x hx y hy hlt
  obtain ⟨_,_,hx₁⟩ := mem_filter.mp hx
  obtain ⟨hy,hh,hy₁⟩ := mem_filter.mp hy
  obtain ⟨hy₁',_⟩ := mem_Ioc.mp hy
  by_contra! hc
  have hs := hc.trans (Nat.log_mono_right (b := 2) hy₁'.le)
  have h := hB y (by omega) hh (y-(x+1)) 1 (y-x) (by omega) (by omega) hs
  rw [show y-(y-(x+1))=x+1 by omega] at h
  exact hy₁.not_gt (h hx₁)

theorem count_drops {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, h^3 ≤ order N →
      (drops A N).card * h ≤ N+h := by
  filter_upwards [separated_drops ha] with N hn
  intro h hh
  have hs : Set.MapsTo (fun z : ℕ × ℕ => z.1+z.2) ↑(drops A N ×ˢ range h) ↑(Ioc N (2*N+h)) := by
    rintro ⟨x,i⟩ hx
    obtain ⟨hx,hi⟩ := mem_product.mp hx
    have ht := mem_Ioc.mp (mem_filter.mp hx).1
    have hl := mem_range.mp hi
    change x+i ∈ Ioc N (2*N+h)
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have hi : Set.InjOn (fun z : ℕ × ℕ => z.1+z.2) ↑(drops A N ×ˢ range h) := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy he
    obtain ⟨hx,hi⟩ := mem_product.mp hx
    obtain ⟨hy,hj⟩ := mem_product.mp hy
    have hl := mem_range.mp hi
    have hu := mem_range.mp hj
    change x+i=y+j at he
    rcases lt_trichotomy x y with ht|ht|ht
    · exact False.elim ((hn x hx y hy ht).not_ge
        ((Nat.pow_le_pow_left (show y-x ≤ h by omega) 3).trans hh))
    · exact Prod.ext ht (show i=j by omega)
    · exact False.elim ((hn y hy x hx ht).not_ge
        ((Nat.pow_le_pow_left (show x-y ≤ h by omega) 3).trans hh))
  have ht := card_le_card_of_injOn _ hs hi
  rw [card_product,card_range,Nat.card_Ioc] at ht
  omega
end A239428.Four
#print axioms A239428.Four.count_drops
