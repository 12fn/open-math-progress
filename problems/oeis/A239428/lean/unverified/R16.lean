import R15
namespace A239428.Four
open OMA.S_oeis_a239428 A239428.Sift
open Nat hiding log
open Finset Filter
open Real (log)

theorem bridge_nat {m d e h : ℕ} (Y : ℕ) (hd : d ≤ h) (he : e ≤ h) :
    (ordered m).card ≤ 2*((ordered (m-d)).card + (ordered (m+e)).card + (Y+h+1)) +
      (exceptions Y m h).card := by
  let B := ordered (m-d) ∪ ordered (m+e) ∪ range (Y+h+1)
  let R := Triple.reflectAt m B
  have hs : ordered m ⊆ B ∪ R ∪ exceptions Y m h := by
    intro x hx
    have hx' := pos_of_good (mem_ordered.mp hx).2
    by_cases h₁ : x ∈ B
    · exact mem_union_left _ (mem_union_left _ h₁)
    by_cases h₂ : m-x ∈ B
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨m-x,h₂,by omega⟩))
    simp only [B,mem_union,mem_range,not_or] at h₁ h₂
    exact mem_union_right _ (four_events hx hd he (by omega) (by omega)
      h₁.1.1 h₁.1.2 h₂.1.1 h₂.1.2)
  have hb : B.card ≤ (ordered (m-d)).card + (ordered (m+e)).card + (Y+h+1) :=
    (card_union_le ..).trans (Nat.add_le_add (card_union_le ..) (card_range _).le)
  have hr : R.card ≤ B.card := card_image_le
  have ht := card_le_card hs
  have hc := card_union_le B R
  have hu := card_union_le (B ∪ R) (exceptions Y m h)
  omega

noncomputable def budget (K Y X h : ℕ) : ℝ :=
  2*(Y+h+1) + 16*(h:ℝ)^4 * error K Y X

theorem bridge {K Y X m d e h : ℕ} (s : Settings K Y X h) (hm : 2*h+2 ≤ m)
    (hx : m < X) (hd : d ≤ h) (he : e ≤ h) :
    Triple.count m ≤ 2*(Triple.count (m-d) + Triple.count (m+e)) + budget K Y X h := by
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr (bridge_nat (m := m) Y hd he)
  push_cast at h₁
  unfold Triple.count budget
  linarith only [h₁,count_exceptions s hm hx]

theorem canonical {n h : ℕ} (hk : 1600 ≤ Triple.order n) (hh : h ≤ Triple.order n) :
    Settings (Triple.large (Triple.order n)) (Triple.depth (Triple.order n)) (4*n) h ∧
      4*h+2 ≤ n := by
  have ho : Triple.order n ≤ n := Nat.log_le_self _ _
  have hp := Triple.depth_pow (by omega : 0 < n)
  have hd := Triple.deep_enough hk
  have hm := (Nat.le_self_pow (by decide : 80 ≠ 0) (Triple.depth (Triple.order n))).trans hp
  have he := Triple.disc_log n
  refine ⟨⟨⟨?_,hd,by omega,?_,?_⟩,?_⟩,?_⟩ <;> unfold Triple.large at * <;> omega

theorem coeff_small {B : ℝ} (hb : 0 < B) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ h : ℕ, h^3 ≤ k →
      B * (h:ℝ)^4 * (1+10*log (Triple.large k))^4 ≤ (k:ℝ)^2 := by
  filter_upwards [Triple.log_coeff (pow_pos hb 3), Filter.eventually_ge_atTop 1] with k hk h₀
  intro h hh
  have hh' : (h:ℝ)^3 ≤ k := by exact_mod_cast hh
  have h₁ := pow_le_pow_left₀ (by positivity) hh' 4
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
  have ht := mul_le_mul hk h₁ (by positivity) (by positivity : (0:ℝ) ≤ k)
  have hu : 1 ≤ (k:ℝ) := by exact_mod_cast h₀
  have hc := pow_le_pow_right₀ hu (by decide : 5 ≤ 6)
  linarith only [ht,hc]
end A239428.Four
