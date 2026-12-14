import R72
namespace A239428.Near
open A239428.Grid A239428.Ramp
open Finset Filter
open Triple (order depth order_tends)
open scoped Classical

def major (A : ℝ) (N t : ℕ) := (N:ℝ) < A*(order N:ℝ)^2*(ends t).card

theorem retained {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, h^4 ≤ (order N)^3 →
      ∀ L R : Finset ℕ, fits N L R → L.card = h → R.card = h →
      ∀ i ∈ L ×ˢ R, major A N (i.1+i.2) →
        (ends (i.1+i.2)).card ≤ 2*free N h L R ∅ i := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (thin_small (by positivity : 0 < 16*A))
  filter_upwards [eventually_ge_atTop M,order_tends.eventually (eventually_ge_atTop 1600),
    small_bill ha,Triple.plain_small (by positivity : 0 < 16*A)] with N hN hk hb hp
  intro h hh L R hf hl hr i hi he
  let t := i.1+i.2
  have ht : N < t ∧ t ≤ 2*N := hf i hi
  have ho : order N ≤ order t := Nat.log_mono_right ht.1.le
  have h₀ := hM t (by omega) h (hh.trans (Nat.pow_le_pow_left ho _))
  have h₁ : 16*A*(order N:ℝ)^2 * (thin t h).card ≤ 2*N := by
    have h₀' : (t:ℝ) ≤ 2*N := by exact_mod_cast ht.2
    refine le_trans ?_ (h₀.trans h₀')
    gcongr
    exact le_add_of_nonneg_left (by norm_num)
  have h₂ := hp 0 (by simp)
  rw [Nat.cast_zero] at h₂
  have h₃ := row_bill (T := ∅) hk (fun j hj => (hf j hj).2) hl hr hi
  have h₄ := Nat.cast_le (α := ℝ) |>.mpr (minor (N := N) (l := i.1) (r := i.2) (h := h))
  push_cast at h₄
  change (N:ℝ) < A*(order N:ℝ)^2*(ends t).card at he
  change ((ends t).card:ℝ) ≤ _ + (thin t h).card + _ at h₄
  have hw : 0 < A * (order N:ℝ)^2 := by positivity
  have hv : ((ends t).card:ℝ) ≤ 2*free N h L R ∅ i := by
    apply le_of_mul_le_mul_left _ hw
    linarith only [h₁,h₂,hb h hh,he,hw,
      mul_le_mul_of_nonneg_left h₄ hw.le,
      mul_le_mul_of_nonneg_left h₃ hw.le]
  exact_mod_cast hv

theorem mass_lower {N h : ℕ} {L R : Finset ℕ}
    (hs : ∀ i ∈ L ×ˢ R, (ends (i.1+i.2)).card ≤ 2*free N h L R ∅ i) :
    total L R ≤ 2*mass N h L R := by
  apply le_trans (sum_le_sum hs)
  rw [← mul_sum]
  unfold free mass
  rw [sum_comm]
  exact Nat.mul_le_mul_left _ (sum_le_sum fun c _ => solo_packing (L ×ˢ R) (cloud N h ∅ c))
end A239428.Near
