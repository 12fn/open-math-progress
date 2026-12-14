import R28
namespace A239428.Wide
open OMA.S_oeis_a239428
open Triple (order depth large order_tends error count)
open Filter Finset

theorem thin_small {A : ℝ} (ha : 0 < A) :
    ∀ᶠ m : ℕ in atTop, ∀ d h : ℕ, 1 ≤ d → d ≤ h → (h*d^2)^4 ≤ (order m)^3 →
      A * (order m:ℝ)^2 * (4 + (thin m d h).card) ≤ m := by
  filter_upwards [Triple.plain_small (by positivity : 0 < 4*A),
    Ramp.sieve_error (by positivity : 0 < 4*A),
    order_tends.eventually (eventually_ge_atTop 1600)] with m hp he hk
  intro d h hd hl hh
  have hd' := Triple.deep_enough hk
  unfold large at hd'
  have hg := Ramp.radius hh
  have h₀ : h ≤ order m :=
    le_trans (Nat.le_mul_of_pos_right h (by positivity : 0 < d^2)) hg
  have ht : (h:ℝ) ≤ depth (order m) := by exact_mod_cast (show h ≤ depth (order m) by omega)
  have hx := hp 0 (by simp)
  rw [Nat.cast_zero] at hx
  obtain ⟨s,hs⟩ := Four.canonical hk h₀
  have hu := candidates_bound s.toSettings (by omega : h ≤ m) hl (by omega)
  have hi := Nat.cast_le (α := ℝ) |>.mpr (thin_count m d h (depth (order m)))
  push_cast at hi
  have hb : 4+((thin m d h).card:ℝ) ≤
      2*(24+2*(depth (order m):ℝ)) + 2*(8*(h:ℝ)*d^2 *
        error (large (order m)) (depth (order m)) (4*m)) := by
    linarith only [hi,hu,ht]
  have he' := he _ hh
  push_cast at he'
  linarith only [hx,he',mul_le_mul_of_nonneg_left hb
    (show 0 ≤ A*(order m:ℝ)^2 by positivity)]

theorem before_drop {A : ℝ} (ha : 0 < A) :
    ∀ᶠ m : ℕ in atTop, Four.High A m → ∀ d r : ℕ, 1 ≤ d → 1 ≤ r →
      (r*d^3)^4 ≤ (order m)^3 → a (m+d) ≤ 1 →
      ((r:ℝ)+1)*count m < 2*count (m-r*d) := by
  filter_upwards [thin_small (by positivity : 0 < 2*A)] with m hm
  intro hh d r hd hr hw he
  have hl : 0 < A*(order m:ℝ)^2 :=
    pos_of_mul_pos_left ((Nat.cast_nonneg _).trans_lt hh) (by unfold count; positivity)
  unfold Four.High at hh
  have hs : 2*(4+((thin m d (r*d)).card:ℝ)) < count m := by
    apply lt_of_mul_lt_mul_left _ hl.le
    have hv := hm d (r*d) hd (Nat.le_mul_of_pos_left _ hr)
      (by rwa [show r*d*d^2=r*d^3 by ring])
    linarith only [hv,hh]
  have hv := ramp m hd (le_refl (r*d))
  have hc := ordered_small he
  have ht : (r+1)*(ordered m).card ≤ (ordered (m-r*d)).card +
      (r+1)*(4+(thin m d (r*d)).card) :=
    hv.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
  have hg := Nat.cast_le (α := ℝ) |>.mpr ht
  push_cast at hg
  unfold count at *
  linarith only [hg,mul_lt_mul_of_pos_left hs (by positivity : 0 < (r:ℝ)+1)]
end A239428.Wide
#print axioms A239428.Wide.before_drop
