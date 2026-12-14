import R79
namespace A239428.Valley
open A239428.Grid A239428.Ramp
open Finset Filter
open Triple (order order_tends depth large)

theorem plain {A : ℝ} (_ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, A * (order N:ℝ)^3 * depth (order N) ≤ N := by
  filter_upwards [order_tends.eventually (eventually_ge_atTop 1600),
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp order_tends).eventually
      (eventually_ge_atTop A),eventually_gt_atTop 0] with N hk he hn
  let k := order N
  have hd : k ≤ depth k := by
    have := Triple.deep_enough hk
    unfold large at this
    unfold k
    omega
  have hp := (Nat.pow_le_pow_right (show 0 < depth k from
    lt_of_lt_of_le (show 0 < k by unfold k;omega) hd) (by decide : 5 ≤ 80)).trans (Triple.depth_pow hn)
  change A ≤ (k:ℝ) at he
  change A * (k:ℝ)^3 * depth k ≤ N
  have hd' : (k:ℝ) ≤ depth k := by exact_mod_cast hd
  calc
    _ ≤ (depth k:ℝ) * (depth k:ℝ)^3 * depth k := by gcongr;exact he.trans hd'
    _ = (depth k:ℝ)^5 := by ring
    _ ≤ _ := by exact_mod_cast hp

theorem scaled_thin {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∀ v h t : ℕ, v ≤ order N → h ≤ order N →
    (v*h)^4 ≤ (order N)^3 → h ≤ t → t ≤ 2*N →
    A*(order N:ℝ)^2*v*(thin t h).card ≤ N := by
  filter_upwards [plain (by positivity : 0 < 12*A),
    sieve_error (by positivity : 0 < 4*A),
    order_tends.eventually (eventually_ge_atTop 1600)] with N hp he hk
  intro v h t hv hh hs hl hu
  let k := order N
  change h ≤ k at hh
  change v ≤ k at hv
  have hd : k ≤ depth k := by
    have := Triple.deep_enough hk
    unfold large at this
    unfold k
    omega
  have ht := he (v*h) hs
  rw [Nat.cast_mul] at ht
  obtain ⟨s,hs⟩ := Four.canonical hk hh
  have hw := candidates_bound s.toSettings hl (by omega)
  have hg := Nat.cast_le (α := ℝ) |>.mpr (thin_count t h (depth k))
  push_cast at hg
  have h₁ : (depth k:ℝ)+h+1 ≤ 3*depth k := by exact_mod_cast
    (show depth k+h+1 ≤ 3*depth k by omega)
  have h₂ : (v:ℝ) ≤ k := by exact_mod_cast hv
  change ((thin t h).card:ℝ) ≤ 2*(↑(depth k)+(h:ℝ)+1)+2*(candidates (depth k) t h).card at hg
  have h₃ : ((thin t h).card:ℝ) ≤ 6*(depth k:ℝ) + 16*h*err3 N := by
    change ((candidates (depth k) t h).card:ℝ) ≤ 8*h*err3 N at hw
    linarith only [hg,hw,h₁]
  change 4*A*(k:ℝ)^2 * (8*((v:ℝ)*h)*err3 N) ≤ N at ht
  change 12*A*(k:ℝ)^3 * depth k ≤ N at hp
  change A*(k:ℝ)^2*(v:ℝ)*(thin t h).card ≤ N
  linarith only [hp,ht,mul_le_mul_of_nonneg_left h₃
    (by positivity : 0 ≤ A*(k:ℝ)^2*(v:ℝ)),
    mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ A*(k:ℝ)^2*depth k)]

theorem weighted_thin {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∀ t, N < t → t ≤ 2*N →
      A * (order N:ℝ)^2 * (len (order N):ℝ)^3 *
        (thin t (width (order N))).card ≤ N := by
  filter_upwards [scaled_thin ha,order_tends.eventually (eventually_gt_atTop 0)]
    with N h hk
  intro t hl hu
  obtain ⟨hv,hh,_⟩ := sizes hk
  rw [← Nat.cast_pow (len (order N)) 3]
  apply h _ _ _ hv hh _ (hh.trans ((Nat.log_le_self 2 N).trans hl.le)) hu
  rw [size_eq]
  exact side_small hk
end A239428.Valley
