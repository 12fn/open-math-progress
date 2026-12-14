import R84
namespace A239428.Valley
open A239428.Grid A239428.Ramp OMA.S_oeis_a239428
open Finset Filter
open Triple (order order_tends depth)
open scoped Classical

theorem rare_poles {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∀ q, 0 < q → q ≤ len (order N) →
      (poles A N q).card * saving (order N) < N := by
  filter_upwards [no_rectangle ha,order_tends.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0,(root_tends.comp order_tends).eventually (eventually_ge_atTop 8)]
    with N hf hk hn hu
  intro q hq hq'
  by_contra! hd
  have hc : width (order N) * (6*saving (order N))^width (order N) ≤ N := by
    apply le_trans _ (capacity hn hk hu)
    exact Nat.mul_le_mul (width_le _) (Nat.pow_le_pow_right
      (by unfold saving;positivity) (width_le _))
  obtain ⟨L,R,hl,hr,he⟩ := rectangle hn (by unfold saving;positivity)
    (show poles A N q ⊆ Ioc N (2*N) from filter_subset ..) hd (width_pos _) hc
  exact hf q hq hq' L R hl hr he

theorem light {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, let k := order N
      4*A*(k:ℝ)^2*len k*(↑(len k)+1) ≤ N := by
  filter_upwards [plain (by positivity : 0 < 8*A),
    order_tends.eventually (eventually_ge_atTop 1600)] with N hp hk
  intro k
  have hv : len k ≤ k := (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans
    (sizes (show 0 < k by unfold k;omega)).1
  have hd : k ≤ depth k := by
    have := Triple.deep_enough hk
    unfold Triple.large at this
    unfold k
    omega
  have hh : (len k:ℝ) * (↑(len k)+1) ≤ k*(2*(depth k:ℝ)) := by
    have := len_pos k
    exact_mod_cast Nat.mul_le_mul hv (show len k+1 ≤ 2*depth k by omega)
  change 8*A*(k:ℝ)^3*depth k ≤ N at hp
  linarith only [hp,mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ A*(k:ℝ)^2)]

noncomputable def irregular (A : ℝ) (N : ℕ) :=
  (Ioc N (2*N)).filter fun n => a n ≤ 1 ∧ ∃ d, 1 ≤ d ∧ d ≤ len (order N) ∧
    (N:ℝ) < A*(order N:ℝ)^2*len (order N)*(ordered (n-d)).card

theorem shift_to_pole {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∀ n ∈ irregular A N, N + len (order N) < n →
      ∃ q ∈ Icc 1 (len (order N)), n-q ∈ poles A N q := by
  filter_upwards [light ha] with N hp
  intro n hn hl
  obtain ⟨ht,he,d,hd,hu,hm⟩ := mem_filter.mp hn
  let v := len (order N)
  have hh := (mem_Ioc.mp ht).2
  obtain ⟨i,hi,hi'⟩ := low_tail (m := n-d) hd hu (by rwa [Nat.sub_add_cancel (by omega)])
  let q := d-i
  refine ⟨q,mem_Icc.mpr ⟨by unfold q;omega,by unfold q;omega⟩,
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨by unfold q;omega,by omega⟩,?_,?_⟩⟩
  · have h₀ := Nat.cast_le (α := ℝ) |>.mpr hi'
    rw [show n-d+i=n-q by unfold q;omega] at h₀
    push_cast at h₀
    dsimp only at hp
    linarith only [hp,hm,mul_le_mul_of_nonneg_left h₀
      (show 0 ≤ A*(order N:ℝ)^2*len (order N) by positivity)]
  · rwa [Nat.sub_add_cancel (by unfold q;omega)]
end A239428.Valley
