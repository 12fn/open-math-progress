import R74
namespace A239428.Near
open A239428.Grid A239428.Ramp
open Finset Filter
open Triple (order depth order_tends)
open scoped Classical

theorem side_large : Tendsto side atTop atTop :=
  tendsto_atTop_mono (f := root) (fun _ => Nat.le_self_pow (by decide : 3 ≠ 0) _) root_tends

theorem rare {A : ℝ} (ha : 0 < A) (B : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ j ≤ side (order N)/2,
      (restricted A B N j).card * saving (order N) < N := by
  let M := 60*A*(↑(16*B+2:ℕ):ℝ)^2/320
  have hm : 0 < M := by unfold M;positivity
  filter_upwards [no_grid ha B,order_tends.eventually (room hm),
    order_tends.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0,
    (root_tends.comp order_tends).eventually (eventually_ge_atTop 8),
    (side_large.comp order_tends).eventually (eventually_ge_atTop 2)]
    with N hf hr hk hn hu hh
  change 2 ≤ side (order N) at hh
  intro j hj
  by_contra! hd
  obtain ⟨L,R,hl,h₁,h₂⟩ := rectangle hn (by unfold saving;positivity)
    (show restricted A B N j ⊆ Ioc N (2*N) from filter_subset ..) hd (by omega)
    (capacity hn hk hu)
  apply hf (side (order N)) hh _ _ j hj L R hl h₁ h₂
  · unfold side
    rw [← pow_mul,mul_comm 3 4,pow_mul]
    exact Nat.pow_le_pow_left (root_low hk) _
  · unfold M at hr
    linarith only [hr]

noncomputable def falls (A : ℝ) (D N : ℕ) :=
  (Ioc N (2*N)).filter fun m => Four.High A m ∧
    (ordered m).card + D*(ordered (m+1)).card ≤ D*(ordered m).card

theorem offset {N D m : ℕ} {A : ℝ} (ha : 0 < A) (hd : 0 < D)
    (hk : 1 ≤ order N) (hm : m ∈ falls A D N) (ht : m + 2*D ≤ 2*N) :
    ∃ i < 2*D, m+i ∈ restricted (4*A*↑((2*D)^2 : ℕ)) ((2*D)^2) N i := by
  obtain ⟨hm,hh,hc⟩ := mem_filter.mp hm
  obtain ⟨hn,hu⟩ := mem_Ioc.mp hm
  obtain ⟨i,hi,he⟩ := Fall.big_end hd hc
  have h₀ : order m ≤ 2*order N := by
    have h₁ : order m ≤ Nat.log 2 (2*N) := Nat.log_mono_right hu
    rw [mul_comm 2 N,Nat.log_mul_base (by decide) (by omega)] at h₁
    change order m ≤ order N+1 at h₁
    omega
  have h₁ : ((ordered m).card:ℝ) ≤ ((2*D)^2 : ℕ)*(↑(ends (m+i)).card:ℝ) :=
    by exact_mod_cast he
  have h₂ : (order m:ℝ)^2 ≤ 4*(order N:ℝ)^2 := by
    have : (order m:ℝ) ≤ 2*order N := by exact_mod_cast h₀
    nlinarith only [pow_le_pow_left₀ (by positivity) this 2]
  refine ⟨i,hi,mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,?_,?_⟩⟩
  · change (m:ℝ) < A*(order m:ℝ)^2*(ordered m).card at hh
    unfold major
    linarith only [hh,Nat.cast_le (α := ℝ) |>.mpr hn.le,
      mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ A*(order N:ℝ)^2),
      mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ A*(ordered m).card)]
  · rw [Nat.add_sub_cancel]
    exact (show (ordered (m+1)).card ≤ (ordered m).card by
      apply Nat.le_of_mul_le_mul_left _ hd
      omega).trans he
end A239428.Near
