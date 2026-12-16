import Uniform
namespace A270706.Fourier
open Finset Real Filter Fine
open A270706.Moment (depth magnify magnify_ge level order order_id order_even piece partition_abs)
noncomputable section
set_option exponentiation.threshold 5000

open Smooth

def radius (T : ℕ) := magnify (T^100)
lemma radius_id (T : ℕ) : radius T = T^(100*2^depth) := by rw [radius,magnify,pow_mul]
lemma radius_comm (T a : ℕ) : radius (T^a) = radius T^a := by
  rw [radius_id,radius_id,←pow_mul,←pow_mul,mul_comm a]

lemma scaled_penalty (a : ℕ) : ∀ᶠ u : ℕ in atTop, penalty (u^a) ≤ u := by
  filter_upwards [scaled_log (38403*a) degree] with u h
  rw [penalty,Nat.cast_pow,Real.log_pow,←mul_assoc]
  exact h

lemma scaled_tau (a : ℕ) : ∀ᶠ u : ℕ in atTop, (tauMax (u^a):ℝ) ≤ u := by
  let b := a*4+1
  have hb : 0 < b := Nat.succ_pos _
  obtain ⟨C,hC,hc⟩ := divisor_growth (by positivity : (0:ℝ)<1/((b:ℝ)*2))
  have ht : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (C^2)),eventually_ge_atTop 128]
    with u hu hu'
  have hpos : 0 < u := by omega
  have hs : C ≤ (u:ℝ)^(1/2:ℝ) := by
    rw [←Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le hu
  suffices tauMax (u^a) ≤ u by exact_mod_cast this
  rw [tauMax,Finset.sup_le_iff]
  intro i hi
  by_cases h0 : i = 0
  · simp [h0]
  have hh : i ≤ u^b := by
    refine (Nat.le_of_lt_succ (mem_range.mp hi)).trans ((G_mono (Nat.le_succ _)).trans
      ((G_le (pow_pos hpos a)).trans ?_))
    rw [←pow_mul,show b = a*4+1 by rfl,pow_succ']
    exact Nat.mul_le_mul_right _ hu'
  rw [← Nat.cast_le (α := ℝ)]
  apply (hc i (by omega)).trans
  have ha : (i:ℝ) ≤ (u:ℝ)^b := by exact_mod_cast hh
  apply (mul_le_mul hs (Real.rpow_le_rpow (by positivity) ha (by positivity :
    (0:ℝ) ≤ 1/((b:ℝ)*2))) (by positivity) (by positivity)).trans
  rw [←Real.rpow_natCast_mul (by positivity),←Real.rpow_add (by positivity),
    show (1/2:ℝ)+↑b*(1/((b:ℝ)*2))=1 by field_simp;ring,Real.rpow_one]

def tuned (a u : ℕ) := 12000 ≤ u ∧ 1600*a+31+1 ≤ u ∧ penalty (u^(400*a)) ≤ u ∧
  (tauMax (u^(400*a)*u^5):ℝ) ≤ u ∧
  ∀ m : ℕ, u^(1600*a+30) ≤ m → m ≤ u^(1600*a+31) →
    ∃ s : Finset ℕ, s.card*u^(400*a) ≤ 1440*m ∧
      ∀ n < m, n ∉ s → 1/(4*(u:ℝ)) ≤ ∑ q ∈ Icc 1 (u^(400*a)), coeffMean n q

lemma tuned_large {a : ℕ} (ha : 1 ≤ a) : ∀ᶠ T : ℕ in atTop, tuned a (radius T) := by
  have ht : Tendsto (fun T : ℕ => T^a) atTop atTop := tendsto_pow_atTop (by omega)
  have hr : Tendsto radius atTop atTop := scale_atTop
  filter_upwards [hr.eventually (eventually_ge_atTop 12000),
    hr.eventually (eventually_ge_atTop (1600*a+31+1)), hr.eventually (scaled_penalty (400*a)),
    hr.eventually (scaled_tau (400*a+5)), scaled_penalty (a*100*400),ht.eventually stable_large,
    eventually_ge_atTop 2] with T hu ha' hp hd hh hs hT
  refine ⟨hu,ha',hp,by rw [pow_add] at hd; exact hd,?_⟩
  intro m hm hm'
  have h0 : 0 < radius T := by omega
  have h1 : radius (T^a)^1600 ≤ m := by
    rw [radius_comm,←pow_mul]
    exact (Nat.pow_le_pow_right h0 (by omega)).trans hm
  have h2 : m ≤ radius (T^a)^2020 := by
    rw [radius_comm,←pow_mul]
    exact hm'.trans (Nat.pow_le_pow_right h0 (by omega))
  obtain ⟨s,hsc,hss⟩ := hs m h1 h2
  have hK : magnify ((T^a)^100)^400 = radius T^(400*a) := by
    change radius (T^a)^400 = _
    rw [radius_comm,←pow_mul,mul_comm]
  rw [hK] at hsc
  refine ⟨s,hsc,fun n hn he => ?_⟩
  have hl := hss n hn he
  rw [hK] at hl
  have hpp := penalty_pos (show 2 ≤ ((T^a)^100)^400 from hT.trans
    ((Nat.le_self_pow (by omega) _).trans ((Nat.le_self_pow (by decide) _).trans
      (Nat.le_self_pow (by decide) _))))
  apply le_trans _ hl
  apply one_div_le_one_div_of_le (by positivity)
  have he' : (T:ℝ) ≤ radius T := by
    rw [radius_id]
    exact_mod_cast Nat.le_self_pow (by decide : 100*2^depth ≠ 0) T
  rw [pow_mul,pow_mul] at hh
  linarith


lemma tuned_count {a u : ℕ} (ha : 1 ≤ a) (hu : tuned a u)
    {m : ℕ} (hm : u^(1600*a+30) ≤ m) (hm' : m ≤ u^(1600*a+31))
    {E : Finset ℕ} (he : ∀ n ∈ E, 3*m ≤ 4*n ∧ n < m)
    (hf : ∀ n ∈ E, ¬DoubleRep n) :
    E.card*u^(400*a) ≤ 4400001440*m*u^5 := by
  obtain ⟨hu0,hb,hp,ht,hh⟩ := hu
  obtain ⟨s,hsc,hss⟩ := hh m hm hm'
  have hu1 : 0 < u := by omega
  have hk : 2 ≤ u^(400*a) := (show 2 ≤ u by omega).trans (Nat.le_self_pow (by omega) u)
  have hm0 : 128*(u^(400*a)*u^5)^4 ≤ m := by
    rw [←pow_add,←pow_mul]
    apply (Nat.mul_le_mul_right _ (show 128 ≤ u by omega)).trans
    rw [←pow_succ']
    exact (Nat.pow_le_pow_right hu1 (by omega)).trans hm
  have hL : 10*(u^3)^6 ≤ u^(400*a)*u^5 := by
    rw [←pow_mul,←pow_add]
    apply (Nat.mul_le_mul_right _ (show 10 ≤ u by omega)).trans
    rw [←pow_succ']
    exact Nat.pow_le_pow_right hu1 (by omega)
  have hl := count_window hu0 hb hk ht hp hm0 hm' hL (E := E \ s)
    (fun n hn => he n (mem_sdiff.mp hn).1)
    (fun n hn => hf n (mem_sdiff.mp hn).1)
    (fun n hn => hss n (he n (mem_sdiff.mp hn).1).2 (mem_sdiff.mp hn).2)
  have hi := card_le_card (inter_subset_right (s₁ := E) (s₂ := s))
  have hd := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := E) (s₂ := s))
  rw [show E \ (E ∩ s) = E \ s by ext; simp] at hd
  have h4 := (Nat.mul_le_mul_right (u^(400*a)) hi).trans
    (hsc.trans (Nat.le_mul_of_pos_right _ (pow_pos hu1 5)))
  rw [←hd,add_mul]
  exact (Nat.add_le_add hl h4).trans_eq (by ring)

end
end A270706.Fourier
