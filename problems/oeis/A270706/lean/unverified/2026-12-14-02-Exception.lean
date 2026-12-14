import Weight
namespace A270706
open Finset Real
noncomputable section

def block (P D X A Y : ℕ) (E : Finset ℕ) : ℂ :=
  ∑ j ∈ E, ∑ x ∈ range X, (divisorWave P D (term P A Y j x) : ℂ)

lemma block_split {P D K : ℕ} (hk : K ≤ D) (X A Y : ℕ) (E : Finset ℕ) :
    block P D X A Y E = E.card*(X:ℂ)*mainWeight P D +
      oscillation P D X A Y (freqs P K) E + oscillation P D X A Y (band P K D) E := by
  have hs : freqs P K ⊆ freqs P D := by
    intro w hw
    obtain ⟨⟨⟨hq,hkq⟩,hc⟩,ha⟩ := freq_mem hw
    exact mem_sigma.mpr ⟨mem_den.mpr ⟨⟨hq,hkq.trans hk⟩,hc⟩,mem_num.mpr ha⟩
  have he : freqs P D \ freqs P K = band P K D := by
    ext w
    rw [mem_sdiff,mem_band]
    simp only [freqs,mem_sigma,mem_den]
    exact and_congr_right fun ⟨⟨⟨hp,_⟩,hc⟩,ha⟩ => by simp [hp,hc,ha]
  unfold block oscillation
  simp_rw [block_transform]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_assoc,sum_comm,add_assoc]
  congr 1
  simp_rw [←mul_sum]
  rw [←he,add_comm,sum_sdiff hs]

lemma lower_osc {a b c d : ℂ} {w : ℝ} (he : a = b+c+d)
    (hb : w ≤ ‖b‖) (ha : ‖a‖ ≤ w/2) : w^2 ≤ 8*(‖c‖^2+‖d‖^2) := by
  have ht : w ≤ ‖a‖ + (‖c‖+‖d‖) := by
    apply hb.trans
    rw [show b = a-(c+d) by rw [he]; ring]
    exact (norm_sub_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
  have h1 : w ≤ 2*(‖c‖+‖d‖) := by linarith
  have h2 : 0 ≤ w := by linarith [norm_nonneg a]
  nlinarith [pow_le_pow_left₀ h2 h1 2,sq_nonneg (‖c‖-‖d‖)]


theorem block_bound {P D X A Y B K N R : ℕ} {E : Finset ℕ} {w C ε η : ℝ}
    (hN : 0 < N) (hx : 0 < X) (hk : K ≤ D) (hK : K^2 ≤ N) (hD : D^2 ≤ R*N)
    (hr : 0 < R) (hE : E ⊆ Icc 1 N) (he : 0 < E.card)
    (hp : 4 ∣ P) (hp' : ∀ q, 1 ≤ q → q ≤ B → q ∣ P)
    (ht : TailSmall B ε) (ht' : TailSmall K η)
    (hw : w ≤ mainWeight P D)
    (hl : ∀ q ∈ denoms P K, B < q → |mainWeight P (D/q)| ≤ 4*w)
    (hc : ∀ d, |mainWeight P d| ≤ C)
    (hs : ‖block P D X A Y E‖ ≤ E.card*(X:ℝ)*w/2) :
    w^2*X*E.card ≤ 256*N*(16*w^2*(1+log K+2*X*ε) +
                            R*C^2*(1+log D+2*X*η)) := by
  have hb : E.card*(X:ℝ)*w ≤ ‖(E.card:ℂ)*X*mainWeight P D‖ := by
    simp only [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hw.trans (le_abs_self _)) (by positivity)
  have hi := lower_osc (block_split hk X A Y E (P := P)) hb hs
  have hlo := osc_energy (Y := Y) (X := X) (A := A) hN hK hE
    (freq_band (D := K) hp').subset hp ht hl
  have hs' : E ⊆ Icc 1 (R*N) := hE.trans (Icc_subset_Icc le_rfl (Nat.le_mul_of_pos_left _ hr))
  have hhi := osc_energy (Y := Y) (X := X) (A := A) (D := D)
    (Nat.mul_pos hr hN) hD hs' (Subset.refl (band P K D)) hp ht' (fun q _ _ => hc _)
  have h := hi.trans (mul_le_mul_of_nonneg_left (add_le_add hlo hhi) (by norm_num))
  push_cast at h
  apply le_of_mul_le_mul_right _ (show 0 < (X:ℝ)*E.card by positivity)
  linear_combination h


lemma budget {D K R X N : ℕ} {w C δ : ℝ}
    (hw : 0 < w) (hc : 0 < C) (hd : 0 < δ) (hr : 0 < R)
    (hk : 0 < K) (hkd : K ≤ D)
    (hX : 1024*(16*w^2+R*C^2)*(1+log D) ≤ w^2*δ*X) :
    256*N*(16*w^2*(1+log K+2*X*(δ/32768)) +
      R*C^2*(1+log D+2*X*(w^2*δ/(32768*R*C^2)))) ≤
      w^2*X*(δ*N) := by
  have hk' : log K ≤ log D := log_le_log (by positivity) (by exact_mod_cast hkd)
  have hr' : (0:ℝ)<R := by positivity
  have he : (R:ℝ)*C^2*(2*X*(w^2*δ/(32768*R*C^2))) = 2*X*(w^2*δ/32768) := by
    field_simp
  rw [show (R:ℝ)*C^2*(1+log D+2*X*(w^2*δ/(32768*R*C^2))) =
      R*C^2*(1+log D)+2*X*(w^2*δ/32768) by rw [mul_add,he]]
  have h : 0 ≤ (N:ℝ)*X*δ*w^2 := by positivity
  linear_combination (N:ℝ)/4 * hX + 4096*N*w^2 * hk' + 31/64 * h


def Rare (P R : ℕ) (w δ : ℝ) : Prop :=
  ∃ (T : ℕ) (U : ℝ), 0 < U ∧ ∀ {D X A Y N : ℕ} {E : Finset ℕ},
    T ≤ D → T ≤ N → 0 < N → 0 < X → D^2 ≤ R*N →
    U*(1+log D) ≤ X → E ⊆ Icc 1 N →
    ‖block P D X A Y E‖ ≤ E.card*(X:ℝ)*w/2 → (E.card:ℝ) ≤ δ*N

theorem rare_modulus {δ : ℝ} (hd : 0 < δ) :
    ∃ B : ℕ, ∀ P : ℕ, 0 < P → 4 ∣ P → (∀ q, 1 ≤ q → q ≤ B → q ∣ P) →
    ∃ w : ℝ, 0 < w ∧ ∀ R : ℕ, 0 < R → Rare P R w δ := by
  obtain ⟨B,hB⟩ := small_tail (show 0 < δ/32768 by positivity)
  refine ⟨B,fun P hp hp4 hp' => ?_⟩
  obtain ⟨w,C,T,hw,hc,hC,hT⟩ := harmonic_weight_bounds hp
  refine ⟨w,hw,fun R hr => ?_⟩
  let η := w^2*δ/(32768*(R:ℝ)*C^2)
  have he : 0 < η := by unfold η; positivity
  obtain ⟨L,hL⟩ := small_tail he
  let K := L+1
  have hk : 0 < K := Nat.succ_pos _
  have hK : TailSmall K η := fun s hs => hL s (fun q hq => Nat.lt_of_succ_lt (hs q hq))
  refine ⟨T*K+K^2+K,1024*(16*w^2+R*C^2)/(w^2*δ),by positivity,?_⟩
  intro D X A Y N E hD hN hn hx hdN hu hE hs
  by_cases h0 : E.card = 0
  · rw [h0,Nat.cast_zero]; positivity
  have htd : T ≤ D := le_trans (Nat.le_mul_of_pos_right T hk) (by omega)
  have hl (q) (hq : q ∈ denoms P K) (_ : B < q) : |mainWeight P (D/q)| ≤ 4*w := by
    obtain ⟨⟨hq0,hqk⟩,_⟩ := mem_den.mp hq
    have htq := (Nat.mul_le_mul_left T hqk).trans (show T*K ≤ D by omega)
    exact (hT _ ((Nat.le_div_iff_mul_le hq0).mpr htq)).2
  have hX : 1024*(16*w^2+R*C^2)*(1+log D) ≤ w^2*δ*X := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hu
    rwa [mul_comm (w^2*δ)]
  have hkd : K ≤ D := by omega
  have h := block_bound hn hx hkd (by omega) hdN hr hE (Nat.pos_of_ne_zero h0)
    hp4 hp' hB hK (hT _ htd).1 hl hC hs
  exact le_of_mul_le_mul_left (h.trans (budget hw hc hd hr hk hkd hX)) (by positivity)

end
end A270706
