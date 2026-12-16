import FinalBig
namespace HeightSwitch.Weyl
open Finset Complex Real
open scoped ComplexConjugate
noncomputable section

def E (u : ℝ) := Complex.exp (↑(2*π*u)*I)
lemma E_norm (u : ℝ) : ‖E u‖ = 1 := norm_exp_ofReal_mul_I _
lemma E_add (u v : ℝ) : E (u+v) = E u * E v := by
  simp only [E,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
lemma E_mul (u : ℝ) (a : ℕ) : E (a*u) = E u ^ a := by
  unfold E
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast; ring
lemma E_zero : E 0 = 1 := by simp [E]
lemma E_int (z : ℤ) : E z = 1 := by
  rw [E,Complex.exp_eq_one_iff]
  exact ⟨z,by push_cast; ring⟩
lemma E_ne {u : ℝ} (hu : ∀ z : ℤ, u ≠ z) : E u ≠ 1 := by
  rw [ne_eq,E,Complex.exp_eq_one_iff]
  rintro ⟨z,hz⟩
  apply hu z
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ (show 2*(π:ℂ)*I ≠ 0 from mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  push_cast at hz ⊢
  linear_combination hz
lemma E_conj (u : ℝ) : conj (E u) = E (-u) := by
  have hn : E u ≠ 0 := norm_ne_zero_iff.mp (by rw [E_norm]; norm_num)
  apply mul_left_cancel₀ hn
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,E_norm,← E_add,add_neg_cancel,E_zero]
  norm_num
lemma E_geom (u : ℝ) (n : ℕ) :
    (∑ j ∈ range n, E (j*u)) * (E u-1) = E (n*u)-1 := by
  simp only [E_mul,geom_sum_mul]

lemma E_sin {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/2) : 4*u ≤ ‖E u-1‖ := by
  have hs := Real.mul_le_sin (x := π*u) (by positivity)
    (by linarith only [mul_le_mul_of_nonneg_left hu' Real.pi_pos.le])
  rw [show 2/π*(π*u) = 2*u by field_simp] at hs
  have hh : (E (u/2)-E (-(u/2))).im = 2*Real.sin (π*u) := by
    rw [← E_conj,Complex.sub_im,Complex.conj_im]
    unfold E
    rw [show 2*π*(u/2) = π*u by ring,Complex.exp_ofReal_mul_I_im]
    ring
  have he : ‖E (u/2)-E (-(u/2))‖ = ‖E u-1‖ := by
    rw [← mul_one ‖_‖,← E_norm (u/2),← norm_mul,sub_mul,← E_add,← E_add,
      neg_add_cancel,E_zero,show u/2+u/2 = u by ring]
  rw [← he]
  exact le_trans (by rw [hh]; linarith) (Complex.im_le_norm _)

lemma E_dist (u : ℝ) : 4*|u-round u| ≤ ‖E u-1‖ := by
  have h := E_sin (abs_nonneg _) (abs_sub_round u)
  have he : E (u-round u) = E u := by
    rw [sub_eq_add_neg,E_add,← Int.cast_neg,E_int,mul_one]
  rcases le_total 0 (u-round u) with hh|hh
  · rwa [abs_of_nonneg hh,he,← abs_of_nonneg hh] at h
  · have hm : ‖E |u-round u|-1‖ = ‖E u-1‖ := by
      rw [abs_of_nonpos hh,← E_conj,he,← map_one (starRingEnd ℂ),← map_sub,Complex.norm_conj,map_one]
    exact h.trans_eq hm

lemma geom_control {u D : ℝ} (hD : 0 < D) (hu : 1/D ≤ |u-round u|) (n : ℕ) :
    ‖∑ j ∈ range n, E (j*u)‖ ≤ D := by
  have h1 : 1 ≤ |u-round u| *D := (div_le_iff₀ hD).mp hu
  have h2 := norm_sub_le (E (n*u)) 1
  rw [← E_geom,E_norm,norm_one,norm_mul] at h2
  by_contra! hh
  have ht := mul_le_mul_of_nonneg_left (E_dist u)
    (norm_nonneg (∑ j ∈ range n, E (j*u)))
  nlinarith only [ht,h2,h1,mul_le_mul_of_nonneg_right hh.le (abs_nonneg (u-round u))]

lemma energy (m T : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ a ∈ range m, ‖∑ i ∈ range T, E (f a i)‖^2 =
      ∑ i ∈ range T, ∑ j ∈ range T, (∑ a ∈ range m, E (f a i-f a j)).re := by
  have he (a : ℕ) : ‖∑ i ∈ range T, E (f a i)‖^2 =
      ∑ i ∈ range T, ∑ j ∈ range T, (E (f a i-f a j)).re := by
    let z := ∑ i ∈ range T, E (f a i)
    have hc : ‖z‖^2 = (z*conj z).re := by rw [Complex.mul_conj,ofReal_re,Complex.sq_norm]
    unfold z at hc
    rw [hc,map_sum,sum_mul]
    simp only [mul_sum,Complex.re_sum,sub_eq_add_neg,E_add,E_conj]
  simp_rw [he,Complex.re_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

lemma period_sum {f : ℕ → ℂ} {m : ℕ} (hp : ∀ a, f (m+a) = f a) (j : ℕ) :
    ∑ a ∈ range m, f (j+a) = ∑ a ∈ range m, f a := by
  have he := sum_range_add f j m
  rw [add_comm j m,sum_range_add] at he
  simp_rw [hp] at he
  exact add_left_cancel (he.symm.trans (add_comm _ _))

def Sep (α : ℝ) (N : ℕ) :=
  ∀ k : ℤ, k ≠ 0 → |k| ≤ N → ∀ z : ℤ, (k:ℝ)*α ≠ z

lemma shift_energy {α : ℝ} {m H : ℕ} {p k : ℤ} (hp : (m:ℝ)*α = p)
    (hk : ∀ i j : ℕ, i < H → j < H → i ≠ j →
      ∀ z : ℤ, (2*(k:ℝ)*(i-j:ℝ))*α ≠ z) :
    ∑ a ∈ range m, ‖∑ i ∈ range H, E ((k:ℝ)*α*((i:ℝ)+a)^2)‖^2 =
      (H:ℝ)*m := by
  rw [energy m H (fun a i => (k:ℝ)*α*((i:ℝ)+a)^2)]
  have h (i j : ℕ) (hi : i ∈ range H) (hj : j ∈ range H) :
      (∑ a ∈ range m, E ((k:ℝ)*α*((i:ℝ)+a)^2 - k*α*((j:ℝ)+a)^2)).re =
        if j = i then (m:ℝ) else 0 := by
    by_cases hji : j = i
    · subst j; simp [E_zero]
    let u := 2*(k:ℝ)*((i:ℝ)-j)*α
    have he : E u ≠ 1 := E_ne (hk i j (mem_range.mp hi) (mem_range.mp hj) (Ne.symm hji))
    have heq : (m:ℝ)*u = ((2*k*((i:ℤ)-j)*p:ℤ):ℝ) := by
      unfold u
      push_cast
      linear_combination 2*(k:ℝ)*(i-j:ℝ)*hp
    have hg := E_geom u m
    rw [heq,E_int,sub_self] at hg
    have hv := (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr he)
    have hf (a : ℕ) :
        E ((k:ℝ)*α*((i:ℝ)+a)^2 - k*α*((j:ℝ)+a)^2) =
        E ((k:ℝ)*α*((i:ℝ)^2-(j:ℝ)^2))*E (a*u) := by
      rw [← E_add]
      congr 1
      unfold u
      ring
    simp_rw [hf]
    rw [← mul_sum,hv,mul_zero,Complex.zero_re,if_neg hji]
  calc
    _ = ∑ i ∈ range H, ∑ j ∈ range H, if j = i then (m:ℝ) else 0 :=
      sum_congr rfl fun i hi => sum_congr rfl fun j hj => h i j hi hj
    _ = ∑ _i ∈ range H, (m:ℝ) := sum_congr rfl fun i hi => by simp [hi]
    _ = _ := by simp

lemma shift_reindex {α : ℝ} {m : ℕ} {p : ℤ} (hp : (m:ℝ)*α = p) (k : ℤ) (i : ℕ) :
    ∑ a ∈ range m, E ((k:ℝ)*α*((i:ℝ)+a)^2) =
      ∑ a ∈ range m, E ((k:ℝ)*α*(a:ℝ)^2) := by
  have hf (a : ℕ) : E ((k:ℝ)*α*((m+a:ℕ):ℝ)^2) = E ((k:ℝ)*α*(a:ℝ)^2) := by
    have he : (k:ℝ)*α*((m+a:ℕ):ℝ)^2 = (k:ℝ)*α*(a:ℝ)^2 +
        ((k*p*((m:ℤ)+2*a):ℤ):ℝ) := by
      push_cast
      linear_combination (k:ℝ)*(m+2*a:ℝ)*hp
    rw [he,E_add,E_int,mul_one]
  simpa only [Nat.cast_add] using
    period_sum (f := fun a => E ((k:ℝ)*α*(a:ℝ)^2)) hf i

lemma gauss_bound {α : ℝ} {m T H : ℕ} {p k : ℤ} (hp : (m:ℝ)*α = p)
    (hs : Sep α (2*T*H)) (ht : 0 < T) (hh : H = (2*T)^2)
    (hk : k ≠ 0) (hk' : |k| ≤ (T:ℤ)) :
    ‖∑ a ∈ range m, E ((k:ℝ)*α*(a:ℝ)^2)‖ ≤ (m:ℝ)/(2*T) := by
  have hx (i j : ℕ) (hi : i < H) (hj : j < H) (hn : i ≠ j) (z : ℤ) :
      (2*(k:ℝ)*(i-j:ℝ))*α ≠ z := by
    have he : 2*k*((i:ℤ)-j) ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) hk) (by omega)
    have hbe : |2*k*((i:ℤ)-j)| ≤ (↑(2*T*H:ℕ):ℤ) := by
      rw [abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ) < 2)]
      push_cast
      have hb : |(i:ℤ)-j| ≤ (H:ℤ) := by rw [abs_le]; omega
      gcongr
    have he' := hs _ he hbe z
    push_cast at he'
    exact he'
  let f (a i : ℕ) := E ((k:ℝ)*α*((i:ℝ)+a)^2)
  let S := ∑ a ∈ range m, E ((k:ℝ)*α*(a:ℝ)^2)
  have hcs := sum_mul_sq_le_sq_mul_sq (range m) (fun _ => (1:ℝ))
    (fun a => ‖∑ i ∈ range H, f a i‖)
  have heq : ∑ a ∈ range m, ‖∑ i ∈ range H, f a i‖^2 = (H:ℝ)*m :=
    shift_energy hp hx
  simp only [one_mul,one_pow,heq,sum_const,card_range,nsmul_eq_mul,mul_one] at hcs
  have hb : ‖∑ a ∈ range m, ∑ i ∈ range H, f a i‖^2 ≤ (m:ℝ)*(H*m:ℝ) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans hcs
  have hg (i : ℕ) : ∑ a ∈ range m, f a i = S := shift_reindex hp k i
  rw [sum_comm] at hb
  simp only [hg,sum_const,card_range,nsmul_eq_mul,norm_mul,Complex.norm_natCast] at hb
  rw [hh] at hb
  push_cast at hb
  rw [le_div_iff₀ (by positivity)]
  change ‖S‖*(2*T:ℝ) ≤ m
  have hsq : (‖S‖*(2*T:ℝ))^2 ≤ (m:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < (2*T:ℝ)^2 by positivity)
    linarith only [hb]
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

lemma fejer_bound {α : ℝ} {m T H : ℕ} {p : ℤ} (hp : (m:ℝ)*α = p)
    (hs : Sep α (2*T*H)) (ht : 0 < T) (hh : H = (2*T)^2) (c : ℝ) :
    (m:ℝ)*T/2 ≤ ∑ a ∈ range m,
      ‖∑ i ∈ range T, E (i*((a:ℝ)^2*α+c))‖^2 := by
  let f (a i : ℕ) := i*((a:ℝ)^2*α+c)
  let F (i j : ℕ) := (∑ a ∈ range m, E (f a i - f a j)).re
  have hb (i j : ℕ) (hi : i ∈ range T) (hj : j ∈ range T) :
      (if j = i then (m:ℝ) else 0) - (m:ℝ)/(2*T) ≤ F i j := by
    by_cases he : j = i
    · subst j
      have hF : F i i = m := by simp [F,E_zero]
      rw [if_pos rfl,hF]
      exact sub_le_self _ (by positivity)
    rw [if_neg he,zero_sub]
    have hk : |(i:ℤ)-j| ≤ (T:ℤ) := by
      rw [abs_le]
      have := mem_range.mp hi
      have := mem_range.mp hj
      omega
    have hg := gauss_bound hp hs ht hh (by omega) hk
    have heq (a : ℕ) : E (f a i - f a j) =
        E (((i:ℝ)-j)*c)*E ((((i:ℤ)-j:ℤ):ℝ)*α*(a:ℝ)^2) := by
      rw [← E_add]
      unfold f
      congr 1
      push_cast
      ring
    have hu : ‖∑ a ∈ range m, E (f a i - f a j)‖ ≤ (m:ℝ)/(2*T) := by
      simp_rw [heq,← mul_sum,norm_mul,E_norm,one_mul]
      exact hg
    exact (abs_le.mp ((Complex.abs_re_le_norm _).trans hu)).1
  rw [energy m T f]
  refine le_trans ?_ (sum_le_sum (fun i hi => sum_le_sum (fun j hj => hb i j hi hj)))
  have heq (i : ℕ) (hi : i ∈ range T) :
      (∑ j ∈ range T, ((if j = i then (m:ℝ) else 0)-(m:ℝ)/(2*T))) = (m:ℝ)/2 := by
    rw [sum_sub_distrib]
    simp only [sum_ite_eq', hi, if_true, sum_const,card_range,nsmul_eq_mul]
    field_simp
    ring
  rw [sum_congr rfl heq,sum_const,card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem square_target {α : ℝ} {m T H : ℕ} {p : ℤ} (hp : (m:ℝ)*α = p) (hm : 0 < m)
    (hs : Sep α (2*T*H)) (ht : 0 < T) (hh : H = (2*T)^2)
    {D : ℝ} (hd : 0 < D) (hl : 2*D^2 < T) :
    ∃ q : ℕ, ∃ z : ℤ, -3/D < (q:ℝ)^2*α-z ∧ (q:ℝ)^2*α-z < -1/D := by
  have hb := fejer_bound hp hs ht hh (2/D)
  suffices ∃ q : ℕ, |((q:ℝ)^2*α+2/D)-round ((q:ℝ)^2*α+2/D)| < 1/D by
    obtain ⟨q,hq⟩ := this
    refine ⟨q,round ((q:ℝ)^2*α+2/D),?_⟩
    rw [abs_lt] at hq
    simp only [div_eq_mul_inv] at hq ⊢
    constructor <;> linarith only [hq.1,hq.2]
  by_contra! hf
  have he := hb.trans (sum_le_sum (fun q _ =>
    pow_le_pow_left₀ (norm_nonneg _) (geom_control hd (hf q) T) 2))
  rw [sum_const,card_range,nsmul_eq_mul] at he
  linarith only [he,mul_lt_mul_of_pos_left hl (show (0:ℝ) < m by positivity)]

end
end HeightSwitch.Weyl
