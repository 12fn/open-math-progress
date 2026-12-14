import R2m
open OMA.S_oeis_a262954
namespace A262954

namespace Mesh
open Finset Wave Local Smooth
open scoped ComplexConjugate
noncomputable section

variable {α : Type*}

def tone (q t u : ℕ) : ℂ := e (-((t:ℝ)*u/q))

theorem tone_pair {q : ℕ} (hq : 0 < q) (u v : ℕ) :
    ∑ t ∈ range q, tone q t u * conj (tone q t v) =
      if u ≡ v [MOD q] then (q:ℂ) else 0 := by
  simp only [show (u ≡ v [MOD q]) = (v ≡ u [MOD q]) by exact propext ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩]
  rw [← ortho hq v u]
  refine sum_congr rfl fun t _ => ?_
  rw [tone,tone,← e_sub]
  congr 1
  ring

theorem gram {q : ℕ} (hq : 0 < q) (S : Finset α) (r : α → ℕ) (z : α → ℂ) :
    (∑ t ∈ range q, ((‖∑ x ∈ S, z x * tone q t (r x)‖^2:ℝ):ℂ)) =
    ∑ x ∈ S, ∑ y ∈ S, z x * conj (z y) *
      (if r x ≡ r y [MOD q] then (q:ℂ) else 0) := by
  simp_rw [Complex.sq_norm,← Complex.mul_conj,map_sum,sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← tone_pair hq,mul_sum]
  apply sum_congr rfl
  intro t _
  rw [map_mul]
  ring

theorem gram_inj {q : ℕ} (hq : 0 < q) {S : Finset α} {r : α → ℕ}
    (hr : ∀ x ∈ S, r x < q) (hi : Set.InjOn r ↑S) (z : α → ℂ) :
    ∑ t ∈ range q, ‖∑ x ∈ S, z x * tone q t (r x)‖^2 =
      (q:ℝ) * ∑ x ∈ S, ‖z x‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,gram hq,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_sum,mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [sum_eq_single_of_mem x hx]
  · rw [if_pos (Nat.ModEq.refl _),Complex.sq_norm,← Complex.mul_conj,mul_comm]
  · intro y hy hne
    rw [if_neg (fun h => hne (hi hy hx (h.symm.eq_of_lt_of_lt (hr y hy) (hr x hx)))),mul_zero]


def thick (M : ℕ) (w : Node × ℕ) := w.1.2*(M/w.1.1)+w.2

theorem thick_repr {T : Finset ℕ} {M D L : ℕ} (ht : T ⊆ Icc 1 D)
    (hd : D.factorial ∣ M) (hv : D^2*L ≤ M) {v : Node × ℕ}
    (h : v ∈ nodes T ×ˢ range L) :
    thick M v*v.1.1 = v.1.2*M+v.2*v.1.1 ∧ thick M v < M := by
  obtain ⟨hn,hj⟩ := mem_product.mp h
  obtain ⟨hd',ha,_⟩ := mem_nodes.mp hn
  obtain ⟨hq,hq'⟩ := mem_Icc.mp (ht hd')
  have hj := mem_range.mp hj
  have he : v.1.1 ∣ M := (Nat.dvd_factorial hq hq').trans hd
  have hr : thick M v*v.1.1 = v.1.2*M+v.2*v.1.1 := by
    rw [thick,add_mul,mul_assoc,Nat.div_mul_cancel he]
  refine ⟨hr, Nat.lt_of_mul_lt_mul_right (a:=v.1.1) ?_⟩
  have h₁ : v.2*v.1.1 < M := by
    apply lt_of_lt_of_le _ hv
    rw [mul_comm v.2]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hj hq)
      (Nat.mul_le_mul_right _ (hq'.trans (Nat.le_self_pow (by decide) _)))
  have h₂ := Nat.mul_le_mul_right M ha
  rw [Nat.succ_mul] at h₂
  rw [hr,mul_comm M]
  omega

theorem thick_inj {T : Finset ℕ} {M D L : ℕ} (ht : T ⊆ Icc 1 D)
    (hd : D.factorial ∣ M) (hv : D^2*L ≤ M) :
    Set.InjOn (thick M) ↑(nodes T ×ˢ range L) := by
  have aux {v w : Node × ℕ} (h : v ∈ nodes T ×ˢ range L) (g : w ∈ nodes T ×ˢ range L)
      (he : thick M v = thick M w) : w.1.2*v.1.1 ≤ v.1.2*w.1.1 := by
    have hh := (thick_repr ht hd hv h).1
    have gg := (thick_repr ht hd hv g).1
    rw [he] at hh
    have h₁ := mem_Icc.mp (ht (mem_nodes.mp (mem_product.mp h).1).1)
    have h₂ := mem_Icc.mp (ht (mem_nodes.mp (mem_product.mp g).1).1)
    have h₃ := mem_range.mp (mem_product.mp h).2
    have hl : v.1.1*w.1.1*v.2 < M :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h₃ (Nat.mul_pos h₁.1 h₂.1))
        ((Nat.mul_le_mul_right _ (by rw [sq]; exact Nat.mul_le_mul h₁.2 h₂.2 :
          v.1.1*w.1.1 ≤ D^2)).trans hv)
    by_contra! hh'
    have hh'' := Nat.mul_le_mul_right M hh'
    rw [Nat.succ_mul] at hh''
    nlinarith only [hl,hh'',congrArg (· * w.1.1) hh,congrArg (· * v.1.1) gg,
      Nat.zero_le (v.1.1*w.1.1*w.2)]
  rintro ⟨⟨r,a⟩,j⟩ h ⟨⟨s,b⟩,k⟩ g he
  have eq : a*s=b*r := le_antisymm (aux g h he.symm) (aux h g he)
  obtain ⟨hr,_,hra⟩ := mem_nodes.mp (mem_product.mp h).1
  obtain ⟨_,_,hsb⟩ := mem_nodes.mp (mem_product.mp g).1
  have h₁ : r ∣ s := hra.dvd_of_dvd_mul_left (by rw [eq]; exact dvd_mul_left ..)
  have h₂ : s ∣ r := hsb.dvd_of_dvd_mul_left (by rw [← eq]; exact dvd_mul_left ..)
  have h₃ := Nat.dvd_antisymm h₁ h₂
  subst s
  have h₄ : a=b := Nat.eq_of_mul_eq_mul_right (mem_Icc.mp (ht hr)).1 eq
  subst b
  simpa [thick] using he


def packet (T : Finset ℕ) (z : Node → ℂ) (t : ℕ) :=
  ∑ v ∈ nodes T, z v * tone v.1 t v.2

def thickSum (M L : ℕ) (T : Finset ℕ) (z : Node → ℂ) (t : ℕ) :=
  ∑ w ∈ nodes T ×ˢ range L, z w.1 * tone M t (thick M w)

theorem thick_eq {T : Finset ℕ} {D M L : ℕ} (ht : T ⊆ Icc 1 D)
    (hd : D.factorial ∣ M) (hv : D^2*L ≤ M) (hm : 0 < M) (z : Node → ℂ) (t : ℕ) :
    thickSum M L T z t = packet T z t * ∑ j ∈ range L, tone M t j := by
  rw [thickSum,packet,sum_mul_sum,Finset.sum_product]
  apply sum_congr rfl
  intro v h
  apply sum_congr rfl
  intro j hj
  have hh := (thick_repr (v:=(v,j)) ht hd hv (mem_product.mpr ⟨h,hj⟩)).1
  have hh' : (thick M (v,j):ℝ)*v.1 = v.2*(M:ℝ)+j*(v.1:ℝ) := by exact_mod_cast hh
  have hp : 0 < v.1 := (mem_Icc.mp (ht (mem_nodes.mp h).1)).1
  rw [mul_assoc]
  simp only [tone,← e_add]
  congr 2
  field_simp
  nlinarith only [congrArg (· * (t:ℝ)) hh']

theorem booster {U L M t : ℕ} (hm : M=16*U*L) (hu : 0 < U) (hl : 0 < L) (ht : t < U) :
    (L:ℝ) ≤ 2 * ‖∑ j ∈ range L, tone M t j‖ := by
  have hp : 0 < M := by rw [hm]; positivity
  have h (j : ℕ) (hj : j ∈ range L) : ‖tone M t j - 1‖ ≤ 1/2 := by
    have hh := e_lip (-((t:ℝ)*j/M)) 0
    rw [e_zero,sub_zero,abs_neg,abs_of_nonneg (by positivity)] at hh
    apply hh.trans
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    exact_mod_cast (show 8*(t*j)*2 ≤ M from by
      rw [hm,show 8*(t*j)*2=16*t*j by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ht.le) (mem_range.mp hj).le)
  have hh := (norm_sum_le ..).trans (sum_le_sum h)
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sum_const,card_range,nsmul_eq_mul,mul_one] at hh
  have h₁ := norm_sub_norm_le (L:ℂ) (∑ j ∈ range L, tone M t j)
  rw [norm_sub_rev,Complex.norm_natCast] at h₁
  linarith


theorem mesh_bound {T : Finset ℕ} {D U : ℕ} (ht : T ⊆ Icc 1 D) (hu : 0 < U)
    (hD : D^2 ≤ U) (z : Node → ℂ) :
    ∑ t ∈ range U, ‖packet T z t‖^2 ≤ 64*(U:ℝ)*∑ v ∈ nodes T, ‖z v‖^2 := by
  let L := D.factorial
  let M := 16*U*L
  have hl : 0 < L := Nat.factorial_pos D
  have hm : 0 < M := by unfold M; positivity
  have hd : D.factorial ∣ M := dvd_mul_left ..
  have hv : D^2*L ≤ M := Nat.mul_le_mul_right _ (by omega)
  have hu' : U ≤ M := le_trans (show U ≤ 16*U by omega) (Nat.le_mul_of_pos_right _ hl)
  have he : ∑ t ∈ range M, ‖thickSum M L T z t‖^2 =
      (M:ℝ) * (L * ∑ v ∈ nodes T, ‖z v‖^2) := by
    have hh := gram_inj hm (fun w h => (thick_repr ht hd hv h).2) (thick_inj ht hd hv)
      (fun w => z w.1)
    conv_rhs at hh => rw [sum_product]; simp only [sum_const,card_range,nsmul_eq_mul,← mul_sum]
    exact hh
  have hb (t) (h : t ∈ range U) :
      (L:ℝ)^2*‖packet T z t‖^2 ≤ 4*‖thickSum M L T z t‖^2 := by
    rw [thick_eq ht hd hv hm,_root_.norm_mul,← mul_pow]
    have hh := mul_le_mul_of_nonneg_right (booster (M:=M) rfl hu hl (mem_range.mp h))
      (norm_nonneg (packet T z t))
    have h₁ := pow_le_pow_left₀ (by positivity) hh 2
    nlinarith only [h₁]
  have h₁ := sum_le_sum hb
  rw [← mul_sum,← mul_sum] at h₁
  have h₂ := sum_le_sum_of_subset_of_nonneg (range_mono hu')
    (fun t _ _ => sq_nonneg ‖thickSum M L T z t‖)
  rw [he] at h₂
  have h₃ : (M:ℝ)=16*U*(L:ℝ) := by unfold M; push_cast; rfl
  rw [h₃] at h₂
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (L:ℝ)^2)
  linarith

end
end Mesh
end A262954
