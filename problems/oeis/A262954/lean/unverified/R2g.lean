import R2f
open OMA.S_oeis_a262954
namespace A262954

namespace Smooth
open Wave Local Finset
open scoped ComplexConjugate
noncomputable section

abbrev Node := ℕ × ℕ
def nodes (T : Finset ℕ) := T.biUnion fun d => {d} ×ˢ red d
def freq (v : Node) : ℝ := (v.2:ℝ)/v.1

theorem mem_nodes {T : Finset ℕ} {v : Node} :
    v ∈ nodes T ↔ v.1 ∈ T ∧ v.2 < v.1 ∧ v.1.Coprime v.2 := by
  cases v
  simp [nodes,mem_red]

theorem node_bound {T : Finset ℕ} {Y : ℕ} (ht : T ⊆ Icc 1 Y) :
    (nodes T).card ≤ Y^2 := by
  have hs : nodes T ⊆ T ×ˢ range Y := by
    intro v hv
    obtain ⟨hd,ha,_⟩ := mem_nodes.mp hv
    exact mem_product.mpr ⟨hd,mem_range.mpr (ha.trans_le (mem_Icc.mp (ht hd)).2)⟩
  have hc : T.card ≤ Y := by simpa using card_le_card ht
  exact (card_le_card hs).trans (by rw [card_product,card_range,sq]; gcongr)

theorem sum_nodes (T : Finset ℕ) (f : Node → ℂ) :
    ∑ v ∈ nodes T, f v = ∑ d ∈ T, ∑ a ∈ red d, f (d,a) := by
  unfold nodes
  rw [sum_biUnion (by
    intro i _ j _ hij
    rw [Function.onFun,disjoint_left]
    intro v hv hw
    apply hij
    exact (mem_singleton.mp (mem_product.mp hv).1).symm.trans
      (mem_singleton.mp (mem_product.mp hw).1))]
  exact sum_congr rfl (fun d _ => by rw [sum_product,sum_singleton])

theorem kernel_sum (T : Finset ℕ) (t : ℕ) :
    (kernel T t:ℂ) = ∑ v ∈ nodes T, e (t*freq v) := by
  rw [kernel,Complex.ofReal_sum,sum_nodes]
  refine sum_congr rfl fun d hd => ?_
  have he : ((ram d t 0).re:ℂ) = ram d t 0 := by
    by_cases h : d = 0
    · simp [h,ram,red]
    rw [ram_formula (Nat.pos_of_ne_zero h)]
    simp only [Complex.re_sum,Complex.ofReal_sum]
    apply sum_congr rfl
    intro x _
    split <;> simp
  rw [he,ram]
  refine sum_congr rfl fun a _ => ?_
  simp [chord,psi,freq]
  ring_nf


theorem norm_chord (x y : ℝ) : ‖e x-e y‖ = ‖e (x-y)-1‖ := by
  rw [show e x-e y = (e (x-y)-1)*e y by rw [sub_mul,one_mul,← e_add,sub_add_cancel],
    _root_.norm_mul,e_norm,mul_one]

theorem centered {m : ℕ} (hm : 0 < m) (z : ℤ) (hz : |z| < (m:ℤ)) (hn : z ≠ 0) :
    4 ≤ (m:ℝ)*‖e ((z:ℝ)/m)-1‖ := by
  have he : (z.bmod m:ℝ) + m*(z.bdiv m:ℝ) = z := by exact_mod_cast Int.bmod_add_bdiv z m
  have h₁ : (z:ℝ)/m = (z.bmod m:ℝ)/m+z.bdiv m := by field_simp; linarith
  have h₂ : 2*|(z.bmod m:ℤ)| ≤ m := by
    have := Int.le_bmod (x := z) hm
    have := Int.bmod_le (x := z) hm
    rw [abs_eq_max_neg]
    omega
  have h₃ : 1 ≤ |(z.bmod m:ℤ)| := by
    by_contra! h
    have h₀ : z.bmod m = 0 := by have := abs_lt.mp h; omega
    have h' := Int.bmod_add_bdiv z m
    rw [h₀,zero_add] at h'
    have hg : (m:ℤ) ∣ z := ⟨_,h'.symm⟩
    exact hz.not_ge (by simpa using Int.le_of_dvd (abs_pos.mpr hn) (by simpa using ((abs_dvd_abs _ _).mpr hg) : (m:ℤ) ∣ |z|))
  have h₄ : 2*|(z.bmod m:ℝ)/m| ≤ 1 := by
    rw [abs_div,Nat.abs_cast]
    field_simp
    exact_mod_cast h₂
  rw [h₁,e_add,e_int,mul_one]
  apply le_trans _ (mul_le_mul_of_nonneg_left (e_lower h₄) (Nat.cast_nonneg _))
  rw [abs_div,Nat.abs_cast]
  field_simp
  linarith [show (1:ℝ) ≤ |(z.bmod m:ℝ)| by exact_mod_cast h₃]

theorem spaced {T : Finset ℕ} {Y : ℕ} (ht : T ⊆ Icc 1 Y) {v w : Node}
    (hv : v ∈ nodes T) (hw : w ∈ nodes T) (he : v ≠ w) :
    4 ≤ (Y:ℝ)^2 * ‖e (freq v) - e (freq w)‖ := by
  rcases v with ⟨r,a⟩
  rcases w with ⟨s,b⟩
  simp only [mem_nodes] at hv hw
  obtain ⟨hr,ha,hra⟩ := hv
  obtain ⟨hs,hb,hsb⟩ := hw
  obtain ⟨hr,hr'⟩ := mem_Icc.mp (ht hr)
  obtain ⟨hs,hs'⟩ := mem_Icc.mp (ht hs)
  have h : a*s ≠ b*r := by
    intro eq
    have h₁ : r ∣ s := hra.dvd_of_dvd_mul_left (by rw [eq]; exact dvd_mul_left ..)
    have h₂ : s ∣ r := hsb.dvd_of_dvd_mul_left (by rw [← eq]; exact dvd_mul_left ..)
    have ht := Nat.dvd_antisymm h₁ h₂
    subst s
    exact he (Prod.ext rfl (Nat.eq_of_mul_eq_mul_right hr eq))
  let z : ℤ := (a:ℤ)*s-b*r
  have hz : |z| < (↑(r*s):ℤ) := by
    unfold z
    rw [abs_lt]
    have h₁ := Nat.mul_lt_mul_of_pos_right ha hs
    have h₂ := Nat.mul_lt_mul_of_pos_right hb hr
    rw [mul_comm s r] at h₂
    omega
  have hn : z ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  rw [norm_chord,show freq (r,a)-freq (s,b) = (z:ℝ)/(↑(r*s):ℝ) by
    simp only [freq,z]; push_cast; field_simp]
  apply (centered (by positivity) z hz hn).trans
  gcongr
  exact_mod_cast (show r*s ≤ Y^2 by rw [sq]; gcongr)


def lump (U : ℕ) (θ : ℝ) (v : Node) := Wave.G U (freq v-θ)
def mult (T : Finset ℕ) (U : ℕ) (θ : ℝ) :=
  (∑ v ∈ nodes T, lump U θ v) - U

theorem lump_norm (U : ℕ) (θ : ℝ) (v : Node) : ‖lump U θ v‖ ≤ U := by
  unfold lump Wave.G
  exact le_trans (norm_sum_le ..) (by simp)

theorem lump_far {Y : ℕ} {θ : ℝ} {v : Node}
    (hv : 2 ≤ (Y:ℝ)^2*‖e (freq v)-e θ‖) (U : ℕ) :
    ‖lump U θ v‖ ≤ (Y:ℝ)^2 := by
  rw [norm_chord] at hv
  have he : lump U θ v * (e (freq v-θ)-1) = e (U*(freq v-θ))-1 := by
    unfold lump Wave.G
    simp_rw [e_pow]
    exact geom_sum_mul ..
  have ht := norm_sub_le (e (U*(freq v-θ))) 1
  rw [e_norm,norm_one,← he,_root_.norm_mul] at ht
  linarith only [mul_le_mul_of_nonneg_left hv (norm_nonneg (lump U θ v)),
    mul_le_mul_of_nonneg_left ht (sq_nonneg (Y:ℝ))]

theorem far_sum {Y U : ℕ} {T : Finset ℕ} {s : Finset Node} {θ : ℝ}
    (ht : T ⊆ Icc 1 Y) (hs : s ⊆ nodes T)
    (h : ∀ v ∈ s, 2 ≤ (Y:ℝ)^2*‖e (freq v)-e θ‖) :
    ‖∑ v ∈ s, lump U θ v‖ ≤ (Y:ℝ)^4 := by
  apply le_trans (norm_sum_le ..)
  apply le_trans (sum_le_sum (fun v hv => lump_far (h v hv) U))
  rw [sum_const,nsmul_eq_mul,show (Y:ℝ)^4 = (Y:ℝ)^2*Y^2 by ring]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card hs).trans (node_bound ht)) (sq_nonneg _)

theorem except_near {Y U : ℕ} {T : Finset ℕ} {v : Node} {θ : ℝ}
    (ht : T ⊆ Icc 1 Y) (hv : v ∈ nodes T)
    (h : (Y:ℝ)^2*‖e (freq v)-e θ‖ ≤ 2) :
    ‖∑ w ∈ (nodes T).erase v, lump U θ w‖ ≤ (Y:ℝ)^4 := by
  apply far_sum ht (erase_subset ..)
  intro w hw
  obtain ⟨he,hw⟩ := mem_erase.mp hw
  have h₁ := spaced ht hw hv he
  have h₂ := norm_sub_le (e (freq w)-e θ) (e (freq v)-e θ)
  rw [sub_sub_sub_cancel_right] at h₂
  linarith only [h,h₁,mul_le_mul_of_nonneg_left h₂ (sq_nonneg (Y:ℝ))]

theorem mult_norm {Y U : ℕ} {T : Finset ℕ} (ht : T ⊆ Icc 1 Y) (hy : Y^4 ≤ U)
    (θ : ℝ) : ‖mult T U θ‖ ≤ 3*U := by
  have hh : (Y:ℝ)^4 ≤ U := by exact_mod_cast hy
  apply le_trans (norm_sub_le ..)
  rw [Complex.norm_natCast]
  by_cases h : ∃ v ∈ nodes T, (Y:ℝ)^2*‖e (freq v)-e θ‖ ≤ 2
  · obtain ⟨v,hv,h⟩ := h
    rw [← add_sum_erase _ _ hv]
    exact (add_le_add_left ((norm_add_le ..).trans
      (add_le_add (lump_norm ..) (except_near ht hv h))) _).trans (by linarith)
  · push Not at h
    exact (add_le_add_left (far_sum ht Subset.rfl (fun _ h' => (h _ h').le)) _).trans
      (by linarith)


theorem reduced {q : ℕ} (hq : 0 < q) (a : ℕ) :
    ∃ v : Node, 1 ≤ v.1 ∧ v.1 ≤ q ∧ v.2 < v.1 ∧ v.1.Coprime v.2 ∧
      e (freq v) = e ((a:ℝ)/q) := by
  let t := a%q
  let g := q.gcd t
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hq
  have ht : t < q := Nat.mod_lt _ hq
  have h₁ := Nat.gcd_dvd_left q t
  have h₂ := Nat.gcd_dvd_right q t
  refine ⟨(q/g,t/g),Nat.div_pos (Nat.le_of_dvd hq h₁) hg,Nat.div_le_self ..,
    (Nat.div_lt_div_right hg.ne' h₂ h₁).mpr ht,Nat.coprime_div_gcd_div_gcd hg,?_⟩
  change psi (q/g) (t/g) = psi q a
  rw [← psi_cancel hg,Nat.mul_div_cancel' h₁,Nat.mul_div_cancel' h₂]
  exact psi_eq hq (Nat.mod_mod ..)

theorem near_node {N R k : ℕ} {T : Finset ℕ} (hn : 0 < N)
    (ht : Icc 1 R ⊆ T) (hk : k ∈ major N R) :
    ∃ v ∈ nodes T, (N:ℝ)*‖e (freq v)-e ((k:ℝ)/N)‖ ≤ 8*R := by
  classical
  obtain ⟨q,hq,hk⟩ := mem_biUnion.mp hk
  obtain ⟨_,a,_,he⟩ := mem_filter.mp hk
  obtain ⟨hq,hq'⟩ := mem_Icc.mp hq
  obtain ⟨v,h₁,h₂,h₃,h₄,h₅⟩ := reduced hq a
  refine ⟨v,mem_nodes.mpr ⟨ht (mem_Icc.mpr ⟨h₁,h₂.trans hq'⟩),h₃,h₄⟩,?_⟩
  rw [h₅,norm_sub_rev]
  apply le_trans (mul_le_mul_of_nonneg_left (e_lip ..) (Nat.cast_nonneg _))
  have h : |(q:ℝ)*k-N*a| ≤ R := by exact_mod_cast he
  rw [show (k:ℝ)/N-a/q = (q*k-(N:ℝ)*a)/(N*q) by field_simp,
    abs_div,abs_mul,Nat.abs_cast,Nat.abs_cast]
  field_simp
  linarith [le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) R)
    (show (1:ℝ) ≤ q by exact_mod_cast hq)]


theorem lump_near {U N R : ℕ} {v : Node} {θ : ℝ} (hn : 0 < N)
    (hv : (N:ℝ)*‖e (freq v)-e θ‖ ≤ 8*R) (hu : ∀ t < U, t*R^3 ≤ N) :
    (R:ℝ)^2 * ‖lump U θ v-U‖ ≤ 8*U := by
  have h (t : ℕ) (ht : t ∈ range U) :
      (R:ℝ)^2 * ‖e ((t:ℝ)*(freq v-θ))-1‖ ≤ 8 := by
    have he : lump t θ v * (e (freq v-θ)-1) = e (t*(freq v-θ))-1 := by
      unfold lump Wave.G
      simp_rw [e_pow]
      exact geom_sum_mul ..
    rw [← he,_root_.norm_mul,← norm_chord]
    have ht' : (t:ℝ)*R^3 ≤ N := by exact_mod_cast hu _ (mem_range.mp ht)
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (lump_norm ..) (norm_nonneg _)) (sq_nonneg _))
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ))
    linarith only [ht',mul_le_mul_of_nonneg_left hv (by positivity : (0:ℝ) ≤ R^2*t)]
  have he : lump U θ v-U = ∑ t ∈ range U, (e (t*(freq v-θ))-1) := by
    simp [lump,Wave.G,sum_sub_distrib]
  rw [he]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le ..) (sq_nonneg _))
  rw [mul_sum]
  simpa only [sum_const,nsmul_eq_mul,card_range,mul_comm (U:ℝ)] using sum_le_sum h

theorem mult_major {T : Finset ℕ} {U N R Y k : ℕ} (hn : 0 < N)
    (ht : Icc 1 R ⊆ T) (ht' : T ⊆ Icc 1 Y) (hk : k ∈ major N R)
    (hy : Y^4*R^2 ≤ U) (hs : 4*R*Y^2 ≤ N) (hu : ∀ t < U, t*R^3 ≤ N) :
    (R:ℝ)^2 * ‖mult T U ((k:ℝ)/N)‖ ≤ 9*U := by
  obtain ⟨v,hv,he⟩ := near_node hn ht hk
  have h₁ : (Y:ℝ)^2*‖e (freq v)-e ((k:ℝ)/N)‖ ≤ 2 := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < N)
    linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (Y:ℝ)),
      show 4*(R:ℝ)*Y^2 ≤ N by exact_mod_cast hs]
  rw [mult,← add_sum_erase _ _ hv,add_sub_right_comm]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le ..) (sq_nonneg _))
  have h₂ := lump_near hn he hu
  have h₃ := except_near (U := U) ht' hv h₁
  linarith only [h₂,mul_le_mul_of_nonneg_left h₃ (sq_nonneg (R:ℝ)),
    show (Y:ℝ)^4*R^2 ≤ U by exact_mod_cast hy]


theorem mult_eq (T : Finset ℕ) (U : ℕ) (θ : ℝ) :
    mult T U θ = (∑ t ∈ range U, (kernel T t:ℂ)*e (-(θ*t))) - U := by
  unfold mult lump Wave.G
  simp_rw [kernel_sum,sum_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun t _ => sum_congr rfl fun v _ => ?_
  rw [← e_add]
  congr 1
  ring

theorem smooth_transform {N : ℕ} (hn : 0 < N) (T : Finset ℕ) (U H Q n : ℕ) :
    Wave.inv N (fun k => amp H Q ((k:ℝ)/N) * mult T U ((k:ℝ)/N)) n =
      (smoothed H Q N n U T:ℂ)*N := by
  have hh (w : ℕ) : ∑ k ∈ range N, amp H Q ((k:ℝ)/N) * e (-((k:ℝ)/N*w)) =
      (W H Q N w:ℂ)*N := by
    have h := inversion (region H Q) value hn w
    simp_rw [signal_amp] at h
    exact h
  have ht (k : ℕ) :
      amp H Q ((k:ℝ)/N)*mult T U ((k:ℝ)/N)*e (-((k:ℝ)/N*n)) =
      (∑ t ∈ range U, (kernel T t:ℂ)*(amp H Q ((k:ℝ)/N)*e (-((k:ℝ)/N*(↑(n+t:ℕ)))))) -
      U*(amp H Q ((k:ℝ)/N)*e (-((k:ℝ)/N*n))) := by
    rw [mult_eq,mul_sub,sub_mul,mul_sum,sum_mul,mul_right_comm _ (U:ℂ),mul_comm _ (U:ℂ)]
    refine congrArg (· - _) (sum_congr rfl fun t _ => ?_)
    rw [Nat.cast_add,mul_add,neg_add,e_add]
    ring
  unfold Wave.inv smoothed
  simp_rw [ht]
  rw [sum_sub_distrib,sum_comm]
  simp_rw [← mul_sum,hh]
  push_cast
  rw [sub_mul,sum_mul]
  simp only [mul_assoc]

theorem smooth_energy {N : ℕ} (hn : 0 < N) (T : Finset ℕ) (U H Q : ℕ) :
    (N:ℝ) * ∑ n ∈ range N, (smoothed H Q N n U T)^2 =
      ∑ k ∈ range N, ‖amp H Q ((k:ℝ)/N) * mult T U ((k:ℝ)/N)‖^2 := by
  have h := planch hn (fun k => amp H Q ((k:ℝ)/N) * mult T U ((k:ℝ)/N))
  apply mul_right_cancel₀ (by positivity : (N:ℝ) ≠ 0)
  rw [← h,mul_comm (N:ℝ),mul_assoc,← sq,sum_mul]
  apply sum_congr rfl
  intro n _
  rw [smooth_transform hn,_root_.norm_mul,Complex.norm_natCast,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]


theorem smooth_major {N H Q R Y U : ℕ} {T : Finset ℕ}
    (hn : 0 < N) (hn' : H^4 ≤ N) (hr : 0 < R)
    (ht : Icc 1 R ⊆ T) (ht' : T ⊆ Icc 1 Y)
    (hy : Y^4*R^2 ≤ U) (hs : 4*R*Y^2 ≤ N) (hu : ∀ t < U, t*R^3 ≤ N) :
    (R:ℝ)^2 * ∑ k ∈ major N R, ‖amp H Q ((k:ℝ)/N)*mult T U ((k:ℝ)/N)‖^2 ≤
      215460*U^2*(H:ℝ)^2*Q^12 := by
  have h₁ (k : ℕ) (hk : k ∈ major N R) :
      (R:ℝ)^4 * ‖amp H Q ((k:ℝ)/N)*mult T U ((k:ℝ)/N)‖^2
      ≤ 81*U^2*Q^12*‖A H ((k:ℝ)/N)‖^2 := by
    rw [_root_.norm_mul]
    have h := mul_le_mul (amp_size Q H ((k:ℝ)/N)) (mult_major hn ht ht' hk hy hs hu)
      (by positivity) (by positivity)
    linarith only [pow_le_pow_left₀ (by positivity) h 2]
  have h₂ := sum_le_sum h₁
  rw [← mul_sum,← mul_sum] at h₂
  have h₃ := total_arc_bound (L := 1) (R := R) (by decide) (by simp)
    (by simpa using (show 1 ≤ R from hr)) hn' hn
  rw [Nat.cast_one,one_mul] at h₃
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < R^2)
  linarith only [h₂,mul_le_mul_of_nonneg_left h₃ (by positivity : (0:ℝ) ≤ 81*U^2*Q^12)]

def energyC : ℝ := 215460 + 18*constantK

theorem smooth_bound {N H Q h j Y U : ℕ} {T : Finset ℕ}
    (he : N = 64*Q^2) (hq : 1 < Q) (hh : Q = H^2)
    (hH : H = radius h) (hj : j ≤ 2*h+1)
    (ht : Icc 1 (radius j) ⊆ T) (ht' : T ⊆ Icc 1 Y)
    (hy : Y^4*(radius j)^2 ≤ U) (hs : 4*(radius j)*Y^2 ≤ N)
    (hu : ∀ t < U, t*(radius j)^3 ≤ N) :
    (2:ℝ)^j * (N * ∑ n ∈ range N, (smoothed H Q N n U T)^2) ≤
      energyC * U^2 * H^2 * Q^12 := by
  have hn : 0 < N := he ▸ by positivity
  rw [smooth_energy hn]
  have hn' : H^4 ≤ N := by rw [he,hh,← pow_mul,show 2*2=4 by rfl]; omega
  let F (k : ℕ) := ‖amp H Q ((k:ℝ)/N)*mult T U ((k:ℝ)/N)‖^2
  have hr : (2:ℝ)^j ≤ (radius j:ℝ)^2 := by
    unfold radius
    push_cast
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h₁ : (2:ℝ)^j * ∑ k ∈ major N (radius j), F k ≤ 215460*U^2*H^2*Q^12 :=
    le_trans (mul_le_mul_of_nonneg_right hr (sum_nonneg (fun _ _ => sq_nonneg _)))
      (smooth_major hn hn' (radius_pos j) ht ht' hy hs hu)
  have hy' : Y^4 ≤ U := (Nat.le_mul_of_pos_right _ (pow_pos (radius_pos j) 2)).trans hy
  have h₂ : ∑ k ∈ minor N j, F k ≤ (3*(U:ℝ))^2 *
      ∑ k ∈ minor N j, ‖amp H Q ((k:ℝ)/N)‖^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro k _
    unfold F
    rw [_root_.norm_mul,mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      (mult_norm ht' hy' _) 2) (sq_nonneg _)
  change (2:ℝ)^j * ∑ k ∈ range N, F k ≤ _
  rw [← sum_sdiff (major_subset N (radius j))]
  change (2:ℝ)^j * ((∑ k ∈ minor N j, F k) + _) ≤ _
  unfold energyC
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ 2^j),
    mul_le_mul_of_nonneg_left (minor_bound he hq hh hH hj) (sq_nonneg (U:ℝ))]


theorem smooth_exception {H Q h j K E Y : ℕ} {T : Finset ℕ}
    (hq : 1 < Q) (hh : Q = H^2)
    (hH : H = radius h) (hj : j ≤ 2*h+1) (hk : 16 ≤ K)
    (ht : Icc 1 (radius j) ⊆ T) (ht' : T ⊆ Icc 1 Y)
    (hc : ∀ n : ℕ, 1 ≤ E * ∑ d ∈ T, b n d)
    (hs : 32*(2^15*K^8)*E*Y^3*(radius j)^3 ≤ H)
    (hy : 0 < Y) (hY : Y^4*(radius j)^5 ≤ H) :
    (2:ℝ)^j * (failures Q K).card ≤ (2*(2^15*(K:ℝ)^8)*E)^2 * energyC * Q^2 := by
  let R := radius j
  let N := 64*Q^2
  let U := width Q 1 R
  have hn : N = 64*Q^2 := rfl
  have h₀ : 0 < U := Nat.succ_pos _
  have hr : 0 < R := radius_pos j
  have hl : H ≤ Q^2 := (by rw [hh,← pow_mul]; exact Nat.le_self_pow (by decide) _)
  have ht₁ : Y^4*R^2 ≤ U := by
    have h : Y^4*R^2 ≤ Q^2/(1*R^3) := by
      rw [Nat.le_div_iff_mul_le (by positivity),one_mul,mul_assoc,← pow_add]
      exact hY.trans hl
    exact h.trans (Nat.le_succ _)
  have ht₂ : 4*R*Y^2 ≤ N := by
    rw [mul_assoc,mul_comm R]
    have h : Y^2*R ≤ Y^4*R^5 := Nat.mul_le_mul (Nat.pow_le_pow_right hy (by decide))
      (Nat.le_self_pow (by decide) _)
    exact Nat.mul_le_mul (by decide : 4 ≤ 64) (h.trans (hY.trans hl))
  have ht₃ (t : ℕ) (ht : t < U) : t*R^3 ≤ N := by
    have ht' := width_mul (D := 1) (by decide) hr (mem_range.mpr ht)
    rw [mul_one] at ht'
    unfold N
    omega
  have he := smooth_bound hn hq hh hH hj ht ht' ht₁ ht₂ ht₃
  let f (n : ℕ) := (smoothed H Q N n U T)^2
  have hsub : failures Q K ⊆ range N := by
    classical
    intro n h
    have := mem_range.mp (mem_filter.mp h).1
    exact mem_range.mpr (by unfold N; omega)
  have hv : (2:ℝ)^j * (N * ∑ n ∈ failures Q K, f n) ≤
      (U:ℝ)^2 * (energyC * H^2 * Q^12) := by
    apply le_trans _ (he.trans_eq (by ring))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
      (Nat.cast_nonneg _)) (by positivity)
  have hg (n : ℕ) (hn' : n ∈ failures Q K) :
      (U:ℝ)^2*H^2*Q^8 ≤ (2*(2^15*(K:ℝ)^8)*E)^2 * f n := by
    have h := smooth_lower hn hh hr hk hy ht' (hc (n+1)) hs hn'
    have h' := pow_le_pow_left₀ (by positivity) h 2
    unfold f U
    linarith only [h']
  have hm := sum_le_sum hg
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hm
  have hp : 0 < H := hH ▸ radius_pos h
  apply exception_algebra (U := (U:ℝ)^2) (H := H) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast hn) (by positivity)
    (by unfold energyC constantK; positivity) _ hv
  exact hm

end
end Smooth
end A262954
