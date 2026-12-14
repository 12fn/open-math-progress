import R2e
open OMA.S_oeis_a262954
namespace A262954

namespace Local
open Finset Wave
noncomputable section

theorem cut_prefix {v : ℕ → ℕ} (hv : Monotone v) (L M : ℕ) :
    ∃ k, {x ∈ range L | v x < M} = range k := by
  induction L with
  | zero => exact ⟨0,by simp⟩
  | succ L ih =>
    by_cases h : v L < M
    · exact ⟨L+1,filter_true_of_mem fun x hx =>
        (hv (Nat.le_of_lt_succ (mem_range.mp hx))).trans_lt h⟩
    obtain ⟨k,hk⟩ := ih
    refine ⟨k,?_⟩
    rw [← hk]
    ext x
    simp only [mem_filter,mem_range]
    by_cases e : x = L
    · subst x; simp [h]
    · omega

theorem abs_range {f : ℕ → ℝ} {B : ℝ} {L : ℕ} (hf : ∀ i < L, |f i| ≤ B) :
    |∑ i ∈ range L, f i| ≤ L*B := by
  apply le_trans (abs_sum_le_sum_abs ..)
  simpa only [sum_const,nsmul_eq_mul,card_range] using
    (sum_le_sum (s := range L) (g := fun _ => B) (f := fun i => |f i|)
      (fun i hi => hf i (mem_range.mp hi)))

theorem line_shift {f : ℕ → ℝ} {v : ℕ → ℕ} {d t : ℕ} (L M : ℕ)
    (hv : Monotone v) (hf : ∀ i, |f i| ≤ d) (ht : t < d) :
    |(∑ i ∈ range L, if v i < M then f (i+t) else 0) -
      (∑ i ∈ range L, if v i < M then f i else 0)| ≤ 2*(d:ℝ)^2 := by
  obtain ⟨k,hk⟩ := cut_prefix hv L M
  rw [← sum_filter,← sum_filter,hk]
  have he : ∑ i ∈ range k, f (i+t) - ∑ i ∈ range k, f i =
      (∑ i ∈ range t, f (k+i)) - ∑ i ∈ range t, f i := by
    simp_rw [add_comm _ t]
    have ha := sum_range_add f t k
    rw [add_comm, sum_range_add f k t] at ha
    linarith
  rw [he]
  apply le_trans (abs_sub _ _)
  have h₁ := abs_range (f := fun i => f (k+i)) (L := t) (fun _ _ => hf _)
  have h₂ := abs_range (L := t) (f := f) (fun _ _ => hf _)
  linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast ht.le : (t:ℝ) ≤ d) (Nat.cast_nonneg (α := ℝ) d)]


def box (H Q M i z : ℕ) :=
  {v ∈ range H ×ˢ range Q ×ˢ range Q | poly v.1 (i+v.2.1) (z+v.2.2) < M}

def roll (d n i z a t u : ℕ) (v : Arg) :=
  waveR d n (v.1+a) (i+v.2.1+t) (z+v.2.2+u)

def boxSum (H Q M d n i z a t u : ℕ) :=
  ∑ v ∈ box H Q M i z, roll d n i z a t u v

theorem box_eq (H Q M d n i z a t u : ℕ) :
    boxSum H Q M d n i z a t u =
    ∑ x ∈ range H, ∑ y ∈ range Q, ∑ w ∈ range Q,
      if poly x (i+y) (z+w) < M then waveR d n (x+a) (i+y+t) (z+w+u) else 0 := by
  simp only [boxSum,box,sum_filter,sum_product,roll]

theorem swap_three (H Q : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ x ∈ range H, ∑ y ∈ range Q, ∑ w ∈ range Q, f x y w) =
    ∑ y ∈ range Q, ∑ w ∈ range Q, ∑ x ∈ range H, f x y w := by
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

theorem box_x {d a : ℕ} (H Q M n i z t u : ℕ) (ha : a < d) :
    |boxSum H Q M d n i z a t u - boxSum H Q M d n i z 0 t u| ≤
      Q*((Q:ℝ)*(2*(d:ℝ)^2)) := by
  rw [box_eq,box_eq,swap_three,swap_three H,← sum_sub_distrib]
  apply abs_range
  intro y _
  rw [← sum_sub_distrib]
  apply abs_range
  intro w _
  exact line_shift (v := fun x => poly x (i+y) (z+w))
    (f := fun x => waveR d n x (i+y+t) (z+w+u)) H M
    (by intro x x' h; dsimp only [poly]; gcongr) (fun _ => waveR_le ..) ha

theorem box_i {d t : ℕ} (H Q M n i z u : ℕ) (ht : t < d) :
    |boxSum H Q M d n i z 0 t u - boxSum H Q M d n i z 0 0 u| ≤
      H*((Q:ℝ)*(2*(d:ℝ)^2)) := by
  rw [box_eq,box_eq,← sum_sub_distrib]
  apply abs_range
  intro x _
  rw [sum_comm,sum_comm (f := fun y w =>
    if poly x (i+y) (z+w) < M then waveR d n (x+0) (i+y+0) (z+w+u) else 0)]
  rw [← sum_sub_distrib]
  apply abs_range
  intro w _
  simpa only [add_assoc,add_zero] using line_shift (v := fun y => poly x (i+y) (z+w))
    (f := fun y => waveR d n x (i+y) (z+w+u)) Q M
    (by intro x x' h; dsimp only [poly]; gcongr) (fun _ => waveR_le ..) ht


theorem box_z {d u : ℕ} (H Q M n i z : ℕ) (hu : u < d) :
    |boxSum H Q M d n i z 0 0 u - boxSum H Q M d n i z 0 0 0| ≤
      H*((Q:ℝ)*(2*(d:ℝ)^2)) := by
  rw [box_eq,box_eq,← sum_sub_distrib]
  apply abs_range
  intro x _
  rw [← sum_sub_distrib]
  apply abs_range
  intro y _
  simpa only [add_assoc,add_zero] using line_shift (v := fun w => poly x (i+y) (z+w))
    (f := fun w => waveR d n x (i+y) (z+w)) Q M
    (by intro x x' h; dsimp only [poly]; gcongr) (fun _ => waveR_le ..) hu

theorem box_move {d a t u H Q : ℕ} (M n i z : ℕ) (hH : H ≤ Q)
    (ha : a < d) (ht : t < d) (hu : u < d) :
    |boxSum H Q M d n i z a t u - boxSum H Q M d n i z 0 0 0| ≤
      6*d^2*(Q:ℝ)^2 := by
  have h₁ := abs_le.mp (box_x H Q M n i z t u ha)
  have h₂ := abs_le.mp (box_i H Q M n i z u ht)
  have h₃ := abs_le.mp (box_z H Q M n i z hu)
  have h := mul_le_mul_of_nonneg_right (by exact_mod_cast hH : (H:ℝ) ≤ Q)
    (by positivity : (0:ℝ) ≤ Q*(2*(d:ℝ)^2))
  rw [abs_le]
  constructor <;> linarith


theorem box_average {d : ℕ} (hd : 0 < d) (H Q M n i z : ℕ) :
    ∑ a ∈ range d, ∑ t ∈ range d, ∑ u ∈ range d, boxSum H Q M d n i z a t u =
      (d:ℝ)^3 * (b (n+1) d * ((box H Q M i z).card:ℝ)) := by
  unfold boxSum roll
  simp_rw [sum_comm (s := range d) (t := box H Q M i z),waveR_sum hd]
  rw [sum_const,nsmul_eq_mul]
  ring

theorem box_discrepancy {d H Q : ℕ} (hd : 0 < d) (hH : H ≤ Q) (M n i z : ℕ) :
    |boxSum H Q M d n i z 0 0 0 - b (n+1) d * ((box H Q M i z).card:ℝ)| ≤
      6*d^2*(Q:ℝ)^2 := by
  have ht : |∑ a ∈ range d, ∑ t ∈ range d, ∑ u ∈ range d,
      (boxSum H Q M d n i z a t u - boxSum H Q M d n i z 0 0 0)| ≤
      (d:ℝ)*(d*(d*(6*d^2*(Q:ℝ)^2))) :=
    abs_range (fun _ ha => abs_range (fun _ ht => abs_range (fun _ hu =>
      box_move M n i z hH ha ht hu)))
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,box_average hd] at ht
  rw [abs_sub_comm]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < d^3 by positivity)
  rw [← abs_of_pos (by positivity : (0:ℝ) < d^3),← abs_mul,
    abs_of_pos (by positivity : (0:ℝ) < d^3)]
  rw [abs_le] at ht ⊢
  constructor <;> linarith


abbrev Off := (ℕ × ℕ) × (ℕ × ℕ)
def offsets (Q : ℕ) := (range Q ×ˢ range Q) ×ˢ (range Q ×ˢ range Q)

def packed (v : Entry) : Off × Arg :=
  ((v.2.1.1,v.2.2.1),v.1,v.2.1.2,v.2.2.2)

def unpacked (v : Off × Arg) : Entry :=
  (v.2.1,(v.1.1,v.2.2.1),(v.1.2,v.2.2.2))

theorem box_split (H Q : ℕ) (f : ℕ → ℝ) :
    ∑ v ∈ region H Q, f (value v) =
      ∑ o ∈ offsets Q, ∑ v ∈ range H ×ˢ range Q ×ˢ range Q,
        f (poly v.1 (o.1.1+o.1.2+v.2.1) (o.2.1+o.2.2+v.2.2)) := by
  rw [← sum_product']
  apply sum_bij' (fun v _ => packed v) (fun v _ => unpacked v)
  · intro v hv
    simp only [packed,offsets,region,triples,mem_product] at hv ⊢
    tauto
  · intro v hv
    simp only [unpacked,offsets,region,triples,mem_product] at hv ⊢
    tauto
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · intro v _
    simp [packed,value,total,poly,pol]

def defect (d n m : ℕ) := (ram d m n).re - (b (n+1) d:ℝ)

theorem box_defect {H Q d : ℕ} (hH : H ≤ Q) (hd : 0 < d) (M n : ℕ) :
    |∑ v ∈ region H Q, if value v < M then defect d n (value v) else 0| ≤
      6*d^2*(Q:ℝ)^6 := by
  rw [box_split H Q (fun x => if x < M then defect d n x else 0)]
  apply le_trans (abs_sum_le_sum_abs ..)
  have hc : (offsets Q).card = Q^4 := by simp [offsets]; ring
  rw [show 6*d^2*(Q:ℝ)^6 = ∑ _v ∈ offsets Q, 6*d^2*(Q:ℝ)^2 by
    rw [sum_const,nsmul_eq_mul,hc,Nat.cast_pow]; ring]
  refine sum_le_sum fun v _ => ?_
  rw [← sum_filter]
  simp only [defect,sum_sub_distrib,sum_const,nsmul_eq_mul]
  have he := box_discrepancy hd hH M n (v.1.1+v.1.2) (v.2.1+v.2.2)
  rw [mul_comm (b (n+1) d:ℝ)] at he
  exact he


theorem window_id {m n U N : ℕ} (hm : m < N) (hn : n+U ≤ N) (f : ℕ → ℝ) :
    (∑ t ∈ range U, if m ≡ n+t [MOD N] then f (n+t) else 0) =
    (if m < n+U then f m else 0) - (if m < n then f m else 0) := by
  by_cases h : n ≤ m
  · have ht : (∑ t ∈ range U, if m ≡ n+t [MOD N] then f (n+t) else 0) =
        ∑ t ∈ range U, if t = m-n then f m else 0 := by
      refine sum_congr rfl fun t ht => ?_
      have h₁ := mem_range.mp ht
      have he : m ≡ n+t [MOD N] ↔ t = m-n :=
        ⟨fun h' => by have := h'.eq_of_lt_of_lt hm (by omega); omega,
          fun h' => by rw [show n+t=m by omega]⟩
      simp only [he]
      split
      · rw [show n+t=m by omega]
      · rfl
    rw [ht,sum_ite_eq',if_neg (by omega : ¬m < n),sub_zero]
    simp only [mem_range,show m-n < U ↔ m < n+U by omega]
  · rw [if_pos (by omega : m < n+U),if_pos (by omega : m < n),sub_self]
    refine sum_eq_zero fun t ht => if_neg ?_
    have := mem_range.mp ht
    exact fun h' => h (by rw [h'.eq_of_lt_of_lt hm (by omega)]; omega)

theorem window_sum {H Q N n U : ℕ} (he : N = 64*Q^2) (hh : Q = H^2)
    (hn : n+U ≤ N) (f : ℕ → ℝ) :
    (∑ t ∈ range U, (W H Q N (n+t):ℝ)*f (n+t)) =
    (∑ v ∈ region H Q, if value v < n+U then f (value v) else 0) -
    (∑ v ∈ region H Q, if value v < n then f (value v) else 0) := by
  rw [← sum_sub_distrib]
  symm
  rw [sum_congr rfl (fun v hv => (window_id (value_lt he hh hv) hn f).symm),sum_comm]
  apply sum_congr rfl
  intro t _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

def kernel (T : Finset ℕ) (t : ℕ) := ∑ d ∈ T, (ram d t 0).re

theorem single_error {H Q N n U d : ℕ} (he : N = 64*Q^2) (hh : Q = H^2)
    (hn : n+U ≤ N) (hd : 0 < d) :
    |∑ t ∈ range U, (W H Q N (n+t):ℝ) * ((ram d t 0).re - (b (n+1) d:ℝ))| ≤
      12*d^2*(Q:ℝ)^6 := by
  have hr (t : ℕ) : (ram d t 0).re - (b (n+1) d:ℝ) = defect d n (n+t) := by
    unfold defect
    rw [add_comm n t,← ram_add hd t 0 n,zero_add]
  simp_rw [hr]
  rw [window_sum he hh hn (defect d n)]
  have hH : H ≤ Q := hh ▸ Nat.le_self_pow (by decide) _
  exact (abs_sub _ _).trans (by linarith only [box_defect hH hd (n+U) n,box_defect hH hd n n])


def smoothed (H Q N n U : ℕ) (T : Finset ℕ) :=
  (∑ t ∈ range U, kernel T t * (W H Q N (n+t):ℝ)) - U*(W H Q N n:ℝ)

theorem smooth_error {H Q N n U Y : ℕ} {T : Finset ℕ} (he : N = 64*Q^2) (hh : Q = H^2)
    (hn : n+U ≤ N) (ht : T ⊆ Icc 1 Y) :
    |(∑ t ∈ range U, kernel T t * (W H Q N (n+t):ℝ)) -
      (∑ d ∈ T, (b (n+1) d:ℝ)) * (∑ t ∈ range U, (W H Q N (n+t):ℝ))| ≤ 12*Y^3*(Q:ℝ)^6 := by
  unfold kernel
  rw [mul_sum,← sum_sub_distrib]
  simp_rw [sum_mul,← sum_sub_distrib,← sub_mul]
  rw [sum_comm]
  apply le_trans (abs_sum_le_sum_abs ..)
  have hc : T.card ≤ Y := by simpa using card_le_card ht
  have h (d : ℕ) (hd : d ∈ T) :
      |∑ t ∈ range U, ((ram d t 0).re - (b (n+1) d:ℝ)) * W H Q N (n+t)| ≤
        12*Y^2*(Q:ℝ)^6 := by
    obtain ⟨hd,hl⟩ := mem_Icc.mp (ht hd)
    simp_rw [mul_comm _ (W H Q N _:ℝ)]
    exact (single_error he hh hn hd).trans (by gcongr)
  apply le_trans (sum_le_sum h)
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity))
  exact le_of_eq (by ring)


theorem raw_mass {n H Q K R : ℕ} (N : ℕ) (hr : 0 < R) (hk : 16 ≤ K)
    (he : Q = H^2) (hh : 8*K^2*1*R^3 ≤ H) (hn : 32*(Q/K)^2 ≤ n)
    (hn' : n < Q^2) :
    width Q 1 R * H * Q^4 ≤
    2^15*K^8*1 * ∑ t ∈ range (width Q 1 R), W H Q N (n+t*1) := by
  let D := 1
  let P := Q/(2*K)
  have hk' : 0 < K := by omega
  have hd : 0 < D := by decide
  have hQ : H ≤ Q := he ▸ Nat.le_self_pow (by decide) H
  have h₁ : K*D ≤ H := by
    apply le_trans _ hh
    apply le_trans _ (Nat.le_mul_of_pos_right _ (pow_pos hr 3))
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have h₂ : 2*K ≤ Q := by
    apply le_trans _ (hh.trans hQ)
    apply le_trans _ (Nat.le_mul_of_pos_right _ (pow_pos hr 3))
    apply le_trans _ (Nat.le_mul_of_pos_right _ hd)
    nlinarith
  have h₃ : D*R^3 ≤ Q^2 := by
    apply le_trans _ (Nat.le_self_pow (by decide) Q)
    apply le_trans _ (hh.trans hQ)
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity))
  have h₄ : width Q D R * (D*R^3) ≤ 2*Q^2 := by
    unfold width
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self (Q^2) (D*R^3)
    simp only [show D = 1 by rfl, one_mul] at this h₃ ⊢
    omega
  have hp : 2*P ≤ Q/K := by
    rw [Nat.le_div_iff_mul_le hk',show 2*P*K = P*(2*K) by ring]
    exact Nat.div_mul_le_self ..
  exact mass_algebra (floor_half (by positivity) h₁) (floor_half (by positivity) (h₁.trans hQ))
    (floor_half (by positivity) (hh.trans hQ)) (floor_half (by positivity) h₂)
    h₄ (tab_lower (j := 0) (R := 0) (by decide) n) ((Nat.mul_le_mul_right (P^4)
      (many_points hd hr hk he (hh.trans hQ) hn hn')).trans
      (points_mass n H Q K D R N P hp)) hd hr (by omega)

theorem smooth_alg {H Q A E Y U R X C W F : ℝ}
    (ha : 0 ≤ A) (he : 0 ≤ E) (hy : 1 ≤ Y) (hr : 1 ≤ R) (hu : 0 ≤ U) (hw : 0 ≤ W)
    (hc : 1 ≤ E*C) (hm : U*H*Q^4 ≤ A*W) (hs : H ≥ 32*A*E*Y^3*R^3)
    (hq : Q^2 ≤ U*R^3) (hx : X ≤ Q^4) (hf : |F-C*W| ≤ 12*Y^3*Q^6) :
    U*H*Q^4 ≤ 2*A*E*(F-U*X) := by
  have h₁ := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ A*W)
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hf).1 (by positivity : 0 ≤ A*E)
  have h₃ := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ U*Q^4)
  have h₄ := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ A*E*Y^3*Q^4)
  have h₅ := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ A*E*U)
  have h₆ := le_mul_of_one_le_right (by positivity : 0 ≤ A*E*U*Q^4)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hy : 1 ≤ Y^3) (one_le_pow₀ hr : 1 ≤ R^3))
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,hm,show 0 ≤ A*E*U*Q^4 by positivity]

theorem smooth_lower {H Q N n R K E Y : ℕ} {T : Finset ℕ}
    (he : N = 64*Q^2) (hh : Q = H^2) (hr : 0 < R) (hk : 16 ≤ K)
    (hy : 0 < Y) (ht : T ⊆ Icc 1 Y) (hc : 1 ≤ E * ∑ d ∈ T, b (n+1) d)
    (hs : 32*(2^15*K^8)*E*Y^3*R^3 ≤ H)
    (hn : n ∈ failures Q K) :
    (width Q 1 R:ℝ)*H*Q^4 ≤ 2*(2^15*(K:ℝ)^8)*E * smoothed H Q N n (width Q 1 R) T := by
  classical
  have hE : 0 < E := by by_contra! h; norm_num [Nat.eq_zero_of_le_zero h] at hc
  obtain ⟨hn,hk',hf⟩ := mem_filter.mp hn
  have hn' := mem_range.mp hn
  have hs' : 8*K^2*1*R^3 ≤ H := by
    apply le_trans _ hs
    apply Nat.mul_le_mul_right
    apply le_trans _ (Nat.le_mul_of_pos_right _ (pow_pos hy 3))
    apply le_trans _ (Nat.le_mul_of_pos_right _ hE)
    rw [mul_one,← mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide))
  have hu : n + width Q 1 R ≤ N := by
    unfold width
    have := Nat.div_le_self (Q^2) (1*R^3)
    omega
  have hw := raw_mass N hr hk hh hs' hk' hn'
  simp only [mul_one] at hw
  have hq : Q^2 ≤ width Q 1 R * R^3 := by
    unfold width
    rw [one_mul,mul_comm]
    exact (Nat.lt_mul_div_succ _ (pow_pos hr 3)).le
  exact smooth_alg (R := R) (by positivity) (by positivity) (by exact_mod_cast (show 1 ≤ Y from hy)) (by exact_mod_cast (show 1 ≤ R from hr))
    (by positivity) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (by exact_mod_cast hc) (by exact_mod_cast hw) (by exact_mod_cast (show H ≥ _ from hs)) (by exact_mod_cast hq)
    (by exact_mod_cast W_small he hh (by omega) hf) (smooth_error he hh hu ht)

end
end Local

end A262954
