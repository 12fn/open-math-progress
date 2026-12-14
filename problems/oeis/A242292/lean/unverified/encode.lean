import analytic
import fdiff
namespace PrimeCollision.RealGrid
open Finset Real
noncomputable section

abbrev Arr (T S D : ℕ) := Fin T × Fin S → Fin (2^D)
variable {T S D X v x : ℕ}

def coef (a : Arr T S D) : ZeroGrid.Coef T S := fun i => (a i).val

def approx (a : Arr T S D) (v x : ℕ) : ℝ :=
  ∑ i, ((a i).val:ℝ) * ((x:ℝ)^i.1.val * trunc (scale v i.2.val*x) (8*D))

def layer (a : Arr T S D) (v X r : ℕ) : ℝ :=
  ∑ i, ((a i).val:ℝ)*((X:ℝ)^i.1.val *
    ∑ t ∈ range (8*D), if i.1.val + t = r then term (scale v i.2.val*X) t else 0)

theorem layer_pos (a : Arr T S D) (v X r : ℕ) : 0 ≤ layer a v X r := by
  apply sum_nonneg
  intro i _
  refine mul_nonneg (by positivity) (mul_nonneg (by positivity) (sum_nonneg fun t _ => ?_))
  split
  · exact term_pos (mul_nonneg (scale_pos _ _) (by positivity)) _
  · exact le_rfl

theorem layer_bound (a : Arr T S D) (r : ℕ) (hv : 0 < v) (hX : 0 < X)
    (hx : X^T ≤ 2^D) (hs : S*X ≤ v*D) (hc : T*S ≤ 2^D) :
    layer a v X r ≤ ((2:ℝ)^D)^4 := by
  let B := (2:ℝ)^D
  have hu (i : Fin T × Fin S) :
      ∑ t ∈ range (8*D), (if i.1.val + t = r then term (scale v i.2.val*X) t else 0) ≤ B := by
    have hp := mul_nonneg (scale_pos v i.2.val) (show 0 ≤ (X:ℝ) by positivity)
    apply le_trans _ ((trunc_le hp (8*D)).trans
      (exp_bound hv ((Nat.mul_le_mul_right _ i.2.isLt.le).trans hs)))
    apply sum_le_sum
    intro t _
    split
    · exact le_rfl
    · exact term_pos hp _
  refine (sum_le_card_nsmul _ _ (B*(B*B)) ?_).trans ?_
  · intro i _
    have h1 : ((a i).val:ℝ) ≤ B := by unfold B; exact_mod_cast (a i).isLt.le
    have h2 : (X:ℝ)^i.1.val ≤ B := by
      unfold B
      exact_mod_cast (Nat.pow_le_pow_right hX i.1.isLt.le).trans hx
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hu i) (by positivity)) (by positivity)
      |>.trans (mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (by positivity))
        (by positivity) (by positivity))
  · simp only [card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
    have h : ((T*S:ℕ):ℝ) ≤ B := by unfold B; exact_mod_cast hc
    exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by unfold B; ring)

theorem layer_eq (a : Arr T S D) (v x : ℕ) (hX : 0 < X) :
    (∑ r ∈ range (T+8*D), layer a v X r * ((x:ℝ)/X)^r) = approx a v x := by
  unfold layer approx
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [trunc,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  have hlt : i.1.val + t ∈ range (T+8*D) := mem_range.mpr
    (Nat.add_lt_add i.1.isLt (mem_range.mp ht))
  rw [sum_eq_single_of_mem (i.1.val+t) hlt]
  · simp only [if_true,term,pow_add,div_pow,mul_pow]
    have hx : (X:ℝ) ≠ 0 := by positivity
    field_simp
  intro b _ hb
  simp [Ne.symm hb]


def code (a : Arr T S D) (v X r : ℕ) := ⌊((2:ℝ)^D)^3*layer a v X r⌋₊

theorem code_bound (a : Arr T S D) (r : ℕ) (hv : 0 < v) (hX : 0 < X)
    (hx : X^T ≤ 2^D) (hs : S*X ≤ v*D) (hc : T*S ≤ 2^D) (hd : 0 < D) :
    code a v X r < 2^(8*D) := by
  apply (Nat.floor_lt (mul_nonneg (by positivity) (layer_pos a v X r))).mpr
  push_cast
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (layer_bound a r hv hX hx hs hc) (by positivity))
  rw [← pow_add,← pow_mul]
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

theorem collide (hv : 0 < v) (hX : 0 < X)
    (hx : X^T ≤ 2^D) (hs : S*X ≤ v*D) (hc : T*S ≤ 2^D)
    (hd : 0 < D) (ht : T ≤ D) (hlo : 100*D ≤ T*S) :
    ∃ a b : Arr T S D, a ≠ b ∧ ∀ r < T+8*D, code a v X r = code b v X r := by
  let F (a : Arr T S D) (r : Fin (T+8*D)) : Fin (2^(8*D)) :=
    ⟨code a v X r.val,code_bound a _ hv hX hx hs hc hd⟩
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by
    simp only [Arr,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_lt_pow_right (by decide)
      (by nlinarith only [Nat.mul_le_mul_left D ht,Nat.mul_le_mul_left D hlo,
        show 0 < D^2 by positivity]))
  exact ⟨a,b,hab,fun r hr => congrArg Fin.val (congrFun he ⟨r,hr⟩)⟩

theorem close_layer (a b : Arr T S D) (r : ℕ) (he : code a v X r = code b v X r) :
    ((2:ℝ)^D)^3 * |layer a v X r - layer b v X r| ≤ 1 := by
  have h1 := Nat.floor_le (mul_nonneg (by positivity : 0 ≤ ((2:ℝ)^D)^3) (layer_pos a v X r))
  have h2 := Nat.floor_le (mul_nonneg (by positivity : 0 ≤ ((2:ℝ)^D)^3) (layer_pos b v X r))
  have h3 := Nat.lt_floor_add_one (((2:ℝ)^D)^3*layer a v X r)
  have h4 := Nat.lt_floor_add_one (((2:ℝ)^D)^3*layer b v X r)
  unfold code at he
  rw [he] at h1 h3
  rw [← abs_of_nonneg (by positivity : 0 ≤ ((2:ℝ)^D)^3),← abs_mul,mul_sub,abs_le]
  constructor <;> linarith only [h1,h2,h3,h4]


theorem close_approx (a b : Arr T S D) (hX : 0 < X) (hx : x ≤ X)
    (hl : T+8*D ≤ 2^D) (he : ∀ r < T+8*D, code a v X r = code b v X r) :
    ((2:ℝ)^D)^3 * |approx a v x - approx b v x| ≤ (2:ℝ)^D := by
  let B := (2:ℝ)^D
  rw [← layer_eq a v x hX,← layer_eq b v x hX,← sum_sub_distrib]
  refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)) ?_
  rw [mul_sum]
  refine (sum_le_card_nsmul _ _ (1:ℝ) ?_).trans ?_
  · intro r hr
    rw [← sub_mul,abs_mul,← mul_assoc]
    have hx' : (x:ℝ)/X ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hx)
    exact mul_le_one₀ (close_layer a b r (he r (mem_range.mp hr))) (abs_nonneg _)
      (by rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ (by positivity) hx')
  · rw [card_range,nsmul_eq_mul,mul_one]
    exact_mod_cast hl

theorem close_integer {p N i j : ℕ} (a : Arr T S D)
    (hv : 0 < v) (hp : p^v ≤ 2^N) (hb : 2^(8*D)*(2^N-p^v) ≤ 2^N)
    (hj : j*S ≤ v) (hi : i*v+j*N ≤ X) (hX : 0 < X)
    (hx : X^T ≤ 2^D) (hs : S*X ≤ v*D) (hc : T*S ≤ 2^D) :
    ((2:ℝ)^D)^8 * |(ZeroGrid.polyVal (coef a) (i*v+j*N) (2^i*p^j) : ℝ)
      - approx a v (i*v+j*N)| ≤ ((2:ℝ)^D)^5 := by
  let B := (2:ℝ)^D
  let x := i*v+j*N
  let y := 2^i*p^j
  have he : (ZeroGrid.polyVal (coef a) x y : ℝ) =
      ∑ r, ((a r).val:ℝ)*((x:ℝ)^r.1.val * (y:ℝ)^r.2.val) := by
    simp [ZeroGrid.polyVal,coef]
  change B^8 * |(ZeroGrid.polyVal (coef a) x y : ℝ) - approx a v x| ≤ B^5
  rw [he,approx,← sum_sub_distrib]
  refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)) ?_
  rw [mul_sum]
  refine (sum_le_card_nsmul _ _ (B^4) ?_).trans ?_
  · intro r _
    have hg := close_trunc (i := i) hv hp hb
      ((Nat.mul_le_mul_left j r.2.isLt.le).trans hj) ((Nat.mul_le_mul r.2.isLt.le hi).trans hs)
    have h1 : ((a r).val:ℝ) ≤ B := by unfold B; exact_mod_cast (a r).isLt.le
    have h2 : (x:ℝ)^r.1.val ≤ B := by
      unfold B x
      exact_mod_cast (Nat.pow_le_pow_left hi _).trans ((Nat.pow_le_pow_right hX r.1.isLt.le).trans hx)
    rw [← mul_sub,← mul_sub,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (show 0 ≤ (x:ℝ)^r.1.val by positivity),mul_left_comm,
      mul_left_comm (B^8)]
    exact (mul_le_mul h1 (mul_le_mul h2 hg (by positivity) (by positivity))
      (by positivity) (by positivity)).trans_eq (by unfold B; ring)
  · simp only [card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
    have h : ((T*S:ℕ):ℝ) ≤ B := by unfold B; exact_mod_cast hc
    exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring)



theorem same_integer {B x y : ℝ} {a b : ℤ} (hb : 2 ≤ B)
    (h1 : B^8*|(a:ℝ)-x| ≤ B^5) (h2 : B^8*|(b:ℝ)-y| ≤ B^5)
    (h3 : B^3*|x-y| ≤ B) : a = b := by
  have hp : 0 < B := by linarith
  have h4 : B^3*|(a:ℝ)-x| ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < B^5 by positivity)
    rw [mul_one,← mul_assoc,← pow_add]
    exact h1
  have h5 : B^3*|(b:ℝ)-y| ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < B^5 by positivity)
    rw [mul_one,← mul_assoc,← pow_add]
    exact h2
  have h6 : B^3*|(a:ℝ)-b| ≤ 1+B+1 := by
    have ht : |(a:ℝ)-b| ≤ |(a:ℝ)-x|+|x-y|+|(b:ℝ)-y| := by
      rw [abs_sub_comm (b:ℝ) y]
      exact (abs_sub_le _ x _).trans (by linarith only [abs_sub_le x y (b:ℝ)])
    apply (mul_le_mul_of_nonneg_left ht (show 0 ≤ B^3 by positivity)).trans
    rw [mul_add,mul_add]
    exact add_le_add (add_le_add h4 h3) h5
  have ht : 1+B+1 < B^3 := by nlinarith only [hb,mul_le_mul_of_nonneg_right hb (sq_nonneg B)]
  have ha : |(a:ℝ)-b| < 1 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ B^3 by positivity)
    rw [mul_one]; exact h6.trans_lt ht
  exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp (by exact_mod_cast ha))

theorem near_vanish {p N : ℕ}
    (hv : 0 < v) (hp : p^v ≤ 2^N) (hb : 2^(8*D)*(2^N-p^v) ≤ 2^N)
    (hX : 0 < X) (hx : X^T ≤ 2^D) (hs : S*X ≤ v*D) (hc : T*S ≤ 2^D)
    (hd : 0 < D) (ht : T ≤ D) (hlo : 100*D ≤ T*S) :
    ∃ c : ZeroGrid.Coef T S, c ≠ 0 ∧ ∀ i j : ℕ, j*S ≤ v → i*v+j*N ≤ X →
      ZeroGrid.polyVal c (i*v+j*N) (2^i*p^j) = 0 := by
  obtain ⟨a,b,hab,he⟩ := collide hv hX hx hs hc hd ht hlo
  refine ⟨coef a - coef b,?_,?_⟩
  · intro e
    apply hab
    funext i
    exact Fin.ext (Int.ofNat_injective (congrFun (sub_eq_zero.mp e) i))
  intro i j hj hi
  rw [ZeroGrid.poly_sub,sub_eq_zero]
  exact same_integer (by exact_mod_cast (Nat.le_self_pow hd.ne' 2) : (2:ℝ) ≤ 2^D)
    (close_integer a hv hp hb hj hi hX hx hs hc)
    (close_integer b hv hp hb hj hi hX hx hs hc)
    (close_approx a b hX hi (by omega) he)

#print axioms near_vanish
end
end PrimeCollision.RealGrid

