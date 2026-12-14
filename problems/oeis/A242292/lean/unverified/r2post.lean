namespace PrimeCollision.RealGrid
open Finset Real
noncomputable section

def term (u : ℝ) (j : ℕ) : ℝ := u^j / j.factorial
def trunc (u : ℝ) (k : ℕ) := ∑ j ∈ range k, term u j

theorem term_sum (u : ℝ) : HasSum (term u) (exp u) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp u

theorem term_pos {u : ℝ} (hu : 0 ≤ u) (j : ℕ) : 0 ≤ term u j := by
  unfold term
  positivity

theorem trunc_le {u : ℝ} (hu : 0 ≤ u) (k : ℕ) : trunc u k ≤ exp u := by
  have hs := (hasSum_nat_add_iff' k).mpr (term_sum u)
  apply sub_nonneg.mp
  change 0 ≤ exp u - ∑ j ∈ range k, term u j
  rw [← hs.tsum_eq]
  exact tsum_nonneg (fun i => term_pos hu _)

theorem tail_bound {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    (2:ℝ)^k * (exp u - trunc u k) ≤ exp u ^ 2 := by
  have hs := ((hasSum_nat_add_iff' k).mpr (term_sum u)).mul_left ((2:ℝ)^k)
  have hs' := (hasSum_nat_add_iff' k).mpr (term_sum (2*u))
  have h : (2:ℝ)^k * (exp u - trunc u k) ≤ exp (2*u) - trunc (2*u) k := by
    refine hasSum_le (fun i => ?_) hs hs'
    unfold term
    rw [mul_pow,mul_div_assoc']
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) (by omega)) (by positivity)) (by positivity)
  rw [sq,← Real.exp_add,← two_mul]
  exact h.trans (sub_le_self _ (sum_nonneg (fun i _ => term_pos (by positivity) _)))

def scale (v s : ℕ) : ℝ := s*(Real.log 2 / v)

theorem scale_pos (v s : ℕ) : 0 ≤ scale v s := by
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold scale
  positivity

theorem exp_bound {v s x D : ℕ} (hv : 0 < v) (hs : s*x ≤ v*D) :
    exp (scale v s*x) ≤ (2:ℝ)^D := by
  rw [← Real.exp_log (by norm_num : (0:ℝ) < 2)]
  unfold scale
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have h : (s:ℝ)*x ≤ (v:ℝ)*D := by exact_mod_cast hs
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hv' : 0 < (v:ℝ) := by positivity
  field_simp
  exact h


def root (v N : ℕ) := exp ((N:ℝ)*(Real.log 2 / v))

theorem root_pow {v : ℕ} (hv : 0 < v) (N : ℕ) : root v N ^ v = (2:ℝ)^N := by
  unfold root
  rw [← Real.exp_nat_mul,show (v:ℝ)*(N*(Real.log 2/v)) = N*Real.log 2 by
    have : 0 < (v:ℝ) := by positivity
    field_simp,Real.exp_nat_mul,Real.exp_log (by norm_num)]

theorem exp_split {v : ℕ} (hv : 0 < v) (N s i j : ℕ) :
    exp (scale v s * ((i*v+j*N:ℕ):ℝ)) = (2:ℝ)^(i*s)*root v N^(j*s) := by
  unfold scale root
  push_cast
  rw [← Real.exp_nat_mul]
  have e : (s:ℝ) * (Real.log 2/v) * (i*v+j*(N:ℝ)) =
      (↑(i*s) : ℝ)*Real.log 2 + (↑(j*s):ℝ)*(N*(Real.log 2/v)) := by
    push_cast
    have : 0 < (v:ℝ) := by positivity
    field_simp
  rw [e,Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num)]

theorem exp_close {v N p s i j D : ℕ} (hv : 0 < v) (hp : p^v ≤ 2^N)
    (hb : 2^(8*D)*(2^N-p^v) ≤ 2^N) (hj : j*s ≤ v) :
    let u := scale v s * ((i*v+j*N:ℕ):ℝ)
    let y := ((2^i*p^j:ℕ):ℝ)
    y^s ≤ exp u ∧ ((2:ℝ)^D)^8*(exp u-y^s) ≤ exp u := by
  have hpr : (p:ℝ) ≤ root v N := by
    by_contra! hh
    have hu := pow_lt_pow_left₀ hh (Real.exp_pos _).le hv.ne'
    rw [root_pow hv] at hu
    exact (show (p:ℝ)^v ≤ 2^N by exact_mod_cast hp).not_gt hu
  have hs : (p:ℝ)^v*root v N^(j*s) ≤ (2:ℝ)^N * (p:ℝ)^(j*s) := by
    rw [← root_pow hv,← Nat.sub_add_cancel hj,pow_add,pow_add,Nat.sub_add_cancel hj]
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg p) hpr (v-j*s)
    have ht := mul_le_mul_of_nonneg_right hpow
      (show 0 ≤ (p:ℝ)^(j*s)*root v N^(j*s) by unfold root; positivity)
    nlinarith only [ht]
  dsimp
  rw [exp_split hv]
  push_cast
  rw [mul_pow,← pow_mul,← pow_mul]
  constructor
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hpr _) (by positivity)
  have hb' : ((2:ℝ)^D)^8*(2^N-(p:ℝ)^v) ≤ 2^N := by
    rw [← pow_mul,mul_comm D]
    have hcast := Nat.cast_le (α := ℝ) |>.mpr hb
    rw [Nat.cast_mul,Nat.cast_sub hp] at hcast
    push_cast at hcast
    exact hcast
  have hp' : 0 < (2:ℝ)^N := by positivity
  have hr' : 0 ≤ root v N^(j*s) := by unfold root; positivity
  rw [← mul_sub,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_of_mul_le_mul_left _ hp'
  nlinarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ ((2:ℝ)^D)^8 by positivity),
    mul_le_mul_of_nonneg_right hb' hr']



theorem close_trunc {v N p s i j D : ℕ} (hv : 0 < v) (hp : p^v ≤ 2^N)
    (hb : 2^(8*D)*(2^N-p^v) ≤ 2^N) (hj : j*s ≤ v) (hs : s*(i*v+j*N) ≤ v*D) :
    let u := scale v s * ((i*v+j*N:ℕ):ℝ)
    let y := ((2^i*p^j:ℕ):ℝ)
    ((2:ℝ)^D)^8 * |y^s-trunc u (8*D)| ≤ ((2:ℝ)^D)^2 := by
  let u := scale v s * ((i*v+j*N:ℕ):ℝ)
  let y := ((2^i*p^j:ℕ):ℝ)
  let B := (2:ℝ)^D
  have he : exp u ≤ B := exp_bound hv hs
  have hB : 1 ≤ B := one_le_pow₀ (by norm_num)
  have hu : 0 ≤ u := mul_nonneg (scale_pos _ _) (by positivity)
  have ht := tail_bound hu (8*D)
  rw [mul_comm 8 D,pow_mul,mul_comm D 8] at ht
  obtain ⟨h1,h2⟩ := exp_close (i := i) hv hp hb hj
  change y^s ≤ exp u at h1
  change B^8*(exp u-y^s) ≤ exp u at h2
  change B^8*|y^s-trunc u (8*D)| ≤ B^2
  rw [← abs_of_nonneg (show 0 ≤ B^8 by positivity),← abs_mul,abs_le]
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ B^8 by positivity)
  have h4 := mul_le_mul_of_nonneg_left (trunc_le hu (8*D)) (show 0 ≤ B^8 by positivity)
  have h5 := pow_le_pow_left₀ (Real.exp_pos _).le he 2
  change B^8*(exp u-trunc u (8*D)) ≤ exp u^2 at ht
  constructor
  · nlinarith only [h2,h4,he,hB]
  · nlinarith only [h3,ht,h5]



theorem value_inj {v N p D S : ℕ} (hv : 0 < v) (hp : p^v ≤ 2^N)
    (hb : 2^(8*D)*(2^N-p^v) ≤ 2^N) (hd : 0 < D) (hs : 0 < S)
    {i j i' j' : ℕ} (hj : j*S ≤ v) (hj' : j'*S ≤ v)
    (hx : S*(i*v+j*N) ≤ v*D) (he : i*v+j*N = i'*v+j'*N) :
    2^i*p^j = 2^i'*p^j' := by
  have hnear (a b : ℕ) (hb' : b*S ≤ v) (he' : i*v+j*N = a*v+b*N) :
      ((2^a*p^b:ℕ):ℝ) ≤ exp (scale v 1*(↑(i*v+j*N):ℝ)) ∧
      exp (scale v 1*(↑(i*v+j*N):ℝ)) < ((2^a*p^b:ℕ):ℝ)+1 := by
    have h1 : b*1 ≤ v := (Nat.mul_le_mul_left b hs).trans hb'
    have hg : 1*(a*v+b*N) ≤ v*D := by
      rw [← he']; exact (Nat.mul_le_mul_right _ hs).trans hx
    rw [he']
    obtain ⟨hu,hu'⟩ := exp_close (i := a) hv hp hb h1
    rw [pow_one] at hu hu'
    refine ⟨hu,?_⟩
    have hpow : (2:ℝ)^D < (2^D:ℝ)^8 :=
      by simpa using pow_lt_pow_right₀ (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) hd.ne') (by decide : 1 < (8:ℕ))
    have ht := hu'.trans_lt ((exp_bound hv hg).trans_lt hpow)
    exact sub_lt_iff_lt_add'.mp ((mul_lt_mul_iff_right₀ (by positivity : 0 < ((2:ℝ)^D)^8)).mp
      (by rw [mul_one]; exact ht))
  obtain ⟨h1,h2⟩ := hnear i j hj rfl
  obtain ⟨h3,h4⟩ := hnear i' j' hj' he
  have hle : 2^i*p^j < 2^i'*p^j'+1 := by exact_mod_cast h1.trans_lt h4
  have hle' : 2^i'*p^j' < 2^i*p^j+1 := by exact_mod_cast h3.trans_lt h2
  omega



end
end PrimeCollision.RealGrid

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

end
end PrimeCollision.RealGrid

namespace PrimeCollision.RealGrid
open Finset Polynomial ZeroGrid
open scoped Polynomial.Bivariate
noncomputable section
variable {n m q I J : ℕ} {Z : ℕ × ℕ →+ ℕ} {f : ℚ[X][Y]}

def rect (I J : ℕ) := range I ×ˢ range J
def shift (I J : ℕ) (u : (ℕ × ℕ) × (ℕ × ℕ)) :=
  (u.2.1+I-u.1.1,u.2.2+J-u.1.2)

def rectZeros (n I J : ℕ) (Z : ℕ × ℕ →+ ℕ) (f : ℚ[X][Y]) :=
  (rect I J).filter fun i => f.evalEval (Z i : ℚ) (yy n i : ℚ) = 0

theorem mem_rect {i : ℕ × ℕ} : i ∈ rect I J ↔ i.1 < I ∧ i.2 < J := by simp [rect]

theorem shift_eq {u v : (ℕ × ℕ) × (ℕ × ℕ)} (hu : u.1 ∈ rect I J) (hv : v.1 ∈ rect I J)
    (he : shift I J u = shift I J v) : u.2 + v.1 = v.2 + u.1 := by
  rw [mem_rect] at hu hv
  simp only [shift,Prod.mk.injEq] at he
  ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> omega

theorem shift_coords {u v : (ℕ × ℕ) × (ℕ × ℕ)} (hn : 0 < n)
    (hu : u.1 ∈ rect I J) (hv : v.1 ∈ rect I J) (he : shift I J u = shift I J v) :
    (Z v.1 : ℚ) + ((Z u.2 : ℚ) - Z u.1) = Z v.2 ∧
    (yy n u.2 : ℚ) / yy n u.1 * yy n v.1 = yy n v.2 := by
  have hx := congrArg (Z) (shift_eq hu hv he)
  have hy := congrArg (yy n) (shift_eq hu hv he)
  rw [map_add,map_add] at hx
  rw [yy_add,yy_add] at hy
  constructor
  · have : (Z u.2 : ℚ) + Z v.1 = Z v.2 + (Z u.1 : ℚ) := by exact_mod_cast hx
    linarith only [this]
  · rw [div_mul_eq_mul_div,div_eq_iff (by exact_mod_cast (yy_pos hn u.1).ne')]
    exact_mod_cast hy

theorem rect_fiber_bound (hn : 0 < n) (hm : Set.InjOn Z (rect I J)) (hq : q.Prime) (hd : q ∣ n) (hq2 : ¬ q ∣ 2)
    (hf : Irreducible f) (hdeg : f.natDegree ≠ 0)
    {r s : ℕ} (hr : f.coeff r ≠ 0) (hs : f.coeff s ≠ 0) (hrs : r ≠ s) (c : ℕ × ℕ) :
    ((rectZeros n I J Z f).offDiag.filter fun u => shift I J u = c).card ≤ 2 * degX f * f.natDegree := by
  let F := (rectZeros n I J Z f).offDiag.filter fun u => shift I J u = c
  have hF (u) (hu : u ∈ F) : u.1 ∈ rect I J ∧ u.2 ∈ rect I J ∧ u.1 ≠ u.2 ∧ shift I J u = c := by
    obtain ⟨h,hc⟩ := mem_filter.mp hu
    obtain ⟨h₁,h₂,h₃⟩ := mem_offDiag.mp h
    exact ⟨(mem_filter.mp h₁).1,(mem_filter.mp h₂).1,h₃,hc⟩
  change F.card ≤ _
  rcases eq_empty_or_nonempty F with h|⟨u,hu⟩
  · simp [h]
  let a := (Z u.2 : ℚ) - Z u.1
  let b := (yy n u.2 : ℚ) / yy n u.1
  have hb : 0 < b := div_pos (by exact_mod_cast yy_pos hn _) (by exact_mod_cast yy_pos hn _)
  have hb1 : b ≠ 1 := by
    intro he
    have he1 := (div_eq_one_iff_eq (by exact_mod_cast (yy_pos hn u.1).ne')).mp he
    exact (hF u hu).2.2.1 (yy_inj hn hq hd hq2 (by exact_mod_cast he1.symm))
  let R := resultant f (translate a b f)
  have hR : R ≠ 0 := resultant_nonzero a hb hb1 hf hdeg hr hs hrs
  refine le_trans ?_ ((Multiset.toFinset_card_le R.roots).trans
    ((card_roots' _).trans (sylvester_bound a b f)))
  apply card_le_card_of_injOn (fun v => (Z v.1 : ℚ))
  · intro v hv
    obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp (mem_filter.mp hv).1
    obtain ⟨he₁,he₂⟩ := shift_coords (Z := Z) hn (hF u hu).1 (hF v hv).1
      ((hF u hu).2.2.2.trans (hF v hv).2.2.2.symm)
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hR).mpr
    apply resultant_root hdeg (mem_filter.mp h₁).2
    unfold a b
    rw [he₁,he₂]
    exact (mem_filter.mp h₂).2
  intro v hv w hw he
  have he' : v.1 = w.1 := hm (hF v hv).1 (hF w hw).1 (Nat.cast_injective (R := ℚ) he)
  have hsum := shift_eq (hF v hv).1 (hF w hw).1 ((hF v hv).2.2.2.trans (hF w hw).2.2.2.symm)
  rw [he'] at hsum
  exact Prod.ext he' (add_right_cancel hsum)


theorem rect_pair_bound (hIJ : I*J = m*m) (hn : 0 < n) (hm : Set.InjOn Z (rect I J)) (hq : q.Prime) (hd : q ∣ n) (hq2 : ¬ q ∣ 2)
    (hf : Irreducible f) (hdeg : f.natDegree ≠ 0)
    {r s : ℕ} (hr : f.coeff r ≠ 0) (hs : f.coeff s ≠ 0) (hrs : r ≠ s) :
    (rectZeros n I J Z f).card * (rectZeros n I J Z f).card - (rectZeros n I J Z f).card ≤
      8*m*m*degX f*f.natDegree := by
  have hm' : ∀ u ∈ (rectZeros n I J Z f).offDiag, shift I J u ∈ rect (2*I) (2*J) := by
    intro u hu
    obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp hu
    have := mem_rect.mp (mem_filter.mp h₂).1
    apply mem_rect.mpr
    unfold shift
    constructor <;> dsimp <;> omega
  have h := card_le_mul_card_image_of_maps_to hm' _ (fun c _ => rect_fiber_bound hn hm hq hd hq2
    hf hdeg hr hs hrs c)
  rw [offDiag_card,rect,card_product,card_range,card_range] at h
  exact h.trans_eq (by rw [mul_assoc 8 m m,← hIJ]; ring)

theorem rect_single_bound (hn : 0 < n) (hm : Set.InjOn Z (rect I J)) (hf : f ≠ 0)
    (h : ∀ j, f.coeff j ≠ 0 → j = f.natDegree) :
    (rectZeros n I J Z f).card ≤ degX f := by
  have hlead : f.coeff f.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have he : f = C (f.coeff f.natDegree)*Y^f.natDegree := by
    apply Polynomial.ext
    intro j
    rw [coeff_C_mul_X_pow]
    split
    · subst j; rfl
    · exact by_contra fun hj => ‹j ≠ f.natDegree› (h j hj)
  refine le_trans ?_ ((Multiset.toFinset_card_le (f.coeff f.natDegree).roots).trans
    ((card_roots' _).trans (degX_coeff f _)))
  apply card_le_card_of_injOn (fun i => (Z i : ℚ))
  · intro i hi
    have hi' := (mem_filter.mp hi).2
    rw [he,evalEval_mul,evalEval_C,evalEval_pow,evalEval_X] at hi'
    exact Multiset.mem_toFinset.mpr ((mem_roots hlead).mpr
      ((mul_eq_zero.mp hi').resolve_right (pow_ne_zero _ (by exact_mod_cast (yy_pos hn i).ne'))))
  intro i hi j hj heq
  exact hm (mem_filter.mp hi).1 (mem_filter.mp hj).1 (Nat.cast_injective (R := ℚ) heq)

theorem rect_irreducible_zeros (hIJ : I*J = m*m) (hn : 0 < n) (hm : Set.InjOn Z (rect I J)) (hq : q.Prime) (hd : q ∣ n)
    (hq2 : ¬ q ∣ 2) (hf : Irreducible f) {R : ℕ} (hr : 0 < R) :
    R*(rectZeros n I J Z f).card ≤ (2*m+R)*(degX f + R^2*f.natDegree) := by
  by_cases h : ∀ j, f.coeff j ≠ 0 → j = f.natDegree
  · exact Nat.mul_le_mul (by omega) ((rect_single_bound hn hm hf.ne_zero h).trans (by omega))
  push Not at h
  obtain ⟨j,hj,hj'⟩ := h
  have hdeg : 0 < f.natDegree := by
    have := le_of_not_gt (mt coeff_eq_zero_of_natDegree_lt hj)
    omega
  exact pair_arithmetic hdeg (rect_pair_bound hIJ hn hm hq hd hq2 hf hdeg.ne' hj
    (show f.coeff f.natDegree ≠ 0 from leadingCoeff_ne_zero.mpr hf.ne_zero) hj') hr



theorem rect_zero_bound (hIJ : I*J = m*m) (hn : 0 < n) (hm : Set.InjOn Z (rect I J)) (hq : q.Prime) (hd : q ∣ n)
    (hq2 : ¬ q ∣ 2) {R : ℕ} (hr : 0 < R) (f : ℚ[X][Y]) (hf : f ≠ 0) :
    R*(rectZeros n I J Z f).card ≤ (2*m+R)*(degX f + R^2*f.natDegree) := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ x hx =>
    have he : rectZeros n I J Z x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      exact (hx.map (evalEvalRingHom (Z i : ℚ) (yy n i : ℚ))).ne_zero (mem_filter.mp hi).2
    simp [he]
  | h₃ a p ha hp ih =>
    have hsub : rectZeros n I J Z (p*a) ⊆ rectZeros n I J Z p ∪ rectZeros n I J Z a := by
      intro i hi
      obtain ⟨hi,hz⟩ := mem_filter.mp hi
      rw [evalEval_mul,mul_eq_zero] at hz
      exact mem_union.mpr (hz.imp (fun h => mem_filter.mpr ⟨hi,h⟩) (fun h => mem_filter.mpr ⟨hi,h⟩))
    have hu := (card_le_card hsub).trans (card_union_le _ _)
    rw [degX_mul hp.ne_zero ha,natDegree_mul hp.ne_zero ha]
    have h₁ := rect_irreducible_zeros hIJ hn hm hq hd hq2 hp.irreducible hr
    have h₂ := ih ha
    exact (Nat.mul_le_mul_left R hu).trans (by rw [mul_add]; exact (Nat.add_le_add h₁ h₂).trans_eq (by ring))

theorem rect_grid_nonzero (hIJ : I*J = m*m) (hn : 0 < n) (hm : Set.InjOn Z (rect I J)) (hq : q.Prime) (hd : q ∣ n)
    (hq2 : ¬ q ∣ 2) {R : ℕ} (hr : 0 < R) (hf : f ≠ 0)
    (hbig : (2*m+R)*(degX f + R^2*f.natDegree) < R*(m*m)) :
    ∃ i ∈ rect I J, f.evalEval (Z i : ℚ) (yy n i : ℚ) ≠ 0 := by
  by_contra! h
  have he : rectZeros n I J Z f = rect I J := filter_true_of_mem h
  have hu := rect_zero_bound hIJ hn hm hq hd hq2 hr f hf
  rw [he,rect,card_product,card_range,card_range,hIJ] at hu
  exact hbig.not_ge hu





def abscissa (v N : ℕ) : ℕ × ℕ →+ ℕ where
  toFun i := i.1*v+i.2*N
  map_zero' := by simp
  map_add' i j := by simp only [Prod.fst_add,Prod.snd_add]; ring

theorem real_grid_contradiction {p v N D X S T R : ℕ}
    (hv : 0 < v) (hp : p^v ≤ 2^N) (hb : 2^(8*D)*(2^N-p^v) ≤ 2^N)
    (hX : 0 < X) (hx : X^T ≤ 2^D) (hs : S*X ≤ v*D) (hc : T*S ≤ 2^D)
    (hd : 0 < D) (ht : T ≤ D) (hlo : 100*D ≤ T*S)
    (hS : 0 < S) (hr : 0 < R) (hIJ : I*J = m*m) (hJ : J*S ≤ v)
    (hmax : I*v+J*N ≤ X) (hbig : (2*m+R)*(T+R^2*S) < R*(m*m))
    (hp' : 0 < p) (hq : q.Prime) (hqp : q ∣ p) (hq2 : ¬ q ∣ 2) : False := by
  let Z := abscissa v N
  have hlim (i : ℕ × ℕ) (hi : i ∈ rect I J) : i.2*S ≤ v ∧ i.1*v+i.2*N ≤ X := by
    obtain ⟨h1,h2⟩ := mem_rect.mp hi
    exact ⟨(Nat.mul_le_mul_right _ h2.le).trans hJ,
      (Nat.add_le_add (Nat.mul_le_mul_right _ h1.le) (Nat.mul_le_mul_right _ h2.le)).trans hmax⟩
  have hinj : Set.InjOn Z (rect I J) := by
    intro i hi j hj he
    obtain ⟨hi',hi''⟩ := hlim i hi
    exact yy_inj hp' hq hqp hq2 (value_inj hv hp hb hd hS hi' (hlim j hj).1
      ((Nat.mul_le_mul_left _ hi'').trans hs) he)
  obtain ⟨c,hc',hval⟩ := near_vanish hv hp hb hX hx hs hc hd ht hlo
  obtain ⟨i,hi,hi'⟩ := rect_grid_nonzero hIJ hp' hinj hq hqp hq2 hr (bpoly_nonzero hc')
    ((Nat.mul_le_mul_left _ (Nat.add_le_add (bpoly_X c)
      (Nat.mul_le_mul_left _ (bpoly_Y c)))).trans_lt hbig)
  apply hi'
  rw [bpoly_eval]
  have hzero : ZeroGrid.polyVal c (Z i) (yy p i) = 0 := hval i.1 i.2 (hlim i hi).1 (hlim i hi).2
  rw [hzero,Int.cast_zero]

end
end PrimeCollision.RealGrid

namespace PrimeCollision.RealGrid

theorem ratio_ceil {v N : ℕ} (hv : 0 < v) (hn : v ≤ N) :
    ∃ b : ℕ, 0 < b ∧ N ≤ v*b^2 ∧ v*b^2 ≤ 4*N := by
  let a := Nat.sqrt (N/v)
  refine ⟨a+1,by omega,?_,?_⟩
  · apply le_of_lt
    rw [mul_comm v,← Nat.div_lt_iff_lt_mul hv,sq]
    exact Nat.lt_succ_sqrt _
  have he : a*a ≤ N/v := Nat.sqrt_le _
  have hd := (Nat.mul_le_mul_right v he).trans (Nat.div_mul_le_self _ _)
  have ha : 0 < a := Nat.sqrt_pos.mpr (Nat.div_pos hn hv)
  have hu : (a+1)^2 ≤ 4*(a*a) := by nlinarith
  nlinarith only [Nat.mul_le_mul_left v hu,hd]

theorem upper_exp {D : ℕ} (hd : 16 ≤ D) : 128*D ≤ 2^D := by
  induction D,hd using Nat.le_induction with
  | base => decide
  | succ d h ih => rw [pow_succ]; omega

theorem large_grid {m R S T : ℕ} (hs : 0 < S) (hr : 0 < R)
    (hm : m = 6*S*R) (ht : T = R^2*S) :
    (2*m+R)*(T+R^2*S) < R*(m*m) := by
  rw [hm,ht]
  have h : 0 < S*R^3 := by positivity
  have hu := Nat.mul_le_mul_left (S*R^3) (show 1 ≤ S from hs)
  nlinarith only [h,hu]

theorem fit_close {v N b L D : ℕ} (hv : 2^40*L^2 ≤ v) (_hl : 2 ≤ L)
    (hb : v*b^2 ≤ 4*N) (hb' : 0 < b) (hd : D = 2^33*b^2*L^2) : 8*D+L ≤ N := by
  rw [hd]
  have h1 := (Nat.mul_le_mul_right (b^2) hv).trans hb
  have h2 : L ≤ L^2*b^2 := (Nat.le_self_pow (by decide) L).trans
    (Nat.le_mul_of_pos_right _ (by positivity))
  nlinarith only [h1,h2]

theorem fit_abscissa {v N b L I J : ℕ} (hl : 2 ≤ L) (hnL : N ≤ 2^L)
    (hb : v*b^2 ≤ 4*N) (hj : J ≤ N) (hi : I = b^2*J) :
    2*I*v ≤ 2^(4*L) := by
  have hu : 2*I*v ≤ 8*N^2 := by
    rw [hi]
    nlinarith only [Nat.mul_le_mul_right J hb,Nat.mul_le_mul_right N hj]
  refine hu.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnL 2)).trans ?_)
  rw [← pow_mul,show (8:ℕ) = 2^3 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)


set_option maxHeartbeats 800000 in
theorem near_power {v N p q L : ℕ} (hl : 2 ≤ L) (hnL : N ≤ 2^L)
    (hp : 2 ≤ p) (hq : q.Prime) (hqp : q ∣ p) (hq2 : ¬ q ∣ 2)
    (h : p^v ≤ 2^N) (hb : 2^N-p^v ≤ 2^L) :
    v < 2^40*L^2 := by
  by_contra! hv
  have hv' : 0 < v := lt_of_lt_of_le (by positivity) hv
  have hvn := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((Nat.pow_le_pow_left hp v).trans h)
  obtain ⟨b,hb',hlo,hhi⟩ := ratio_ceil hv' hvn
  let S := 512*L
  let R := 2048*b
  let T := R^2*S
  let J := 12288*S
  let I := b^2*J
  let m := b*J
  let D := 32768*b^2*S^2
  let X := 2*I*v
  have hS : 0 < S := by unfold S; positivity
  have hJ : 0 < J := by unfold J; positivity
  have hI : 0 < I := by unfold I; positivity
  have hR : 0 < R := by unfold R; positivity
  have hT : 0 < T := by unfold T; positivity
  have hD : 0 < D := by unfold D; positivity
  have hX : 0 < X := by unfold X; positivity
  have hJS : J*S ≤ v := by
    unfold J S
    nlinarith only [hv,sq_nonneg L]
  have hJN := ((Nat.le_mul_of_pos_right J hS).trans hJS).trans hvn
  have hD' : D = 4*L*T := by unfold D T R S; ring
  have hfit := fit_close hv hl hhi hb' (show D = 2^33*b^2*L^2 by unfold D S; ring)
  have hcost : 2^(8*D)*(2^N-p^v) ≤ 2^N :=
    (Nat.mul_le_mul_left _ hb).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hfit)
  have hxt : X^T ≤ 2^D := by
    rw [hD',pow_mul 2 (4*L)]
    exact Nat.pow_le_pow_left (fit_abscissa hl hnL hhi hJN rfl) _
  have hsx : S*X ≤ v*D := by
    unfold X I J D
    nlinarith only [show 0 ≤ b^2*S^2*v by positivity]
  have hts : T*S = 128*D := by unfold T R D; ring
  have hD16 : 16 ≤ D := by
    unfold D
    have := Nat.one_le_pow 2 b hb'
    have := Nat.one_le_pow 2 S hS
    nlinarith only [Nat.mul_le_mul (Nat.one_le_pow 2 b hb') (Nat.one_le_pow 2 S hS)]
  have htl : T ≤ D := by rw [hD']; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hmax : I*v+J*N ≤ X := by unfold X I; nlinarith only [Nat.mul_le_mul_left J hlo]
  have hbig := large_grid hS hR (show m = 6*S*R by unfold m J R; ring) (show T = R^2*S by rfl)
  exact real_grid_contradiction hv' h hcost hX hxt hsx (hts.trans_le (upper_exp hD16))
    hD htl (by omega) hS hR (show I*J=m*m by unfold I m; ring) hJS hmax hbig
    (by omega) hq hqp hq2

end PrimeCollision.RealGrid

namespace PrimeCollision
open Finset OMA.S_oeis_a242292

theorem separated_power {a n y v L q : ℕ} (hl : 2 ≤ L) (hnL : n ≤ 2^L)
    (hy : 2 ≤ y) (hq : q.Prime) (hqp : q ∣ y) (hq2 : ¬ q ∣ 2)
    (h : 2^n-n = 2^a*y^v) :
    v < 2^40*L^2 := by
  have ha : a ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_mul_of_pos_right (2^a) (by positivity : 0 < y^v)).trans
      (h.symm.trans_le (Nat.sub_le _ _)))
  have he : 2^a*2^(n-a) = 2^n := by rw [← pow_add,Nat.add_sub_of_le ha]
  have hu : y^v ≤ 2^(n-a) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^a)
    rw [he,← h]
    exact Nat.sub_le _ _
  have hb : 2^(n-a) - y^v ≤ n := by
    apply (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^a)).trans
    rw [Nat.mul_sub,he,← h,Nat.sub_sub_self Nat.lt_two_pow_self.le]
  exact RealGrid.near_power hl ((Nat.sub_le n a).trans hnL) hy hq hqp hq2 hu (hb.trans hnL)

theorem two_odd_decomposition {z p : ℕ} (hz : z ≠ 0) (he : z.primeFactors.erase 2 = {p}) :
    z = 2^(z.factorization 2)*p^(oddCount z) := by
  unfold oddCount
  rw [he,sum_singleton]
  have h := Nat.prod_primeFactors_pow_factorization hz
  by_cases h2 : 2 ∈ z.primeFactors
  · rw [← mul_prod_erase _ _ h2,he,prod_singleton] at h
    exact h
  · have h0 : z.factorization 2 = 0 := by
      by_contra hn
      exact h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
        (Nat.prime_two.dvd_iff_one_le_factorization hz).mpr (by omega),hz⟩)
    rw [erase_eq_of_notMem h2] at he
    rw [he,prod_singleton] at h
    rwa [h0,pow_zero,one_mul]

theorem one_odd_count {n L : ℕ} (hl : 2 ≤ L) (hnL : n ≤ 2^L)
    (hc : ((2^n-n).primeFactors.erase 2).card ≤ 1) :
    oddCount (2^n-n) ≤ 2^40*L^2 := by
  rcases Nat.eq_zero_or_pos ((2^n-n).primeFactors.erase 2).card with he|he
  · simp [oddCount,card_eq_zero.mp he]
  obtain ⟨p,hp⟩ := card_eq_one.mp (show ((2^n-n).primeFactors.erase 2).card = 1 by omega)
  have hmem : p ∈ (2^n-n).primeFactors.erase 2 := hp.symm ▸ mem_singleton_self _
  obtain ⟨hp2,hp'⟩ := mem_erase.mp hmem
  have hpr := Nat.prime_of_mem_primeFactors hp'
  have hh : ¬ p ∣ 2 := fun hd => hp2 ((Nat.prime_two.dvd_iff_eq hpr.ne_one).mp hd).symm
  exact (separated_power hl hnL hpr.two_le hpr (dvd_refl p) hh
    (two_odd_decomposition (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne' hp)).le



theorem fifth_log {l : ℕ} (hl : 128 ≤ l) : 2^85 * (l+1)^5 < 2^l := by
  induction l,hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    have h := Nat.pow_le_pow_left (by omega : 128*(l+1+1) ≤ 129*(l+1)) 5
    rw [mul_pow 128,mul_pow 129] at h
    have h2 := (h.trans (Nat.mul_le_mul_right _ (by decide : 129^5 ≤ 128^5*2)))
    apply Nat.lt_of_mul_lt_mul_left (a := 128^5)
    rw [pow_succ 2 l]
    nlinarith only [Nat.mul_le_mul_left (2^85) h2,ih]

theorem count_large {L : ℕ} (hl : 2 ≤ L) :
    (16*(2^40*L^2)^2+4)*L + 4*(2^40*L^2)+4 ≤ 2^85*L^5 := by
  have hh := Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 2 ≤ 5)
  have h1 : L ≤ L^2 := Nat.le_self_pow (by decide) _
  nlinarith only [h1,hh,hl]

theorem primitive_of_one_odd (hc : okRelations = true) {n : ℕ}
    (hn : 2^128 ≤ n) (h : ((2^n-n).primeFactors.erase 2).card ≤ 1) :
    ∃ p : ℕ, Prim n p := by
  have hn' : 0 < n := lt_of_lt_of_le (by decide) hn
  let L := Nat.log 2 n+1
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have hl : 2 ≤ L := by unfold L; omega
  have hnL : n ≤ 2^L := (Nat.lt_pow_succ_log_self (by decide) _).le
  by_contra hbad
  have hu := growing_bound hc hn' hnL (by positivity) (one_odd_count hl hnL h) hbad
  exact ((hu.trans (count_large hl)).trans_lt (fifth_log hlog)).not_ge (Nat.pow_log_le_self _ hn'.ne')

end PrimeCollision

namespace PrimeCollision.TranslateDet
open Polynomial Finset Matrix
noncomputable section

variable {R : Type} [CommRing R] [IsDomain R] [DecidableEq R] {S T : ℕ}

def nz (f : R[X]) := if f = 0 then (1:R[X]) else f

theorem nz_ne (f : R[X]) : nz f ≠ 0 := by
  unfold nz
  split <;> simp [*]

omit [IsDomain R] in
theorem nz_degree (f : R[X]) : (nz f).natDegree = f.natDegree := by
  unfold nz
  split <;> simp [*]

def column (F : Fin S → R[X]) (a b : Fin S → R) : Matrix (Fin S) (Fin S) R[X] :=
  Matrix.of fun i j => C (b i^j.val) * taylor (a i) (nz (F j))

theorem entry_degree (F : Fin S → R[X]) (a b : Fin S → R) (hb : ∀ i, b i ≠ 0)
    (i j : Fin S) :
    (column F a b i j).natDegree = (F j).natDegree := by
  rw [column,Matrix.of_apply,natDegree_C_mul (pow_ne_zero _ (hb i)),natDegree_taylor,nz_degree]

theorem entry_lead (F : Fin S → R[X]) (a b : Fin S → R) (i j : Fin S) :
    (column F a b i j).leadingCoeff = (nz (F j)).leadingCoeff * vandermonde b i j := by
  rw [column,Matrix.of_apply,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_taylor,vandermonde_apply,mul_comm]

theorem entry_ne (F : Fin S → R[X]) (a b : Fin S → R) (hb : ∀ i, b i ≠ 0)
    (i j : Fin S) : column F a b i j ≠ 0 := by
  rw [← leadingCoeff_ne_zero,entry_lead,vandermonde_apply]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr (nz_ne _)) (pow_ne_zero _ (hb i))

theorem column_top (F : Fin S → R[X]) (a b : Fin S → R) (hb : ∀ i, b i ≠ 0) :
    (column F a b).det.coeff (∑ j, (F j).natDegree) =
      (∏ j, (nz (F j)).leadingCoeff) * (vandermonde b).det := by
  rw [← det_mul_row,det_apply,det_apply,finsetSum_coeff]
  apply sum_congr rfl
  intro σ _
  rw [coeff_smul]
  have he : (∏ j, column F a b (σ j) j).natDegree = ∑ j, (F j).natDegree := by
    rw [natDegree_prod _ _ (fun j _ => entry_ne _ _ _ hb _ _)]
    simp only [entry_degree F a b hb]
  rw [← he,← leadingCoeff,leadingCoeff_prod]
  simp only [entry_lead,Matrix.of_apply]

theorem column_nonzero (F : Fin S → R[X]) (a b : Fin S → R) (hb : ∀ i, b i ≠ 0)
    (hinj : Function.Injective b) : (column F a b).det ≠ 0 := by
  intro he
  have h := column_top F a b hb
  rw [he,coeff_zero] at h
  exact mul_ne_zero (prod_ne_zero_iff.mpr (fun i _ => leadingCoeff_ne_zero.mpr (nz_ne _)))
    (det_vandermonde_ne_zero_iff.mpr hinj) h.symm

omit [IsDomain R] [DecidableEq R] in
theorem det_degree (M : Matrix (Fin S) (Fin S) R[X])
    (hb : ∀ i j, (M i j).natDegree ≤ T) : M.det.natDegree ≤ S*T := by
  rw [det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  exact (sum_le_card_nsmul _ _ T (fun i _ => hb (σ i) i)).trans_eq (by simp)



omit [IsDomain R] [DecidableEq R] in
theorem eval_shift (φ : R →+* ℚ) (a : R) (u : ℚ) (f : R[X]) :
    eval₂ φ u (taylor a f) = eval₂ φ (u+φ a) f := by
  rw [taylor_apply,eval₂_eq_eval_map,eval₂_eq_eval_map,map_comp,eval_comp]
  simp

omit [IsDomain R] in
theorem column_root (φ : R →+* ℚ) (F : Fin S → R[X]) (a b : Fin S → R)
    (x y : ℚ) (hy : y ≠ 0) (hne : ∃ j, F j ≠ 0)
    (he : ∀ i, ∑ j : Fin S, eval₂ φ (x+φ (a i)) (F j) * (φ (b i)*y)^j.val = 0) :
    eval₂ φ x (column F a b).det = 0 := by
  let v (j : Fin S) := if F j = 0 then (0:ℚ) else y^j.val
  have hv : v ≠ 0 := by
    obtain ⟨j,hj⟩ := hne
    intro h
    have h0 := congrFun h j
    exact (pow_ne_zero _ hy) (by simpa [v,hj] using h0 : y^j.val = 0)
  let ψ := eval₂RingHom φ x
  change ψ _ = _
  rw [RingHom.map_det]
  by_contra h
  apply hv
  apply Matrix.eq_zero_of_mulVec_eq_zero h
  funext i
  change ∑ j, ψ (column F a b i j) * v j = 0
  rw [← he i]
  apply sum_congr rfl
  intro j _
  rw [column,Matrix.of_apply,map_mul]
  by_cases hj : F j = 0
  · simp [hj,v]
  simp only [v,nz,if_neg hj,ψ,coe_eval₂RingHom,eval₂_C,eval_shift,map_pow,mul_pow]
  ring



end
end PrimeCollision.TranslateDet

namespace PrimeCollision.Plane
open Polynomial Finset ZeroGrid
open scoped Polynomial.Bivariate
noncomputable section
variable {f g : ℚ[X][Y]}

theorem degX_iff {A : ℕ} : degX f ≤ A ↔ ∀ i, (f.coeff i).natDegree ≤ A := by
  refine ⟨fun h i => (degX_coeff _ _).trans h,fun h => ?_⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  apply Polynomial.ext
  intro i
  rw [coeff_swap,coeff_zero]
  exact coeff_eq_zero_of_natDegree_lt ((h i).trans_lt hj)

theorem swap_eval (x y : ℚ) (f : ℚ[X][Y]) :
    (Bivariate.swap f).evalEval x y = f.evalEval y x := by
  rw [← coe_aevalAeval_eq_evalEval,Bivariate.aevalAeval_swap,coe_aevalAeval_eq_evalEval]

theorem taylor_eval₂ (u : ℚ[X]) (x y : ℚ) (f : ℚ[X][Y]) :
    (taylor u f).evalEval x y = f.evalEval x (y+u.eval x) := by
  rw [← eval₂_evalRingHom]
  exact TranslateDet.eval_shift (evalRingHom x) _ _ _

theorem degX_taylor (f : ℚ[X][Y]) (u : ℚ[X]) :
    degX (taylor u f) ≤ degX f + f.natDegree * u.natDegree := by
  unfold degX
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow]
  rw [map_sum,map_sum]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [taylor_mul,taylor_C,taylor_X_pow,map_mul,Bivariate.swap_C,map_pow,map_add,
    Bivariate.swap_Y,Bivariate.swap_C]
  apply natDegree_mul_le.trans
  apply Nat.add_le_add
  · exact natDegree_map_le.trans (degX_coeff f i)
  rw [natDegree_pow]
  apply Nat.mul_le_mul hi'
  apply (natDegree_add_le _ _).trans
  exact max_le (by simp) natDegree_map_le

def tx (a : ℚ[X]) (f : ℚ[X][Y]) := Bivariate.swap (taylor a (Bivariate.swap f))

theorem tx_eval (x y : ℚ) (a : ℚ[X]) (f : ℚ[X][Y]) :
    (tx a f).evalEval x y = f.evalEval (x+a.eval y) y := by
  rw [tx,swap_eval,taylor_eval₂,swap_eval]

theorem tx_X (a : ℚ[X]) (f : ℚ[X][Y]) : degX (tx a f) = degX f := by
  rw [tx,degX,Bivariate.swap_swap_apply,natDegree_taylor]; rfl

theorem tx_Y (a : ℚ[X]) (f : ℚ[X][Y]) :
    (tx a f).natDegree ≤ f.natDegree + degX f * a.natDegree := by
  have h := degX_taylor (Bivariate.swap f) a
  unfold degX at h
  rw [Bivariate.swap_swap_apply] at h
  exact h

def move (a b : ℚ) (f : ℚ[X][Y]) := taylor (C b) (tx (C a) f)

theorem move_eval (x y a b : ℚ) (f : ℚ[X][Y]) :
    (move a b f).evalEval x y = f.evalEval (x+a) (y+b) := by
  rw [move,taylor_eval₂,tx_eval,eval_C,eval_C]

theorem move_X (a b : ℚ) (f : ℚ[X][Y]) : degX (move a b f) ≤ degX f := by
  apply (degX_taylor _ _).trans
  rw [natDegree_C,tx_X,mul_zero,add_zero]

theorem move_Y (a b : ℚ) (f : ℚ[X][Y]) : (move a b f).natDegree ≤ f.natDegree := by
  rw [move,natDegree_taylor]
  simpa using tx_Y (C a) f



theorem line_eval (u w : ℚ[X]) (f : ℚ[X][Y]) (t : ℚ) :
    (f.aevalAeval u w).eval t = f.evalEval (u.eval t) (w.eval t) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add,eval_add,hf,hg,evalEval_add]
  | monomial n p =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aevalAeval_C,aevalAeval_Y,
      eval_mul,eval_pow,evalEval_mul,evalEval_pow,evalEval_C,evalEval_X]
    rw [aeval_def,algebraMap_eq,← comp,eval_comp]

theorem line_zero {a b x y : ℚ} (hd : f ∣ move a b f) (he : f.evalEval x y = 0) (t : ℚ) :
    f.evalEval (x+t*a) (y+t*b) = 0 := by
  have hu (i : ℕ) : f.evalEval (x+i*a) (y+i*b) = 0 := by
    induction i with
    | zero => simpa using he
    | succ i ih =>
      have h := evalEval_dvd (x+i*a) (y+i*b) hd
      rw [ih,zero_dvd_iff,move_eval] at h
      push_cast
      rw [add_mul,add_mul,one_mul,one_mul,← add_assoc,← add_assoc]
      exact h
  let g := f.aevalAeval (C x + X*C a) (C y + X*C b)
  have hg (r : ℚ) : g.eval r = f.evalEval (x+r*a) (y+r*b) := by
    simp only [g,line_eval,eval_add,eval_mul,eval_C,eval_X]
  have hz : g = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
    rintro _ ⟨i,rfl⟩
    exact (hg i).trans (hu i)
  rw [← hg,hz,eval_zero]

theorem section_ne (hf : f ≠ 0) :
    ∃ x : ℚ, f.map (evalRingHom x) ≠ 0 := by
  by_contra! h
  apply hf
  apply Polynomial.ext
  intro i
  apply Polynomial.funext
  intro x
  have he := congrArg (fun g : ℚ[X] => g.coeff i) (h x)
  simp only [coeff_map,coe_evalRingHom,coeff_zero] at he
  rw [coeff_zero,eval_zero]
  exact he


theorem move_degree (a b : ℚ) (f : ℚ[X][Y]) :
    (resultant f (move a b f)).natDegree ≤ 2 * degX f * f.natDegree := by
  let g := move a b f
  have hentry : ∀ i j, ((sylvester f g f.natDegree g.natDegree) i j).natDegree ≤ degX f := by
    intro i j
    induction j using Fin.addCases
    · rw [sylvester, Matrix.of_apply, Fin.addCases_left]
      split
      · exact (degX_coeff g _).trans (move_X a b f)
      · simp
    · rw [sylvester, Matrix.of_apply, Fin.addCases_right]
      split
      · exact degX_coeff _ _
      · simp
  rw [resultant,Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  refine (sum_le_sum (fun i _ => hentry (σ i) i)).trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  nlinarith only [Nat.mul_le_mul_right (degX f) (move_Y a b f)]


theorem move_nonzero (a b : ℚ) (hf : Irreducible f) (hdeg : f.natDegree ≠ 0)
    (hnd : ¬ f ∣ move a b f) : resultant f (move a b f) ≠ 0 := by
  let K := FractionRing ℚ[X]
  let φ := algebraMap ℚ[X] K
  have hφ := IsFractionRing.injective ℚ[X] K
  have hp := hf.isPrimitive hdeg
  have hir : Irreducible (f.map φ) :=
    (hp.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hf
  have hc : IsCoprime (f.map φ) ((move a b f).map φ) :=
    hir.coprime_iff_not_dvd.mpr (mt (hp.dvd_iff_fraction_map_dvd_fraction_map K).mpr hnd)
  have h := resultant_ne_zero _ _ hc
  rw [natDegree_map_eq_of_injective hφ,natDegree_map_eq_of_injective hφ,resultant_map_map] at h
  exact fun e => h (by rw [e,map_zero])


theorem move_root {x y a b : ℚ} {f : ℚ[X][Y]} (hdeg : f.natDegree ≠ 0)
    (hf : f.evalEval x y = 0) (hg : f.evalEval (x+a) (y+b) = 0) :
    (resultant f (move a b f)).IsRoot x := by
  obtain ⟨p,q,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant f (move a b f)
    le_rfl le_rfl (Or.inl hdeg)
  have h := congrArg (evalEval x y) he
  rw [evalEval_add,evalEval_mul,evalEval_mul,move_eval,hf,hg,evalEval_C,zero_mul,
    zero_mul,zero_add] at h
  exact h.symm



end
end PrimeCollision.Plane

namespace PrimeCollision.Plane
open Polynomial Finset ZeroGrid
open scoped Polynomial.Bivariate
noncomputable section

abbrev Point := ℚ × ℚ
def delta (u : Point × Point) := u.2 - u.1
def sol (P : Finset Point) (f : ℚ[X][Y]) :=
  P.filter fun t => f.evalEval t.1 t.2 = 0

structure Thin (P : Finset Point) (H : ℕ) : Prop where
  inj : Set.InjOn (fun t : Point => t.1) ↑P
  lines : ∀ a b : ℚ, (P.filter fun t => t.2 = a*t.1+b).card ≤ H
  few : (P.offDiag.image delta).card ≤ 8*P.card
  big : 128*H^2 ≤ P.card

variable {P : Finset Point} {H : ℕ} {f : ℚ[X][Y]}

theorem invariant_count (ht : Thin P H) (hf : f ≠ 0)
    {a b : ℚ} (ha : a ≠ 0) (hd : f ∣ move a b f) :
    (sol P f).card ≤ H*f.natDegree := by
  obtain ⟨x,hx⟩ := section_ne hf
  let φ (t : Point) := t.2+(x-t.1)/a*b
  let g := f.map (evalRingHom x)
  have him : ∀ t ∈ sol P f, φ t ∈ g.roots.toFinset := by
    intro t ht
    have h := line_zero hd (mem_filter.mp ht).2 ((x-t.1)/a)
    rw [div_mul_cancel₀ _ ha,add_sub_cancel] at h
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hx).mpr
    unfold IsRoot
    rw [← eval₂_eq_eval_map,eval₂_evalRingHom]
    exact h
  apply le_trans _ (Nat.mul_le_mul_left H ((Multiset.toFinset_card_le g.roots).trans
    ((card_roots' _).trans natDegree_map_le)))
  apply card_le_mul_card_image_of_maps_to him
  intro y _
  apply le_trans _ (ht.lines (b/a) (y-x/a*b))
  apply card_le_card
  intro t ht
  obtain ⟨h1,h2⟩ := mem_filter.mp ht
  apply mem_filter.mpr
  refine ⟨(mem_filter.mp h1).1,?_⟩
  rw [← h2]
  unfold φ
  ring

theorem const_count (ht : Thin P H) (hf : f ≠ 0) (hd : f.natDegree = 0) :
    (sol P f).card ≤ degX f := by
  have h0 := eq_C_of_natDegree_eq_zero hd
  have hn : f.coeff 0 ≠ 0 := fun e => hf (h0.trans (by rw [e,map_zero]))
  refine le_trans ?_ ((Multiset.toFinset_card_le (f.coeff 0).roots).trans
    ((card_roots' _).trans (degX_coeff f _)))
  apply card_le_card_of_injOn Prod.fst
  · intro t h
    have he := (mem_filter.mp h).2
    rw [h0,evalEval_C] at he
    exact Multiset.mem_toFinset.mpr ((mem_roots hn).mpr he)
  intro t ht' u hu he
  exact ht.inj (mem_filter.mp ht').1 (mem_filter.mp hu).1 he

theorem moved_fiber (ht : Thin P H) (hf : Irreducible f) (hdeg : f.natDegree ≠ 0)
    (hnd : ∀ a b : ℚ, a ≠ 0 → ¬ f ∣ move a b f) (c : Point) :
    ((sol P f).offDiag.filter fun u => delta u = c).card ≤ 2*degX f*f.natDegree := by
  let S := (sol P f).offDiag.filter fun u => delta u = c
  have info (u) (hu : u ∈ S) : u.1 ∈ P ∧ u.2 ∈ P ∧ u.1 ≠ u.2 ∧ u.2 = u.1+c := by
    obtain ⟨h,hc⟩ := mem_filter.mp hu
    obtain ⟨h1,h2,h3⟩ := mem_offDiag.mp h
    exact ⟨(mem_filter.mp h1).1,(mem_filter.mp h2).1,h3,by rw [← hc,delta,add_sub_cancel]⟩
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with he|⟨u,hu⟩
  · simp [he]
  have ha : c.1 ≠ 0 := by
    obtain ⟨h1,h2,h3,h4⟩ := info u hu
    intro he
    exact h3 (ht.inj h1 h2 (by simp only [h4,Prod.fst_add,he,add_zero]))
  let g := resultant f (move c.1 c.2 f)
  have hne : g ≠ 0 := move_nonzero _ _ hf hdeg (hnd _ _ ha)
  refine le_trans ?_ ((Multiset.toFinset_card_le g.roots).trans
    ((card_roots' _).trans (move_degree c.1 c.2 f)))
  apply card_le_card_of_injOn (fun u => u.1.1)
  · intro v hv
    obtain ⟨h1,h2,_⟩ := mem_offDiag.mp (mem_filter.mp hv).1
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hne).mpr
    apply move_root hdeg (mem_filter.mp h1).2
    have he := (mem_filter.mp h2).2
    rw [(info v hv).2.2.2] at he
    exact he
  intro v hv w hw he
  have he' := ht.inj (info v hv).1 (info w hw).1 he
  exact Prod.ext he' (by rw [(info v hv).2.2.2,(info w hw).2.2.2,he'])


theorem count_arith {A B p m H : ℕ} (ha : 0 < B) (hp : 128*H^2 ≤ p)
    (hm : m ≤ p) (hh : m*m-m ≤ 16*A*B*p) :
    H*m ≤ (A+B)*p := by
  have h1 : m^2 ≤ 17*(A+B)^2*p := by
    have h0 : 1 ≤ (A+B)^2 := Nat.one_le_pow _ _ (by omega)
    nlinarith only [Nat.sub_le_iff_le_add.mp hh,hm,Nat.mul_le_mul_right p h0,Nat.mul_le_mul_right p
      (show A*B ≤ (A+B)^2 by nlinarith)]
  apply le_of_not_gt
  intro he
  have hs := Nat.pow_lt_pow_left he (by decide : (2:ℕ) ≠ 0)
  nlinarith only [hs,Nat.mul_le_mul_left (H^2) h1,Nat.mul_le_mul_right ((A+B)^2*p) hp,
    Nat.zero_le (H^2*(A+B)^2*p)]

theorem irred_count (ht : Thin P H) (hf : Irreducible f) :
    H*(sol P f).card ≤ (degX f+f.natDegree)*P.card := by
  have hp : H ≤ P.card := by have := ht.big; nlinarith [Nat.le_self_pow (by decide : 2 ≠ (0:ℕ)) H]
  rcases Nat.eq_zero_or_pos f.natDegree with hdeg|hdeg
  · rw [hdeg,add_zero,mul_comm]
    exact Nat.mul_le_mul (const_count ht hf.ne_zero hdeg) hp
  by_cases hnd : ∀ a b : ℚ, a ≠ 0 → ¬ f ∣ move a b f
  · apply count_arith hdeg ht.big (card_le_card (filter_subset _ _))
    have him : ∀ u ∈ (sol P f).offDiag, delta u ∈ P.offDiag.image delta := by
      intro u hu
      obtain ⟨h₁,h₂,h₃⟩ := mem_offDiag.mp hu
      exact mem_image.mpr ⟨u,mem_offDiag.mpr
        ⟨(mem_filter.mp h₁).1,(mem_filter.mp h₂).1,h₃⟩,rfl⟩
    have he := card_le_mul_card_image_of_maps_to him _
      (fun c _ => moved_fiber ht hf hdeg.ne' hnd c)
    rw [offDiag_card] at he
    exact (he.trans (Nat.mul_le_mul_left _ ht.few)).trans_eq (by ring)
  push Not at hnd
  obtain ⟨a,b,ha,hd⟩ := hnd
  apply (Nat.mul_le_mul_left H (invariant_count ht hf.ne_zero ha hd)).trans
  have hu : H^2 ≤ P.card := by have := ht.big; omega
  nlinarith only [Nat.mul_le_mul_right f.natDegree hu,Nat.zero_le (degX f*P.card)]



theorem all_count (ht : Thin P H) (f : ℚ[X][Y]) (hf : f ≠ 0) :
    H*(sol P f).card ≤ (degX f+f.natDegree)*P.card := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ x hx =>
    have he : sol P x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      exact (hx.map (evalEvalRingHom i.1 i.2)).ne_zero (mem_filter.mp hi).2
    simp [he]
  | h₃ a p ha hp ih =>
    have hsub : sol P (p*a) ⊆ sol P p ∪ sol P a := by
      intro i hi
      obtain ⟨hi,hz⟩ := mem_filter.mp hi
      rw [evalEval_mul,mul_eq_zero] at hz
      exact mem_union.mpr (hz.imp (fun h => mem_filter.mpr ⟨hi,h⟩) (fun h => mem_filter.mpr ⟨hi,h⟩))
    have hu := (card_le_card hsub).trans (card_union_le _ _)
    rw [degX_mul hp.ne_zero ha,natDegree_mul hp.ne_zero ha]
    exact (Nat.mul_le_mul_left H hu).trans (by
      rw [mul_add]
      exact (Nat.add_le_add (irred_count ht hp.irreducible) (ih ha)).trans_eq (by ring))

theorem find_line {P : Finset Point} (hinj : Set.InjOn (fun t : Point => t.1) ↑P)
    (hfew : (P.offDiag.image delta).card ≤ 8*P.card) (hbig : 128*H^2 ≤ P.card)
    (hf : f ≠ 0) (hdeg : degX f + f.natDegree < H)
    (hz : ∀ t ∈ P, f.evalEval t.1 t.2 = 0) :
    ∃ a b : ℚ, H < (P.filter fun t => t.2 = a*t.1+b).card := by
  by_contra! h
  have ht : Thin P H := ⟨hinj,h,hfew,hbig⟩
  have hh := all_count ht f hf
  have he : sol P f = P := filter_true_of_mem hz
  rw [he] at hh
  have hH : 0 < H := by omega
  exact (Nat.mul_lt_mul_of_pos_right hdeg (lt_of_lt_of_le (by positivity) hbig)).not_ge hh

end
end PrimeCollision.Plane

namespace PrimeCollision.Plane
open Polynomial Finset ZeroGrid
open scoped Polynomial.Bivariate
noncomputable section

def shear (c : ℚ) (t : Point) : Point := (t.1+c*t.2,t.2)

theorem shear_exists (P : Finset Point) :
    ∃ c : ℚ, Set.InjOn (fun t : Point => t.1) ↑(P.image (shear c)) := by
  let S := (P ×ˢ P).image (fun t => (t.2.1-t.1.1)/(t.1.2-t.2.2))
  obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset S
  refine ⟨c,?_⟩
  intro s hs t ht he
  obtain ⟨s,hs1,rfl⟩ := mem_image.mp hs
  obtain ⟨t,ht1,rfl⟩ := mem_image.mp ht
  simp only [shear] at he
  apply Prod.ext he
  change s.2 = t.2
  by_contra h
  apply hc
  exact mem_image.mpr ⟨(s,t),mem_product.mpr ⟨hs1,ht1⟩,
    (div_eq_iff (sub_ne_zero.mpr h)).mpr (by linarith only [he])⟩

theorem shear_inj (c : ℚ) : Function.Injective (shear c) := by
  intro s t h
  simp only [shear,Prod.mk.injEq] at h
  exact Prod.ext (by linarith only [h.1,congrArg (c*·) h.2]) h.2

theorem shear_delta (P : Finset Point) (c : ℚ) :
    ((P.image (shear c)).offDiag.image delta).card ≤ (P.offDiag.image delta).card := by
  apply le_trans _ (card_image_le (s := P.offDiag.image delta) (f := shear c))
  apply card_le_card
  intro x hx
  obtain ⟨⟨s,t⟩,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨hs,ht,hne⟩ := mem_offDiag.mp hu
  obtain ⟨s',hs',es⟩ := mem_image.mp hs
  obtain ⟨t',ht',et⟩ := mem_image.mp ht
  change shear c s' = s at es
  change shear c t' = t at et
  subst s t
  have hne' : s' ≠ t' := fun he => hne (congrArg (shear c) he)
  refine mem_image.mpr ⟨delta (s',t'),mem_image.mpr ⟨(s',t'),
    mem_offDiag.mpr ⟨hs',ht',hne'⟩,rfl⟩,?_⟩
  ext <;> simp only [delta,shear,Prod.fst_sub,Prod.snd_sub]; ring

theorem shear_poly_ne (c : ℚ) {f : ℚ[X][Y]} (hf : f ≠ 0) :
    tx (C (-c)*X) f ≠ 0 := by
  intro h
  unfold tx at h
  have hh := (map_eq_zero_iff _ Bivariate.swap.injective).mp h
  rw [taylor_eq_zero] at hh
  exact hf ((map_eq_zero_iff _ Bivariate.swap.injective).mp hh)

def Aligned (s : Finset Point) : Prop :=
  (∃ a b : ℚ, ∀ t ∈ s, t.1 = a*t.2+b) ∨ (∃ b : ℚ, ∀ t ∈ s, t.2 = b)

theorem aligned_points {P : Finset Point} {H : ℕ} {f : ℚ[X][Y]}
    (hfew : (P.offDiag.image delta).card ≤ 8*P.card) (hbig : 128*H^2 ≤ P.card)
    (hf : f ≠ 0) (hdeg : 2*degX f + f.natDegree < H)
    (hz : ∀ t ∈ P, f.evalEval t.1 t.2 = 0) :
    ∃ s ⊆ P, H < s.card ∧ Aligned s := by
  obtain ⟨c,hc⟩ := shear_exists P
  have hcard := card_image_of_injective P (shear_inj c)
  have hdeg' : degX (tx (C (-c)*X) f) + (tx (C (-c)*X) f).natDegree < H := by
    have hu := tx_Y (C (-c)*X) f
    have hd := (natDegree_C_mul_le (-c) X).trans (natDegree_X_le)
    have he := Nat.mul_le_mul_left (degX f) hd
    rw [tx_X]
    omega
  have hz' : ∀ t ∈ P.image (shear c), (tx (C (-c)*X) f).evalEval t.1 t.2 = 0 := by
    intro t ht
    obtain ⟨t,ht1,rfl⟩ := mem_image.mp ht
    simp only [shear,tx_eval,eval_mul,eval_C,eval_X]
    rw [show t.1+c*t.2 + -c*t.2 = t.1 by ring]
    exact hz t ht1
  obtain ⟨a,b,hline⟩ := find_line hc (by rw [hcard]; exact (shear_delta P c).trans hfew)
    (by rwa [hcard]) (shear_poly_ne c hf) hdeg' hz'
  let Q := P.filter fun t => t.2 = a*(t.1+c*t.2)+b
  refine ⟨Q,filter_subset _ _,?_,?_⟩
  · rw [filter_image] at hline
    exact hline.trans_le card_image_le
  by_cases ha : a = 0
  · right
    refine ⟨b,fun t ht => ?_⟩
    simpa [ha] using (mem_filter.mp ht).2
  left
  refine ⟨1/a-c,-b/a,fun t ht => ?_⟩
  field_simp
  nlinarith only [(mem_filter.mp ht).2]



end
end PrimeCollision.Plane

namespace PrimeCollision.RealGrid
open Finset Real
noncomputable section
variable {U V : Type} [Fintype U] [Fintype V] {D : ℕ}

def combo (W : U → V → ℝ) (a : U → Fin (2^D)) (j : V) : ℝ :=
  ∑ i, ((a i).val:ℝ)*W i j

omit [Fintype V] in
theorem combo_nonneg {W : U → V → ℝ} (hw : ∀ i j, 0 ≤ W i j) (a : U → Fin (2^D)) (j : V) :
    0 ≤ combo W a j :=
  sum_nonneg fun i _ => mul_nonneg (by positivity) (hw _ _)

omit [Fintype V] in
theorem combo_lt {W : U → V → ℝ} (hw : ∀ i j, W i j ≤ ((2:ℝ)^D)^6)
    (hc : Fintype.card U ≤ 2^D) (hd : 0 < D) (a : U → Fin (2^D)) (j : V) :
    ((2:ℝ)^D)^3 * combo W a j < ((2:ℝ)^D)^12 := by
  let B := (2:ℝ)^D
  have hh : 1 < B := one_lt_pow₀ (by norm_num) hd.ne'
  have hu : (Fintype.card U:ℝ) ≤ B := by unfold B; exact_mod_cast hc
  have he : combo W a j ≤ B^8 := by
    refine (sum_le_card_nsmul _ _ (B*B^6) ?_).trans ?_
    · intro i _
      have ha : ((a i).val:ℝ) ≤ B := by unfold B; exact_mod_cast (a i).isLt.le
      exact (mul_le_mul_of_nonneg_left (hw i j) (by positivity)).trans
        (mul_le_mul_of_nonneg_right ha (by positivity))
    rw [card_univ,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq (by ring)
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ B^3)).trans_lt
  rw [← pow_add]
  exact pow_lt_pow_right₀ hh (by decide)

theorem combo_collision {W : U → V → ℝ} (hw : ∀ i j, 0 ≤ W i j)
    (hw' : ∀ i j, W i j ≤ ((2:ℝ)^D)^6) (hc : Fintype.card U ≤ 2^D) (hd : 0 < D)
    (hdim : 12*Fintype.card V < Fintype.card U) :
    ∃ a b : U → Fin (2^D), a ≠ b ∧ ∀ j, ((2:ℝ)^D)^3 * |combo W a j-combo W b j| ≤ 1 := by
  classical
  let B := (2:ℝ)^D
  let F (a : U → Fin (2^D)) (j : V) : Fin ((2^D)^12) := ⟨⌊B^3*combo W a j⌋₊,by
    apply (Nat.floor_lt (mul_nonneg (by positivity) (combo_nonneg hw _ _))).mpr
    unfold B
    push_cast
    exact combo_lt hw' hc hd a j⟩
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by
    simp only [Fintype.card_fun,Fintype.card_fin,← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by
      rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hdim hd))
  refine ⟨a,b,hab,fun j => ?_⟩
  have h : ⌊B^3*combo W a j⌋₊ = ⌊B^3*combo W b j⌋₊ := congrArg Fin.val (congrFun he j)
  have h1 := Nat.floor_le (mul_nonneg (by positivity : 0 ≤ B^3) (combo_nonneg hw a j))
  have h2 := Nat.floor_le (mul_nonneg (by positivity : 0 ≤ B^3) (combo_nonneg hw b j))
  have h3 := Nat.lt_floor_add_one (B^3*combo W a j)
  have h4 := Nat.lt_floor_add_one (B^3*combo W b j)
  rw [h] at h1 h3
  change B^3 * _ ≤ _
  rw [← abs_of_nonneg (by positivity : 0 ≤ B^3),← abs_mul,mul_sub,abs_le]
  constructor <;> linarith only [h1,h2,h3,h4]


theorem rank_drop {W : U → V → ℝ} (hw : ∀ i j, 0 ≤ W i j)
    (hw' : ∀ i j, W i j ≤ ((2:ℝ)^D)^6) (hc : Fintype.card U ≤ 2^D) (hd : 0 < D)
    (hdim : 12*Fintype.card V < Fintype.card U) :
    ∃ c : U → ℤ, c ≠ 0 ∧ ∀ (z : U → ℕ) (u : V → ℝ),
    (∀ j, 0 ≤ u j) → (∀ j, u j ≤ 1) →
    (∀ i, ((2:ℝ)^D)^5 * |(z i:ℝ) - ∑ j, W i j * u j| ≤ 1) →
    ∑ i, c i * (z i:ℤ) = 0 := by
  obtain ⟨a,b,hab,he⟩ := combo_collision hw hw' hc hd hdim
  refine ⟨fun i => ((a i).val:ℤ) - (b i).val,?_,?_⟩
  · intro h
    apply hab
    funext i
    exact Fin.ext (Int.ofNat_injective (sub_eq_zero.mp (congrFun h i)))
  intro z u hu hu' hz
  let B := (2:ℝ)^D
  have hU : (Fintype.card U:ℝ) ≤ B := by unfold B; exact_mod_cast hc
  have hV : (Fintype.card V:ℝ) ≤ B := by
    unfold B; exact_mod_cast (show Fintype.card V ≤ 2^D by omega)
  have hnear (d : U → Fin (2^D)) :
      B^8 * |((∑ i, ((d i).val:ℤ) * z i:ℤ):ℝ) - ∑ j, combo W d j * u j| ≤ B^5 := by
    push_cast
    unfold combo
    simp only [sum_mul]
    rw [sum_comm (s := univ (α := V)), ← sum_sub_distrib,
      show B^8 = B^3 * B^5 by ring, mul_assoc]
    suffices h : B^5 * |∑ i, (((d i).val:ℝ) * z i -
        ∑ j, ((d i).val:ℝ)*W i j*u j)| ≤ B^2 from
      (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)
    refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)) ?_
    rw [mul_sum]
    refine (sum_le_card_nsmul _ _ B ?_).trans ?_
    · intro i _
      simp only [mul_assoc, ← mul_sum, ← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (d i).val)]
      rw [mul_left_comm]
      have h1 : ((d i).val:ℝ) ≤ B := by unfold B; exact_mod_cast (d i).isLt.le
      exact (mul_le_mul_of_nonneg_left (hz i) (Nat.cast_nonneg _)).trans (by simpa using h1)
    rw [card_univ,nsmul_eq_mul,sq]; exact mul_le_mul_of_nonneg_right hU (by positivity)
  simp only [sub_mul,sum_sub_distrib,sub_eq_zero]
  apply same_integer (by unfold B; exact_mod_cast (Nat.le_self_pow hd.ne' 2) : 2 ≤ B)
    (hnear a) (hnear b)
  rw [← sum_sub_distrib]
  refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)) ?_
  rw [mul_sum]
  refine (sum_le_card_nsmul _ _ (1:ℝ) ?_).trans ?_
  · intro j _
    rw [← sub_mul,abs_mul,abs_of_nonneg (hu j),← mul_assoc]
    exact mul_le_one₀ (he j) (hu _) (hu' _)
  rw [card_univ,nsmul_eq_mul,mul_one]; exact hV

end
end PrimeCollision.RealGrid

namespace PrimeCollision.RealGrid
open Finset Real
noncomputable section
variable {T S D X x : ℕ}

def axis (D X : ℕ) (θ : ℝ) (a r : ℕ) : ℝ := (X:ℝ)^a *
    ∑ t ∈ range (16*D), if a + t = r then term (θ*X) t else 0

theorem axis_nonneg {θ : ℝ} (ht : 0 ≤ θ) (a r : ℕ) : 0 ≤ axis D X θ a r := by
  refine mul_nonneg (by positivity) (sum_nonneg fun t _ => ?_)
  split
  · exact term_pos (by positivity) _
  · exact le_rfl

theorem axis_bound {θ : ℝ} (ht : 0 ≤ θ) (hB : exp (θ*X) ≤ (2:ℝ)^D)
    (hX : 0 < X) (hx : X^T ≤ 2^D) (a : Fin T) (r : ℕ) :
    axis D X θ a.val r ≤ ((2:ℝ)^D)^2 := by
  have h1 : (X:ℝ)^a.val ≤ 2^D := by
    exact_mod_cast (Nat.pow_le_pow_right hX a.isLt.le).trans hx
  unfold axis
  rw [sq]
  refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans
    (mul_le_mul_of_nonneg_right h1 (by positivity))
  apply le_trans _ ((trunc_le (by positivity) (16*D)).trans hB)
  apply sum_le_sum
  intro t _
  split
  · exact le_rfl
  · exact term_pos (by positivity) _

theorem axis_eval (D : ℕ) (θ : ℝ) (a : Fin T) (x : ℕ) (hX : 0 < X) :
    (∑ r : Fin (T+16*D), axis D X θ a.val r.val * ((x:ℝ)/X)^r.val) =
      (x:ℝ)^a.val * trunc (θ*x) (16*D) := by
  rw [Fin.sum_univ_eq_sum_range (fun r => axis D X θ a.val r * ((x:ℝ)/X)^r)]
  simp only [axis,trunc,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  have hlt : a.val + t ∈ range (T+16*D) := mem_range.mpr
    (Nat.add_lt_add a.isLt (mem_range.mp ht))
  rw [sum_eq_single_of_mem (a.val+t) hlt]
  · simp only [if_true,term,pow_add,div_pow,mul_pow]
    have hx : (X:ℝ) ≠ 0 := by positivity
    field_simp
  intro b _ hb
  simp [Ne.symm hb]

def Good (D y s : ℕ) (r : ℝ) : Prop :=
  ((2:ℝ)^D)^16 * |exp r - (y:ℝ)^s| ≤ exp r

theorem approx_tail {u : ℝ} (hu : 0 ≤ u) (h : exp u ≤ (2:ℝ)^D) :
    ((2:ℝ)^D)^16 * (exp u - trunc u (16*D)) ≤ ((2:ℝ)^D)^2 := by
  have ht := tail_bound hu (16*D)
  rw [mul_comm 16 D,pow_mul,mul_comm D 16] at ht
  exact ht.trans (pow_le_pow_left₀ (exp_pos _).le h 2)

theorem approx_two {u v t m : ℝ} {y s : ℕ} (hd : 0 < D) (hu : 0 ≤ u)
    (hU : exp u ≤ (2:ℝ)^D) (hV : exp v ≤ (2:ℝ)^D) (ht : 0 ≤ t) (ht' : t ≤ exp v)
    (hT : ((2:ℝ)^D)^16 * (exp v - t) ≤ ((2:ℝ)^D)^2)
    (hm : 0 ≤ m) (hm' : m ≤ ((2:ℝ)^D)^2) (hg : Good D y s (u+v)) :
    ((2:ℝ)^D)^5 * |m*(y:ℝ)^s - m*(trunc u (16*D)*t)| ≤ 1 := by
  let B := (2:ℝ)^D
  have hb : 2 ≤ B := by unfold B; exact_mod_cast (Nat.le_self_pow hd.ne' 2)
  have h1 : 1 ≤ B := by linarith only [hb]
  have h2 := trunc_le hu (16*D)
  have h3 := approx_tail hu hU
  unfold Good at hg
  rw [Real.exp_add] at hg
  have ht0 : 0 ≤ trunc u (16*D) := sum_nonneg fun j _ => term_pos hu _
  have h4 := mul_le_mul h2 ht' ht (exp_pos _).le
  have h5 : B^16 * (exp u * exp v - trunc u (16*D)*t) ≤ B^4 := by
    have ha := mul_le_mul h3 hV (exp_pos _).le (by positivity)
    have hb' := mul_le_mul hT (h2.trans hU) ht0 (by positivity)
    apply le_trans _ (show 2*B^3 ≤ B^4 by
      exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ B^3)).trans_eq (by ring))
    unfold B
    linarith only [ha,hb']
  have h6 : B^16 * |(y:ℝ)^s-trunc u (16*D)*t| ≤ B^5 := by
    have ha := hg.trans (mul_le_mul hU hV (exp_pos _).le (by positivity))
    rw [abs_sub_comm] at ha
    refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (exp u*exp v) _) (by positivity)).trans ?_
    rw [mul_add,abs_of_nonneg (sub_nonneg.mpr h4)]
    apply (add_le_add ha h5).trans
    have he : B*B ≤ B^4 := by rw [← sq]; exact pow_le_pow_right₀ h1 (by decide)
    linarith only [he,mul_le_mul_of_nonneg_right hb (show 0 ≤ B^4 by positivity)]
  rw [← mul_sub,abs_mul,abs_of_nonneg hm,mul_left_comm]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < B^11)
  rw [mul_left_comm,← mul_assoc (B^11),mul_one]
  change m * (B^11*B^5*_) ≤ B^11
  rw [← pow_add]
  apply (mul_le_mul hm' h6 (by positivity) (by positivity)).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ h1 (by decide)

theorem unit_pow (r : ℕ) (hX : 0 < X) (hx : x ≤ X) : ((x:ℝ)/X)^r ≤ 1 :=
  pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hx))

theorem power_cap {a : ℕ} (ha : a ≤ T) (hX : 0 < X) (hx : x ≤ X) (ht : X^T ≤ 2^D) :
    (x:ℝ)^a ≤ 2^D := by
  exact_mod_cast (Nat.pow_le_pow_left hx _).trans ((Nat.pow_le_pow_right hX ha).trans ht)

theorem line_vanish (θ γ : Fin S → ℝ) (ht : ∀ s, 0 ≤ θ s)
    (hU : ∀ s, exp (θ s*X) ≤ (2:ℝ)^D) (hV : ∀ s, exp (γ s) ≤ (2:ℝ)^D)
    (hX : 0 < X) (hT : X^T ≤ 2^D) (hd : 0 < D)
    (hc : S*T ≤ 2^D) (hm : 12*(T+16*D) < S*T) :
    ∃ c : Fin S × Fin T → ℤ, c ≠ 0 ∧ ∀ x y : ℕ, x ≤ X →
      (∀ s, Good D y s.val (θ s*x+γ s)) →
      ∑ s : Fin S, (∑ a : Fin T, (c (s,a):ℚ)*(x:ℚ)^a.val) * (y:ℚ)^s.val = 0 := by
  let W (i : Fin S × Fin T) (r : Fin (T+16*D)) :=
    axis D X (θ i.1) i.2.val r.val * exp (γ i.1)
  have hb : 1 ≤ (2:ℝ)^D := one_le_pow₀ (by norm_num)
  have hw (i r) : W i r ≤ ((2:ℝ)^D)^6 := by
    apply (mul_le_mul (axis_bound (ht _) (hU _) hX hT i.2 r.val)
      (hV i.1) (exp_pos _).le (by positivity)).trans
    rw [← pow_succ]
    exact pow_le_pow_right₀ hb (by decide)
  obtain ⟨c,hn,he⟩ := rank_drop
    (fun i r => mul_nonneg (axis_nonneg (ht _) _ _) (exp_pos _).le) hw
    (by simpa using hc) hd (by simpa using hm)
  refine ⟨c,hn,?_⟩
  intro x y hx hg
  have e := he (fun i => x^i.2.val*y^i.1.val) (fun r => ((x:ℝ)/X)^r.val)
    (by intros; positivity) (fun r => unit_pow _ hX hx) (by
      intro i
      have hU' := (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (show (x:ℝ) ≤ X by exact_mod_cast hx) (ht i.1))).trans (hU i.1)
      have h := approx_two hd (mul_nonneg (ht i.1) (Nat.cast_nonneg _)) hU' (hV i.1)
        (exp_pos _).le le_rfl (by simp) (pow_nonneg (Nat.cast_nonneg x) i.2.val)
        ((power_cap i.2.isLt.le hX hx hT).trans (le_self_pow₀ hb (by decide))) (hg i.1)
      push_cast
      simp only [mul_right_comm _ (exp (γ i.1)) _, ← sum_mul, axis_eval D _ _ _ hX]
      rw [mul_assoc ((x:ℝ)^i.2.val)]
      exact h)
  simp only [Fintype.sum_prod_type,Int.natCast_mul,Int.natCast_pow,← mul_assoc,← sum_mul] at e
  exact_mod_cast e

theorem plane_vanish {Z : ℕ} (θ μ : Fin S → ℝ) (ht : ∀ s, 0 ≤ θ s) (hu : ∀ s, 0 ≤ μ s)
    (hU : ∀ s, exp (θ s*X) ≤ (2:ℝ)^D) (hV : ∀ s, exp (μ s*Z) ≤ (2:ℝ)^D)
    (hX : 0 < X) (hT : X^T ≤ 2^D) (hZ : 0 < Z) (hT' : Z^T ≤ 2^D) (hd : 0 < D)
    (hc : S*(T*T) ≤ 2^D) (hm : 12*((T+16*D)*(T+16*D)) < S*(T*T)) :
    ∃ c : Fin S → ZeroGrid.Coef T T, c ≠ 0 ∧ ∀ x z y : ℕ, x ≤ X → z ≤ Z →
      (∀ s, Good D y s.val (θ s*x+μ s*z)) →
      ∑ s : Fin S, ZeroGrid.polyVal (c s) x z * (y:ℤ)^s.val = 0 := by
  let W (i : Fin S × Fin T × Fin T) (r : Fin (T+16*D) × Fin (T+16*D)) :=
    axis D X (θ i.1) i.2.1.val r.1.val * axis D Z (μ i.1) i.2.2.val r.2.val
  have hb : 1 ≤ (2:ℝ)^D := one_le_pow₀ (by norm_num)
  have hw (i r) : W i r ≤ ((2:ℝ)^D)^6 := by
    apply (mul_le_mul (axis_bound (ht _) (hU _) hX hT i.2.1 r.1.val)
      (axis_bound (hu _) (hV _) hZ hT' i.2.2 r.2.val)
      (axis_nonneg (hu _) _ _) (by positivity)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ hb (by decide)
  obtain ⟨c,hn,he⟩ := rank_drop
    (fun i r => mul_nonneg (axis_nonneg (ht _) _ _) (axis_nonneg (hu _) _ _)) hw
    (by simpa using hc) hd (by simpa using hm)
  refine ⟨fun s j => c (s,j),fun h => hn (funext fun i => congrFun (congrFun h i.1) i.2),?_⟩
  intro x z y hx hz hg
  have e := he (fun i => x^i.2.1.val*z^i.2.2.val*y^i.1.val)
    (fun r => ((x:ℝ)/X)^r.1.val * ((z:ℝ)/Z)^r.2.val)
    (by intros; positivity) (fun r => mul_le_one₀ (unit_pow _ hX hx) (by positivity) (unit_pow _ hZ hz)) (by
      intro i
      have hU' := (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (show (x:ℝ) ≤ X by exact_mod_cast hx) (ht i.1))).trans (hU i.1)
      have hV' := (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (show (z:ℝ) ≤ Z by exact_mod_cast hz) (hu i.1))).trans (hV i.1)
      have hv' := mul_nonneg (hu i.1) (Nat.cast_nonneg z)
      have h := approx_two hd (mul_nonneg (ht i.1) (Nat.cast_nonneg _)) hU' hV'
        (sum_nonneg fun j _ => term_pos hv' j) (trunc_le hv' _) (approx_tail hv' hV')
        (by positivity) (show (x:ℝ)^i.2.1.val * (z:ℝ)^i.2.2.val ≤ ((2:ℝ)^D)^2 from by
          rw [sq]
          exact mul_le_mul (power_cap i.2.1.isLt.le hX hx hT)
            (power_cap i.2.2.isLt.le hZ hz hT') (by positivity) (by positivity)) (hg i.1)
      push_cast
      rw [Fintype.sum_prod_type]
      simp only [mul_mul_mul_comm (axis D X _ _ _) (axis D Z _ _ _) _ _, ← mul_sum,
        ← sum_mul, axis_eval D _ _ _ hX, axis_eval D _ _ _ hZ]
      rw [mul_mul_mul_comm ((x:ℝ)^i.2.1.val) (trunc _ _) _ _]
      exact h)
  rw [Fintype.sum_prod_type] at e
  simp only [ZeroGrid.polyVal,Int.natCast_mul,Int.natCast_pow,mul_assoc,sum_mul] at e ⊢
  exact e

end
end PrimeCollision.RealGrid

namespace PrimeCollision.RealGrid
open Finset Polynomial TranslateDet
noncomputable section
variable {U : Type} [Fintype U] {S T D X₀ : ℕ}

def linePoly (c : Fin S × Fin T → ℤ) (s : Fin S) : ℚ[X] :=
  ∑ a : Fin T, monomial a.val (c (s,a):ℚ)

theorem line_degree (c : Fin S × Fin T → ℤ) (s : Fin S) :
    (linePoly c s).natDegree ≤ T :=
  natDegree_sum_le_of_forall_le _ _ (fun a _ => (natDegree_monomial_le _).trans a.isLt.le)

theorem line_ne {c : Fin S × Fin T → ℤ} (hc : c ≠ 0) : ∃ s, linePoly c s ≠ 0 := by
  by_contra! h
  apply hc
  funext i
  have he : (linePoly c i.1).coeff i.2.val = (c i:ℚ) := by
    unfold linePoly
    rw [finsetSum_coeff,sum_eq_single i.2]
    · simp
    · intro j _ hj
      rw [coeff_monomial,if_neg (fun he => hj (Fin.ext he))]
    · simp
  rw [h,coeff_zero] at he
  exact_mod_cast he.symm

theorem sum_impossible (x y : U → ℕ) (hx : Function.Injective x)
    (hy : Function.Injective y) (hp : ∀ i, 0 < y i)
    (hbig : S*T < Fintype.card U) (ht : 0 < T)
    {c : Fin S × Fin T → ℤ} (hc : c ≠ 0)
    (he : ∀ i j, ∑ s : Fin S, (∑ a : Fin T, (c (s,a):ℚ)*((↑(x i+x j):ℚ))^a.val) *
      (↑(y i*y j):ℚ)^s.val = 0) : False := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin S) ≤ Fintype.card U by
      rw [Fintype.card_fin]; exact (Nat.le_mul_of_pos_right _ ht).trans hbig.le)
  let a (i : Fin S) : ℚ := x (f i)
  let b (i : Fin S) : ℚ := y (f i)
  have hb (i : Fin S) : b i ≠ 0 := by unfold b; exact_mod_cast (hp _).ne'
  have hbi : Function.Injective b := fun i j h =>
    f.injective (hy (by unfold b at h; exact_mod_cast h))
  let g := (column (linePoly c) a b).det
  have hg : g ≠ 0 := column_nonzero _ _ _ hb hbi
  have hdeg : g.natDegree ≤ S*T := det_degree _ fun i j => by
    rw [entry_degree _ _ _ hb]; exact line_degree _ _
  have hm : ∀ i ∈ (univ : Finset U), (x i:ℚ) ∈ g.roots.toFinset := by
    intro i _
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hg).mpr
    change eval (x i:ℚ) g = 0
    change eval₂ (RingHom.id ℚ) _ g = 0
    apply column_root (RingHom.id ℚ) _ _ _ _ (y i:ℚ) (by exact_mod_cast (hp i).ne') (line_ne hc)
    intro j
    simpa [linePoly,a,b,eval₂_eq_eval_map,eval_finsetSum,mul_comm (y i:ℚ)] using he i (f j)
  apply hbig.not_ge
  rw [← card_univ]
  apply le_trans _ ((Multiset.toFinset_card_le g.roots).trans ((card_roots' _).trans hdeg))
  apply card_le_card_of_injOn (fun i => (x i:ℚ)) hm
  intro i _ j _ h
  exact hx (by dsimp at h; exact_mod_cast h)


theorem orient_line [Nonempty U] (t : U → ℕ) (ht : Function.Injective t)
    (hX : ∀ i, t i ≤ X₀) (α β : ℝ) :
    ∃ (u : U → ℕ) (m c : ℝ) (lo hi : U), Function.Injective u ∧ 0 ≤ m ∧
      u lo = 0 ∧ u hi ≤ X₀ ∧ ∀ i, u i ≤ u hi ∧ α * t i + β = m * u i + c := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ t univ_nonempty
  obtain ⟨j,_,hj⟩ := exists_max_image univ t univ_nonempty
  have hmin (k : U) := hi k (mem_univ _)
  have hmax (k : U) := hj k (mem_univ _)
  rcases le_total 0 α with h | h
  · refine ⟨fun k => t k - t i, α, α * t i+β, i, j,?_,h,Nat.sub_self _,
      (Nat.sub_le _ _).trans (hX j), fun k => ⟨Nat.sub_le_sub_right (hmax k) _,?_⟩⟩
    · intro k l e
      have := hmin k
      have := hmin l
      apply ht; dsimp at e; omega
    · rw [Nat.cast_sub (hmin k)]; ring
  · refine ⟨fun k => t j - t k, -α, α * t j+β, j, i,?_,neg_nonneg.mpr h,Nat.sub_self _,
      (Nat.sub_le _ _).trans (hX j), fun k => ⟨Nat.sub_le_sub_left (hmin k) _,?_⟩⟩
    · intro k l e
      have := hmax k
      have := hmax l
      apply ht; dsimp at e; omega
    · rw [Nat.cast_sub (hmax k)]; ring

open Real

theorem line_forbidden (t y : U → ℕ) (r : U → ℝ) (α β : ℝ)
    (hin : Function.Injective t) (hy : Function.Injective y) (hp : ∀ i, 0 < y i)
    (hx : ∀ i, t i ≤ X₀) (hr : ∀ i, 0 ≤ r i) (he : ∀ i, r i = α*t i + β)
    (hb : ∀ i (s : Fin S), exp (s.val*(r i+r i)) ≤ (2:ℝ)^D)
    (hg : ∀ i j (s : Fin S), Good D (y i*y j) s.val (s.val*(r i+r j)))
    (hT : (2*X₀)^T ≤ 2^D) (hd : 0 < D) (hc : S*T ≤ 2^D)
    (hm : 12*(T+16*D) < S*T) (hbig : S*T < Fintype.card U) : False := by
  have ht : 0 < T := Nat.pos_of_ne_zero fun h => by simp [h] at hm
  have hst : 0 < S*T := by omega
  let : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u,m,c,l,k,hu,hp',hl,hk,h⟩ := orient_line t hin hx α β
  have he' (i : U) : r i = m*u i+c := (he i).trans (h i).2
  have hpos : 0 < u k := by
    by_contra! hn
    have hs : ∀ i ∈ (univ : Finset U), ∀ j ∈ (univ : Finset U), i = j := by
      intro i _ j _
      apply hu
      have h1 := (h i).1
      have h2 := (h j).1
      omega
    have := Finset.card_le_one.mpr hs
    rw [card_univ] at this; omega
  have hc' : 0 ≤ c := by simpa [he' l,hl] using hr l
  let θ (s : Fin S) : ℝ := s.val * m
  let γ (s : Fin S) : ℝ := s.val * (c+c)
  have h1 (s : Fin S) : exp (θ s*↑(2*u k)) ≤ (2:ℝ)^D := by
    apply le_trans _ (hb k s)
    apply exp_le_exp.mpr
    rw [he' k]
    unfold θ
    push_cast
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) s.val) hc']
  have h2 (s : Fin S) : exp (γ s) ≤ (2:ℝ)^D := by
    simpa [he' l,hl,γ] using hb l s
  obtain ⟨a,ha,heq⟩ := line_vanish θ γ (fun s => mul_nonneg (by positivity) hp') h1 h2
    (by positivity) ((Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hk) _).trans hT) hd hc hm
  apply sum_impossible u y hu hy hp hbig ht ha
  intro i j
  apply heq _ _ (by have := (h i).1; have := (h j).1; omega)
  intro s
  rw [show θ s * ↑(u i+u j)+γ s = (s.val:ℝ)*(r i+r j) by
    rw [he',he' j]; unfold θ γ; push_cast; ring]
  exact hg _ _ _

end
end PrimeCollision.RealGrid

namespace PrimeCollision.Plane
open Polynomial Finset ZeroGrid TranslateDet RealGrid
open scoped Polynomial.Bivariate
noncomputable section
variable {U : Type} {T S D M N : ℕ}

theorem column_degX (F : Fin S → ℚ[X][Y]) (a b : Fin S → ℚ)
    (h : ∀ i, degX (F i) ≤ T) :
    degX (column F (fun i => C (a i)) (fun i => C (b i))).det ≤ S*T := by
  unfold degX
  rw [← AlgEquiv.coe_toAlgHom, AlgHom.map_det]
  apply det_degree
  intro i j
  change degX (column F _ _ i j) ≤ T
  rw [column,Matrix.of_apply,← map_pow]
  have hd : degX (nz (F j)) ≤ T := by
    unfold nz
    split
    · simp [degX]
    · exact h j
  have ht := degX_taylor (nz (F j)) (C (a i))
  rw [natDegree_C,mul_zero,add_zero] at ht
  unfold degX
  rw [map_mul,Bivariate.swap_C,map_C]
  exact (natDegree_C_mul_le _ _).trans (ht.trans hd)

theorem plane_eliminate {c : Fin S → Coef T T} (hc : c ≠ 0)
    (a b : Fin S → ℕ) (hb : ∀ i, 0 < b i) (hbi : Function.Injective b) :
    ∃ g : ℚ[X][Y], g ≠ 0 ∧ degX g ≤ S*T ∧ g.natDegree ≤ S*T ∧
      ∀ x z y : ℕ, 0 < y →
      (∀ i, ∑ s : Fin S, polyVal (c s) x (z+a i) * (↑(b i*y):ℤ)^s.val = 0) →
      g.evalEval (x:ℚ) (z:ℚ) = 0 := by
  let F (s : Fin S) := bpoly (c s)
  let A (i : Fin S) := C (a i:ℚ)
  let B (i : Fin S) := C (b i:ℚ)
  have hb' (i : Fin S) : B i ≠ 0 := by
    unfold B; exact C_ne_zero.mpr (by exact_mod_cast (hb i).ne')
  have hbi' : Function.Injective B := by
    intro i j e
    have h := C_injective e
    exact hbi (by exact_mod_cast h)
  have hne : ∃ s, F s ≠ 0 := by
    by_contra! hh
    apply hc
    funext i
    exact by_contra fun hn => bpoly_nonzero hn (hh i)
  refine ⟨_,column_nonzero F A B hb' hbi',column_degX F _ _ (fun i => bpoly_X _),
    det_degree _ (fun i j => (entry_degree F A B hb' i j).le.trans (bpoly_Y _)),?_⟩
  intro x z y hy he
  rw [← eval₂_evalRingHom]
  apply column_root _ F A B _ (y:ℚ) (by exact_mod_cast hy.ne') hne
  intro i
  simp only [A,B,F,coe_evalRingHom,eval_C,eval₂_evalRingHom,← Nat.cast_add,bpoly_eval]
  exact_mod_cast he i

def point (x z : U → ℕ) (i : U) : Point := (x i,z i)

def rate (θ μ : ℝ) (x z : U → ℕ) (i : U) := θ*x i + μ*z i

theorem line_param {s : Finset Point} (x z : s → ℕ) (θ μ : ℝ)
    (hs : Aligned s) (h : ∀ i, point x z i = i.val)
    (hx : ∀ i, x i ≤ M) (hz : ∀ i, z i ≤ N) :
    ∃ (t : s → ℕ) (α β : ℝ), Function.Injective t ∧
    (∀ i, t i ≤ max M N) ∧ ∀ i, rate θ μ x z i = α*t i + β := by
  have hi {i j : s} (h1 : (x i:ℚ) = x j) (h2 : (z i:ℚ) = z j) : i = j := by
    apply Subtype.ext
    rw [← h i,← h j]; exact Prod.ext h1 h2
  rcases hs with ⟨a,b,ha⟩ | ⟨b,hb⟩
  · have he (i : s) : (x i:ℚ) = a * z i + b := by
      have hh := ha i i.property
      rw [← h i] at hh; exact hh
    refine ⟨z,θ*a+μ,θ*b,?_,fun i => (hz i).trans (le_max_right _ _),?_⟩
    · intro i j e
      exact hi (by rw [he,he,e]) (by rw [e])
    intro i
    have hh : (x i:ℝ) = a * (z i:ℝ) + (b:ℝ) := by exact_mod_cast he i
    unfold rate
    rw [hh]; ring
  · have he (i : s) : (z i:ℚ) = b := by
      have hh := hb i i.property
      rw [← h i] at hh; exact hh
    refine ⟨x,θ,μ*b,?_,fun i => (hx i).trans (le_max_left _ _),?_⟩
    · intro i j e
      exact hi (by rw [e]) (by rw [he,he])
    intro i
    have hh : (z i:ℝ) = b := by exact_mod_cast he i
    unfold rate
    rw [hh]

open Real

structure Sizes (S T D M N : ℕ) : Prop where
  pos : 0 < D
  mpos : 0 < M
  npos : 0 < N
  mx : (2*M)^T ≤ 2^D
  nz : (2*N)^T ≤ 2^D
  count : S*(T*T) ≤ 2^D
  rank1 : 12*(T+16*D) < S*T
  rank2 : 12*((T+16*D)*(T+16*D)) < S*(T*T)

theorem no_line [Fintype U] (hsz : Sizes S T D M N) (x z y : U → ℕ) (θ μ : ℝ)
    (hx : ∀ i, x i ≤ M) (hz : ∀ i, z i ≤ N) (hy : Function.Injective y) (hp : ∀ i, 0 < y i)
    (hr : ∀ i, 0 ≤ rate θ μ x z i)
    (hb : ∀ i (s : Fin S), exp (s.val*(rate θ μ x z i+rate θ μ x z i)) ≤ (2:ℝ)^D)
    (hg : ∀ i j (s : Fin S), Good D (y i*y j) s.val (s.val*(rate θ μ x z i+rate θ μ x z j)))
    {s : Finset Point} (hs : s ⊆ univ.image (point x z)) (ha : Aligned s)
    (hbig : S*T < s.card) : False := by
  have hh (i : s) : ∃ j : U, point x z j = i.val := by
    obtain ⟨j,_,hj⟩ := mem_image.mp (hs i.property)
    exact ⟨j,hj⟩
  choose f hf using hh
  have hfi : Function.Injective f := by
    intro i j h
    apply Subtype.ext; rw [← hf,← hf,h]
  obtain ⟨t,α,β,hin,ht,he⟩ := line_param (x ∘ f) (z ∘ f) θ μ ha hf
    (fun i => hx _) (fun i => hz _)
  have hT : (2*max M N)^T ≤ 2^D := by
    rcases le_total M N with h|h
    · rw [max_eq_right h]; exact hsz.nz
    rw [max_eq_left h]; exact hsz.mx
  have h1 := hsz.rank1
  have ht' : 0 < T := Nat.pos_of_ne_zero fun h => by simp [h] at h1
  exact line_forbidden t (y ∘ f) (rate θ μ x z ∘ f) α β hin (hy.comp hfi)
    (fun i => hp _) ht (fun i => hr _) he (fun i => hb _) (fun i j => hg _ _) hT hsz.pos
    ((Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right T ht')).trans hsz.count) h1 (by simpa)

theorem grid_contra [Fintype U] (hsz : Sizes S T D M N) (x z y : U → ℕ)
    (a b : Fin S → ℕ) (θ μ : ℝ) (ht : 0 ≤ θ) (hu : 0 ≤ μ)
    (hx : ∀ i, x i ≤ M) (hz : ∀ i, z i ≤ N) (ha : ∀ i j, z i + a j ≤ N)
    (hy : Function.Injective y) (hp : ∀ i, 0 < y i) (hb : ∀ i, 0 < b i)
    (hbi : Function.Injective b)
    (hU : ∀ s : Fin S, exp (s.val*θ*M) ≤ (2:ℝ)^D)
    (hV : ∀ s : Fin S, exp (s.val*μ*N) ≤ (2:ℝ)^D)
    (hB : ∀ i (s : Fin S), exp (s.val*(rate θ μ x z i+rate θ μ x z i)) ≤ (2:ℝ)^D)
    (hg : ∀ i j (s : Fin S), Good D (y i*y j) s.val (s.val*(rate θ μ x z i+rate θ μ x z j)))
    (hg' : ∀ i j (s : Fin S), Good D (b j*y i) s.val
      (s.val*θ*x i + s.val*μ*↑(z i+a j)))
    (hfew : ((univ.image (point x z)).offDiag.image delta).card ≤ 8*(univ.image (point x z)).card)
    (hbig : 128*(4*(S*T))^2 ≤ (univ.image (point x z)).card) : False := by
  obtain ⟨c,hc,he⟩ := plane_vanish (fun s : Fin S => s.val*θ) (fun s => s.val*μ)
    (by intros; positivity) (by intros; positivity) hU hV hsz.mpos
    ((Nat.pow_le_pow_left (show M ≤ 2*M by omega) _).trans hsz.mx) hsz.npos
    ((Nat.pow_le_pow_left (show N ≤ 2*N by omega) _).trans hsz.nz) hsz.pos hsz.count hsz.rank2
  obtain ⟨g,hne,h1,h2,he'⟩ := plane_eliminate hc a b hb hbi
  have hst := hsz.rank1
  obtain ⟨s,hs,hbig',hal⟩ := aligned_points hfew hbig hne (by omega) (by
    intro t ht'
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht'
    exact he' _ _ _ (hp i) fun j => he _ _ _ (hx i) (ha i j) (hg' i j))
  exact no_line hsz x z y θ μ hx hz hy hp (by intro i; unfold rate; positivity)
    hB hg hs hal (by omega)

end
end PrimeCollision.Plane

namespace PrimeCollision.PairGrid
open Finset Plane Real RealGrid
noncomputable section
variable {p q v w i j k N D s : ℕ}

def Gap (D P R : ℕ) := 2^(16*D)*(P-R) ≤ R ∧ 2^(16*D)*(R-P) ≤ R

theorem gap_real {P R : ℕ} (hg : Gap D P R) :
    ((2:ℝ)^D)^16 * |(P:ℝ)-R| ≤ R := by
  have aux {a b : ℕ} (h : 2^(16*D)*(a-b) ≤ R) :
      ((2:ℝ)^D)^16*((a:ℝ)-b) ≤ R := by
    rw [← pow_mul,mul_comm D]
    rcases le_total a b with ha|ha
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr (by exact_mod_cast ha))).trans (by positivity)
    have hh := (Nat.cast_le (α := ℝ)).mpr h
    rw [Nat.cast_mul,Nat.cast_sub ha] at hh
    push_cast at hh; exact hh
  rw [← abs_of_nonneg (by positivity : 0 ≤ ((2:ℝ)^D)^16),← abs_mul,abs_le]
  constructor <;> linarith only [aux hg.1,aux hg.2]

theorem ratio_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hv : 0 < v) (hj : j ≤ v) (he : a^v = b^j) :
    |a-1| ≤ |b-1| := by
  rcases le_total 1 b with h|h
  · have hl : 1 ≤ a := by
      by_contra! hh
      exact (one_le_pow₀ h (n := j)).not_gt (he ▸ pow_lt_one₀ ha hh hv.ne')
    have hu : a ≤ b := by
      by_contra! hh
      exact (pow_le_pow_right₀ h hj).not_gt (he ▸ pow_lt_pow_left₀ hh hb.le hv.ne')
    rw [abs_of_nonneg (sub_nonneg.mpr hl),abs_of_nonneg (sub_nonneg.mpr h)]
    linarith
  · have hu : a ≤ 1 := by
      by_contra! hh
      exact (pow_le_one₀ hb.le h (n := j)).not_gt (he ▸ one_lt_pow₀ hh hv.ne')
    have hl : b ≤ a := by
      by_contra! hh
      exact (pow_le_pow_of_le_one hb.le h hj).not_gt (he ▸ pow_lt_pow_left₀ hh ha hv.ne')
    rw [abs_of_nonpos (sub_nonpos.mpr hu),abs_of_nonpos (sub_nonpos.mpr h)]
    linarith

theorem gap_ratio {P R : ℕ} {Y E : ℝ} (hP : 0 < P) (hR : 0 < R) (hY : 0 ≤ Y) (hE : 0 < E)
    (hv : 0 < v) (hj : j ≤ v) (he : Y^v*(R:ℝ)^j = E^v*(P:ℝ)^j)
    (hg : Gap D P R) :
    ((2:ℝ)^D)^16 * |E-Y| ≤ E := by
  have hr : 0 < (R:ℝ) := by positivity
  have ht := ratio_bound (show 0 ≤ Y/E by positivity) (show 0 < (P:ℝ)/R by positivity)
    hv hj (by
      rw [div_pow,div_pow,div_eq_div_iff (by positivity) (by positivity),he,mul_comm])
  rw [div_sub_one hE.ne',div_sub_one hr.ne',abs_div,abs_div,
    abs_of_pos hE,abs_of_pos hr] at ht
  rw [abs_sub_comm]
  have h := (div_le_div_iff₀ hE hr).mp ht
  apply le_of_mul_le_mul_right _ hr
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((2:ℝ)^D)^16),
    mul_le_mul_of_nonneg_right (gap_real hg) hE.le]

def slope (v q : ℕ) : ℝ := Real.log q / v

def val (p q i j k : ℕ) := 2^i*p^j*q^k

theorem exp_id (hv : 0 < v) (hq : 0 < q) (x z s : ℕ) :
    exp ((s:ℝ)*(slope v 2*x+slope v q*z))^v = ((2:ℝ)^x * (q:ℝ)^z)^s := by
  have hq' : 0 < (q:ℝ) := by positivity
  rw [← Real.exp_nat_mul]
  unfold slope
  rw [show (v:ℝ)*(s*((Real.log (↑(2:ℕ))/v)*x+(Real.log q/v)*z)) =
        (s:ℝ)*(x*Real.log 2+z*Real.log q) by
      push_cast; have : (v:ℝ) ≠ 0 := by positivity
      field_simp,
    Real.exp_nat_mul,Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log hq',
    Real.exp_log (by norm_num)]

theorem val_eq (hp : 0 < p) (hq : 0 < q) (hv : 0 < v) (hj : j*s ≤ v) (hk : j*w ≤ k*v)
    (hg : Gap D (p^v*q^w) (2^N)) (i : ℕ) :
    Good D (val p q i j k) s ((s:ℝ)*(slope v 2*↑(i*v+j*N)+slope v q*↑(k*v-j*w))) := by
  refine gap_ratio (by positivity : 0 < p^v*q^w) (by positivity : 0 < 2^N)
    (by positivity) (exp_pos _) hv hj ?_ hg
  rw [exp_id hv hq]
  unfold val
  push_cast
  simp only [mul_pow,← pow_mul]
  have hq1 : (k*v-j*w)*s+w*(j*s) = k*s*v := by
    rw [show w*(j*s)=j*w*s by ring,← add_mul,Nat.sub_add_cancel hk]; ring
  rw [show (i*v+j*N)*s=i*s*v+N*(j*s) by ring, pow_add,
    show v*(j*s) = j*s*v by ring]
  rw [← hq1,pow_add]; ring

theorem slope_pos (hq : 0 < q) : 0 ≤ slope v q :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast hq : 1 ≤ (q:ℝ))) (by positivity)

theorem slope_le {B : ℕ} (hq : 0 < q) (hB : q ≤ 2^B) :
    slope v q ≤ B*slope v 2 := by
  unfold slope
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hB)

theorem height_bound {B x z : ℕ} (hv : 0 < v) (hq : 0 < q) (hB : q ≤ 2^B)
    (h : s*(x+B*z) ≤ v*D) :
    exp (s*(slope v 2*x+slope v q*z)) ≤ (2:ℝ)^D := by
  apply le_trans _ (exp_bound hv h)
  apply exp_le_exp.mpr
  have h2 := mul_le_mul_of_nonneg_right (slope_le (v := v) hq hB) (Nat.cast_nonneg (α := ℝ) z)
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) (Nat.cast_nonneg (α := ℝ) s))
  unfold scale slope
  push_cast; exact le_of_eq (by ring)

theorem good_unique {a b : ℕ} {r : ℝ} (hd : 0 < D) (h : exp r ≤ (2:ℝ)^D)
    (ha : Good D a 1 r) (hb : Good D b 1 r) : a = b := by
  unfold Good at ha hb
  rw [pow_one,abs_sub_comm] at ha
  rw [pow_one] at hb
  have ht := mul_le_mul_of_nonneg_left (abs_sub_le (a:ℝ) (exp r) b)
    (by positivity : 0 ≤ ((2:ℝ)^D)^16)
  rw [mul_add] at ht
  have h1 := ht.trans (add_le_add (ha.trans h) (hb.trans h))
  have h2 : 2 ≤ (2:ℝ)^D := by exact_mod_cast Nat.le_self_pow hd.ne' 2
  have h3 : (2:ℝ)^D+(2:ℝ)^D < ((2:ℝ)^D)^16 := by
    apply lt_of_le_of_lt _ (pow_lt_pow_right₀ (by linarith : 1 < (2:ℝ)^D) (by decide : 2 < 16))
    nlinarith only [h2]
  have h4 := (mul_lt_mul_iff_right₀ (by positivity : 0 < ((2:ℝ)^D)^16)).mp
    (show ((2:ℝ)^D)^16 * |(a:ℝ)-b| < ((2:ℝ)^D)^16 * 1 by rw [mul_one]; exact h1.trans_lt h3)
  have e : (a:ℤ) = b := sub_eq_zero.mp (Int.abs_lt_one_iff.mp (by exact_mod_cast h4))
  exact_mod_cast e

theorem val_mul (p q i j k i' j' k' : ℕ) :
    val p q i j k * val p q i' j' k' = val p q (i+i') (j+j') (k+k') := by
  simp only [val,pow_add]; ring

theorem val_inj {i' j' k' : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hpq : p ≠ q) (he : val p q i j k = val p q i' j' k') :
    i = i' ∧ j = j' ∧ k = k' := by
  have := hp.pos
  have := hq.pos
  unfold val at he
  have hf := congrArg Nat.factorization he
  simp only [Nat.factorization_mul (by positivity : 2^i*p^j ≠ 0) (by positivity : q^k ≠ 0),
    Nat.factorization_mul (by positivity : 2^i'*p^j' ≠ 0) (by positivity : q^k' ≠ 0),
    Nat.factorization_mul (by positivity : 2^i ≠ 0) (by positivity : p^j ≠ 0),
    Nat.factorization_mul (by positivity : 2^i' ≠ 0) (by positivity : p^j' ≠ 0),
    Nat.factorization_pow,Nat.prime_two.factorization,
    hp.factorization,hq.factorization] at hf
  exact ⟨by simpa [hp2,hq2,Ne.symm hp2,Ne.symm hq2] using DFunLike.congr_fun hf 2,
    by simpa [hp2,hpq,Ne.symm hp2,Ne.symm hpq] using DFunLike.congr_fun hf p,
    by simpa [hq2,hpq,Ne.symm hq2,Ne.symm hpq] using DFunLike.congr_fun hf q⟩

end
end PrimeCollision.PairGrid

namespace PrimeCollision.PairGrid
open Finset Plane Real RealGrid
noncomputable section
variable {p q v w N D S T M Z b I J K O : ℕ}

abbrev Box (I J K : ℕ) := Fin I × Fin J × Fin K

def first (v N : ℕ) (i : Box I J K) := i.1.val*v+i.2.1.val*N
def second (v w O : ℕ) (i : Box I J K) := (O+i.2.2.val)*v-i.2.1.val*w
def yCoord (p q O : ℕ) (i : Box I J K) := val p q i.1.val i.2.1.val (O+i.2.2.val)

theorem y_inj (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hpq : p ≠ q) :
    Function.Injective (yCoord (I := I) (J := J) (K := K) p q O) := by
  intro i j he
  obtain ⟨h1,h2,h3⟩ := val_inj hp hq hp2 hq2 hpq he
  exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext (Nat.add_left_cancel h3)))

theorem zpos (ho : J*w ≤ O*v) (i : Box I J K) : i.2.1.val*w ≤ (O+i.2.2.val)*v :=
  (Nat.mul_le_mul_right _ i.2.1.isLt.le).trans (ho.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))

def points (v N w O I J K : ℕ) := (univ : Finset (Box I J K)).image
  (point (first v N) (second v w O))

def diff (I J K v N w : ℕ) (u : ℕ × ℕ × ℕ) : Point :=
  (((u.1:ℚ)-I)*v+(u.2.1-J:ℚ)*N, ((u.2.2:ℚ)-K)*v-(u.2.1-J:ℚ)*w)

theorem few (ho : J*w ≤ O*v) :
    ((points v N w O I J K).offDiag.image delta).card ≤ 8*(I*(J*K)) := by
  let F := range (2*I) ×ˢ range (2*J) ×ˢ range (2*K)
  have hs : ((points v N w O I J K).offDiag.image delta) ⊆ F.image (diff I J K v N w) := by
    intro t ht
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp ht
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨(j.1.val+I-i.1.val,j.2.1.val+J-i.2.1.val,j.2.2.val+K-i.2.2.val),?_,?_⟩
    · simp only [F,mem_product,mem_range]
      omega
    simp only [delta,diff,point,first,second,Nat.cast_sub (zpos ho i),Nat.cast_sub (zpos ho j),
      Nat.cast_sub (by omega : i.1.val ≤ j.1.val+I),
      Nat.cast_sub (by omega : i.2.1.val ≤ j.2.1.val+J),
      Nat.cast_sub (by omega : i.2.2.val ≤ j.2.2.val+K)]
    push_cast
    ext <;> simp <;> ring
  apply ((card_le_card hs).trans card_image_le).trans
  simp only [F,card_product,card_range]
  exact le_of_eq (by ring)

theorem sum_good (hp : 0 < p) (hq : 0 < q) (hv : 0 < v)
    (ho : J*w ≤ O*v) (hJ : 2*J*S ≤ v)
    (hg : Gap D (p^v*q^w) (2^N)) (i j : Box I J K) (s : Fin S) :
    Good D (yCoord p q O i*yCoord p q O j) s.val
      (s.val*(rate (slope v 2) (slope v q) (first v N) (second v w O) i+
        rate (slope v 2) (slope v q) (first v N) (second v w O) j)) := by
  have h1 := zpos ho i
  have h2 := zpos ho j
  have hj := (Nat.mul_le_mul (show i.2.1.val+j.2.1.val ≤ 2*J by omega) s.isLt.le).trans hJ
  have hk : (i.2.1.val+j.2.1.val)*w ≤ (O+i.2.2.val+(O+j.2.2.val))*v := by
    rw [add_mul,add_mul]; exact Nat.add_le_add h1 h2
  unfold yCoord
  rw [val_mul]
  apply (show _ = _ from ?_).mp (val_eq hp hq hv hj hk hg (i.1.val+j.1.val))
  congr 1
  unfold rate first second
  rw [Nat.cast_sub hk,Nat.cast_sub h1,Nat.cast_sub h2]
  push_cast; ring

theorem shift_good (hp : 0 < p) (hq : 0 < q) (hv : 0 < v)
    (ho : J*w ≤ O*v) (hJ : 2*J*S ≤ v)
    (hg : Gap D (p^v*q^w) (2^N)) (i : Box I J K) (j s : Fin S) :
    Good D (q^j.val*yCoord p q O i) s.val
      (s.val*slope v 2*first v N i + s.val*slope v q*↑(second v w O i+j.val*v)) := by
  have hj := (Nat.mul_le_mul (show i.2.1.val ≤ 2*J by omega) s.isLt.le).trans hJ
  have hk : i.2.1.val*w ≤ (O+i.2.2.val+j.val)*v :=
    (zpos ho i).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have he : q^j.val*yCoord p q O i =
      val p q i.1.val i.2.1.val (O+i.2.2.val+j.val) := by
    unfold yCoord val
    rw [pow_add]; ring
  rw [he]
  apply (show _ = _ from ?_).mp (val_eq hp hq hv hj hk hg i.1.val)
  congr 1
  unfold first second
  rw [Nat.cast_sub hk,Nat.cast_add _ (j.val*v),Nat.cast_sub (zpos ho i)]
  push_cast; ring

theorem xcap (hm : I*v+J*N ≤ M) (i : Box I J K) : first v N i ≤ M :=
  (Nat.add_le_add (Nat.mul_le_mul_right _ i.1.isLt.le)
    (Nat.mul_le_mul_right _ i.2.1.isLt.le)).trans hm

theorem zcap (hz : (O+K+S)*v ≤ Z) (i : Box I J K) {j : ℕ} (hj : j ≤ S) :
    second v w O i + j*v ≤ Z := by
  apply (Nat.add_le_add_right (Nat.sub_le _ _) _).trans
  rw [← add_mul]
  exact (Nat.mul_le_mul_right _ (by omega)).trans hz

theorem height_two (hv : 0 < v) (hq : 0 < q) (hb : q ≤ 2^b)
    (hm : I*v+J*N ≤ M) (hz : (O+K+S)*v ≤ Z)
    (hd : 2*S*(M+b*Z) ≤ v*D) (i : Box I J K) {s : ℕ} (hs : s ≤ S) :
    exp ((s:ℝ)*(rate (slope v 2) (slope v q) (first v N) (second v w O) i+
      rate (slope v 2) (slope v q) (first v N) (second v w O) i)) ≤ (2:ℝ)^D := by
  rw [← two_mul,← mul_assoc, mul_comm (s:ℝ),show 2*(s:ℝ) = ↑(2*s) by push_cast; rfl]
  have h := zcap (w := w) hz i (Nat.zero_le _)
  rw [zero_mul,add_zero] at h
  exact height_bound hv hq hb ((Nat.mul_le_mul (Nat.mul_le_mul_left 2 hs)
    (Nat.add_le_add (xcap hm i) (Nat.mul_le_mul_left b h))).trans hd)

theorem box_card (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (hv : 0 < v) (hb : q ≤ 2^b) (hs : 0 < S) (hd' : 0 < D)
    (ho : J*w ≤ O*v) (hJ : 2*J*S ≤ v)
    (hm : I*v+J*N ≤ M) (hz : (O+K+S)*v ≤ Z) (hd : 2*S*(M+b*Z) ≤ v*D)
    (hg : Gap D (p^v*q^w) (2^N)) :
    (points v N w O I J K).card = I*(J*K) := by
  have h (i : Box I J K) :
      Good D (yCoord p q O i) 1 (rate (slope v 2) (slope v q) (first v N) (second v w O) i) := by
    have hj : i.2.1.val*1 ≤ v := (Nat.mul_le_mul (by omega : i.2.1.val ≤ 2*J) hs).trans hJ
    simpa [rate,yCoord,first,second] using val_eq hp.pos hq.pos hv hj (zpos ho i) hg i.1.val
  have hi : Function.Injective (point (first v N) (second v w O) (U := Box I J K)) := by
    intro i j e
    have h1 : first v N i = first v N j := Nat.cast_injective (R := ℚ) (congrArg Prod.fst e)
    have h2 : second v w O i = second v w O j := Nat.cast_injective (R := ℚ) (congrArg Prod.snd e)
    have hj := h j
    unfold rate at hj
    rw [← h1,← h2] at hj
    apply y_inj (O := O) hp hq hp2 hq2 hpq
    apply good_unique hd' _ (h i) hj
    have hu := height_two (w := w) hv hq.pos hb hm hz hd i hs
    rw [Nat.cast_one,one_mul] at hu
    apply le_trans _ hu
    exact exp_le_exp.mpr (le_add_of_nonneg_right (by
      unfold rate
      exact add_nonneg (mul_nonneg (slope_pos (by decide)) (by positivity))
        (mul_nonneg (slope_pos hq.pos) (by positivity))))
  simp [points,card_image_of_injective _ hi,Box]

theorem box_contra (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (hv : 0 < v) (hb : q ≤ 2^b) (hs : 0 < S) (hsz : Sizes S T D M Z)
    (ho : J*w ≤ O*v) (hJ : 2*J*S ≤ v)
    (hm : I*v+J*N ≤ M) (hz : (O+K+S)*v ≤ Z) (hd : 2*S*(M+b*Z) ≤ v*D)
    (hg : Gap D (p^v*q^w) (2^N)) (hbig : 128*(4*(S*T))^2 ≤ I*(J*K)) : False := by
  have hc := box_card hp hq hp2 hq2 hpq hv hb hs hsz.pos ho hJ hm hz hd hg
  have hp' := hp.pos
  have hq' := hq.pos
  refine grid_contra (U := Box I J K) hsz (first v N) (second v w O) (yCoord p q O)
    (fun i => i.val*v) (fun i => q^i.val) (slope v 2) (slope v q)
    (slope_pos (by decide)) (slope_pos hq') (xcap hm) ?_
    (fun i j => zcap hz i j.isLt.le) (y_inj hp hq hp2 hq2 hpq)
    (by intro i; unfold yCoord val; positivity) (by intros; positivity)
    (fun i j h => Fin.ext ((pow_right_strictMono₀ hq.one_lt).injective h)) ?_ ?_
    (fun i s => height_two hv hq' hb hm hz hd i s.isLt.le)
    (sum_good hp' hq' hv ho hJ hg) (shift_good hp' hq' hv ho hJ hg) ?_ ?_
  · intro i
    simpa using zcap (w := w) hz i (Nat.zero_le _)
  · intro s
    have he : s.val*M ≤ v*D := (Nat.mul_le_mul (by omega : s.val ≤ 2*S) (Nat.le_add_right M (b*Z))).trans hd
    simpa [slope,scale] using exp_bound hv he
  · intro s
    have he : s.val*(0+b*Z) ≤ v*D :=
      (Nat.mul_le_mul (by omega : s.val ≤ 2*S) (by omega : 0+b*Z ≤ M+b*Z)).trans hd
    simpa [mul_assoc] using height_bound hv hq' hb he
  · change ((points v N w O I J K).offDiag.image delta).card ≤ 8*(points v N w O I J K).card
    rw [hc]; exact few ho
  · exact hbig.trans_eq hc.symm

end
end PrimeCollision.PairGrid

namespace PrimeCollision.PairGrid
open Plane
variable {p q a b v w N L D S T M Z I J K H : ℕ}

theorem cube_exp (hd : 16 ≤ D) : D^3 ≤ 2^D := by
  induction D,hd using Nat.le_induction with
  | base => decide
  | succ d h ih =>
    have ht := Nat.pow_le_pow_left (by omega : 16*(d+1) ≤ 17*d) 3
    rw [mul_pow,mul_pow] at ht
    rw [pow_succ 2 d]
    omega

theorem ranks (hl : 2 ≤ L) (ht : 0 < T) (hs : S = 2^20*L^2) (hd : D = 8*L*T) :
    12*(T+16*D) < S*T ∧ 12*((T+16*D)*(T+16*D)) < S*(T*T) := by
  have h1 : T+16*D ≤ 129*L*T := by
    rw [hd]
    nlinarith only [Nat.le_mul_of_pos_left T (by omega : 0 < L)]
  rw [hs]
  have hl' : 0 < L*T := by positivity
  have hu := Nat.mul_le_mul_right (L*T) (show 1 ≤ L by omega)
  constructor
  · nlinarith only [hu,h1,hl']
  nlinarith only [Nat.mul_le_mul h1 h1,show 0 < L^2*T^2 by positivity]

theorem size_bound (hl : 2 ≤ L) (ht : 0 < T) (hs : S = 2^20*L^2) (hd : D = 8*L*T)
    (hD : S ≤ D) (hm : 0 < M) (hz : 0 < Z)
    (hm' : 2*M ≤ 2^(8*L)) (hz' : 2*Z ≤ 2^(8*L)) : Sizes S T D M Z := by
  have hh : 16 ≤ D := by rw [hd]; nlinarith
  have ht' : T ≤ D := by rw [hd]; exact Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨h1,h2⟩ := ranks hl ht hs hd
  refine ⟨by omega,hm,hz,?_,?_,?_,h1,h2⟩
  · rw [hd,pow_mul]; exact Nat.pow_le_pow_left hm' _
  · rw [hd,pow_mul]; exact Nat.pow_le_pow_left hz' _
  · exact (Nat.mul_le_mul hD (Nat.mul_le_mul ht' ht')).trans
      ((show D*(D*D) = D^3 by ring).trans_le (cube_exp hh))

theorem axis_cap (hl : 2 ≤ L) (hn : N ≤ 2^L) (hv : v ≤ 2^L)
    (hi : I ≤ N) : 2*(16*I*v) ≤ 2^(8*L) := by
  calc
    _ ≤ 2*(16*2^L*2^L) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul_left _ (hi.trans hn)) hv)
    _ = 2^(5+L+L) := by rw [pow_add,pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem point_count (hH : H = 2^104*L^6)
    (hI : I = a*b*H) (hJ : J = b*H) (hK : K = a*H)
    (hs : S = 2^20*L^2) (ht : T = 16*I*(2^20*L)) :
    128*(4*(S*T))^2 ≤ I*(J*K) := by
  rw [hs,ht]
  have he : I*(J*K) = H*I^2 := by rw [hI,hJ,hK]; ring
  rw [he,hH]
  nlinarith only [show 0 ≤ L^6*I^2 by positivity]

def cost (a b L : ℕ) := 2^131*a*b*L^8

set_option maxHeartbeats 900000 in
theorem pair_gap (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (ha : 0 < a) (hb : 0 < b) (hq' : q ≤ 2^b) (hv : 0 < v)
    (hl : 2 ≤ L) (hn : N ≤ 2^L) (hv' : v ≤ 2^L)
    (hn' : N ≤ 4*a*v) (hw : b*w ≤ 8*a*v) (hc : cost a b L ≤ N) :
    ¬ Gap (cost a b L) (p^v*q^w) (2^N) := by
  let H := 2^104*L^6
  let I := a*b*H
  let J := b*H
  let K := a*H
  let S := 2^20*L^2
  let T := 16*I*(2^20*L)
  let D := cost a b L
  have hH : 0 < H := by unfold H; positivity
  have hI : 0 < I := by unfold I; positivity
  have hJ : 0 < J := by unfold J; positivity
  have hK : 0 < K := by unfold K; positivity
  have hs : 0 < S := by unfold S; positivity
  have ht : 0 < T := by unfold T; positivity
  have hki : K ≤ I := Nat.mul_le_mul_right H (Nat.le_mul_of_pos_right _ hb)
  have hsk : S ≤ K := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ ha)
    unfold H S
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide))
  have hd : D = 128*I*S := by unfold D cost I S H; ring
  have hd' : D = 8*L*T := by rw [hd]; unfold T S; ring
  have hi : I ≤ D := by rw [hd]; nlinarith
  have hsd : S ≤ D := hsk.trans (hki.trans hi)
  have hsize := size_bound hl ht (show S = 2^20*L^2 from rfl) hd' hsd
    (show 0 < 8*I*v by positivity) (show 0 < 16*K*v by positivity)
    ((show 2*(8*I*v) ≤ 2*(16*I*v) by nlinarith).trans (axis_cap hl hn hv' (hi.trans hc)))
    (axis_cap hl hn hv' (hki.trans (hi.trans hc)))
  have hbig := point_count (show H = 2^104*L^6 from rfl) (show I = a*b*H from rfl)
    (show J = b*H from rfl) (show K = a*H from rfl) (show S = 2^20*L^2 from rfl)
    (show T = 16*I*(2^20*L) from rfl)
  intro hg
  refine box_contra hp hq hp2 hq2 hpq hv hq' hs hsize (O := 8*K) ?_ ?_ ?_ ?_ ?_ hg hbig
  · unfold J K
    nlinarith only [Nat.mul_le_mul_right H hw]
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*a by positivity)
    have h := hd.symm.trans_le (hc.trans hn')
    unfold I at h
    unfold J
    nlinarith only [h,show 0 ≤ a*b*H*S by positivity]
  · have h := Nat.mul_le_mul_left J hn'
    have he : a*J = I := by unfold I J; ring
    nlinarith only [h,congrArg (· * v) he,show 0 ≤ I*v by positivity]
  · rw [mul_assoc 16]
    nlinarith only [Nat.mul_le_mul_right v hsk,show 0 ≤ K*v by positivity]
  · rw [hd]
    have he : b*K = I := by unfold K I; ring
    nlinarith only [congrArg (· * (v*S)) he,show 0 ≤ I*v*S by positivity]

end PrimeCollision.PairGrid

namespace PrimeCollision.PairGrid
open OMA.S_oeis_a242292 Finset
variable {n k L t l h d e g p q v w N M E F C : ℕ}

def shift (n : ℕ) := n - n.factorization 2
def rest (n : ℕ) := n / 2^n.factorization 2

theorem split_two (n : ℕ) : 2^n.factorization 2 * rest n = n :=
  Nat.ordProj_mul_ordCompl_eq_self n 2

theorem rest_le (n : ℕ) : rest n ≤ n := Nat.div_le_self _ _

theorem rest_pos (hn : 0 < n) : 0 < rest n :=
  Nat.pos_of_mul_pos_left ((split_two n).symm ▸ hn : 0 < 2^n.factorization 2 * rest n)

theorem two_lt (hn : 0 < n) : n.factorization 2 < n := by
  exact (show n.factorization 2 < 2^n.factorization 2 from Nat.lt_two_pow_self).trans_le
    (Nat.le_of_dvd hn (Nat.ordProj_dvd n 2))

theorem split_sub (hn : 0 < n) :
    2^n-n = 2^n.factorization 2 * (2^shift n - rest n) := by
  rw [Nat.mul_sub,split_two,← pow_add,shift,Nat.add_sub_of_le (two_lt hn).le]

theorem rest_lt (hn : 0 < n) : rest n < 2^shift n := by
  have h : 0 < 2^n-n := Nat.sub_pos_of_lt Nat.lt_two_pow_self
  rw [split_sub hn] at h
  exact Nat.lt_of_sub_pos (Nat.pos_of_mul_pos_left h)

theorem rest_coprime (hn : 0 < n) : Nat.Coprime 2 (2^shift n - rest n) := by
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  have hd : 2 ∣ 2^shift n := dvd_pow_self 2 (Nat.sub_pos_of_lt (two_lt hn)).ne'
  rw [Nat.dvd_sub_iff_right (rest_lt hn).le hd]
  exact Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl Nat.prime_two hn.ne')

theorem sub_factor_two (hn : 0 < n) : (2^n-n).factorization 2 = n.factorization 2 := by
  rw [split_sub hn,Nat.factorization_mul (by positivity) (Nat.sub_pos_of_lt (rest_lt hn)).ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd
      (Nat.prime_two.coprime_iff_not_dvd.mp (rest_coprime hn)),add_zero,
    Nat.factorization_pow,Finsupp.smul_apply,Nat.prime_two.factorization_self,smul_eq_mul,mul_one]

theorem prime_odd (hp : p.Prime) (hp2 : p ≠ 2) : Nat.Coprime 2 p :=
  Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun h => hp2 ((hp.dvd_iff_eq (by decide : 2 ≠ 1)).mp h))

theorem odd_split {z : ℕ} (hz : 0 < z) (hpq : p ≠ q)
    (he : z.primeFactors.erase 2 = {p,q}) :
    z = 2^z.factorization 2 * (p^z.factorization p * q^z.factorization q) := by
  have h := Nat.prod_primeFactors_pow_factorization hz.ne'
  by_cases h2 : 2 ∈ z.primeFactors
  · rw [← mul_prod_erase _ _ h2,he,prod_insert (by simpa using hpq),prod_singleton] at h
    exact h
  have h0 : z.factorization 2 = 0 := by
    by_contra hn
    exact h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
      (Nat.prime_two.dvd_iff_one_le_factorization hz.ne').mpr (by omega),hz.ne'⟩)
  rw [erase_eq_of_notMem h2] at he
  rw [he,prod_insert (by simpa using hpq),prod_singleton] at h
  rwa [h0,pow_zero,one_mul]

theorem reduced (hn : 0 < n) (he : l*k = t*n+h)
    (hpow : k^l = 2^h*n^t) :
    l*shift k = t*shift n ∧ rest k ^ l = rest n ^ t := by
  have h2 := congrArg (fun x : ℕ => x.factorization 2) hpow
  simp only [Nat.factorization_mul (by positivity : (2:ℕ)^h ≠ 0) (by positivity : n^t ≠ 0),
    Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
    Nat.prime_two.factorization_self,mul_one] at h2
  constructor
  · rw [shift,shift,Nat.mul_sub,Nat.mul_sub,he,h2]
    omega
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^(l*k.factorization 2))
  calc
    _ = k^l := by rw [mul_comm l,pow_mul,← mul_pow,split_two]
    _ = 2^h*n^t := hpow
    _ = _ := by
      rw [h2,pow_add,mul_assoc,mul_comm t,pow_mul,← mul_pow,split_two]

theorem common_base (ht : 0 < t) (htl : t < l) (hL : l ≤ L)
    (h : l*M = t*N) (he : F^l = E^t) :
    ∃ g C d e : ℕ, 0 < e ∧ e < d ∧ d ≤ L ∧ d.Coprime e ∧
      N = g*d ∧ M = g*e ∧ E = C^d ∧ F = C^e := by
  let r := Nat.gcd l t
  let d := l/r
  let e := t/r
  have hl := ht.trans htl
  have hr : 0 < r := Nat.gcd_pos_of_pos_left _ hl
  have hd : d*r = l := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have he' : e*r = t := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hc : d.Coprime e := Nat.gcd_div_gcd_div_gcd_of_pos_left hl
  obtain ⟨C,hf,hc'⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hl.ne') he
  have hdm : d*M = e*N := by
    apply Nat.eq_of_mul_eq_mul_right hr
    rw [mul_right_comm,hd,mul_right_comm e,he',h]
  have hdv := hc.dvd_of_dvd_mul_left (show d ∣ e*N by rw [← hdm]; exact dvd_mul_right _ _)
  obtain ⟨g,hg⟩ := hdv
  have hm : M = g*e := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mul_pos_right (hd.trans_gt hl))
    rw [hdm,hg]; ring
  exact ⟨g,C,d,e,Nat.pos_of_mul_pos_right (he'.trans_gt ht),
    Nat.lt_of_mul_lt_mul_right (hd ▸ he'.trans_lt htl : e*r < d*r),
    (Nat.div_le_self l r).trans hL,hc,hg.trans (mul_comm _ _),hm,hc',hf⟩

theorem common_divisor {A B R : ℕ} (hA : A.Coprime R) (hle : B ≤ A)
    (hc : d.Coprime e) (hd : R ∣ A^d - B^d) (he : R ∣ A^e - B^e) :
    R ∣ A-B := by
  let u := ZMod.unitOfCoprime A hA
  let x := (B:ZMod R) * ↑u⁻¹
  have hu : (u : ZMod R) = A := ZMod.coe_unitOfCoprime _ _
  have heq {j : ℕ} (hj : R ∣ A^j - B^j) : x^j = 1 := by
    have hf := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      ((Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hle j)).mpr hj)
    rw [Nat.cast_pow,Nat.cast_pow] at hf
    unfold x
    rw [mul_pow,hf,← hu,← mul_pow,
      Units.mul_inv,one_pow]
  have hx := (pow_eq_one_iff_of_coprime hc).mp ⟨heq hd,heq he⟩
  apply (Nat.modEq_iff_dvd' hle).mp
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have hf := congrArg (fun y : ZMod R => y*u) hx
  rw [← hu]
  simpa [x,mul_assoc] using hf

theorem quotient_power {A B R : ℕ} (hp : p.Prime) (hc : A.Coprime R)
    (hle : B < A) (hde : d.Coprime e) (he : R ∣ A^e-B^e)
    (h : A^d-B^d = p^v*R) (hr : 0 < R) :
    ∃ j ≤ v, (A-B)*p^j = A^d-B^d := by
  obtain ⟨x,hx⟩ := Nat.sub_dvd_pow_sub_pow A B d
  obtain ⟨y,hy⟩ := common_divisor hc hle.le hde (h.symm ▸ dvd_mul_left R (p^v)) he
  have hv : x ∣ p^v := by
    refine ⟨y,?_⟩
    apply Nat.eq_of_mul_eq_mul_right hr
    rw [← h,hx,hy]; ring
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hp).mp hv
  exact ⟨j,hj,hx.symm⟩

theorem normalized_relation (hr : Related n k) (hpow : ¬∃ j : ℕ, n = 2^j)
    (hn : n ≤ 2^L) :
    ∃ t l h : ℕ, 0 < t ∧ t < l ∧ l ≤ L ∧ 0 < h ∧
      l*k = t*n+h ∧ k^l = 2^h*n^t := by
  have hn' : 0 < n := by have := hr.1; have := hr.2.1; omega
  obtain ⟨q,hq,hq2,hd⟩ : ∃ q : ℕ, q.Prime ∧ ¬q ∣ 2 ∧ q ∣ n := by
    by_contra! h
    refine hpow ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn'.ne' ?_⟩
    intro q hq hd
    exact ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp (by by_contra hh; exact h q hq hh hd)).symm
  obtain ⟨ht,htl,h,hh,h1,h2⟩ := normalize_relation hr hq hq2 hd
  exact ⟨_,_,h,ht,htl,factor_bound hn' hq (hn.trans (Nat.pow_le_pow_left hq.two_le _)),hh,h1,h2⟩

theorem exception_power (hp : p.Prime) (hq : q.Prime) (hq2 : q ≠ 2)
    (hn : n ≤ 2^L) (hr : Related n k) (hpow : ¬∃ j : ℕ, n = 2^j)
    (h : 2^shift n - rest n = p^v*q^w) (hd : q^w ∣ 2^k-k) :
    ∃ g C d j : ℕ, 2 ≤ d ∧ d ≤ L ∧ shift n = g*d ∧ rest n = C^d ∧
      C < 2^g ∧ j ≤ v ∧ (2^g-C)*p^j = 2^shift n - rest n := by
  obtain ⟨t,l,h',ht,htl,hl,_,he,hp'⟩ := normalized_relation hr hpow hn
  have hk : 0 < k := by have := hr.1; omega
  have hn' := hk.trans hr.2.1
  obtain ⟨h1,h2⟩ := reduced hn' he hp'
  obtain ⟨g,C,d,e,he',hed,hd',hc,hN,hM,hE,hF⟩ := common_base ht htl hl h1 h2
  have hqr := (prime_odd hq hq2).pow_right w
  rw [split_sub hk] at hd
  have hdv := (hqr.symm.pow_right _).dvd_of_dvd_mul_left hd
  rw [hM,hF,pow_mul] at hdv
  have hcn : C < 2^g := by
    have ht' := rest_lt hn'
    rw [hE,hN,pow_mul] at ht'
    exact Nat.lt_of_not_ge fun hge => ht'.not_ge (Nat.pow_le_pow_left hge _)
  rw [hN,hE,pow_mul] at h
  obtain ⟨j,hj,hj'⟩ := quotient_power hp (hqr.pow_left g) hcn hc hdv h (pow_pos hq.pos w)
  exact ⟨g,C,d,j,by omega,hd',hN,hE,hcn,hj,by rw [hN,hE,pow_mul,hj']⟩

end PrimeCollision.PairGrid

namespace PrimeCollision.PairGrid
open OMA.S_oeis_a242292 Finset
variable {n k L p q v w N M E C D g d a b : ℕ}

theorem quotient_gap {x : ℕ} (hc : C ≤ 2^L) (he : E ≤ 2^L)
    (hg : 16*D+L+1 ≤ g) (hx : (2^g-C)*x = 2^(g+M)-E) :
    Gap D x (2^M) ∧ 2^M ≤ 2*x := by
  have h1 : 2^L ≤ 2^(16*D+L) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) hg
  rw [pow_succ] at h2
  have h3 : 2^(16*D)*2^L ≤ 2^g-C := by rw [← pow_add]; omega
  have h4 : C ≤ 2^g := by omega
  have h5 : E ≤ 2^g*2^M := (show E ≤ 2^g by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))
  rw [pow_add] at hx
  have h6 := Nat.sub_add_cancel h5
  have h7 : E ≤ 2^L*2^M := he.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have h8 := Nat.mul_le_mul_right (2^M) hc
  have h9 : (2^g-C)*2^M = 2^g*2^M-C*2^M := Nat.sub_mul _ _ _
  have h10 := Nat.mul_le_mul_right (2^M) h4
  have aux {y : ℕ} (hy : (2^g-C)*y ≤ 2^L*2^M) : 2^(16*D)*y ≤ 2^M := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^L)
    rw [← mul_assoc,mul_comm (2^L)]
    exact (Nat.mul_le_mul_right y h3).trans hy
  refine ⟨⟨aux (by rw [Nat.mul_sub]; omega),aux (by rw [Nat.mul_sub]; omega)⟩,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^g)
  have hu := Nat.mul_le_mul_right x (Nat.sub_le (2^g) C)
  rw [mul_left_comm]
  have h11 := Nat.mul_le_mul_right (2^M) h2
  rw [mul_right_comm] at h11
  have := Nat.le_mul_of_pos_right (2^g) (by positivity : 0 < 2^M)
  omega

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 4096 in
theorem log_sixtyfour {l : ℕ} (hl : 1024 ≤ l) : (l+1)^64 ≤ 2^l := by
  induction l,hl using Nat.le_induction with
  | base => norm_num
  | succ l hl ih =>
    have h := Nat.pow_le_pow_left (by omega : 1024*(l+1+1) ≤ 1025*(l+1)) 64
    rw [mul_pow 1024,mul_pow 1025] at h
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 1024^64)
    refine h.trans ((Nat.mul_le_mul (by decide : 1025^64 ≤ 1024^64*2) ih).trans_eq ?_)
    rw [pow_succ 2 l]; ring

structure Large (n L : ℕ) : Prop where
  lo : 1024 ≤ L
  high : L^64 ≤ n
  up : n ≤ 2^L

theorem Large.parts (h : Large n L) :
    0 < n ∧ n.factorization 2 ≤ L ∧ n ≤ shift n + L ∧ shift n ≤ n ∧ rest n ≤ 2^L := by
  have h1 := h.lo
  have hn : 0 < n := lt_of_lt_of_le (by positivity) h.high
  have h2 := factor_bound hn Nat.prime_two h.up
  exact ⟨hn,h2,by unfold shift; omega,Nat.sub_le _ _,(rest_le _).trans h.up⟩

theorem Large.lower (h : Large n L) {i : ℕ} (hi : i ≤ 63) : 1024*L^i ≤ n := by
  exact (Nat.mul_le_mul h.lo (Nat.pow_le_pow_right (by have := h.lo; omega) hi)).trans
    (by rw [← pow_succ']; exact h.high)

theorem Large.first (h : Large n L) : 1024*L ≤ n := by simpa using h.lower (by decide : 1 ≤ 63)

theorem cost_upper (hl : 1024 ≤ L) (b : ℕ) :
    16*cost (2560*L) b L ≤ L^24*b := by
  have h1 := Nat.pow_le_pow_left hl 15
  have h2 : 16*(2^131*2560) ≤ L^15 := (by decide : 16*(2^131*2560) ≤ 1024^15).trans h1
  unfold cost
  nlinarith only [Nat.mul_le_mul_right (L^9*b) h2]

theorem Large.g_bound (h : Large n L) (hd : d ≤ L) (hg : shift n = g*d) :
    16*cost (2560*L) 3 L+L+1 ≤ g := by
  have hl := h.lo
  have h1 := h.lower (by decide : 25 ≤ 63)
  have h2 := h.parts.2.2.1
  have h3 := Nat.mul_le_mul_left g hd
  have h4 := Nat.mul_le_mul_right L (cost_upper hl 3)
  have h5 : L^2 ≤ L^25 := Nat.pow_le_pow_right (by omega) (by decide)
  have h6 : L ≤ L^2 := Nat.le_self_pow (by decide) _
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < L)
  nlinarith only [h1,h2,h3,h4,h5,h6,hg]

theorem pure_impossible (hp : p.Prime) (hp2 : p ≠ 2) (ha : p ≤ 2^(2560*L))
    (hl : 1024 ≤ L) (hv : v ≤ 2^L) (hm : M ≤ 2^L)
    (hd : 16*cost (2560*L) 3 L + L + 1 ≤ M)
    (hx : Gap (cost (2560*L) 3 L) (p^v) (2^M)) (hlo : 2^M ≤ 2*p^v) : False := by
  have hu : M ≤ 1+2560*L*v := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_add,pow_mul 2 (2560*L),pow_one]
    exact hlo.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _))
  have hv' : 0 < v := by by_contra! hh; rw [show v = 0 by omega,mul_zero] at hu; omega
  obtain ⟨q,hq,hq2,hpq,hq'⟩ : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ p ≠ q ∧ q ≤ 2^3 := by
    by_cases h : p = 3
    · exact ⟨5,by decide,by decide,by omega,by decide⟩
    exact ⟨3,by decide,by decide,h,by decide⟩
  apply pair_gap (w := 0) hp hq hp2 hq2 hpq (by positivity : 0 < 2560*L) (by decide : 0 < 3)
    hq' hv' (by omega) hm hv (by nlinarith) (by simp) (by omega)
  simpa using hx

theorem exception_impossible (h : Large n L) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (ha : p ≤ 2^(2560*L)) (hv : v ≤ 2^L)
    (hr : Related n k) (hpow : ¬∃ j : ℕ, n = 2^j)
    (he : 2^shift n - rest n = p^v*q^w) (hd : q^w ∣ 2^k-k) : False := by
  obtain ⟨g,C,d,j,hd',hdL,hN,hE,_,hj,hj'⟩ :=
    exception_power hp hq hq2 h.up hr hpow he hd
  have hG := h.g_bound hdL hN
  have h2 : 2*g ≤ shift n := by rw [hN,mul_comm 2]; exact Nat.mul_le_mul_left g hd'
  have he' := h.parts.2.2.2.2
  have hc := (Nat.le_self_pow (by omega : d ≠ 0) C).trans (hE.symm.trans_le he')
  let M := shift n - g
  have hm : g+M = shift n := Nat.add_sub_of_le (by omega)
  have hm' : M ≤ 2^L := (Nat.sub_le _ _).trans (h.parts.2.2.2.1.trans h.up)
  obtain ⟨hgap,hq'⟩ := quotient_gap (M := M) hc he' hG (by rw [hm]; exact hj' :
    (2^g-C)*p^j = 2^(g+M)-rest n)
  exact pure_impossible hp hp2 ha h.lo (hj.trans hv) hm' (by omega) hgap hq'

end PrimeCollision.PairGrid

namespace PrimeCollision.PairGrid
open OMA.S_oeis_a242292 Finset
variable {n k L p q v w X Y a : ℕ}

theorem no_large_relation (h : Large n L) (hr : Related n k)
    (hpow : ¬∃ j : ℕ, n = 2^j) (hk : n ≤ 3*k) : False := by
  obtain ⟨t,l,e,ht,htl,hl,he,heq,hpow'⟩ := normalized_relation hr hpow h.up
  have hl' := ht.trans htl
  have hsmall : e ≤ L^2 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      _ ≤ 2^e*n^t := Nat.le_mul_of_pos_right _ (pow_pos h.parts.1 _)
      _ = k^l := hpow'.symm
      _ ≤ (2^L)^L := (Nat.pow_le_pow_left (hr.2.1.le.trans h.up) l).trans
        (Nat.pow_le_pow_right (by positivity) hl)
      _ = _ := by rw [← pow_mul,sq]
  have hlt : l ≤ 4*t := by
    apply Nat.le_of_mul_le_mul_right _ h.parts.1
    have hu := h.lower (by decide : 2 ≤ 63)
    nlinarith only [heq,Nat.mul_le_mul_left l hk,hu,hsmall,Nat.le_mul_of_pos_left n ht]
  have hd : n^t ∣ e^l := by
    have hdv : n^t ∣ k^l := by rw [hpow']; exact dvd_mul_left _ _
    rw [Nat.dvd_pow_iff_ceilRoot_dvd hl'.ne'] at hdv ⊢
    have hdv' := (Nat.dvd_pow_iff_ceilRoot_dvd hl'.ne').mp (Nat.pow_dvd_pow n htl.le)
    rw [show e = l*k-t*n by omega]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right hdv _) (dvd_mul_of_dvd_right hdv' _)
  have h8 : L^8 < n := by
    have := h.lower (by decide : 8 ≤ 63)
    have := h.parts.1
    omega
  apply lt_irrefl (n^t)
  calc
    _ ≤ e^l := Nat.le_of_dvd (by positivity) hd
    _ ≤ (L^2)^l := Nat.pow_le_pow_left hsmall _
    _ ≤ (L^2)^(4*t) := Nat.pow_le_pow_right (he.trans_le hsmall) hlt
    _ = (L^8)^t := by rw [pow_mul,← pow_mul L 2 4]
    _ < n^t := Nat.pow_lt_pow_left h8 ht.ne'

theorem dominant_size (h : Large n L) (he : 2^shift n - rest n = X*Y)
    (hy : Y ≤ X) (ha : X ≤ 2^a) : n ≤ 3*a := by
  obtain ⟨_,_,hn,_,hr⟩ := h.parts
  have h1 := Nat.sub_add_cancel (rest_lt h.parts.1).le
  have hh : 2^shift n ≤ 2^(2*a+L+1) := by
    have h2 : X*Y ≤ 2^(2*a+L) := by
      apply (Nat.mul_le_mul ha (hy.trans ha)).trans
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have h3 := hr.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : L ≤ 2*a+L))
    rw [pow_succ]; omega
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh
  have := h.first
  have := h.lo
  omega

theorem old_at (h : ¬∃ p, Prim n p) (hp : p.Prime) (hd : p ∣ 2^n-n) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ p ∣ 2^k-k := by
  by_contra! hn
  exact h ⟨p,hp,hd,hn⟩

theorem dominant_bound (h : Large n L) (hbad : ¬∃ p, Prim n p)
    (hp : p.Prime) (hv : 0 < v) (he : 2^shift n - rest n = p^v*Y) (hy : Y ≤ p^v) :
    p ≤ 2^(2560*L) := by
  have hd : p^v ∣ 2^n-n := by
    rw [split_sub h.parts.1,he]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hd' := (dvd_pow_self p hv.ne').trans hd
  obtain ⟨k,hk,hkn,hpk⟩ := old_at hbad hp hd'
  by_contra! hh
  rcases lifted_power_bound h.up hk hkn hp hv (by decide : 0 < 32)
    (by omega : n ≤ 32*(n/32+1)) hh hpk hd with ⟨hr,hpk'⟩|hu
  · have h3 := dominant_size h he hy ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hpk').trans
      (Nat.sub_le _ _))
    apply no_large_relation h hr _ h3
    apply no_power_two_ratio (D := 0) (T := 3) hr _ h3 hpk hd'
    rw [pow_zero,one_mul]
    exact (Nat.pow_le_pow_left h.up 3).trans_lt (by rw [← pow_mul]; exact
      (Nat.pow_le_pow_right (by decide) (by omega : L*3 ≤ 2560*L)).trans_lt hh)
  · have := dominant_size h he hy hu
    have := h.first
    have := h.lo
    omega

def threshold (n L : ℕ) := 2^(n/L^30+1)*n^(L^30)

theorem height_fit (h : Large n L) (hq : q.Prime) (hsmall : q ≤ threshold n L) :
    16*cost (2560*L) (Nat.log 2 q+1) L + L ≤ shift n := by
  have hl := h.lo
  have hu : threshold n L ≤ 2^(n/L^30+1+L*L^30) := by
    rw [threshold,pow_add 2 (_+1),pow_mul 2 L]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.up _)
  have hq' : Nat.log 2 q ≤ n/L^30+1+L*L^30 :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.pow_log_le_self _ hq.ne_zero).trans (hsmall.trans hu))
  have h1 : 1024*L^24 ≤ L^30 := by
    exact (Nat.mul_le_mul hl le_rfl).trans (by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by decide))
  have h2 := Nat.div_mul_le_self n (L^30)
  have h3 := h.lower (by decide : 55 ≤ 63)
  have h4 := h.lower (by decide : 24 ≤ 63)
  have h5 := h.first
  have h6 := h.parts.2.2.1
  have h7 := cost_upper hl (Nat.log 2 q+1)
  nlinarith only [h2,h3,h4,h5,h6,h7,Nat.mul_le_mul_right (n/L^30) h1,
    Nat.mul_le_mul_left (L^24) hq']

theorem factor_bit {a : ℕ} (hp : p.Prime) (h : p^v ≤ 2^a) :
    v ≤ a ∧ (Nat.log 2 p+1)*v ≤ 2*a := by
  have h1 : v ≤ a := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left hp.two_le v).trans h)
  have h2 : Nat.log 2 p*v ≤ a := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]; exact (Nat.pow_le_pow_left (Nat.pow_log_le_self _ hp.ne_zero) _).trans h
  rw [add_mul,one_mul]; exact ⟨h1,by omega⟩

theorem small_impossible (h : Large n L) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) (hv : 0 < v)
    (he : 2^shift n - rest n = p^v*q^w)
    (hn : n ≤ 3*(2560*L*v)) (hsmall : q ≤ threshold n L) : False := by
  have hl := h.lo
  have h1 := height_fit h hq hsmall
  have h2 := h.parts.2.2.2.1
  have h3 := h.parts.2.2.2.2
  have hu := he.symm.trans_le (Nat.sub_le _ _)
  have hv' := (factor_bit hp ((Nat.le_mul_of_pos_right _ (pow_pos hq.pos w)).trans hu)).1
  have hw' := (factor_bit hq ((Nat.le_mul_of_pos_left _ (pow_pos hp.pos v)).trans hu)).2
  apply pair_gap (w := w) (b := Nat.log 2 q+1) hp hq hp2 hq2 hpq (by positivity : 0 < 2560*L)
    (by omega) (Nat.lt_pow_succ_log_self (by decide) _).le hv (by omega) (h2.trans h.up)
    (hv'.trans (h2.trans h.up)) (by nlinarith only [h2,hn,show 0 ≤ L*v by positivity])
    (by nlinarith only [hw',h2,hn,show 0 ≤ L*v by positivity]) (by omega)
  constructor
  · rw [Nat.sub_eq_zero_of_le hu,mul_zero]; omega
  · rw [← he,Nat.sub_sub_self (rest_lt h.parts.1).le]
    exact (Nat.mul_le_mul_left _ h3).trans (by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) h1)

theorem both_impossible (h : Large n L) (hbad : ¬∃ p, Prim n p)
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (hv : 0 < v) (hw : 0 < w) (he : 2^shift n - rest n = p^v*q^w) (hy : q^w ≤ p^v) : False := by
  have ha := dominant_bound h hbad hp hv he hy
  have hn := dominant_size h he hy (by rw [pow_mul]; exact Nat.pow_le_pow_left ha _ :
    p^v ≤ 2^(2560*L*v))
  by_cases hs : q ≤ threshold n L
  · exact small_impossible h hp hq hp2 hq2 hpq hv he hn hs
  have hd : q^w ∣ 2^n-n := by
    rw [split_sub h.parts.1,he]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hd' := (dvd_pow_self q hw.ne').trans hd
  obtain ⟨k,hk,hkn,hqk⟩ := old_at hbad hq hd'
  have hl := h.lo
  have ht : 0 < L^30 := by positivity
  have hT := h.lower (by decide : 30 ≤ 63)
  have h3 : 3 ≤ n/L^30+1 := Nat.succ_le_succ ((Nat.le_div_iff_mul_le ht).mpr (by omega))
  have hh : n ≤ L^30*(n/L^30+1) := (Nat.div_lt_iff_lt_mul ht).mp
    (Nat.lt_succ_self _) |>.le.trans_eq (mul_comm _ _)
  obtain ⟨hpow,hr,hu⟩ := large_prime_structure hk hkn hqk hd' hh h3 hq (by omega) (lt_of_not_ge hs)
  have hv' := (factor_bit hp ((Nat.le_mul_of_pos_right _ (pow_pos hq.pos w)).trans
    (he.symm.trans_le (Nat.sub_le _ _)))).1
  exact exception_impossible h hp hq hp2 hq2 ha (hv'.trans (h.parts.2.2.2.1.trans h.up)) hr hpow he (hu _ hd)

end PrimeCollision.PairGrid

namespace PrimeCollision
open OMA.S_oeis_a242292 Finset PairGrid

theorem primitive_of_two_odd (hc : okRelations = true) {n : ℕ}
    (hn : 2^1024 ≤ n) (h : ((2^n-n).primeFactors.erase 2).card ≤ 2) :
    ∃ p : ℕ, Prim n p := by
  by_cases h1 : ((2^n-n).primeFactors.erase 2).card ≤ 1
  · exact primitive_of_one_odd hc ((Nat.pow_le_pow_right (by decide) (by decide)).trans hn) h1
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hz : 0 < 2^n-n := Nat.sub_pos_of_lt Nat.lt_two_pow_self
  let L := Nat.log 2 n+1
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have hL : Large n L := ⟨by unfold L; omega,
    (log_sixtyfour hl).trans (Nat.pow_log_le_self 2 hn'.ne'),
    (Nat.lt_pow_succ_log_self (by decide) _).le⟩
  obtain ⟨p,q,hpq,he⟩ := card_eq_two.mp
    (show ((2^n-n).primeFactors.erase 2).card = 2 by omega)
  have hx (r : ℕ) (hr : r ∈ ({p,q} : Finset ℕ)) :
      r ≠ 2 ∧ r.Prime ∧ 0 < (2^n-n).factorization r := by
    rw [← he] at hr
    obtain ⟨hr2,hr'⟩ := mem_erase.mp hr
    obtain ⟨hrp,hrd,_⟩ := Nat.mem_primeFactors.mp hr'
    exact ⟨hr2,hrp,(hrp.dvd_iff_one_le_factorization hz.ne').mp hrd⟩
  obtain ⟨hp2,hp,hv⟩ := hx p (by simp)
  obtain ⟨hq2,hq,hw⟩ := hx q (by simp)
  have heq := odd_split hz hpq he
  rw [sub_factor_two hn'] at heq
  have e := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^n.factorization 2)
    ((split_sub hn').symm.trans heq)
  by_contra hbad
  rcases le_total (q^(2^n-n).factorization q) (p^(2^n-n).factorization p) with hle|hle
  · exact both_impossible hL hbad hp hq hp2 hq2 hpq hv hw e hle
  · rw [mul_comm] at e
    exact both_impossible hL hbad hq hp hq2 hp2 hpq.symm hw hv e hle

end PrimeCollision

