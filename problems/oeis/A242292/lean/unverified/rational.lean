import collide
namespace PrimeCollision.RationalGrid
open PairGrid RealGrid Real Plane
noncomputable section
variable {p d e v N L K i j k S D s : ℕ}

def mu (v d e : ℕ) := slope v d - slope v e
def off (K e : ℕ) := K * Real.log e

theorem mu_pos (he : 0 < e) (hd : e < d) : 0 ≤ mu v d e := by
  apply sub_nonneg.mpr
  exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
    (by exact_mod_cast hd.le)) (by positivity)

theorem off_pos (he : 0 < e) : 0 ≤ off K e :=
  mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast he : 1 ≤ (e:ℝ)))

theorem exp_denom (he : 0 < e) (hd : 0 < d) (hv : 0 < v) (K x z s : ℕ) :
    exp ((s:ℝ)*(off K e+(slope v 2*x+mu v d e*z)))^v * (e:ℝ)^(z*s) =
      ((e:ℝ)^(K*v)*((2:ℝ)^x * (d:ℝ)^z))^s := by
  have he' : 0 < (e:ℝ) := by positivity
  rw [mul_pow,← exp_id hv hd,← pow_mul (e:ℝ)]
  have hp (a : ℕ) : (e:ℝ)^a = exp (a*Real.log e) := by rw [Real.exp_nat_mul,Real.exp_log he']
  rw [hp (z*s),hp (K*v*s),← Real.exp_nat_mul,← Real.exp_nat_mul,← exp_add,← exp_add]
  congr 1
  unfold off mu PairGrid.slope
  push_cast
  have hh : (v:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem rational_good (hp : 0 < p) (hd : 0 < d) (he : 0 < e) (hv : 0 < v)
    (hlo : p^v*e ≤ 2^N*d) (hhi : 2^(16*D)*(2^N*d-p^v*e) ≤ 2^N*d)
    (hj : j*s ≤ v) (hk : k ≤ K) (i : ℕ) :
    Good D (ordinate p d e K i j k) s
      ((s:ℝ)*(off K e+(slope v 2*↑(i*v+j*N)+mu v d e*↑(k*v+j)))) := by
  have hg : Gap D (p^v*e) (2^N*d) := ⟨by rw [Nat.sub_eq_zero_of_le hlo,mul_zero]; omega,hhi⟩
  refine gap_ratio (by positivity) (by positivity) (by positivity) (exp_pos _) hv hj ?_ hg
  apply mul_right_cancel₀ (by positivity : (e:ℝ)^((k*v+j)*s) ≠ 0)
  rw [mul_right_comm _ ((↑(p^v*e):ℝ)^(j*s)),exp_denom he hd hv]
  unfold ordinate mult
  push_cast
  simp only [mul_pow,← pow_mul]
  rw [show (i*v+j*N)*s=i*s*v+N*(j*s) by ring,pow_add,
    show v*(j*s) = j*s*v by ring,
    show (k*v+j)*s = k*s*v + j*s by ring,
    show K*v*s=(K-k)*s*v+k*s*v by
      rw [show (K-k)*s*v+k*s*v=(K-k+k)*s*v by ring,Nat.sub_add_cancel hk]; ring,
    pow_add,pow_add,pow_add]
  ring

def height (v d e K x z : ℕ) := off K e+(slope v 2*x+mu v d e*z)

theorem height_nonneg (he : 0 < e) (hd : e < d) (K x z : ℕ) :
    0 ≤ height v d e K x z :=
  add_nonneg (off_pos he) (add_nonneg (mul_nonneg (slope_pos (by decide)) (by positivity))
    (mul_nonneg (mu_pos he hd) (by positivity)))

theorem height_mono {x z X Z : ℕ} (he : 0 < e) (hd : e < d)
    (hx : x ≤ X) (hz : z ≤ Z) :
    height v d e K x z ≤ height v d e K X Z :=
  add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast hx)
    (slope_pos (by decide))) (mul_le_mul_of_nonneg_left (by exact_mod_cast hz) (mu_pos he hd)))

theorem height_limit {x z : ℕ} (he : 0 < e) (hd : e < d) (hv : 0 < v) (hc : d ≤ 2^L)
    (h : s*(K*L*v+x+L*z) ≤ v*D) :
    exp (s*height v d e K x z) ≤ (2:ℝ)^D := by
  apply le_trans _ (exp_bound hv h)
  apply exp_le_exp.mpr
  have hm : mu v d e ≤ L*slope v 2 :=
    (sub_le_self _ (slope_pos he)).trans (slope_le (he.trans hd) hc)
  have h1 : off K e ≤ (K:ℝ)*L*v*slope v 2 := by
    have h2 := mul_le_mul_of_nonneg_left (slope_le (v := v) he (hd.le.trans hc))
      (show 0 ≤ (K:ℝ)*v by positivity)
    have e1 : off K e = (K:ℝ)*v*slope v e := by
      unfold off PairGrid.slope
      have : (v:ℝ) ≠ 0 := by positivity
      field_simp
    rw [e1]; exact h2.trans_eq (by ring)
  have h2 := add_le_add h1 (add_le_add (le_refl (slope v 2 * (x:ℝ)))
    (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg z)))
  apply (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg s)).trans
  unfold scale PairGrid.slope
  push_cast; exact le_of_eq (by ring)

theorem ordinate_mul {k' K' i' j' : ℕ} (hk : k ≤ K) (hk' : k' ≤ K') :
    ordinate p d e K i j k * ordinate p d e K' i' j' k' =
      ordinate p d e (K+K') (i+i') (j+j') (k+k') := by
  unfold ordinate mult
  rw [show K+K'-(k+k') = K-k+(K'-k') by omega]
  simp only [pow_add]; ring

def z (v : ℕ) (i : Cube K) := i.2.2.val*v+i.2.1.val

theorem Near.pos (h : Near p d e v N L) : 0 < v ∧ 0 < p ∧ 0 < d := by
  have hl := h.lo
  exact ⟨lt_of_lt_of_le (by positivity) h.vbig,lt_of_lt_of_le (by decide) h.ppos,h.epos.trans h.ord⟩

theorem Near.approx (h : Near p d e v N L) (hj : j*s ≤ v) (hk : k ≤ K) (i : ℕ) :
    Good (prec L) (ordinate p d e K i j k) s
      ((s:ℝ)*height v d e K (i*v+j*N) (k*v+j)) :=
  rational_good h.pos.2.1 h.pos.2.2 h.epos h.pos.1 h.low
    ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega : 16*prec L ≤ 32*prec L))).trans
      h.high) hj hk i

theorem good_pair (h : Near p d e v N L) (hJ : 2*K*S ≤ v)
    (a b : Cube K) (s : Fin S) :
    Good (prec L) (y p d e a * y p d e b) s.val ((s.val:ℝ)*
      ((off K e + rate (slope v 2) (mu v d e) (first v N) (z v) a) +
        (off K e + rate (slope v 2) (mu v d e) (first v N) (z v) b))) := by
  have hj := (Nat.mul_le_mul (show a.2.1.val+b.2.1.val ≤ 2*K by omega) s.isLt.le).trans hJ
  have hk := Nat.add_le_add a.2.2.isLt.le b.2.2.isLt.le
  unfold y
  rw [ordinate_mul a.2.2.isLt.le b.2.2.isLt.le]
  apply (show _ = _ from ?_).mp (h.approx hj hk (a.1.val+b.1.val))
  congr 1
  unfold height off rate first z
  push_cast; ring

theorem good_shift (h : Near p d e v N L) (hJ : 2*K*S ≤ v) (hs : S ≤ K)
    (a : Cube K) (b s : Fin S) :
    Good (prec L) (mult d e K b.val * y p d e a) s.val
      ((s.val:ℝ)*(off K e+off K e) +
        (s.val*slope v 2*first v N a+s.val*mu v d e*↑(z v a+b.val*v))) := by
  have hj := (Nat.mul_le_mul (show a.2.1.val ≤ 2*K by omega) s.isLt.le).trans hJ
  have hk := Nat.add_le_add (b.isLt.le.trans hs) a.2.2.isLt.le
  have he : mult d e K b.val = ordinate p d e K 0 0 b.val := by simp [ordinate]
  unfold y
  rw [he,ordinate_mul (b.isLt.le.trans hs) a.2.2.isLt.le,zero_add,zero_add]
  apply (show _ = _ from ?_).mp (h.approx hj hk a.1.val)
  congr 1
  unfold height off first z
  push_cast; ring

end
end PrimeCollision.RationalGrid
