namespace PrimeCollision.RealGrid
open Finset Real
noncomputable section
variable {T S D X : ℕ}
theorem approx_weight {u v t m r : ℝ} {y s : ℕ} (hd : 0 < D) (hu : 0 ≤ u)
    (hU : exp u ≤ (2:ℝ)^D) (hV : exp v ≤ (2:ℝ)^D) (ht : 0 ≤ t) (ht' : t ≤ exp v)
    (hT : ((2:ℝ)^D)^16 * (exp v - t) ≤ ((2:ℝ)^D)^2)
    (hm : 0 ≤ m) (hm' : m ≤ ((2:ℝ)^D)^2) (hr : exp r ≤ (2:ℝ)^D) (hg : Good D y s (r+(u+v))) :
    ((2:ℝ)^D)^5 * |m*(y:ℝ)^s - m*(exp r*(trunc u (16*D)*t))| ≤ 1 := by
  let B := (2:ℝ)^D
  have hb : 2 ≤ B := by unfold B; exact_mod_cast (Nat.le_self_pow hd.ne' 2)
  have h1 : 1 ≤ B := by linarith only [hb]
  have h2 := trunc_le hu (16*D)
  have h3 := approx_tail hu hU
  unfold Good at hg
  rw [Real.exp_add,Real.exp_add] at hg
  have ht0 : 0 ≤ trunc u (16*D) := sum_nonneg fun j _ => term_pos hu _
  have h4 := mul_le_mul h2 ht' ht (exp_pos _).le
  have h5 : B^16 * (exp u * exp v - trunc u (16*D)*t) ≤ B^4 := by
    have ha := mul_le_mul h3 hV (exp_pos _).le (by positivity)
    have hb' := mul_le_mul hT (h2.trans hU) ht0 (by positivity)
    apply le_trans _ (show 2*B^3 ≤ B^4 by
      exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ B^3)).trans_eq (by ring))
    unfold B
    linarith only [ha,hb']
  have h6 : B^16 * |(y:ℝ)^s-exp r*(trunc u (16*D)*t)| ≤ B^6 := by
    have ha := hg.trans (mul_le_mul hr (mul_le_mul hU hV (exp_pos _).le (by positivity))
      (by positivity) (by positivity))
    rw [abs_sub_comm] at ha
    refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (exp r*(exp u*exp v)) _) (by positivity)).trans ?_
    rw [mul_add,abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left h4 (exp_pos r).le)),
      ← mul_sub,mul_left_comm (B^16) (exp r)]
    apply (add_le_add ha (mul_le_mul hr h5 (by positivity) (by positivity))).trans
    have he : B^3 ≤ B^5 := pow_le_pow_right₀ h1 (by decide)
    change B*(B*B)+B*B^4 ≤ B^6
    linarith only [he,mul_le_mul_of_nonneg_right hb (show 0 ≤ B^5 by positivity)]
  rw [← mul_sub,abs_mul,abs_of_nonneg hm,mul_left_comm]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < B^11)
  rw [mul_left_comm,← mul_assoc (B^11),mul_one]
  change m * (B^11*B^5*_) ≤ B^11
  rw [← pow_add]
  apply (mul_le_mul hm' h6 (by positivity) (by positivity)).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ h1 (by decide)

theorem weighted_vanish {Z : ℕ} (θ μ γ : Fin S → ℝ)
    (hG : ∀ s, exp (γ s) ≤ (2:ℝ)^D) (ht : ∀ s, 0 ≤ θ s) (hu : ∀ s, 0 ≤ μ s)
    (hU : ∀ s, exp (θ s*X) ≤ (2:ℝ)^D) (hV : ∀ s, exp (μ s*Z) ≤ (2:ℝ)^D)
    (hX : 0 < X) (hT : X^T ≤ 2^D) (hZ : 0 < Z) (hT' : Z^T ≤ 2^D) (hd : 0 < D)
    (hc : S*(T*T) ≤ 2^D) (hm : 12*((T+16*D)*(T+16*D)) < S*(T*T)) :
    ∃ c : Fin S → ZeroGrid.Coef T T, c ≠ 0 ∧ ∀ x z y : ℕ, x ≤ X → z ≤ Z →
      (∀ s, Good D y s.val (γ s+(θ s*x+μ s*z))) →
      ∑ s : Fin S, ZeroGrid.polyVal (c s) x z * (y:ℤ)^s.val = 0 := by
  let W (i : Fin S × Fin T × Fin T) (r : Fin (T+16*D) × Fin (T+16*D)) :=
    exp (γ i.1) * (axis D X (θ i.1) i.2.1.val r.1.val * axis D Z (μ i.1) i.2.2.val r.2.val)
  have hb : 1 ≤ (2:ℝ)^D := one_le_pow₀ (by norm_num)
  have hw (i r) : W i r ≤ ((2:ℝ)^D)^6 := by
    apply (mul_le_mul (hG i.1) (mul_le_mul (axis_bound (ht _) (hU _) hX hT i.2.1 r.1.val)
      (axis_bound (hu _) (hV _) hZ hT' i.2.2 r.2.val)
      (axis_nonneg (hu _) _ _) (by positivity))
      (mul_nonneg (axis_nonneg (ht _) _ _) (axis_nonneg (hu _) _ _)) (by positivity)).trans
    rw [← pow_add,← pow_succ']
    exact pow_le_pow_right₀ hb (by decide)
  obtain ⟨c,hn,he⟩ := rank_drop
    (fun i r => mul_nonneg (exp_pos _).le (mul_nonneg (axis_nonneg (ht _) _ _) (axis_nonneg (hu _) _ _))) hw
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
      have h := approx_weight hd (mul_nonneg (ht i.1) (Nat.cast_nonneg _)) hU' hV'
        (sum_nonneg fun j _ => term_pos hv' j) (trunc_le hv' _) (approx_tail hv' hV')
        (by positivity) (show (x:ℝ)^i.2.1.val * (z:ℝ)^i.2.2.val ≤ ((2:ℝ)^D)^2 from by
          rw [sq]
          exact mul_le_mul (power_cap i.2.1.isLt.le hX hx hT)
            (power_cap i.2.2.isLt.le hZ hz hT') (by positivity) (by positivity)) (hG i.1) (hg i.1)
      push_cast
      rw [Fintype.sum_prod_type]
      simp only [mul_assoc (exp (γ i.1)),mul_mul_mul_comm (axis D X _ _ _) (axis D Z _ _ _) _ _, ← mul_sum,
        ← sum_mul, axis_eval D _ _ _ hX, axis_eval D _ _ _ hZ]
      rw [mul_mul_mul_comm ((x:ℝ)^i.2.1.val) (trunc _ _) _ _]
      rw [mul_left_comm (exp (γ i.1))]; exact h)
  rw [Fintype.sum_prod_type] at e
  simp only [ZeroGrid.polyVal,Int.natCast_mul,Int.natCast_pow,mul_assoc,sum_mul] at e ⊢
  exact e

end
end PrimeCollision.RealGrid

namespace PrimeCollision.Plane
open Polynomial Finset ZeroGrid TranslateDet RealGrid Real
noncomputable section
variable {U : Type} {T S D M N : ℕ}
theorem offset_line [Fintype U] (hsz : Sizes S T D M N) (x z y : U → ℕ) (θ μ γ : ℝ)
    (hx : ∀ i, x i ≤ M) (hz : ∀ i, z i ≤ N) (hy : Function.Injective y) (hp : ∀ i, 0 < y i)
    (hr : ∀ i, 0 ≤ (γ + rate θ μ x z i))
    (hb : ∀ i (s : Fin S), exp (s.val*((γ + rate θ μ x z i)+(γ + rate θ μ x z i))) ≤ (2:ℝ)^D)
    (hg : ∀ i j (s : Fin S), Good D (y i*y j) s.val (s.val*((γ + rate θ μ x z i)+(γ + rate θ μ x z j))))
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
  exact line_forbidden t (y ∘ f) (fun i => γ + rate θ μ x z (f i)) α (γ+β) hin (hy.comp hfi)
    (fun i => hp _) ht (fun i => hr _) (by
      intro i; change γ+rate θ μ (x ∘ f) (z ∘ f) i = _; rw [he]; ring) (fun i => hb _) (fun i j => hg _ _) hT hsz.pos
    ((Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right T ht')).trans hsz.count) h1 (by simpa)

theorem offset_contra [Fintype U] (hsz : Sizes S T D M N) (x z y : U → ℕ)
    (a b : Fin S → ℕ) (θ μ γ : ℝ) (hγ : 0 ≤ γ) (ht : 0 ≤ θ) (hu : 0 ≤ μ)
    (hx : ∀ i, x i ≤ M) (hz : ∀ i, z i ≤ N) (ha : ∀ i j, z i + a j ≤ N)
    (hy : Function.Injective y) (hp : ∀ i, 0 < y i) (hb : ∀ i, 0 < b i)
    (hbi : Function.Injective b)
    (hG : ∀ s : Fin S, exp (s.val*(γ+γ)) ≤ (2:ℝ)^D)
    (hU : ∀ s : Fin S, exp (s.val*θ*M) ≤ (2:ℝ)^D)
    (hV : ∀ s : Fin S, exp (s.val*μ*N) ≤ (2:ℝ)^D)
    (hB : ∀ i (s : Fin S), exp (s.val*((γ + rate θ μ x z i)+(γ + rate θ μ x z i))) ≤ (2:ℝ)^D)
    (hg : ∀ i j (s : Fin S), Good D (y i*y j) s.val (s.val*((γ + rate θ μ x z i)+(γ + rate θ μ x z j))))
    (hg' : ∀ i j (s : Fin S), Good D (b j*y i) s.val
      (s.val*(γ+γ)+(s.val*θ*x i + s.val*μ*↑(z i+a j))))
    (hfew : ((univ.image (point x z)).offDiag.image delta).card ≤ 8*(univ.image (point x z)).card)
    (hbig : 128*(4*(S*T))^2 ≤ (univ.image (point x z)).card) : False := by
  obtain ⟨c,hc,he⟩ := weighted_vanish (fun s : Fin S => s.val*θ) (fun s => s.val*μ)
    (fun s => s.val*(γ+γ)) hG
    (by intros; positivity) (by intros; positivity) hU hV hsz.mpos
    ((Nat.pow_le_pow_left (show M ≤ 2*M by omega) _).trans hsz.mx) hsz.npos
    ((Nat.pow_le_pow_left (show N ≤ 2*N by omega) _).trans hsz.nz) hsz.pos hsz.count hsz.rank2
  obtain ⟨g,hne,h1,h2,he'⟩ := plane_eliminate hc a b hb hbi
  have hst := hsz.rank1
  obtain ⟨s,hs,hbig',hal⟩ := aligned_points hfew hbig hne (by omega) (by
    intro t ht'
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht'
    exact he' _ _ _ (hp i) fun j => he _ _ _ (hx i) (ha i j) (hg' i j))
  exact offset_line hsz x z y θ μ γ hx hz hy hp (by intro i; unfold rate; positivity)
    hB hg hs hal (by omega)

end
end PrimeCollision.Plane

namespace PrimeCollision.RealGrid
set_option maxHeartbeats 800000 in
theorem near_power_relative {v N p q L : ℕ} (hl : 2 ≤ L) (hnL : N ≤ 2^L)
    (hp : 2 ≤ p) (hq : q.Prime) (hqp : q ∣ p) (hq2 : ¬ q ∣ 2)
    (h : p^v ≤ 2^N) (hm : N ≤ L*v) (hb : 2^(2^44*L^3)*(2^N-p^v) ≤ 2^N) :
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
  have hfit : b^2 ≤ 4*L := by
    apply Nat.le_of_mul_le_mul_left _ hv'
    nlinarith only [hhi,hm]
  have hcost : 2^(8*D)*(2^N-p^v) ≤ 2^N := by
    apply le_trans _ hb
    apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_right (by decide)
    unfold D S
    nlinarith only [Nat.mul_le_mul_right (L^2) hfit,show 0 ≤ L^3 by positivity]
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

namespace PrimeCollision.RationalGrid
open PairGrid RealGrid
variable {A B P R r D U p q d e N v L K i j i' j' : ℕ}

theorem pow_relative (h : A ≤ B) (hg : U*(B-A) ≤ B) (r : ℕ) :
    U*(B^r-A^r) ≤ r*B^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have he : B^(r+1)-A^(r+1) = (B^r-A^r)*B + A^r*(B-A) := by
      rw [pow_succ,pow_succ,Nat.sub_mul,Nat.mul_sub]
      have := Nat.mul_le_mul_right B (Nat.pow_le_pow_left h r)
      have := Nat.mul_le_mul_left (A^r) h
      omega
    rw [he,pow_succ]
    nlinarith only [Nat.mul_le_mul_right B ih, Nat.mul_le_mul
      (Nat.pow_le_pow_left h r) hg]

theorem lift_ratio (hB : 0 < B) (h : A ≤ B) (hg : 2^(32*D)*(B-A) ≤ B)
    (hr : r ≤ 2^(16*D)) (he : P*B^r = R*A^r) :
    P ≤ R ∧ 2^(16*D)*(R-P) ≤ R := by
  have hb := pow_pos hB r
  have h1 : P ≤ R := Nat.le_of_mul_le_mul_right (he.trans_le
    (Nat.mul_le_mul_left R (Nat.pow_le_pow_left h r))) hb
  refine ⟨h1,?_⟩
  have hu := pow_relative h hg r
  rw [show 32*D=16*D+16*D by omega,pow_add] at hu
  have hh : 2^(16*D)*(B^r-A^r) ≤ B^r := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(16*D))
    rw [← mul_assoc]; exact hu.trans (Nat.mul_le_mul_right _ hr)
  apply Nat.le_of_mul_le_mul_right _ hb
  rw [mul_assoc,Nat.sub_mul,he,← Nat.mul_sub,mul_left_comm]
  exact Nat.mul_le_mul_left R hh

theorem collide_id (hp : 0 < p) (hi : i ≤ N*r+i') (hj : j' ≤ v*r+j)
    (he : 2^i*p^j*d^r = 2^i'*p^j'*e^r) :
    p^(v*r+j-j')*(2^N*d)^r = 2^(N*r+i'-i)*(p^v*e)^r := by
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2^i*p^j')
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
  calc
    _ = p^(v*r+j-j')*p^j'*2^(N*r)*(2^i*d^r) := by ring
    _ = 2^(N*r)*p^(v*r)*(2^i*p^j*d^r) := by
      rw [← pow_add,Nat.sub_add_cancel hj,pow_add]; ring
    _ = 2^(N*r+i'-i)*2^i*(p^(v*r)*e^r)*p^j' := by
      rw [← pow_add,Nat.sub_add_cancel hi,pow_add,he]; ring
    _ = _ := by ring

def side (L : ℕ) := 2^128*L^12
def prec (L : ℕ) := 2^155*L^15

structure Near (p d e v N L : ℕ) : Prop where
  lo : 2 ≤ L
  ppos : 2 ≤ p
  ord : e < d
  epos : 0 < e
  cap : d ≤ 2^L
  vcap : v ≤ 2^L
  ncap : N ≤ 2^L
  coeff : N ≤ L*v
  vbig : 2^180*L^18 ≤ v
  nbig : side L ≤ N
  low : p^v*e ≤ 2^N*d
  high : 2^(32*prec L)*(2^N*d-p^v*e) ≤ 2^N*d

theorem Near.lower (h : Near p d e v N L) : 2*side L ≤ v ∧ 2*(2^40*(4*L)^2) ≤ v := by
  have hl := h.lo
  constructor
  · unfold side
    rw [← mul_assoc]
    exact (Nat.mul_le_mul (by decide : 2*2^128 ≤ 2^180)
      (Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 12 ≤ 18))).trans h.vbig
  · apply le_trans _ h.vbig
    nlinarith only [Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 2 ≤ 18),sq_nonneg L]

theorem Near.precise (h : Near p d e v N L) :
    L ≤ 16*prec L ∧ 2^44*(4*L)^3 ≤ 16*prec L := by
  have hl := h.lo
  unfold prec
  constructor
  · nlinarith only [Nat.le_self_pow (by decide : 15 ≠ 0) L,show 0 ≤ L^15 by positivity]
  · nlinarith only [Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 3 ≤ 15),
      show 0 ≤ L^15 by positivity]

theorem collide_absurd (h : Near p d e v N L) (hq : q.Prime) (hqp : q ∣ p) (hq2 : ¬ q ∣ 2)
    (hr : 0 < r) (hr' : r ≤ side L)
    (hi : i ≤ side L) (hi' : i' ≤ side L) (hj' : j' ≤ side L)
    (he : 2^i*p^j*d^r = 2^i'*p^j'*e^r) : False := by
  let M := N*r+i'-i
  let V := v*r+j-j'
  have h1 := h.lower.1
  have h2 := h.lower.2
  have h3 := h.nbig
  have h4 := Nat.le_mul_of_pos_right N hr
  have h5 := Nat.le_mul_of_pos_right v hr
  have hp := h.ppos
  have he' := collide_id (by omega : 0 < p)
    (by omega : i ≤ N*r+i') (by omega : j' ≤ v*r+j) he
  have hd : 0 < d := h.epos.trans h.ord
  have hl := h.lo
  have hr2 := hr'.trans (h.nbig.trans h.ncap)
  obtain ⟨hlo,hhi⟩ := lift_ratio (by positivity) h.low h.high
    (hr2.trans (Nat.pow_le_pow_right (by decide) h.precise.1)) he'
  have hM : M ≤ 2^(4*L) := by
    have hu := Nat.mul_le_mul h.ncap hr2
    rw [← pow_add] at hu
    have hu' := hi'.trans (h.nbig.trans (h.ncap.trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : L ≤ L+L))))
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : L+L+1 ≤ 4*L))
    rw [pow_succ]; unfold M; omega
  have hV : 2^40*(4*L)^2 ≤ V := by unfold V; omega
  have hv : v*r ≤ 2*V := by unfold V; omega
  have hm : M ≤ 4*L*V := by
    have hu := Nat.mul_le_mul_right r h.coeff
    have hb : M ≤ 2*(N*r) := by unfold M; omega
    nlinarith only [hb,hu,Nat.mul_le_mul_left L hv]
  exact (near_power_relative (by omega) hM hp hq hqp hq2 hlo hm
    ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h.precise.2)).trans hhi)).not_ge hV

def mult (d e K k : ℕ) := d^k*e^(K-k)
def ordinate (p d e K i j k : ℕ) := 2^i*p^j*mult d e K k

theorem mult_pos (hd : 0 < d) (he : 0 < e) (K k : ℕ) : 0 < mult d e K k := by
  unfold mult; positivity

theorem mult_strict (he : 0 < e) (hd : e < d) {i j K : ℕ} (hij : i < j) (hj : j ≤ K) :
    mult d e K i < mult d e K j := by
  unfold mult
  rw [show K-i=(j-i)+(K-j) by omega,pow_add,← mul_assoc,
    show d^j=d^i*d^(j-i) by rw [← pow_add,Nat.add_sub_of_le hij.le]]
  exact Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hd (by omega : j-i ≠ 0))
      (pow_pos (he.trans hd) _)) (by positivity)

theorem unequal_last (h : Near p d e v N L) (hq : q.Prime) (hqp : q ∣ p) (hq2 : ¬ q ∣ 2)
    {k k' : ℕ} (hi : i ≤ side L) (hi' : i' ≤ side L) (hj' : j' ≤ side L)
    (hk : k ≤ side L) (hk' : k' < k)
    (he : ordinate p d e (side L) i j k = ordinate p d e (side L) i' j' k') : False := by
  have he' := h.epos
  have hd := he'.trans h.ord
  apply collide_absurd h hq hqp hq2 (by omega : 0 < k-k') (by omega) hi hi' hj' (j := j)
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < d^k'*e^(side L-k))
  unfold ordinate mult at he
  rw [show d^k = d^(k-k')*d^k' by rw [← pow_add,Nat.sub_add_cancel hk'.le],
    show e^(side L-k') = e^(k-k')*e^(side L-k) by rw [← pow_add]; congr 1; omega] at he
  nlinarith only [he]

abbrev Cube (K : ℕ) := Box K K K
def y (p d e : ℕ) (i : Cube K) := ordinate p d e K i.1.val i.2.1.val i.2.2.val

theorem y_injective (h : Near p d e v N L) (hq : q.Prime) (hqp : q ∣ p) (hq2 : ¬ q ∣ 2) :
    Function.Injective (y (K := side L) p d e) := by
  intro a b he
  have he' := h.epos
  have hd := he'.trans h.ord
  have h3 : a.2.2 = b.2.2 := by
    apply Fin.ext
    rcases lt_trichotomy a.2.2.val b.2.2.val with hl|hl|hl
    · exact (unequal_last h hq hqp hq2 b.1.isLt.le a.1.isLt.le a.2.1.isLt.le b.2.2.isLt.le hl he.symm).elim
    · exact hl
    · exact (unequal_last h hq hqp hq2 a.1.isLt.le b.1.isLt.le b.2.1.isLt.le a.2.2.isLt.le hl he).elim
  unfold y ordinate at he
  rw [h3] at he
  have heq := Nat.eq_of_mul_eq_mul_right (mult_pos hd he' _ _) he
  have hp := h.ppos
  have hc := ZeroGrid.yy_inj (by omega : 0 < p) hq hqp hq2
    (i := (a.1.val,a.2.1.val)) (j := (b.1.val,b.2.1.val)) heq
  exact Prod.ext (Fin.ext (congrArg Prod.fst hc))
    (Prod.ext (Fin.ext (congrArg Prod.snd hc)) h3)

end PrimeCollision.RationalGrid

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

namespace PrimeCollision.RationalGrid
open Finset Plane Real RealGrid PairGrid
noncomputable section
variable {p q d e v N L K S T D M Z : ℕ}
def cubePoints (v N K : ℕ) := (univ : Finset (Cube K)).image
  (point (first v N) (z v))

def diff (K v N : ℕ) (u : ℕ × ℕ × ℕ) : Point :=
  (((u.1:ℚ)-K)*v+(u.2.1-K:ℚ)*N, ((u.2.2:ℚ)-K)*v+(u.2.1-K:ℚ))

theorem cube_few :
    ((cubePoints v N K).offDiag.image delta).card ≤ 8*(K*(K*K)) := by
  let F := range (2*K) ×ˢ range (2*K) ×ˢ range (2*K)
  have hs : ((cubePoints v N K).offDiag.image delta) ⊆ F.image (diff K v N) := by
    intro t ht
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp ht
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨(j.1.val+K-i.1.val,j.2.1.val+K-i.2.1.val,j.2.2.val+K-i.2.2.val),?_,?_⟩
    · simp only [F,mem_product,mem_range]
      omega
    simp only [delta,diff,point,first,z,
      Nat.cast_sub (by omega : i.1.val ≤ j.1.val+K),
      Nat.cast_sub (by omega : i.2.1.val ≤ j.2.1.val+K),
      Nat.cast_sub (by omega : i.2.2.val ≤ j.2.2.val+K)]
    push_cast
    ext <;> simp <;> ring
  apply ((card_le_card hs).trans card_image_le).trans
  simp only [F,card_product,card_range]
  exact le_of_eq (by ring)


theorem cube_card (h : K ≤ v) : (cubePoints v N K).card = K*(K*K) := by
  have hi : Function.Injective (point (first v N) (z v) (U := Cube K)) := by
    intro i j e
    have h1 : first v N i = first v N j := Nat.cast_injective (R := ℚ) (congrArg Prod.fst e)
    have h2 : z v i = z v j := Nat.cast_injective (R := ℚ) (congrArg Prod.snd e)
    have hv := i.2.1.isLt.trans_le h
    have hv' := j.2.1.isLt.trans_le h
    have h3 := congrArg (· % v) h2
    simp [z,Nat.add_mod,Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt hv'] at h3
    unfold first at h1
    unfold z at h2
    rw [h3] at h1 h2
    exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < v) (Nat.add_right_cancel h1)))
      (Prod.ext (Fin.ext h3) (Fin.ext
        (Nat.eq_of_mul_eq_mul_right (by omega : 0 < v) (Nat.add_right_cancel h2))))
  simp [cubePoints,card_image_of_injective _ hi,Cube,Box]

theorem cube_bounds (h : Near p d e v N L) (hs : S ≤ K) (a : Cube K) {j : ℕ} (hj : j ≤ S) :
    first v N a ≤ 2*K*L*v ∧ z v a + j*v ≤ 4*K*v := by
  have hv := h.pos.1
  have hl := h.lo
  constructor
  · apply (xcap (M := K*v+K*N) le_rfl a).trans
    nlinarith only [Nat.mul_le_mul_left K h.coeff,
      Nat.mul_le_mul_right (K*v) (by omega : 1 ≤ L)]
  unfold z
  have h1 := Nat.mul_le_mul_right v a.2.2.isLt.le
  have h2 := Nat.mul_le_mul_right v (hj.trans hs)
  have h3 := a.2.1.isLt.le.trans (Nat.le_mul_of_pos_right K hv)
  nlinarith only [h1,h2,h3,show 0 ≤ K*v by positivity]

theorem height_limits (h : Near p d e v N L)
    (hh : 2*S*(K*L*v+M+L*Z) ≤ v*D) (s : Fin S) :
    exp (s.val*(off K e+off K e)) ≤ (2:ℝ)^D ∧
    exp (s.val*slope v 2*M) ≤ (2:ℝ)^D ∧
    exp (s.val*mu v d e*Z) ≤ (2:ℝ)^D ∧
    ∀ x z : ℕ, x ≤ M → z ≤ Z →
      exp (s.val*(height v d e K x z+height v d e K x z)) ≤ (2:ℝ)^D := by
  have hm := height_limit h.epos h.ord h.pos.1 h.cap
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 s.isLt.le)).trans hh)
  have hh' : exp ((s.val:ℝ)*(height v d e K M Z+height v d e K M Z)) ≤ (2:ℝ)^D := by
    rw [← two_mul,← mul_assoc,mul_comm (s.val:ℝ)]
    push_cast at hm
    exact hm
  have h1 := off_pos (K := K) h.epos
  have h2 := mul_nonneg (slope_pos (v := v) (by decide : 0 < 2)) (Nat.cast_nonneg M)
  have h3 := mul_nonneg (mu_pos (v := v) h.epos h.ord) (Nat.cast_nonneg Z)
  refine ⟨?_,?_,?_,?_⟩
  · apply le_trans _ hh'
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold height; linarith only [h1,h2,h3]
  · apply le_trans _ hh'
    rw [mul_assoc]
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold height; linarith only [h1,h2,h3]
  · apply le_trans _ hh'
    rw [mul_assoc]
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold height; linarith only [h1,h2,h3]
  intro x z hx hz
  apply le_trans _ hh'
  have hu := height_mono (v := v) (K := K) h.epos h.ord hx hz
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add hu hu) (by positivity))

theorem cube_contra (h : Near p d e v N L) (hq : q.Prime) (hqp : q ∣ p) (hq2 : ¬q ∣ 2)
    (hs : S ≤ side L) (hJ : 2*side L*S ≤ v)
    (hsz : Sizes S T (prec L) (2*side L*L*v) (4*side L*v))
    (hh : 2*S*(side L*L*v+2*side L*L*v+L*(4*side L*v)) ≤ v*prec L)
    (hbig : 128*(4*(S*T))^2 ≤ side L*(side L*side L)) : False := by
  have hc := cube_card (N := N) (show side L ≤ v by have := h.lower.1; omega)
  have hu (s : Fin S) := height_limits h hh s
  have hx (i : Cube (side L)) := (cube_bounds h hs i (Nat.zero_le _)).1
  have hz (i : Cube (side L)) : z v i ≤ 4*side L*v := by
    simpa using (cube_bounds h hs i (Nat.zero_le _)).2
  have hp := h.pos.2.1
  have hd := h.pos.2.2
  have he := h.epos
  refine offset_contra (U := Cube (side L)) hsz (first v N) (z v) (y p d e)
    (fun i => i.val*v) (fun i => mult d e (side L) i.val) (slope v 2) (mu v d e)
    (off (side L) e) (off_pos he) (slope_pos (by decide)) (mu_pos he h.ord) hx hz
    (fun i j => (cube_bounds h hs i j.isLt.le).2) (y_injective h hq hqp hq2)
    (by intro i; unfold y ordinate mult; positivity) (fun i => mult_pos hd he _ _) ?_
    (fun s => (hu s).1) (fun s => (hu s).2.1) (fun s => (hu s).2.2.1)
    (fun i s => (hu s).2.2.2 _ _ (hx i) (hz i))
    (good_pair h hJ) (good_shift h hJ hs) ?_ (hbig.trans_eq hc.symm)
  · intro i j h'
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hh|hh|hh
    · exact ((mult_strict he h.ord hh (j.isLt.le.trans hs)).ne h').elim
    · exact hh
    exact ((mult_strict he h.ord hh (i.isLt.le.trans hs)).ne h'.symm).elim
  exact cube_few.trans_eq (congrArg (8*·) hc.symm)

theorem rational_impossible (h : Near p d e v N L) (hq : q.Prime) (hqp : q ∣ p)
    (hq2 : ¬q ∣ 2) : False := by
  let S := 2^20*L^2
  let K := side L
  let T := 16*K*S
  have hl := h.lo
  have hv := h.pos.1
  have hK : 0 < K := by unfold K side; positivity
  have hs : 0 < S := by unfold S; positivity
  have ht : 0 < T := by unfold T; positivity
  have hsk : S ≤ K := Nat.mul_le_mul (by decide : 2^20 ≤ 2^128)
    (Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 2 ≤ 12))
  have hJ : 2*K*S ≤ v := by
    apply le_trans _ h.vbig
    unfold K side S
    nlinarith only [Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 14 ≤ 18),
      show 0 ≤ L^18 by positivity]
  have hd : prec L = 8*L*T := by unfold prec T K side S; ring
  have hsd : S ≤ prec L := by
    rw [hd]
    exact (Nat.le_mul_of_pos_left S (show 0 < 16*K by positivity)).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  have hk := h.nbig.trans h.ncap
  have hM : 2*(2*K*L*v) ≤ 2^(8*L) := by
    have hu := Nat.mul_le_mul (Nat.mul_le_mul hk (Nat.lt_two_pow_self.le : L ≤ 2^L)) h.vcap
    rw [← pow_add,← pow_add] at hu
    exact le_trans (show 2*(2*K*L*v) ≤ 2^(2+(L+L+L)) by
      rw [pow_add 2 2]
      change K*L*v ≤ _ at hu
      nlinarith only [hu]) (Nat.pow_le_pow_right (by decide) (by omega))
  have hZ : 2*(4*K*v) ≤ 2^(8*L) := by
    apply le_trans _ hM
    nlinarith only [Nat.mul_le_mul_right (K*v) hl]
  have hsize := size_bound hl ht (show S = 2^20*L^2 from rfl) hd hsd
    (by positivity) (by positivity) hM hZ
  apply cube_contra h hq hqp hq2 hsk hJ hsize
  · rw [hd]
    unfold T K
    nlinarith only [show 0 ≤ S*side L*L*v by positivity]
  · unfold T K S side
    nlinarith only [Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 32 ≤ 36),
      show 0 ≤ L^36 by positivity]

end
end PrimeCollision.RationalGrid

namespace PrimeCollision.RationalGrid
open PairGrid
variable {m b l t C v N n k u r d e : ℕ}

theorem height_log (hb : 1024 ≤ b) (hm : b^64 ≤ m) : 2^180*(4*b)^20 ≤ m := by
  apply le_trans _ hm
  rw [mul_pow,← mul_assoc]
  have h1 : 2^180*4^20 ≤ b^44 :=
    (by decide : 2^180*4^20 ≤ 1024^44).trans (Nat.pow_le_pow_left hb _)
  exact (Nat.mul_le_mul_right (b^20) h1).trans_eq (by rw [← pow_add])

theorem shift_size (hb : 1024 ≤ b) (hbm : 2^180*(4*b)^20 ≤ m)
    (hn : m ≤ N+5*b+1) (hnv : N ≤ 4*b*v) :
    2^180*(4*b)^18 ≤ v ∧ side (4*b) ≤ N ∧ 32*prec (4*b)+2*b ≤ N := by
  have h1 : 4*b ≤ (4*b)^20 := Nat.le_self_pow (by decide) _
  have h2 : 1024*(4*b)^19 ≤ (4*b)^20 := by
    rw [pow_succ' _ 19]
    exact Nat.mul_le_mul_right _ (by omega)
  have h3 : 2^180*(4*b)^19 ≤ N := by
    have h4 := Nat.mul_le_mul_left (2^180) h2
    omega
  refine ⟨?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 4*b)
    exact (show 4*b*(2^180*(4*b)^18) = 2^180*(4*b)^19 by ring).trans_le (h3.trans hnv)
  · exact (Nat.mul_le_mul (by decide : 2^128 ≤ 2^180)
      (Nat.pow_le_pow_right (by omega : 0 < 4*b) (by decide : 12 ≤ 19))).trans h3
  · have h4 := Nat.pow_le_pow_right (by omega : 0 < 4*b) (by decide : 15 ≤ 19)
    have h5 : 4*b ≤ (4*b)^19 := Nat.le_self_pow (by decide) _
    unfold prec; omega

theorem quotient_coeff (hb : 0 < b) (hm : m ≤ 2^b) (ht : t ≤ m)
    (hl : 0 < l) (hc : C ≤ m^2) (hv : 0 < v)
    (hu : 2^N*l ≤ C^v*t+m^2) : N ≤ 4*b*v := by
  have h1 : C^v ≤ 2^(b*2*v) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (hc.trans (Nat.pow_le_pow_left hm _)) _
  have h2 : C^v*t ≤ 2^(b*2*v+b) := by
    rw [pow_add]; exact Nat.mul_le_mul h1 (ht.trans hm)
  have h3 : m^2 ≤ 2^(b*2*v+b) := by
    apply (Nat.pow_le_pow_left hm 2).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ((Nat.le_mul_of_pos_right _ hv).trans (by omega))
  have h4 := (Nat.le_mul_of_pos_right _ hl).trans hu
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show b*2*v+b+1 ≤ 4*b*v by nlinarith))
  rw [pow_succ]; omega

theorem near_relation (hb : 1024 ≤ b) (hm : m ≤ 2^b) (hbm : b^64 ≤ m)
    (hN : N ≤ m) (hn : m ≤ N+5*b+1)
    (hc : C ≤ m^2) (hp : 2 ≤ C) (ht : 0 < t) (htl : t < l) (hl : l ≤ m)
    (hv : 0 < v) (hvm : v ≤ m)
    (hlo : C^v*t ≤ 2^N*l) (hhi : 2^N*l ≤ C^v*t+m^2) :
    Near C l t v N (4*b) := by
  have hu := quotient_coeff (by omega) hm (htl.le.trans hl) (ht.trans htl) hc hv hhi
  obtain ⟨h1,h2,h3⟩ := shift_size hb (height_log hb hbm) hn hu
  have h4 := hm.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b ≤ 4*b))
  refine ⟨by omega,hp,htl,ht,hl.trans h4,hvm.trans h4,hN.trans h4,hu,h1,h2,hlo,?_⟩
  apply (Nat.mul_le_mul_left _ ((show 2^N*l-C^v*t ≤ m^2 by omega).trans
    (Nat.pow_le_pow_left hm 2))).trans
  rw [← pow_mul,← pow_add]
  exact (Nat.pow_le_pow_right (by decide) (by omega : 32*prec (4*b)+b*2 ≤ N)).trans
    (Nat.le_mul_of_pos_right _ (ht.trans htl))

theorem relation_bounds {a : ℕ}
    (he : e < d) (hr : r < u) (hh : a ≤ m^2)
    (hx : l*(2^u*C^e) = t*(2^r*C^d)+a) (hc : 0 < C) :
    C^(d-e)*t ≤ 2^(u-r)*l ∧ 2^(u-r)*l ≤ C^(d-e)*t+m^2 := by
  have hp : 0 < 2^r*C^e := by positivity
  have h1 : 2^r*C^e*(2^(u-r)*l) = l*(2^u*C^e) := by
    rw [show u = r+(u-r) from (Nat.add_sub_of_le hr.le).symm] at *
    simp only [Nat.add_sub_cancel_left,pow_add]; ring
  have h2 : 2^r*C^e*(C^(d-e)*t) = t*(2^r*C^d) := by
    calc
      _ = t*(2^r*(C^e*C^(d-e))) := by ring
      _ = _ := by rw [← pow_add,Nat.add_sub_of_le he.le]
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hp
    rw [h1,h2,hx]; omega
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [h1,mul_add,h2,hx]
  exact Nat.add_le_add_left (hh.trans (Nat.le_mul_of_pos_left _ hp)) _

theorem relation_indices {a : ℕ} (hn : 2^(m-1) ≤ n) (hm : m ≤ 2^b)
    (hk : k = 2^u*C^e) (hc : C^e ≤ m^2)
    (ht : 0 < t) (hl : l ≤ m) (hx : l*k = t*n+a)
    (hru : r < u) (hr : 2^r ≤ m^2) : m ≤ u-r+5*b+1 := by
  have h1 := (Nat.le_mul_of_pos_left n ht).trans (by omega : t*n ≤ l*k)
  have h2 : 2^(m-1) ≤ 2^(b+(u+b*2)) := by
    apply (hn.trans h1).trans
    rw [hk,pow_add,pow_add,pow_mul]
    exact Nat.mul_le_mul (hl.trans hm) (Nat.mul_le_mul_left _ (hc.trans (Nat.pow_le_pow_left hm 2)))
  have h3 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2
  have h4 := hr.trans (Nat.pow_le_pow_left hm 2)
  rw [← pow_mul] at h4
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h4
  omega

theorem twos_bounds {a : ℕ} (hn : 2^r ∣ n) (hk : 2^u ∣ k) (hx : l*k = t*n+a)
    (ha : 0 < a) (hh : a ≤ m^2) (hu : m^2 < 2^u) :
    r < u ∧ 2^r ≤ m^2 := by
  have hv : 2^min r u ∣ a := by
    rw [show a = l*k-t*n by omega]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right
      ((Nat.pow_dvd_pow 2 (min_le_right r u)).trans hk) _)
      (dvd_mul_of_dvd_right ((Nat.pow_dvd_pow 2 (min_le_left r u)).trans hn) _)
  have h := (Nat.le_of_dvd ha hv).trans hh
  have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (h.trans_lt hu)
  have hr : r < u := by omega
  rw [min_eq_left hr.le] at h; exact ⟨hr,h⟩

theorem relation_absurd (hr : Related n k) (hnp : ¬∃ j : ℕ, n = 2^j)
    (hn' : 2^(m-1) ≤ n) (hn : n ≤ 2^m) (hm : 2^1024 ≤ m)
    (hb : 1024 ≤ b) (hm' : m ≤ 2^b) (hbm : b^64 ≤ m) : False := by
  have hpos := hr.1
  have hkn := hr.2.1
  have h0 : 0 < n := by omega
  have hm24 : 24 ≤ m-1 := by omega
  have h5 : m^5 < n := by
    have h := log_fifth_estimate hm24
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h
    exact h.trans_le hn'
  obtain ⟨q,hq,hq2,hqn⟩ := odd_witness h0 hnp
  obtain ⟨ht,htl,hl,hk,hnr,a,ha,he,hpow⟩ := odd_bounds hr hq hq2 hqn hn (by omega) h5
  have hu := (related_data hr hq hq2 hqn hn (by omega) h5).2.1
  obtain ⟨_,_,a',ha',he',_⟩ := normalize_relation hr hq hq2 hqn
  have ha0 : 0 < a := by omega
  obtain ⟨hru,hr'⟩ := twos_bounds (Nat.ordProj_dvd n 2) (Nat.ordProj_dvd k 2) he ha0 ha hu
  obtain ⟨hmn,hf⟩ := reduced h0 he hpow
  obtain ⟨g,C,d,e,he0,hed,hdm,_,_,_,hE,hF⟩ := common_base ht htl hl hmn hf
  have hnE : n = 2^n.factorization 2 * C^d := by rw [← hE,split_two]
  have hkF : k = 2^k.factorization 2 * C^e := by rw [← hF,split_two]
  have hc : C^e ≤ m^2 := hF.symm.trans_le hk
  have hc' : C ≤ m^2 := (Nat.le_self_pow he0.ne' _).trans hc
  have hqC : q ∣ C := by
    rw [hnE] at hqn
    rcases hq.dvd_mul.mp hqn with h|h
    · exact (hq2 (hq.dvd_of_dvd_pow h)).elim
    exact hq.dvd_of_dvd_pow h
  have hC0 : 0 < C := by
    have h : 0 < C^e := hF ▸ rest_pos (by omega : 0 < k)
    by_contra! h0; rw [show C = 0 by omega,zero_pow he0.ne'] at h; omega
  have hC := hq.two_le.trans (Nat.le_of_dvd hC0 hqC)
  have hkb := factor_bound (by omega : 0 < k) Nat.prime_two (hkn.le.trans hn)
  have hlen := relation_indices hn' hm' hkF hc ht hl he hru hr'
  obtain ⟨hlo,hhi⟩ := relation_bounds hed hru ha
    (by rw [← hkF,← hnE]; exact he :
      n.factorization q*(2^k.factorization 2*C^e) =
        k.factorization q*(2^n.factorization 2*C^d)+a) hC0
  exact rational_impossible (near_relation hb hm' hbm ((Nat.sub_le _ _).trans hkb) hlen
    hc' hC ht htl hl (Nat.sub_pos_of_lt hed) ((Nat.sub_le d e).trans hdm) hlo hhi) hq hqC hq2

theorem no_exception {n k : ℕ} (hn : 2^1024 ≤ Nat.log 2 n+1)
    (hr : Related n k) (hnp : ¬∃ j : ℕ, n = 2^j) : False := by
  let m := Nat.log 2 n+1
  have h := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have h0 : 0 < n := by have := hr.1; have := hr.2.1; omega
  exact relation_absurd hr hnp (by simpa [m] using Nat.pow_log_le_self 2 h0.ne' : 2^(m-1) ≤ n)
    (Nat.lt_pow_succ_log_self (by decide) _).le hn
    (by unfold m; omega : 1024 ≤ Nat.log 2 m + 1)
    (Nat.lt_pow_succ_log_self (by decide) _).le
    ((log_sixtyfour h).trans (Nat.pow_log_le_self 2 (by omega)))

end PrimeCollision.RationalGrid

namespace PrimeCollision
open OMA.S_oeis_a242292 PairGrid
variable {n k L D T p : ℕ}

theorem overlap_limit (hn : 2^1024 ≤ Nat.log 2 n+1) (hk : 0 < k) (hkn : k < n)
    (hD : 3 ≤ D) (hT : n ≤ T*D) : overlap n k ≤ 2^D*n^T := by
  by_contra! hh
  obtain ⟨hpow,hr⟩ := modulus_structure hk hkn (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _) hT hD hh
  exact RationalGrid.no_exception hn hr hpow

theorem primitive_large (hn : 2^1024 ≤ Nat.log 2 n+1) (hp : p.Prime)
    (hd : p ∣ 2^n-n) (hD : 3 ≤ D) (hT : n ≤ T*D) (hl : 2^D*n^T < p) : Prim n p := by
  refine ⟨hp,hd,fun k hk hkn hpk => hl.not_ge ?_⟩
  have hg : 0 < overlap n k := Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt Nat.lt_two_pow_self)
  exact (Nat.le_of_dvd hg (Nat.dvd_gcd hd hpk)).trans (overlap_limit hn hk hkn hD hT)

def rootWidth (n L : ℕ) := Nat.sqrt (n/L)+1

theorem root_params (h : Large n L) :
    3 ≤ L*rootWidth n L ∧ n ≤ rootWidth n L*(L*rootWidth n L) ∧
      rootWidth n L ≤ n ∧ L*(rootWidth n L)^2 ≤ 4*n := by
  have hl := h.lo
  have h1 := h.first
  have hl' : 0 < L := by omega
  let x := Nat.sqrt (n/L)
  have hx : 0 < x := Nat.sqrt_pos.mpr (Nat.div_pos (by omega) hl')
  have h2 : x*x*L ≤ n := (Nat.mul_le_mul_right L (Nat.sqrt_le _)).trans (Nat.div_mul_le_self _ _)
  have h3 : n < (x+1)*(x+1)*L := (Nat.div_lt_iff_lt_mul hl').mp (Nat.lt_succ_sqrt _)
  change 3 ≤ L*(x+1) ∧ n ≤ (x+1)*(L*(x+1)) ∧ x+1 ≤ n ∧ L*(x+1)^2 ≤ 4*n
  have h4 : (x+1)^2 ≤ 4*(x*x) := by nlinarith
  have h5 := Nat.le_mul_of_pos_right x hx
  have h6 := Nat.mul_le_mul_right (x*x) hl
  rw [mul_comm L] at h6
  constructor
  · nlinarith
  refine ⟨h3.le.trans_eq (by ring),by omega,?_⟩
  nlinarith only [Nat.mul_le_mul_left L h4,h2]

set_option exponentiation.threshold 2048 in
theorem old_limit (hn : 2^1024 ≤ Nat.log 2 n+1) (hk : 0 < k) (hkn : k < n) :
    let L := Nat.log 2 n+1
    overlap n k ≤ 2^(2*L*rootWidth n L) := by
  let L := Nat.log 2 n+1
  have hm : 1024 ≤ Nat.log 2 n := by omega
  have hL : Large n L := ⟨by unfold L; omega,(log_sixtyfour hm).trans
    (Nat.pow_log_le_self _ (hk.trans hkn).ne'),(Nat.lt_pow_succ_log_self (by decide) _).le⟩
  obtain ⟨hD,hT,_,_⟩ := root_params hL
  apply (overlap_limit hn hk hkn hD hT).trans
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL.up _)).trans
  rw [← pow_mul,← pow_add]
  exact le_of_eq (by congr 1; ring)

end PrimeCollision

namespace PrimeCollision.PairGrid
open Finset Plane Real RealGrid
variable {p q v w N D S T M Z b I J K O L a : ℕ}

theorem y_inj_coprime (hp : p.Prime) (hq : 1 < q) (hp2 : p ≠ 2)
    (hq2 : Nat.Coprime 2 q) (hpq : Nat.Coprime p q) :
    Function.Injective (yCoord (I := I) (J := J) (K := K) p q O) := by
  have hq' : 0 < q := by omega
  have hp' := hp.pos
  have hval (r : ℕ) (i : Box I J K) : (yCoord p q O i).factorization r =
      i.1.val*Nat.factorization 2 r + i.2.1.val*p.factorization r +
      (O+i.2.2.val)*q.factorization r := by
    unfold yCoord val
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)]
    simp only [Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  intro i j he
  have hf (r : ℕ) := (hval r i).symm.trans ((congrArg (fun x : ℕ => x.factorization r) he).trans (hval r j))
  have h1 : i.1.val = j.1.val := by
    simpa [Nat.prime_two.factorization_self,Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp hq2),
      Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp (prime_odd hp hp2))]
      using hf 2
  have h2 : i.2.1.val = j.2.1.val := by
    simpa [h1,hp.factorization_self,Nat.factorization_eq_zero_of_not_dvd
      (hp.coprime_iff_not_dvd.mp hpq)] using hf p
  unfold yCoord val at he
  rw [h1,h2] at he
  have h3 := (pow_right_strictMono₀ hq).injective
    (Nat.eq_of_mul_eq_mul_left (by positivity) he)
  exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext (Nat.add_left_cancel h3)))

theorem box_count_general (hp : p.Prime) (hq : 1 < q) (hp2 : p ≠ 2) (hq2 : Nat.Coprime 2 q) (hpq : Nat.Coprime p q)
    (hv : 0 < v) (hb : q ≤ 2^b) (hs : 0 < S) (hd' : 0 < D)
    (ho : J*w ≤ O*v) (hJ : 2*J*S ≤ v)
    (hm : I*v+J*N ≤ M) (hz : (O+K+S)*v ≤ Z) (hd : 2*S*(M+b*Z) ≤ v*D)
    (hg : Gap D (p^v*q^w) (2^N)) :
    (points v N w O I J K).card = I*(J*K) := by
  have h (i : Box I J K) :
      Good D (yCoord p q O i) 1 (rate (slope v 2) (slope v q) (first v N) (second v w O) i) := by
    have hj : i.2.1.val*1 ≤ v := (Nat.mul_le_mul (by omega : i.2.1.val ≤ 2*J) hs).trans hJ
    simpa [rate,yCoord,first,second] using val_eq hp.pos (by omega : 0 < q) hv hj (zpos ho i) hg i.1.val
  have hi : Function.Injective (point (first v N) (second v w O) (U := Box I J K)) := by
    intro i j e
    have h1 : first v N i = first v N j := Nat.cast_injective (R := ℚ) (congrArg Prod.fst e)
    have h2 : second v w O i = second v w O j := Nat.cast_injective (R := ℚ) (congrArg Prod.snd e)
    have hj := h j
    unfold rate at hj
    rw [← h1,← h2] at hj
    apply y_inj_coprime (O := O) hp hq hp2 hq2 hpq
    apply good_unique hd' _ (h i) hj
    have hu := height_two (w := w) hv (by omega : 0 < q) hb hm hz hd i hs
    rw [Nat.cast_one,one_mul] at hu
    apply le_trans _ hu
    exact exp_le_exp.mpr (le_add_of_nonneg_right (by
      unfold rate
      exact add_nonneg (mul_nonneg (slope_pos (by decide)) (by positivity))
        (mul_nonneg (slope_pos (by omega : 0 < q)) (by positivity))))
  simp [points,card_image_of_injective _ hi,Box]

theorem box_absurd_general (hp : p.Prime) (hq : 1 < q) (hp2 : p ≠ 2) (hq2 : Nat.Coprime 2 q) (hpq : Nat.Coprime p q)
    (hv : 0 < v) (hb : q ≤ 2^b) (hs : 0 < S) (hsz : Sizes S T D M Z)
    (ho : J*w ≤ O*v) (hJ : 2*J*S ≤ v)
    (hm : I*v+J*N ≤ M) (hz : (O+K+S)*v ≤ Z) (hd : 2*S*(M+b*Z) ≤ v*D)
    (hg : Gap D (p^v*q^w) (2^N)) (hbig : 128*(4*(S*T))^2 ≤ I*(J*K)) : False := by
  have hc := box_count_general hp hq hp2 hq2 hpq hv hb hs hsz.pos ho hJ hm hz hd hg
  have hp' := hp.pos
  have hq' := (by omega : 0 < q)
  refine grid_contra (U := Box I J K) hsz (first v N) (second v w O) (yCoord p q O)
    (fun i => i.val*v) (fun i => q^i.val) (slope v 2) (slope v q)
    (slope_pos (by decide)) (slope_pos hq') (xcap hm) ?_
    (fun i j => zcap hz i j.isLt.le) (y_inj_coprime hp hq hp2 hq2 hpq)
    (by intro i; unfold yCoord val; positivity) (by intros; positivity)
    (fun i j h => Fin.ext ((pow_right_strictMono₀ hq).injective h)) ?_ ?_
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

set_option maxHeartbeats 900000 in
theorem pair_gap_general (hp : p.Prime) (hq : 1 < q) (hp2 : p ≠ 2) (hq2 : Nat.Coprime 2 q) (hpq : Nat.Coprime p q)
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
  refine box_absurd_general hp hq hp2 hq2 hpq hv hq' hs hsize (O := 8*K) ?_ ?_ ?_ ?_ ?_ hg hbig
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
variable {n k m g d e C X M L D p q : ℕ}

def Cleared (n X : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ X → (¬ ∃ j : ℕ, n = 2^j) →
    ∀ k, Related n k → ¬ p^(2^n-n).factorization p ∣ 2^k-k

structure Portion (n L M X : ℕ) : Prop where
  mid : shift n ≤ 2*M
  up : M ≤ n
  size : 2^M ≤ 2*X
  dvd : X ∣ 2^n-n
  odd : Nat.Coprime 2 X
  clean : Cleared n X
  near : ∀ D, 4*L*(16*D+L+1) ≤ n → Gap D X (2^M)

theorem Large.fifth (h : Large n L) : L^5 < n := by
  have := h.lower (by decide : 5 ≤ 63)
  have := h.parts.1
  omega

theorem Large.precision (h : Large n L) (hd : 4*L*(16*D+L+1) ≤ n) :
    2*L*(16*D+L+1) ≤ shift n := by
  have := h.first
  have := h.parts.2.2.1
  nlinarith only [h.first,h.parts.2.2.1,hd]

theorem Large.simple (h : Large n L) (he : ¬∃ k, Related n k ∧ ¬∃ j : ℕ, n = 2^j) :
    Portion n L (shift n) (2^shift n-rest n) := by
  have hn := h.parts.1
  have hu := h.parts.2.2.1
  have hr := h.parts.2.2.2.2
  have hl := h.lo
  have hh := h.first
  refine ⟨by omega,h.parts.2.2.2.1,?_,?_,rest_coprime hn,?_,?_⟩
  · have ha := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : L+1 ≤ shift n)
    rw [pow_succ] at ha; omega
  · rw [split_sub hn]; exact dvd_mul_left _ _
  · intro p hp hpx hnp k hk _
    exact he ⟨k,hk,hnp⟩
  intro D hd
  have hc := h.precision hd
  have h1 : 16*D+L ≤ shift n := (Nat.le_succ _).trans
    ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*L)).trans hc)
  constructor
  · rw [Nat.sub_eq_zero_of_le (Nat.sub_le _ _),mul_zero]; exact Nat.zero_le _
  · rw [Nat.sub_sub_self (rest_lt hn).le]
    exact (Nat.mul_le_mul_left _ hr).trans (by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) h1)

theorem clear_factor (h : Large n L) (hr : Related n k)
    (hc : d.Coprime e) (h1 : shift n = g*d) (h2 : shift k = g*e)
    (h3 : rest n = C^d) (h4 : rest k = C^e) (h5 : C < 2^g)
    (hX : 2^shift n-rest n = (2^g-C)*X) (ho : Nat.Coprime 2 X) : Cleared n X := by
  intro p hp hpx hpow j hj hd
  have hn := h.parts.1
  obtain ⟨q,hq,hq2,hqn⟩ := odd_witness hn hpow
  have hl := h.lo
  have hjk := related_eq hj hr hq hq2 hqn h.up (by omega) h.fifth
  subst j
  have hk : 0 < k := by have := hr.1; omega
  let v := (2^n-n).factorization p
  have hp' := (ho.of_dvd_right hpx).symm.pow_left v
  have hn' : p^v ∣ 2^n-n := Nat.ordProj_dvd (2^n-n) p
  rw [split_sub hn] at hn'
  rw [split_sub hk] at hd
  have hn'' := (hp'.pow_right _).dvd_of_dvd_mul_left hn'
  have hk'' := (hp'.pow_right _).dvd_of_dvd_mul_left hd
  rw [h1,h3,pow_mul] at hn''
  rw [h2,h4,pow_mul] at hk''
  have hdv := common_divisor (hp'.symm.pow_left g) h5.le hc hn'' hk''
  have hdv' : p^(v+1) ∣ 2^n-n := by
    rw [pow_succ,split_sub hn,hX]
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul hdv hpx) _
  have ha := (hp.pow_dvd_iff_le_factorization
    (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne').mp hdv'
  exact (Nat.not_succ_le_self v) ha

theorem Large.portion (h : Large n L) : ∃ M X : ℕ, Portion n L M X := by
  by_cases hh : ∃ k, Related n k ∧ ¬∃ j : ℕ, n = 2^j
  case neg => exact ⟨_,_,h.simple hh⟩
  obtain ⟨k,hr,hpow⟩ := hh
  obtain ⟨t,l,a,ht,htl,hl,_,he,hp⟩ := normalized_relation hr hpow h.up
  have hn := h.parts.1
  obtain ⟨hu,hv⟩ := reduced hn he hp
  obtain ⟨g,C,d,e,he',hed,hd,hc,h1,h2,h3,h4⟩ := common_base ht htl hl hu hv
  have h5 : C < 2^g := by
    have ha := rest_lt hn
    rw [h1,h3,pow_mul] at ha
    exact lt_of_not_ge fun hh => ha.not_ge (Nat.pow_le_pow_left hh _)
  have hdv : 2^g-C ∣ 2^shift n-rest n := by rw [h1,h3,pow_mul]; exact Nat.sub_dvd_pow_sub_pow _ _ _
  obtain ⟨X,hX⟩ := hdv
  let M := shift n-g
  have h6 : 2*g ≤ shift n := by rw [h1,mul_comm 2]; exact Nat.mul_le_mul_left g (by omega)
  have h7 : g+M = shift n := Nat.add_sub_of_le (by omega)
  have ho := (rest_coprime hn).of_dvd_right (show X ∣ 2^shift n-rest n by rw [hX]; exact dvd_mul_left _ _)
  have hgap (D : ℕ) (hb : 16*D+L+1 ≤ g) :
      Gap D X (2^M) ∧ 2^M ≤ 2*X := by
    have hE := h.parts.2.2.2.2
    have hC := (Nat.le_self_pow (by omega : d ≠ 0) C).trans (h3.symm.trans_le hE)
    exact quotient_gap hC hE hb (by rw [h7,hX])
  refine ⟨M,X,by omega,(Nat.sub_le _ _).trans h.parts.2.2.2.1,
    (hgap _ (h.g_bound hd h1)).2,?_,ho,clear_factor h hr hc h1 h2 h3 h4 h5 hX ho,?_⟩
  · rw [split_sub hn,hX]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  intro D hD
  apply (hgap D _).1
  apply Nat.le_of_mul_le_mul_left _ (by have := h.lo; omega : 0 < 2*L)
  exact (h.precision hD).trans (by rw [h1,mul_comm g]; exact Nat.mul_le_mul_right _ (by omega))

theorem Portion.pos (h : Portion n L M X) : 0 < X :=
  Nat.pos_of_dvd_of_pos h.dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self)

theorem Portion.limit (h : Large n L) (hh : Portion n L M X) (hbad : ¬∃ p, Prim n p)
    (hp : p.Prime) (hd : p ∣ X) : p ≤ 2^(2*L*rootWidth n L) := by
  have hd' := hd.trans hh.dvd
  obtain ⟨k,hk,hkn,hpk⟩ := old_at hbad hp hd'
  obtain ⟨hD,hT,ht,_⟩ := root_params h
  by_contra! hl
  have hhi : 2^(L*rootWidth n L)*n^(rootWidth n L) < p := by
    apply lt_of_le_of_lt _ hl
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.up _)).trans
    rw [← pow_mul,← pow_add]; exact le_of_eq (by congr 1; ring)
  obtain ⟨hnp,hr,hu⟩ := large_prime_structure hk hkn hpk hd' hT hD hp ht hhi
  exact hh.clean p hp hd hnp k hr (hu _ (Nat.ordProj_dvd _ _))

theorem Portion.dominant (h : Large n L) (hh : Portion n L M X) (hbad : ¬∃ p, Prim n p)
    (hp : p.Prime) (hx : p ∣ X)
    (he : ∀ a : ℕ, p^X.factorization p ≤ 2^a → n ≤ 8*a) :
    p ≤ 2^(5120*L) := by
  have hd := hx.trans hh.dvd
  obtain ⟨k,hk,hkn,hpk⟩ := old_at hbad hp hd
  let v := (2^n-n).factorization p
  have hv : 0 < v := (hp.dvd_iff_one_le_factorization
    (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne').mp hd
  have hle : X.factorization p ≤ v := (hp.pow_dvd_iff_le_factorization
    (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne').mp ((Nat.ordProj_dvd _ _).trans hh.dvd)
  have hu (a : ℕ) (ha : p^v ≤ 2^a) := he a ((Nat.pow_le_pow_right hp.pos hle).trans ha)
  by_contra! hl
  rcases lifted_power_bound h.up hk hkn hp hv (by decide : 0 < 64)
    (by omega : n ≤ 64*(n/64+1)) hl hpk (Nat.ordProj_dvd _ _) with ⟨hr,htr⟩|hlo
  · have hnk := hu k ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) htr).trans
      (Nat.sub_le _ _))
    apply hh.clean p hp hx _ k hr htr
    apply no_power_two_ratio (D := 0) hr _ hnk hpk hd
    rw [pow_zero,one_mul]
    exact (Nat.pow_le_pow_left h.up 8).trans_lt (by
      rw [← pow_mul]; exact (Nat.pow_le_pow_right (by decide) (by omega : L*8 ≤ 5120*L)).trans_lt hl)
  have := hu _ hlo
  have := h.first
  have := h.lo
  omega

def cofactor (X p : ℕ) := X / p^X.factorization p

theorem small_cost (h : Large n L) {b : ℕ} (hb : L^26*b ≤ n) :
    4*L*(16*cost (5120*L) b L+L+1) ≤ n := by
  have hl := h.lo
  have h1 := cost_upper hl b
  have h2 := Nat.mul_le_mul_right (L^25*b) (by omega : 16 ≤ L)
  have h3 := h.lower (by decide : 2 ≤ 63)
  have h4 : L ≤ L^2 := Nat.le_self_pow (by decide) _
  unfold cost at *
  nlinarith only [Nat.mul_le_mul_left L h1,h2,h3,h4,hb]

theorem Portion.excess (h : Large n L) (hh : Portion n L M X)
    (hbad : ¬∃ p, Prim n p) (hp : p.Prime) :
    n < L^26*(Nat.log 2 (cofactor X p)+1) := by
  let v := X.factorization p
  let Q := cofactor X p
  let b := max 3 (Nat.log 2 Q+1)
  have hX : p^v*Q = X := Nat.ordProj_mul_ordCompl_eq_self X p
  have hQ : 0 < Q := Nat.pos_of_mul_pos_left (hX.trans_gt hh.pos)
  have hb : 3 ≤ b := le_max_left _ _
  have hQ' : Q ≤ 2^b := (Nat.lt_pow_succ_log_self (by decide) _).le.trans
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  by_contra! hsmall
  have hl := h.lo
  have h1 := h.lower (by decide : 26 ≤ 63)
  have hb' : L^26*b ≤ n := by
    unfold b
    rcases le_total 3 (Nat.log 2 Q+1) with hhq|hhq
    · rw [max_eq_right hhq]; exact hsmall
    rw [max_eq_left hhq]; omega
  have hn := h.parts.2.2.1
  have hmid := hh.mid
  have hs := hh.size
  have h2 := h.first
  have h3 : 1024*b ≤ n := (Nat.mul_le_mul_right b
    (hl.trans (Nat.le_self_pow (by decide : 26 ≠ 0) L))).trans hb'
  have he (a : ℕ) (ha : p^v ≤ 2^a) : M ≤ 1+a+b := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    apply hs.trans
    rw [← hX,pow_add,pow_add,pow_one,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hQ')
  have hu (a : ℕ) (ha : p^v ≤ 2^a) : n ≤ 8*a := by have := he a ha; omega
  have hv : 0 < v := by
    by_contra! hv0
    have := hu 0 (by rw [show v = 0 by omega]; simp)
    omega
  have hx := (hp.dvd_iff_one_le_factorization hh.pos.ne').mpr hv
  have hp2 : p ≠ 2 := fun he => Nat.prime_two.coprime_iff_not_dvd.mp hh.odd (he ▸ hx)
  have hP := hh.dominant h hbad hp hx hu
  have h4 : p^v ≤ 2^(5120*L*v) := by rw [pow_mul]; exact Nat.pow_le_pow_left hP _
  have h5 := he _ h4
  have h6 := hu _ h4
  have h7 := small_cost h hb'
  have h8 : cost (5120*L) b L ≤ M := by
    have ha := h.precision h7
    have hz := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*L)).trans ha
    omega
  have hu' : M ≤ 4*(5120*L)*v := by nlinarith only [h5,h6,h3,hb]
  have hv' := (factor_bit hp ((Nat.ordProj_dvd X p |>.trans hh.dvd
    |> Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self)).trans (Nat.sub_le _ _))).1
  obtain ⟨q,w,hq,hq2,hpq,hq',hw,heq⟩ : ∃ q w : ℕ, 1 < q ∧ Nat.Coprime 2 q ∧
      Nat.Coprime p q ∧ q ≤ 2^b ∧ w ≤ 1 ∧ q^w = Q := by
    by_cases hq : Q = 1
    · obtain ⟨q,hq',hne,hpq,hq3⟩ : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ p ≠ q ∧ q ≤ 2^3 := by
        by_cases h : p = 3
        · exact ⟨5,by decide,by decide,by omega,by decide⟩
        exact ⟨3,by decide,by decide,h,by decide⟩
      exact ⟨q,0,hq'.one_lt,prime_odd hq' hne,(Nat.coprime_primes hp hq').mpr hpq,
        hq3.trans (Nat.pow_le_pow_right (by decide) hb),by decide,by simp [hq]⟩
    exact ⟨Q,1,by omega,hh.odd.of_dvd_right (hX ▸ dvd_mul_left Q (p^v)),
      Nat.coprime_ordCompl hp hh.pos.ne',hQ',le_rfl,pow_one _⟩
  apply pair_gap_general (w := w) hp hq hp2 hq2 hpq (by positivity : 0 < 5120*L) (by omega)
    hq' hv (by omega) (hh.up.trans h.up) (hv'.trans h.up) hu'
    (by nlinarith only [h3,h6,Nat.mul_le_mul_left b hw]) h8
  rw [heq,hX]
  exact hh.near _ h7

end PrimeCollision.PairGrid

namespace PrimeCollision
open OMA.S_oeis_a242292 Finset PairGrid
variable {n L X M p : ℕ}

def countExcept (m p : ℕ) := ∑ q ∈ (m.primeFactors.erase 2).erase p, m.factorization q

theorem cofactor_product (hx : 0 < X) (hp : p.Prime) :
    cofactor X p = ∏ q ∈ X.primeFactors.erase p, q^X.factorization q := by
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _ : 0 < p^X.factorization p)
  rw [show p^X.factorization p*cofactor X p = X from Nat.ordProj_mul_ordCompl_eq_self X p]
  have h := Nat.prod_primeFactors_pow_factorization hx.ne'
  by_cases h1 : p ∈ X.primeFactors
  · rw [← mul_prod_erase _ _ h1] at h
    exact h
  have h2 : ¬p ∣ X := fun hd => h1 (Nat.mem_primeFactors.mpr ⟨hp,hd,hx.ne'⟩)
  rwa [erase_eq_of_notMem h1,Nat.factorization_eq_zero_of_not_dvd h2,pow_zero,one_mul]

theorem cofactor_log (h : Large n L) (hh : Portion n L M X) (hp : p.Prime)
    (hbad : ¬∃ p, Prim n p) :
    Nat.log 2 (cofactor X p) ≤ 2*L*rootWidth n L*countExcept (2^n-n) p := by
  have hz : 0 < 2^n-n := Nat.sub_pos_of_lt Nat.lt_two_pow_self
  have hs : X.primeFactors.erase p ⊆ ((2^n-n).primeFactors.erase 2).erase p := by
    apply erase_subset_erase
    intro q hq
    obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp hq
    exact mem_erase.mpr ⟨fun hq2 => Nat.prime_two.coprime_iff_not_dvd.mp hh.odd (hq2 ▸ hd),
      Nat.mem_primeFactors.mpr ⟨hq,hd.trans hh.dvd,hz.ne'⟩⟩
  let B := 2*L*rootWidth n L
  have hu : cofactor X p ≤ 2^(B*countExcept (2^n-n) p) := by
    rw [cofactor_product hh.pos hp,pow_mul]
    calc
      _ ≤ ∏ q ∈ X.primeFactors.erase p, (2^B)^(2^n-n).factorization q := by
        apply prod_le_prod'
        intro q hq
        obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp (mem_erase.mp hq).2
        have hv := (hq.pow_dvd_iff_le_factorization hz.ne').mp ((Nat.ordProj_dvd X q).trans hh.dvd)
        exact (Nat.pow_le_pow_left (hh.limit h hbad hq hd) _).trans
          (Nat.pow_le_pow_right (by positivity) hv)
      _ = (2^B)^(∑ q ∈ X.primeFactors.erase p, (2^n-n).factorization q) := prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := Nat.pow_le_pow_right (by positivity) (sum_le_sum_of_subset hs)
  have hx : 0 < cofactor X p := Nat.pos_of_mul_pos_left
    ((Nat.ordProj_mul_ordCompl_eq_self X p).trans_gt hh.pos)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((Nat.pow_log_le_self _ hx.ne').trans hu)

theorem residual_count (h : Large n L) (hp : p.Prime) (hbad : ¬∃ p, Prim n p) :
    n < L^26*(2*L*rootWidth n L*countExcept (2^n-n) p+1) := by
  obtain ⟨M,X,hh⟩ := h.portion
  exact (hh.excess h hbad hp).trans_le
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ (cofactor_log h hh hp hbad)))

theorem residual_square (h : Large n L) (hp : p.Prime) (hbad : ¬∃ p, Prim n p) :
    n < 64*L^53*(countExcept (2^n-n) p)^2 := by
  have hu := residual_count h hp hbad
  have h1 := h.lower (by decide : 26 ≤ 63)
  have h2 := (root_params h).2.2.2
  let c := countExcept (2^n-n) p
  let r := rootWidth n L
  have h3 : n < 4*L^27*r*c := by
    change n < L^26*(2*L*r*c+1) at hu
    nlinarith only [hu,h1]
  have h4 := Nat.pow_lt_pow_left h3 (by decide : (2:ℕ) ≠ 0)
  have h5 := Nat.mul_le_mul_left (16*L^53*c^2) h2
  change 16*L^53*c^2*(L*r^2) ≤ _ at h5
  apply Nat.lt_of_mul_lt_mul_left (a := n)
  change n*n < n*(64*L^53*c^2)
  nlinarith only [h4,h5]

set_option exponentiation.threshold 2048 in
theorem primitive_after_deletion (hn : 2^1024 ≤ n) (hp : p.Prime)
    (hc : 64*(Nat.log 2 n+1)^53*(countExcept (2^n-n) p)^2 ≤ n) :
    ∃ q, Prim n q := by
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have h : Large n (Nat.log 2 n+1) := ⟨by omega,(log_sixtyfour hl).trans
    (Nat.pow_log_le_self _ hn'.ne'),(Nat.lt_pow_succ_log_self (by decide) _).le⟩
  exact by_contra fun hb => (residual_square h hp hb).not_ge hc

end PrimeCollision

namespace PrimeCollision
open PairGrid Finset OMA.S_oeis_a242292
variable {n L p A X M : ℕ}

def cut (n L : ℕ) := Nat.sqrt (n/L^32)

theorem cut_iff (hl : 0 < L) (a : ℕ) : a ≤ cut n L ↔ a^2*L^32 ≤ n := by
  rw [cut,Nat.le_sqrt,sq,Nat.le_div_iff_mul_le (by positivity)]

theorem cut_bounds (h : Large n L) :
    L ≤ cut n L ∧ (cut n L)^2*L^32 ≤ n ∧ cut n L ≤ n := by
  have hl : 0 < L := by have := h.lo; omega
  have ha := (cut_iff (n := n) hl (cut n L)).mp le_rfl
  refine ⟨(cut_iff hl L).mpr ?_,ha,?_⟩
  · rw [← pow_add]; exact (Nat.pow_le_pow_right hl (by decide : 2+32 ≤ 64)).trans h.high
  exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans ha)

theorem small_cube (h : Large n L) (hn : 2^L ≤ n^2) (hp : p^32 < 2^L) :
    p^3*L^4 ≤ cut n L := by
  have hl := h.lo
  have h1 : p^16 ≤ n := by
    by_contra! hx
    have hu := Nat.pow_lt_pow_left hx (by decide : 2 ≠ 0)
    rw [← pow_mul] at hu
    exact (hp.trans_le hn).not_ge hu.le
  apply (cut_iff (by omega) _).mpr
  apply le_of_not_gt
  intro hh
  apply (Nat.pow_lt_pow_left hh (by decide : 8 ≠ 0)).not_ge
  calc
    _ = (p^16)^3*(L^64)^5 := by ring
    _ ≤ n^3*n^5 := Nat.mul_le_mul (Nat.pow_le_pow_left h1 _) (Nat.pow_le_pow_left h.high _)
    _ = _ := by rw [← pow_add]

theorem cut_power (h : Large n L) (hn : 2^L ≤ n^2) (hp : p.Prime) (hpa : p ≤ cut n L) :
    p^(2^n-n).factorization p ≤ 2^(2^49*cut n L) := by
  obtain ⟨hl,_,ha⟩ := cut_bounds h
  have hn0 := h.parts.1
  have hl0 : 0 < L := by have := h.lo; omega
  rcases eq_or_ne p 2 with rfl|hp2
  · exact (two_part hn0).trans (h.up.trans
      (Nat.pow_le_pow_right (by decide) (hl.trans (Nat.le_mul_of_pos_left _ (by positivity)))))
  by_cases hs : p^32 < 2^L
  · apply (ZeroGrid.odd_prime_bound hn0 hl0 h.up hp hp2 (hpa.trans ha)
      (Nat.ordProj_dvd _ _)).le.trans
    apply Nat.pow_le_pow_right (by decide)
    rw [mul_assoc]
    exact Nat.mul_le_mul (by decide)
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le _ _) 3)).trans (small_cube h hn hs))
  have he := (Nat.ModEq.pow_card_sub_one_eq_one hp (prime_odd hp hp2)).symm
  have hd := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp he
  apply (ZeroGrid.linear_period hn0 hl0 h.up hp hp2 (hpa.trans ha) hd (Nat.sub_pos_of_lt hp.one_lt)
    (by decide : 0 < 32) (le_of_not_gt hs) (Nat.ordProj_dvd _ _)).trans
  apply Nat.pow_le_pow_right (by decide)
  norm_num
  omega

def aboveExcept (m A p : ℕ) := (m.primeFactors.erase p).filter (fun q => A < q)
def aboveCount (m A p : ℕ) := ∑ q ∈ aboveExcept m A p, m.factorization q

theorem cofactor_cut (h : Large n L) (hn : 2^L ≤ n^2) (hh : Portion n L M X) (hp : p.Prime)
    (hbad : ¬∃ p, Prim n p) :
    Nat.log 2 (cofactor X p) ≤ 2^49*(cut n L)^2 +
      2*L*rootWidth n L*aboveCount (2^n-n) (cut n L) p := by
  let A := cut n L
  let B := 2*L*rootWidth n L
  let S := X.primeFactors.erase p
  let U := S.filter fun q => ¬ A < q
  let V := S.filter fun q => A < q
  have hz : 0 < 2^n-n := Nat.sub_pos_of_lt Nat.lt_two_pow_self
  have hq {q : ℕ} (hq : q ∈ S) : q.Prime ∧ q ∣ X ∧ X.factorization q ≤ (2^n-n).factorization q := by
    obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp (mem_erase.mp hq).2
    exact ⟨hq,hd,(hq.pow_dvd_iff_le_factorization hz.ne').mp ((Nat.ordProj_dvd _ _).trans hh.dvd)⟩
  have hU : U.card ≤ A := by
    have hu : U ⊆ Icc 1 A := by
      intro q hq'
      obtain ⟨hs,hqa⟩ := mem_filter.mp hq'
      exact mem_Icc.mpr ⟨(hq hs).1.pos,le_of_not_gt hqa⟩
    simpa using card_le_card hu
  have hV : V ⊆ aboveExcept (2^n-n) A p := by
    intro q hq'
    obtain ⟨hs,hqa⟩ := mem_filter.mp hq'
    obtain ⟨hqp,hd,_⟩ := hq hs
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hs).1,
      Nat.mem_primeFactors.mpr ⟨hqp,hd.trans hh.dvd,hz.ne'⟩⟩,hqa⟩
  have hs : ∏ q ∈ U, q^X.factorization q ≤ 2^(2^49*A^2) := by
    apply le_trans (b := ∏ _q ∈ U, 2^(2^49*A)) (prod_le_prod' ?_) ?_
    · intro q hq'
      obtain ⟨hs,hqa⟩ := mem_filter.mp hq'
      obtain ⟨hqp,_,hle⟩ := hq hs
      exact (Nat.pow_le_pow_right hqp.pos hle).trans (cut_power h hn hqp (le_of_not_gt hqa))
    rw [prod_const,← pow_mul,sq A,← mul_assoc]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hU)
  have hl : ∏ q ∈ V, q^X.factorization q ≤ 2^(B*aboveCount (2^n-n) A p) := by
    rw [pow_mul]
    calc
      _ ≤ ∏ q ∈ V, (2^B)^(2^n-n).factorization q := by
        apply prod_le_prod'
        intro q hq'
        obtain ⟨hqp,hd,hv⟩ := hq (mem_filter.mp hq').1
        exact (Nat.pow_le_pow_left (hh.limit h hbad hqp hd) _).trans
          (Nat.pow_le_pow_right (by positivity) hv)
      _ = (2^B)^(∑ q ∈ V, (2^n-n).factorization q) := prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := Nat.pow_le_pow_right (by positivity) (sum_le_sum_of_subset hV)
  have hx : 0 < cofactor X p := Nat.pos_of_mul_pos_left
    ((Nat.ordProj_mul_ordCompl_eq_self X p).trans_gt hh.pos)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  apply (Nat.pow_log_le_self _ hx.ne').trans
  rw [cofactor_product hh.pos hp,pow_add,← prod_filter_mul_prod_filter_not S (fun q => A < q),
    mul_comm (∏ q ∈ V, q^X.factorization q)]
  exact Nat.mul_le_mul hs hl

theorem above_square (h : Large n L) (hn : 2^L ≤ n^2) (hp : p.Prime) (hbad : ¬∃ p, Prim n p) :
    n < 256*L^53*(aboveCount (2^n-n) (cut n L) p)^2 := by
  obtain ⟨M,X,hh⟩ := h.portion
  have hu := (hh.excess h hbad hp).trans_le (Nat.mul_le_mul_left _
    (Nat.succ_le_succ (cofactor_cut h hn hh hp hbad)))
  have hl := h.lo
  have h1 := h.lower (by decide : 26 ≤ 63)
  have h2 := (root_params h).2.2.2
  let c := aboveCount (2^n-n) (cut n L) p
  let r := rootWidth n L
  let A := cut n L
  have h3 : 2*(L^26*(2^49*A^2)) ≤ n := by
    have hb : 2^50 ≤ L^6 := (by decide : 2^50 ≤ 1024^6).trans (Nat.pow_le_pow_left hl _)
    apply le_trans _ (cut_bounds h).2.1
    nlinarith only [Nat.mul_le_mul_right (A^2*L^26) hb]
  have h4 : n < 8*L^27*r*c := by
    change n < L^26*(2^49*A^2+2*L*r*c+1) at hu
    nlinarith only [hu,h1,h3]
  have h5 := Nat.pow_lt_pow_left h4 (by decide : (2:ℕ) ≠ 0)
  have h6 := Nat.mul_le_mul_left (64*L^53*c^2) h2
  change 64*L^53*c^2*(L*r^2) ≤ _ at h6
  apply Nat.lt_of_mul_lt_mul_left (a := n)
  change n*n < n*(256*L^53*c^2)
  nlinarith only [h5,h6]

set_option exponentiation.threshold 2048 in
theorem log_large (hn : 2^1024 ≤ n) :
    Large n (Nat.log 2 n+1) ∧ 2^(Nat.log 2 n+1) ≤ n^2 := by
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have h1 := Nat.pow_log_le_self 2 hn'.ne'
  refine ⟨⟨by omega,(log_sixtyfour hl).trans h1,(Nat.lt_pow_succ_log_self (by decide) _).le⟩,?_⟩
  rw [pow_succ,sq]
  exact Nat.mul_le_mul h1 ((Nat.le_self_pow (by decide : 1024 ≠ 0) 2).trans hn)

theorem primitive_of_above (hn : 2^1024 ≤ n) (hp : p.Prime)
    (hc : 256*(Nat.log 2 n+1)^53*(aboveCount (2^n-n) (cut n (Nat.log 2 n+1)) p)^2 ≤ n) :
    ∃ q, Prim n q := by
  obtain ⟨h,hl⟩ := log_large hn
  exact by_contra fun hb => (above_square h hl hp hb).not_ge hc

theorem second_factor (hn : 2^1024 ≤ n) (hp : p.Prime) (hbad : ¬∃ p, Prim n p) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2^n-n ∧ q ≠ p ∧ n < q^2*(Nat.log 2 n+1)^32 := by
  let L := Nat.log 2 n+1
  have hs : (aboveExcept (2^n-n) (cut n L) p).Nonempty := by
    by_contra! hh
    apply hbad
    apply primitive_of_above hn hp
    unfold L at hh
    simp [aboveCount,hh]
  obtain ⟨q,hq⟩ := hs
  obtain ⟨hq,hq'⟩ := mem_filter.mp hq
  obtain ⟨hqp,hq⟩ := mem_erase.mp hq
  obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hq
  exact ⟨q,hp',hd,hqp,lt_of_not_ge fun h => hq'.not_ge ((cut_iff (Nat.succ_pos _) q).mpr h)⟩

theorem two_large_necessary (hn : 2^1024 ≤ n) (hbad : ¬∃ p, Prim n p) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ 2^n-n ∧ q ∣ 2^n-n ∧ p ≠ q ∧
      n < p^2*(Nat.log 2 n+1)^32 ∧ n < q^2*(Nat.log 2 n+1)^32 := by
  obtain ⟨p,hp,hd,_,hh⟩ := second_factor hn Nat.prime_two hbad
  obtain ⟨q,hq,hq',hne,hh'⟩ := second_factor hn hp hbad
  exact ⟨p,q,hp,hq,hd,hq',hne.symm,hh,hh'⟩

end PrimeCollision

namespace PrimeCollision
open PairGrid Finset OMA.S_oeis_a242292
variable {n k L p q X M A Y T D v : ℕ}

def tailPart (X A p : ℕ) := ∏ q ∈ aboveExcept X A p, q^X.factorization q

theorem tail_dvd (hx : 0 < X) (A p : ℕ) : tailPart X A p ∣ X := by
  have hs : aboveExcept X A p ⊆ X.primeFactors := (filter_subset _ _).trans (erase_subset _ _)
  exact (prod_dvd_prod_of_subset _ _ (fun q => q^X.factorization q) hs).trans
    (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hx.ne').symm)

theorem tail_primes (hq : q.Prime) (hd : q ∣ tailPart X A p) :
    A < q ∧ q ≠ p := by
  obtain ⟨r,hr,hqr⟩ := (hq.prime.dvd_finsetProd_iff _).mp hd
  obtain ⟨hr,hra⟩ := mem_filter.mp hr
  obtain ⟨hrp,hr⟩ := mem_erase.mp hr
  have h := ((Nat.prime_of_mem_primeFactors hr).dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hqr)
  rw [← h]; exact ⟨hra,hrp⟩

theorem tail_size (h : Large n L) (hn : 2^L ≤ n^2) (hh : Portion n L M X) (hp : p.Prime)
    (hbad : ¬∃ p, Prim n p) :
    n < 2*L^26*Nat.log 2 (tailPart X (cut n L) p) := by
  let A := cut n L
  let U := (X.primeFactors.erase p).filter fun q => ¬ A < q
  have hz : 0 < 2^n-n := Nat.sub_pos_of_lt Nat.lt_two_pow_self
  have hU : U.card ≤ A := by
    have hu : U ⊆ Icc 1 A := by
      intro q hq'
      obtain ⟨hs,hqa⟩ := mem_filter.mp hq'
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors (mem_erase.mp hs).2).pos,le_of_not_gt hqa⟩
    simpa using card_le_card hu
  have hs : ∏ q ∈ U, q^X.factorization q ≤ 2^(2^49*A^2) := by
    apply le_trans (b := ∏ _q ∈ U, 2^(2^49*A)) (prod_le_prod' ?_) ?_
    · intro q hq'
      obtain ⟨hs,hqa⟩ := mem_filter.mp hq'
      have hqp := Nat.prime_of_mem_primeFactors (mem_erase.mp hs).2
      have hle := (hqp.pow_dvd_iff_le_factorization hz.ne').mp ((Nat.ordProj_dvd X q).trans hh.dvd)
      exact (Nat.pow_le_pow_right hqp.pos hle).trans (cut_power h hn hqp (le_of_not_gt hqa))
    rw [prod_const,← pow_mul,sq A,← mul_assoc]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hU)
  let b := Nat.log 2 (tailPart X A p)
  have hu : cofactor X p ≤ 2^(b+1+2^49*A^2) := by
    rw [cofactor_product hh.pos hp,← prod_filter_mul_prod_filter_not _ (fun q => A < q),
      pow_add 2 (b+1)]
    exact Nat.mul_le_mul (Nat.lt_pow_succ_log_self (by decide) (tailPart X A p)).le hs
  have hx : 0 < cofactor X p := Nat.pos_of_mul_pos_left
    ((Nat.ordProj_mul_ordCompl_eq_self X p).trans_gt hh.pos)
  have h1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((Nat.pow_log_le_self _ hx.ne').trans hu)
  have h2 := hh.excess h hbad hp
  have h3 := h.lower (by decide : 26 ≤ 63)
  have h4 : 4*(L^26*(2^49*A^2)) ≤ n := by
    have hb : 2^51 ≤ L^6 := (by decide : 2^51 ≤ 1024^6).trans (Nat.pow_le_pow_left h.lo _)
    apply le_trans _ (cut_bounds h).2.1
    nlinarith only [Nat.mul_le_mul_right (A^2*L^26) hb]
  change n < 2*L^26*b
  nlinarith only [Nat.mul_le_mul_left (L^26) h1,h2,h3,h4]

theorem blocked_transfer (h : Large n L) (hh : Portion n L M X)
    (hp : p.Prime) (hpX : p ∣ X) (hpL : L < p)
    (hr : Related n k) (hnp : ¬∃ j : ℕ, n = 2^j) (hpk : p ∣ 2^k-k) : False := by
  obtain ⟨t,l,a,ht,htl,hl,_,h1,h2⟩ := normalized_relation hr hnp h.up
  let v := (2^n-n).factorization p
  have hpp : Above l (p^v) := by
    intro r hr hd
    rw [← (hp.dvd_iff_eq hr.ne_one).mp (hr.dvd_of_dvd_pow hd)]
    exact hl.trans_lt hpL
  apply hh.clean p hp hpX hnp k hr
  exact composite_lift ((hh.odd.of_dvd_right hpX).symm.pow_left v)
    (ht.trans htl) hpp (pow_dvd_pow_of_dvd hpk v) (Nat.ordProj_dvd _ _) h1 h2

def earlierGroup (Y k v : ℕ) := Nat.gcd Y ((2^k-k)^v)

theorem free_group {n k M v L q h : ℕ} (hnL : n ≤ 2^L) (hl : 2 ≤ L)
    (hk : 0 < k) (hkn : k < n) (hc : M.Coprime 2)
    (hq : 0 < q) (hnq : n ≤ q*h) (hm : M ∣ (2^k-k)^v) (hn : M ∣ 2^n-n) :
    ((¬∃ j : ℕ, n = 2^j) ∧ Related n k) ∨ M ≤ 2^(max (80*q*L*v) (4*h)) := by
  by_cases hu : M ≤ 2^(max (80*q*L*v) (4*h))
  · exact Or.inr hu
  have hlo : 2^(80*(v*q)*L) < M := by
    rw [show 80*(v*q)*L = 80*q*L*v by ring]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left _ _)).trans_lt (lt_of_not_ge hu)
  have hv : 0 < v := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hm
    have hle := Nat.le_of_dvd (by decide : 0 < 1) hm
    exact hu (hle.trans (Nat.one_le_pow _ _ (by decide)))
  let g := (2^k-k).gcd M
  have hm' : M ∣ g^v := into_gcd_power hm
  have hgm : g ∣ M := Nat.gcd_dvd_right _ _
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt Nat.lt_two_pow_self)
  have hlarge : 2^(80*q*L) < g := by
    have hgv := hlo.trans_le (Nat.le_of_dvd (pow_pos hg v) hm')
    rw [show 80*(v*q)*L = 80*q*L*v by ring,pow_mul] at hgv
    exact lt_of_not_ge (fun h => hgv.not_ge (Nat.pow_le_pow_left h _))
  have hgk : g ∣ 2^k-k := Nat.gcd_dvd_left _ _
  have ha : Above q 1 := fun r hr hd => (hr.not_dvd_one hd).elim
  rcases composite_grid hnL hk hkn (Nat.coprime_one_left _) ha (one_dvd _) hv hq hnq hlarge hgk
    (one_dvd _) (hgm.trans hn) with
    he|⟨D,f,t,hgrid⟩
  · exact Or.inl ⟨he.1,he.2.1⟩
  have hbn : 80*(v*q)*L < n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (hlo.trans_le ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hn).trans
      (Nat.sub_le _ _)))
  have hel := Nat.mul_le_mul_left (v*q) hl
  have hb : 6*(v*q) ≤ n := by nlinarith only [hbn,hel]
  have hnz := hgrid.ne_zero hb hk hkn hnL (by nlinarith only [hel])
  have hlim : M ≤ 2^(40*(v*q)*L+2*h) :=
    ((Nat.le_of_dvd (Int.natAbs_pos.mpr hnz) (hgrid.dvd_any hc hgk hn hm')).trans
      (hgrid.size hb hkn hnL)).trans (Nat.pow_le_pow_right (by decide) (by nlinarith only [hel]))
  have hh := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hlo.trans_le hlim)
  exact Or.inr (hlim.trans (Nat.pow_le_pow_right (by decide) (le_max_of_le_right
    (by nlinarith only [hh]))))





theorem group_max (h : Large n L) (hh : Portion n L M X) (hk : 0 < k) (hkn : k < n)
    (hy : Y ∣ X) (ha : Above (cut n L) Y) (ht : 0 < T)
    (hd : n ≤ T*D) (v : ℕ) :
    earlierGroup Y k v ≤ 2^(80*T*L*v+4*D) := by
  let G := earlierGroup Y k v
  have hg : G ∣ Y := Nat.gcd_dvd_left _ _
  have hg' : G ∣ (2^k-k)^v := Nat.gcd_dvd_right _ _
  have hgd := hg.trans hy
  have hc := (hh.odd.of_dvd_right hgd).symm
  
  have hl := h.lo
  rcases free_group h.up (by omega) hk hkn hc ht hd hg' (hgd.trans hh.dvd) with
    ⟨hnp,hr⟩|hu
  · by_cases h1 : G = 1
    · change G ≤ _
      rw [h1]; exact Nat.one_le_pow _ _ (by decide)
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1
    exact (blocked_transfer h hh hp (hd.trans hgd)
      ((cut_bounds h).1.trans_lt (ha _ hp (hd.trans hg))) hr hnp (hp.dvd_of_dvd_pow (hd.trans hg'))).elim
  exact hu.trans (Nat.pow_le_pow_right (by decide) (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)))

def Supplied (n A p : ℕ) (s : Finset ℕ) (R : ℕ → ℕ) : Prop :=
  (∀ k ∈ s, 0 < k ∧ k < n ∧ 0 < R k) ∧
  ∀ q, q.Prime → q ∣ 2^n-n → A < q → q ≠ p →
    ∃ k ∈ s, q^(2^n-n).factorization q ∣ (2^k-k)^R k

variable {s : Finset ℕ} {R : ℕ → ℕ}

theorem tail_groups (h : Supplied n A p s R) (hy : Y ∣ 2^n-n)
    (ha : ∀ q, q.Prime → q ∣ Y → A < q ∧ q ≠ p) :
    Y ≤ ∏ k ∈ s, earlierGroup Y k (R k) := by
  have hu : 0 < ∏ k ∈ s, earlierGroup Y k (R k) := prod_pos fun k _ =>
    Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos hy (Nat.sub_pos_of_lt Nat.lt_two_pow_self))
  apply Nat.le_of_dvd hu
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro q v hq hd
  rcases Nat.eq_zero_or_pos v with rfl|hv
  · simp
  have hq' := (dvd_pow_self q hv.ne').trans hd
  obtain ⟨h1,h2⟩ := ha q hq hq'
  obtain ⟨k,hk,hkq⟩ := h.2 q hq (hq'.trans hy) h1 h2
  have hv' := (hq.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne').mp
    (hd.trans hy)
  exact (Nat.dvd_gcd hd ((Nat.pow_dvd_pow q hv').trans hkq)).trans
    (dvd_prod_of_mem (fun k => earlierGroup Y k (R k)) hk)

theorem supplied_estimate (h : Large n L) (hn : 2^L ≤ n^2) (hp : p.Prime)
    (hbad : ¬∃ p, Prim n p) (hs : Supplied n (cut n L) p s R)
    (ht : 0 < T) (hd : n ≤ T*D) :
    n < 2*L^26*(80*T*L*(∑ k ∈ s, R k)+s.card*(4*D)) := by
  obtain ⟨M,X,hh⟩ := h.portion
  let Y := tailPart X (cut n L) p
  have hx := tail_dvd hh.pos (cut n L) p
  have he := tail_groups hs (hx.trans hh.dvd) (fun _ hq hd => tail_primes hq hd)
  have ha : Above (cut n L) Y := fun q hq hd => (tail_primes (p := p) hq hd).1
  have hY : Y ≤ 2^(80*T*L*(∑ k ∈ s, R k)+s.card*(4*D)) := by
    apply he.trans
    apply le_trans (b := ∏ k ∈ s, 2^(80*T*L*R k+4*D)) (prod_le_prod' ?_) ?_
    · intro k hk
      obtain ⟨hk0,hkn,_⟩ := hs.1 k hk
      exact group_max h hh hk0 hkn hx ha ht hd _
    rw [prod_pow_eq_pow_sum,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul]
  have hlog := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_log_le_self _ (Nat.pos_of_dvd_of_pos hx hh.pos).ne').trans hY)
  exact (tail_size h hn hh hp hbad).trans_le (Nat.mul_le_mul_left _ hlog)

theorem supplied_count (h : Large n L) (hn : 2^L ≤ n^2) (hp : p.Prime)
    (hbad : ¬∃ p, Prim n p) (hs : Supplied n (cut n L) p s R) :
    n < 10240*L^53*s.card*(∑ k ∈ s, R k) := by
  have hl := h.lo
  have hpos : 0 < s.card := by
    by_contra! h0
    have hh := supplied_estimate h hn hp hbad hs (by decide : 0 < 1) (by simp : n ≤ 1*n)
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)] at hh
    simp at hh
  let H := 32*L^26*s.card
  have hH : 0 < H := by unfold H; positivity
  have hc : s.card ≤ ∑ k ∈ s, R k := by
    simpa using sum_le_sum (s := s) (f := fun _ => (1:ℕ)) (g := R)
      (fun k hk => (hs.1 k hk).2.2)
  by_cases hu : n < H
  · apply hu.trans_le
    have hx := Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 26 ≤ 53)
    exact (Nat.mul_le_mul_right s.card (Nat.mul_le_mul (by decide : 32 ≤ 10240) hx)).trans
      (Nat.le_mul_of_pos_right _ (hpos.trans_le hc))
  let D := n/H+1
  have hD : n ≤ H*D := (Nat.lt_mul_div_succ n hH).le
  have hD' : H*D ≤ 2*n := by unfold D; rw [mul_add,mul_one]; have := Nat.mul_div_le n H; omega
  have he := supplied_estimate h hn hp hbad hs hH hD
  unfold H at hD' he
  nlinarith only [hD',he]

theorem primitive_from_supply (hn : 2^1024 ≤ n) (hp : p.Prime)
    (hs : Supplied n (cut n (Nat.log 2 n+1)) p s R)
    (hsize : 10240*(Nat.log 2 n+1)^53*s.card*(∑ k ∈ s, R k) ≤ n) :
    ∃ q, Prim n q := by
  obtain ⟨h,hl⟩ := log_large hn
  exact by_contra fun hb => (supplied_count h hl hp hb hs).not_ge hsize


end PrimeCollision

namespace PrimeCollision
open PairGrid OMA.S_oeis_a242292 Finset
open scoped Classical
variable {n m X p q R k L T D : ℕ}

noncomputable def special (n : ℕ) :=
  (Ico 1 n).filter (fun k => Related n k ∧ ¬∃ j : ℕ, n = 2^j)

theorem special_single (h : Large n L) : (special n).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨h1,hpow⟩ := (mem_filter.mp hi).2
  obtain ⟨r,hr,hr2,hd⟩ := odd_witness h.parts.1 hpow
  exact related_eq h1 (mem_filter.mp hj).2.1 hr hr2 hd h.up (by have := h.lo; omega) h.fifth

theorem from_special (h : Large n L) (hp : p.Prime) (hpL : L < p) (hk : k ∈ special n)
    (hd : p ∣ 2^k-k) : p^(2^n-n).factorization p ∣ 2^k-k := by
  obtain ⟨hr,hnp⟩ := (mem_filter.mp hk).2
  obtain ⟨t,l,a,ht,htl,hl,_,h1,h2⟩ := normalized_relation hr hnp h.up
  let v := (2^n-n).factorization p
  have ha : Above l (p^v) := by
    intro r hr hdr
    rw [← (hp.dvd_iff_eq hr.ne_one).mp (hr.dvd_of_dvd_pow hdr)]
    exact hl.trans_lt hpL
  have hp2 : p ≠ 2 := by have := h.lo; omega
  exact composite_lift ((prime_odd hp hp2).symm.pow_left v)
    (ht.trans htl) ha (pow_dvd_pow_of_dvd hd v) (Nat.ordProj_dvd _ _) h1 h2

def FirstPower (n R p : ℕ) : Prop := p.Prime ∧ p^R ∣ 2^n-n ∧
  ∀ k : ℕ, 0 < k → k < n → ¬p^R ∣ 2^k-k

theorem power_supply (h : Large n L) (hbad : ¬∃ p, Prim n p)
    (hR : 0 < R) (hD : 3 ≤ D) (ht : n ≤ T*D) (hl : 2^D*n^T < 2^R)
    (hn : ¬∃ q, q ≠ p ∧ FirstPower n R q) :
    Supplied n (cut n L) p (good n ∪ special n) (fun _ => R) := by
  constructor
  · intro k hk
    rcases mem_union.mp hk with hh|hh
    · exact ⟨(mem_good.mp hh).2.1,(mem_good.mp hh).1,hR⟩
    · obtain ⟨hk,hkn⟩ := mem_Ico.mp (mem_filter.mp hh).1
      exact ⟨hk,hkn,hR⟩
  intro q hq hqn hh hqp
  let v := (2^n-n).factorization q
  rcases le_or_gt v R with hv|hv
  · have hex : ∃ k : ℕ, 0 < k ∧ q ∣ 2^k-k := ⟨n,h.parts.1,hqn⟩
    let k := Nat.find hex
    obtain ⟨hk,hkq⟩ := Nat.find_spec hex
    have hprim : Prim k q := ⟨hq,hkq,fun i hi hik hqi => Nat.find_min hex hik ⟨hi,hqi⟩⟩
    have hkn : k < n := lt_of_le_of_ne (Nat.find_min' hex ⟨h.parts.1,hqn⟩)
      fun he => hbad ⟨q,he ▸ hprim⟩
    exact ⟨k,mem_union_left _ (mem_good.mpr ⟨hkn,hk,q,hprim⟩),
      (Nat.pow_dvd_pow q hv).trans (pow_dvd_pow_of_dvd hkq R)⟩
  have hqR : q^R ∣ 2^n-n := (Nat.pow_dvd_pow q hv.le).trans (Nat.ordProj_dvd _ _)
  obtain ⟨k,hk,hkn,hd⟩ : ∃ k : ℕ, 0 < k ∧ k < n ∧ q^R ∣ 2^k-k := by
    by_contra! hnone
    exact hn ⟨q,hqp,hq,hqR,hnone⟩
  obtain ⟨hnp,hr⟩ := modulus_structure hk hkn hd hqR ht hD
    (hl.trans_le (Nat.pow_le_pow_left hq.two_le _))
  have hs : k ∈ special n := mem_filter.mpr ⟨mem_Ico.mpr ⟨hk,hkn⟩,hr,hnp⟩
  have htr := from_special h hq ((cut_bounds h).1.trans_lt hh) hs
    ((dvd_pow_self q hR.ne').trans hd)
  exact ⟨k,mem_union_right _ hs,htr.trans (dvd_pow_self _ hR.ne')⟩

theorem peak_room (hm : 1024 ≤ m) (hu : n < 2^(16*m)) :
    2^(2^(8*m))*n^(2^(8*m)) < 2^(2^(11*m)) := by
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu.le _))
  rw [← pow_mul,← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  rw [show 11*m=3*m+8*m by ring,pow_add]
  rw [← one_add_mul]
  apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
  have h1 : 1+16*m < m^2 := by nlinarith
  have h2 := (Nat.pow_le_pow_right (by omega : 0 < m) (by decide : 2 ≤ 64)).trans
    ((Nat.pow_le_pow_left (Nat.le_succ m) _).trans (log_sixtyfour hm))
  exact h1.trans_le (h2.trans (Nat.pow_le_pow_right (by decide) (by omega)))

theorem peak_enough (hm : 1024 ≤ m) (hu : L ≤ 16*m) {c : ℕ} (hc : c ≤ 2^m) :
    10240*L^53*c*(c*2^(11*m)) ≤ 2^(15*m) := by
  have hh : 10240*L^53 ≤ 2^(2*m) := by
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 53)).trans
    rw [mul_pow,← mul_assoc,two_mul,pow_add]
    have h1 : 10240*16^53 ≤ 2^m :=
      (by decide : 10240*16^53 ≤ 2^230).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 := (Nat.pow_le_pow_right (by omega : 0 < m) (by decide : 53 ≤ 64)).trans
      ((Nat.pow_le_pow_left (Nat.le_succ m) _).trans (log_sixtyfour hm))
    exact Nat.mul_le_mul h1 h2
  apply (Nat.mul_le_mul (Nat.mul_le_mul hh hc) (Nat.mul_le_mul_right _ hc)).trans_eq
  rw [← pow_add,← pow_add,← pow_add]; congr 1; ring

set_option exponentiation.threshold 2048 in
theorem another_power (hm : 1024 ≤ m) (hX : X ≤ 2^(16*m)) (hn : n < X)
    (hlo : 2^(15*m) ≤ n) (hg : (good X).card < 2^m)
    (hbad : ¬∃ p, Prim n p) (hp : p.Prime) :
    ∃ q, q ≠ p ∧ FirstPower n (2^(11*m)) q := by
  have hu := hn.trans_le hX
  have ht := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1024 ≤ 15*m)).trans hlo
  obtain ⟨h,hl⟩ := log_large ht
  have hsub : good n ⊆ good X := by
    intro k hk
    exact mem_good.mpr ⟨(mem_good.mp hk).1.trans hn,(mem_good.mp hk).2⟩
  have hc : (good n ∪ special n).card ≤ 2^m := by
    apply (card_union_le _ _).trans
    have := card_le_card hsub
    have := special_single h
    omega
  by_contra hnone
  have hT : n ≤ 2^(8*m)*2^(8*m) := by rw [← pow_add,show 8*m+8*m=16*m by omega]; exact hu.le
  have hD : 3 ≤ 2^(8*m) := (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hs := power_supply h hbad (by positivity) hD hT (peak_room hm hu) hnone
  have he := supplied_count h hl hp hbad hs
  rw [sum_const,smul_eq_mul] at he
  have hlog := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_log_le_self 2 h.parts.1.ne').trans_lt hu)
  exact he.not_ge ((peak_enough hm (show Nat.log 2 n+1 ≤ 16*m from hlog) hc).trans hlo)


noncomputable def freshPowers (X R n : ℕ) :=
  (supportBefore X).filter (FirstPower n R)

theorem mem_fresh (hn : 0 < n) (hu : n < X) (hr : 0 < R)
    (hp : FirstPower n R p) : p ∈ freshPowers X R n := by
  have hd := (dvd_pow_self p hr.ne').trans hp.2.1
  have hd' : p ∣ termsProd (Ico 1 X) := hd.trans
    (dvd_prod_of_mem (fun k => 2^k-k) (mem_Ico.mpr ⟨hn,hu⟩))
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp.1,hd',(termsProd_pos _).ne'⟩,hp⟩

theorem fresh_disjoint (R X : ℕ) {S : Finset ℕ} (hs : ∀ n ∈ S, 0 < n) :
    Set.PairwiseDisjoint (↑S : Set ℕ) (freshPowers X R) := by
  intro i hi j hj hne
  apply disjoint_left.mpr
  intro p hpi hpj
  obtain ⟨_,h1,h2⟩ := (mem_filter.mp hpi).2
  obtain ⟨_,h3,h4⟩ := (mem_filter.mp hpj).2
  rcases lt_or_gt_of_ne hne with hl|hl
  · exact h4 _ (hs i hi) hl h1
  · exact h2 _ (hs j hj) hl h3

theorem double_support (hm : 1024 ≤ m) (hX : X ≤ 2^(16*m)) (hg : (good X).card < 2^m) :
    2*X ≤ (supportBefore X).card + 2*(good X).card + 2*2^(15*m) := by
  let S := Ico (2^(15*m)) X \ good X
  let R := 2^(11*m)
  have hS (i : ℕ) (hi : i ∈ S) : 2^(15*m) ≤ i ∧ i < X ∧ ¬∃ p, Prim i p := by
    obtain ⟨hi,hh⟩ := mem_sdiff.mp hi
    obtain ⟨h1,h2⟩ := mem_Ico.mp hi
    exact ⟨h1,h2,fun he => hh (mem_good.mpr ⟨h2,lt_of_lt_of_le (by positivity) h1,he⟩)⟩
  have hpos (i : ℕ) (hi : i ∈ S) := lt_of_lt_of_le (by positivity : 0 < 2^(15*m)) (hS i hi).1
  have htwo (i : ℕ) (hi : i ∈ S) : 2 ≤ (freshPowers X R i).card := by
    obtain ⟨h1,h2,h3⟩ := hS i hi
    obtain ⟨p,_,hp⟩ := another_power hm hX h2 h1 hg h3 Nat.prime_two
    obtain ⟨q,hqp,hq⟩ := another_power hm hX h2 h1 hg h3 hp.1
    have hsub : ({q,p} : Finset ℕ) ⊆ freshPowers X R i :=
      insert_subset (mem_fresh (hpos i hi) h2 (by unfold R; positivity) hq)
        (singleton_subset_iff.mpr (mem_fresh (hpos i hi) h2 (by unfold R; positivity) hp))
    simpa [hqp] using card_le_card hsub
  have hsum : 2*S.card ≤ (supportBefore X).card := by
    have hsub : S.biUnion (freshPowers X R) ⊆ supportBefore X := by
      intro p hp
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
      exact (mem_filter.mp hi).1
    apply le_trans _ (card_le_card hsub)
    rw [card_biUnion (fresh_disjoint R X hpos)]
    simpa [mul_comm] using sum_le_sum (s := S) (f := fun _ => (2:ℕ))
      (g := fun i => (freshPowers X R i).card) htwo
  have hle : (Ico (2^(15*m)) X).card ≤ S.card + (good X).card := by
    apply le_trans _ (card_union_le S (good X))
    apply card_le_card
    intro i hi
    by_cases hg : i ∈ good X
    · exact mem_union_right _ hg
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi,hg⟩)
  rw [Nat.card_Ico] at hle
  omega

end PrimeCollision

namespace PrimeCollision
open PairGrid Finset OMA.S_oeis_a242292
variable {n L p q k K R : ℕ}

def Jump (n L K R q : ℕ) : Prop :=
  q.Prime ∧ cut n L < q ∧ q ≤ 2^(20480*L^28*K) ∧
  q^(R+1) ∣ 2^n-n ∧
  ∃ k : ℕ, 0 < k ∧ k < n ∧ Prim k q ∧ ¬ q^(2^n-n).factorization q ∣ (2^k-k)^R

theorem find_jump (h : Large n L) (hn : 2^L ≤ n^2) (hp : p.Prime)
    (hbad : ¬∃ p, Prim n p) (hK : K = (sourceSet n (cut n L)).card)
    (hR : 0 < R) (hsmall : 10240*L^53*K^2*R ≤ n) :
    ∃ q : ℕ, q ≠ p ∧ q.Prime ∧ cut n L < q ∧ q ∣ 2^n-n ∧
      ∃ k : ℕ, 0 < k ∧ k < n ∧ Prim k q ∧ ¬ q^(2^n-n).factorization q ∣ (2^k-k)^R := by
  classical
  by_contra! hnone
  let s := sourceSet n (cut n L)
  have hs : Supplied n (cut n L) p s (fun _ => R) := by
    refine ⟨fun k hk => ?_,?_⟩
    · obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hk).1
      exact ⟨h1,h2,hR⟩
    intro q hq hd hqA hqp
    have hex : ∃ k : ℕ, 0 < k ∧ q ∣ 2^k-k := ⟨n,h.parts.1,hd⟩
    let k := Nat.find hex
    obtain ⟨hk,hkq⟩ := Nat.find_spec hex
    have hprim : Prim k q := ⟨hq,hkq,fun i hi hik hqi => Nat.find_min hex hik ⟨hi,hqi⟩⟩
    have hkn : k < n := lt_of_le_of_ne (Nat.find_min' hex ⟨h.parts.1,hd⟩)
      fun he => hbad ⟨q,he ▸ hprim⟩
    have hk' : k ∈ s := mem_filter.mpr ⟨mem_Ico.mpr ⟨hk,hkn⟩,q,
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,hd,(Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne'⟩,
        hqA,hprim⟩⟩
    exact ⟨k,hk',hnone q hqp hq hqA hd k hk hkn hprim⟩
  have hu := supplied_count h hn hp hbad hs
  rw [sum_const,smul_eq_mul] at hu
  change K = s.card at hK
  rw [← hK] at hu
  exact hu.not_ge ((show 10240*L^53*K*(K*R) = 10240*L^53*K^2*R by ring).trans_le hsmall)

theorem jump_cap (h : Large n L) (hp : p.Prime)
    (hK : 0 < K) (hR : 0 < R) (hbig : n < 10240*L^53*K^2*(R+1))
    (hk : 0 < k) (hkn : k < n) (hpk : p ∣ 2^k-k)
    (htr : ¬p^(2^n-n).factorization p ∣ (2^k-k)^R) :
    R < (2^n-n).factorization p ∧ p ≤ 2^(20480*L^28*K) := by
  let v := (2^n-n).factorization p
  have hv : R < v := lt_of_not_ge fun hle =>
    htr ((Nat.pow_dvd_pow p hle).trans (pow_dvd_pow_of_dvd hpk R))
  refine ⟨hv,?_⟩
  let T := 256*L^27*K
  have hl := h.lo
  have ht : 0 < T := by unfold T; positivity
  by_contra! hh
  have hlo : 2^(80*T*L) < p := by
    rw [show 80*T*L=20480*L^28*K by unfold T; ring]; exact hh
  have hv' := hR.trans hv
  rcases lifted_power_bound h.up hk hkn hp hv' ht (Nat.lt_mul_div_succ n ht).le hlo hpk
    (Nat.ordProj_dvd _ _) with he|he
  · exact htr (he.2.trans (dvd_pow_self _ hR.ne'))
  have h1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((show 2^(80*T*L*v) < p^v by rw [pow_mul]; exact Nat.pow_lt_pow_left hlo hv'.ne').trans_le he)
  have h2 := Nat.mul_div_le n T
  have h3 : T ≤ n := by
    have : 80*T*L*v < n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      ((show 2^(80*T*L*v) < p^v by rw [pow_mul]; exact Nat.pow_lt_pow_left hlo hv'.ne').trans_le
      ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) (Nat.ordProj_dvd (2^n-n) p)).trans
      (Nat.sub_le _ _)))
    exact (Nat.le_mul_of_pos_left T (by decide : 0 < 80)).trans
      ((Nat.le_mul_of_pos_right _ (by omega : 0 < L)).trans ((Nat.le_mul_of_pos_right _ hv').trans this.le))
  have h4 : T*(80*T*L*v) < 8*n := by
    apply (Nat.mul_lt_mul_of_pos_left h1 ht).trans_le
    nlinarith only [h2,h3]
  have h5 : n < 10240*L^53*K^2*v := hbig.trans_le (Nat.mul_le_mul_left _ hv)
  have h6 := Nat.mul_le_mul_right (K^2*v) (Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 53 ≤ 55))
  unfold T at h4
  nlinarith only [h4,h5,h6,show 0 ≤ L^55*(K^2*v) by positivity]

theorem jump_witness (h : Large n L) (hn : 2^L ≤ n^2) (hp : p.Prime)
    (hbad : ¬∃ p, Prim n p) (hK : K = (sourceSet n (cut n L)).card)
    (hR : 0 < R) (hsmall : 10240*L^53*K^2*R ≤ n)
    (hbig : n < 10240*L^53*K^2*(R+1)) :
    ∃ q, q ≠ p ∧ Jump n L K R q := by
  obtain ⟨q,hqp,hq,hqA,_,k,hk,hkn,hprim,htr⟩ := find_jump h hn hp hbad hK hR hsmall
  have hK' : 0 < K := by by_contra! hh; simp [show K = 0 by omega] at hbig
  obtain ⟨hv,hq'⟩ := jump_cap h hq hK' hR hbig hk hkn hprim.2.1 htr
  exact ⟨q,hqp,hq,hqA,hq',(Nat.pow_dvd_pow q hv).trans (Nat.ordProj_dvd _ _),k,hk,hkn,hprim,htr⟩

theorem jump_pair (h : Large n L) (hn : 2^L ≤ n^2)
    (hbad : ¬∃ p, Prim n p) (hK : K = (sourceSet n (cut n L)).card) :
    n < 10240*L^53*K^2 ∨
    let R := n / (10240*L^53*K^2)
    0 < R ∧ ∃ p q, p ≠ q ∧ Jump n L K R p ∧ Jump n L K R q := by
  classical
  by_cases hs : n < 10240*L^53*K^2
  · exact Or.inl hs
  right
  have hk : 0 < K := by
    by_contra! hh
    obtain ⟨p,_,_,hpa,hd,k,hk,hkn,hprim,_⟩ := find_jump h hn Nat.prime_two hbad hK
      (by decide : 0 < 1) (by simp [show K = 0 by omega])
    have hx : k ∈ sourceSet n (cut n L) := by
      apply mem_filter.mpr
      refine ⟨mem_Ico.mpr ⟨hk,hkn⟩,p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hprim.1,hd,(Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne'⟩,?_,hprim⟩⟩
      exact hpa
    exact (card_pos.mpr ⟨k,hx⟩).not_ge (hK ▸ hh)
  have hl := h.lo
  have hpos : 0 < 10240*L^53*K^2 := by positivity
  have hR := Nat.div_pos (not_lt.mp hs) hpos
  have h1 := Nat.mul_div_le n (10240*L^53*K^2)
  have h2 := Nat.lt_mul_div_succ n hpos
  obtain ⟨p,_,hp⟩ := jump_witness h hn Nat.prime_two hbad hK hR h1 h2
  obtain ⟨q,hqp,hq⟩ := jump_witness h hn hp.1 hbad hK hR h1 h2
  exact ⟨hR,p,q,hqp.symm,hp,hq⟩

end PrimeCollision

namespace PrimeCollision.PairGrid
open OMA.S_oeis_a242292
variable {n L p M X v B : ℕ}

theorem Portion.fraction_cap (h : Large n L) (hh : Portion n L M X) (hbad : ¬∃ p, Prim n p)
    (hp : p.Prime) (hv : 0 < v) (hx : p^v ∣ X) (hb : 0 < B) (hn : 8*B < n)
    (he : ∀ a : ℕ, p^v ≤ 2^a → n ≤ B*a) :
    p ≤ 2^(640*B*L) := by
  have hpX := (dvd_pow_self p hv.ne').trans hx
  have hd := hpX.trans hh.dvd
  obtain ⟨k,hk,hkn,hpk⟩ := old_at hbad hp hd
  let w := (2^n-n).factorization p
  have hle : v ≤ w := (hp.pow_dvd_iff_le_factorization
    (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne').mp (hx.trans hh.dvd)
  have hu (a : ℕ) (ha : p^w ≤ 2^a) := he a ((Nat.pow_le_pow_right hp.pos hle).trans ha)
  by_contra! hl
  have ht : 0 < 8*B := by positivity
  have hlo : 2^(80*(8*B)*L) < p := by rw [show 80*(8*B)=640*B by ring]; exact hl
  rcases lifted_power_bound h.up hk hkn hp (hv.trans_le hle) ht
    (Nat.lt_mul_div_succ n ht).le hlo hpk (Nat.ordProj_dvd _ _) with ⟨hr,htr⟩|hs
  · have hnk := hu k ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) htr).trans
      (Nat.sub_le _ _))
    apply hh.clean p hp hpX _ k hr htr
    apply no_power_two_ratio (D := 0) hr _ hnk hpk hd
    rw [pow_zero,one_mul]
    apply (Nat.pow_le_pow_left h.up B).trans_lt
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by nlinarith only [show 0 ≤ L*B by positivity] : L*B ≤ 640*B*L)).trans_lt hl
  nlinarith only [hu _ hs,hn,Nat.mul_div_le n (8*B)]

theorem Portion.secondary_cap (h : Large n L) (hh : Portion n L M X) (hbad : ¬∃ p, Prim n p)
    (hp : p.Prime) (hv : 0 < v) (hx : p^v ∣ X)
    (he : n < 4*L^26*(Nat.log 2 (p^v)+1)) :
    p ≤ 2^(5120*L^27) := by
  have hl := h.lo
  have h1 := h.lower (by decide : 26 ≤ 63)
  rw [show 5120*L^27 = 640*(8*L^26)*L by ring]
  apply hh.fraction_cap h hbad hp hv hx (by positivity)
  · have := h.parts.1
    omega
  intro a ha
  have hu := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_log_le_self 2 (pow_pos hp.pos v).ne').trans ha)
  nlinarith only [h1,he,Nat.mul_le_mul_left (L^26) hu]

end PrimeCollision.PairGrid

