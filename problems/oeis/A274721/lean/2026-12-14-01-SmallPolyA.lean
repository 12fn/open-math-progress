import Check11

namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

def beta (c : GaussianInt) := ι (star c) / ι c

theorem nonzero (hc : Short n c) : c ≠ 0 := by
  intro e
  have := hc.1
  simp [e] at this

theorem dist_eq (hc : Short n c) :
    ‖beta c - α^n‖ * ‖ι (J^n*c)‖ = 2 := by
  have e : beta c - α^n = delta n c * α^n := by
    rw [beta,delta,twist]
    have := alpha_ne
    have hc' := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr (nonzero hc)
    field_simp
  have ha : ‖α‖ = 1 := by
    rw [α,norm_div,length_star,length_eq,div_self (by positivity)]
  have b := congrArg (fun z : ℂ => ‖z‖) (delta_identity n hc.1)
  simp only [norm_mul, Complex.norm_I,Complex.norm_ofNat,mul_one] at b
  rwa [e,norm_mul,norm_pow,ha,one_pow,mul_one]

def integralEval (P : GaussianInt[X]) (d : ℕ) (c : GaussianInt) :=
  ∑ i ∈ Finset.range (d+1), P.coeff i * (star c)^i * c^(d-i)

theorem map_integralEval {K : Type*} [Field K] (φ : GaussianInt →+* K)
    (hd : P.natDegree ≤ d) (hc : φ c ≠ 0) :
    φ (integralEval P d c) = (P.map φ).eval (φ (star c) / φ c) * φ c ^ d := by
  rw [integralEval,map_sum,eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_map_le.trans hd)),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_mul,map_mul,map_pow,map_pow,coeff_map,div_pow]
  conv_rhs => arg 2; rw [← Nat.add_sub_of_le hi',pow_add]
  field_simp

end
end OMA.A274721.Interpolation.SmallPoly

namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

def size (n d : ℕ) (P : GaussianInt[X]) :=
  weight (taylor (α^n) (P.map ι)) d n

theorem vanishing_of_eval {z : ℂ} (hc : Short n c) (hd : P.natDegree ≤ d)
    (he : (P.map ι).eval (beta c) = z)
    (hw : ‖z‖ * ‖ι (J^n*c)‖^d < (Real.sqrt 17 ^ n)^d) :
    integralEval P d c = 0 := by
  by_contra hne
  have hl := mag_lb hne
  change 1 ≤ ‖ι _‖ at hl
  have hc' := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr (nonzero hc)
  rw [map_integralEval ι hd hc',← beta,he,norm_mul,norm_pow] at hl
  rw [map_mul,map_pow,norm_mul,norm_pow,length_eq,mul_pow,mul_left_comm] at hw
  exact hw.not_ge (le_mul_of_one_le_right (by positivity) hl)

theorem vanishes (hc : Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d)
    (hw : size n d P < (Real.sqrt 17 ^ n)^d) :
    integralEval P d c = 0 := by
  have ht : (taylor (α^n) (P.map ι)).natDegree ≤ d := by
    rw [natDegree_taylor]
    exact natDegree_map_le.trans hd
  have h := weight_bound ht (norm_nonneg _) (length_bound hc hn) (dist_eq hc)
  rw [taylor_eval,sub_add_cancel] at h
  exact vanishing_of_eval hc hd rfl (h.trans_lt hw)

theorem vanishes_complex (hc : Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d)
    (hw : size n d P < (Real.sqrt 17 ^ n)^d) :
    (P.map ι).eval (beta c) = 0 := by
  have hc' := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr (nonzero hc)
  have e := map_integralEval ι hd hc'
  rw [vanishes hc hn hd hw,map_zero,← beta] at e
  exact (mul_eq_zero.mp e.symm).resolve_right (pow_ne_zero _ hc')

theorem common_root {K : Type*} [Field K] {p q : K[X]} {x : K}
    (hp : p.eval x = 0) (hq : q.eval x = 0) : ¬ IsCoprime p q := by
  intro he
  exact (he.map (evalRingHom x)).ne_zero_or_ne_zero.elim (· hp) (· hq)

def Small (n d : ℕ) (P : GaussianInt[X]) : Prop :=
  P.natDegree ≤ d ∧ size n d P < (Real.sqrt 17 ^ n)^d

open OMA.S_oeis_a274721

theorem from_pair (cover : ∀ n : ℕ, 105000000 < n →
    ∃ d m P Q, Small n d P ∧ Small n m Q ∧ IsCoprime (P.map ι) (Q.map ι)) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  obtain ⟨c,hc⟩ := (criterion hn).mp e
  obtain ⟨d,m,P,Q,⟨hp,sp⟩,⟨hq,sq⟩,cop⟩ := cover n (exception_large e)
  exact common_root (vanishes_complex hc hn hp sp) (vanishes_complex hc hn hq sq) cop

end
end OMA.A274721.Interpolation.SmallPoly

namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

theorem weight_deriv (Q : ℂ[X]) (n : ℕ) (hh : h ≤ d) :
    2^h * weight (hasseDeriv h Q) (d-h) n ≤ (d.choose h : ℝ) * weight Q d n := by
  let f : ℕ → ℝ := fun i => ‖Q.coeff i‖ * 2^i * ((5:ℝ)^n)^(d-i)
  have hs : Finset.Ico h (d+1) ⊆ Finset.range (d+1) :=
    fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  calc
    _ ≤ (d.choose h : ℝ) * ∑ i ∈ Finset.Ico h (d+1), f i := by
      rw [Finset.sum_Ico_eq_sum_range,show d+1-h = d-h+1 by omega,weight,
        Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hch : ((i+h).choose h : ℝ) ≤ d.choose h := by
        exact_mod_cast Nat.choose_le_choose h (show i+h ≤ d by omega)
      dsimp [f]
      rw [hasseDeriv_coeff,norm_mul,Complex.norm_natCast,add_comm h i,
        show d-(i+h) = d-h-i by omega,pow_add]
      have hpos : 0 ≤ ‖Q.coeff (i+h)‖ * (2^i * 2^h) * ((5:ℝ)^n)^(d-h-i) := by positivity
      exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hch hpos)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg hs fun i _ _ => by dsimp [f]; positivity

theorem hasse_map {K : Type*} [Field K] (φ : GaussianInt →+* K)
    (P : GaussianInt[X]) (h : ℕ) :
    (hasseDeriv h P).map φ = hasseDeriv h (P.map φ) := by
  ext i
  simp [hasseDeriv_coeff]

theorem commute (Q : ℂ[X]) (a : ℂ) (h : ℕ) :
    taylor a (hasseDeriv h Q) = hasseDeriv h (taylor a Q) := by
  apply Polynomial.funext
  intro x
  rw [taylor_eval,← taylor_coeff x,taylor_taylor,taylor_coeff]

end
end OMA.A274721.Interpolation.SmallPoly

namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

def SmallAt (n d : ℕ) (P : GaussianInt[X]) (h : ℕ) : Prop :=
  (d.choose h : ℝ) * size n d P < 2^h * (Real.sqrt 17 ^ n)^(d-h)

theorem SmallAt.deriv (ha : SmallAt n d P h) (hd : P.natDegree ≤ d) (hh : h ≤ d) :
    Small n (d-h) (hasseDeriv h P) := by
  refine ⟨(natDegree_hasseDeriv_le P h).trans (Nat.sub_le_sub_right hd h),?_⟩
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 2^h by positivity)
  rw [size,hasse_map,commute]
  exact (weight_deriv _ _ hh).trans_lt ha

theorem multiplicity (hc : Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d)
    (hm : m ≤ d+1) (hs : ∀ h < m, SmallAt n d P h) :
    (X - C (beta c)) ^ m ∣ (P.map ι) := by
  rw [X_sub_C_pow_dvd_iff,← taylor_apply,X_pow_dvd_iff]
  intro i hi
  have hi' := (hs i hi).deriv hd (by omega)
  rw [taylor_coeff,← hasse_map]
  exact vanishes_complex hc hn hi'.1 hi'.2

theorem ordinary_deriv (ha : SmallAt n d P 1) (hd : P.natDegree ≤ d) (hh : 1 ≤ d) :
    Small n (d-1) (derivative P) := by
  rw [← hasseDeriv_one]
  exact ha.deriv hd hh

open OMA.S_oeis_a274721

theorem from_derivative (cover : ∀ n : ℕ, 105000000 < n →
    ∃ d P, 1 ≤ d ∧ Small n d P ∧ SmallAt n d P 1 ∧
      IsCoprime (P.map ι) (derivative (P.map ι))) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  apply from_pair
  intro n hn
  obtain ⟨d,P,hd,hp,ha,cop⟩ := cover n hn
  refine ⟨d,d-1,P,derivative P,hp,ordinary_deriv ha hp.1 hd,?_⟩
  rwa [← hasseDeriv_one,hasse_map,hasseDeriv_one]

end
end OMA.A274721.Interpolation.SmallPoly

namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

variable {K : Type*} [Field K] (φ : GaussianInt →+* K)

theorem projective (hc : Short n c) (ht : (2:K) ≠ 0) :
    φ c ≠ 0 ∨ φ (star c) ≠ 0 := by
  by_contra! e
  have hd : star (J^n*c) - J^n*c = 2*I := by
    apply Zsqrtd.ext <;> simp only [Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_star,
      Zsqrtd.im_star,hc.1] <;> norm_num [I]
  have he := congrArg φ hd
  rw [map_sub,star_mul,map_mul,map_mul,e.1,e.2,zero_mul,mul_zero,sub_zero,
    map_mul,map_ofNat] at he
  have hi := (mul_eq_zero.mp he.symm).resolve_left ht
  have hs := congrArg φ (show I * I = -1 by decide)
  simp [hi] at hs

theorem homogeneous_top (hz : φ c = 0) (P : GaussianInt[X]) (d : ℕ) :
    φ (integralEval P d c) = φ (P.coeff d) * φ (star c)^d := by
  rw [integralEval,map_sum,Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr (by omega))]
  · simp
  · intro i hi hne
    have := Finset.mem_range.mp hi
    rw [map_mul,map_pow,hz,zero_pow (by omega : d-i ≠ 0),mul_zero]

theorem survives (hc : Short n c) (ht : (2:K) ≠ 0) (hn : 1 < n)
    (hp : Small n d P) (htop : φ (P.coeff d) ≠ 0) : φ c ≠ 0 := by
  intro hz
  have e := homogeneous_top φ hz P d
  rw [vanishes hc hn hp.1 hp.2,map_zero] at e
  exact (mul_ne_zero htop (pow_ne_zero _ ((projective φ hc ht).resolve_left (by simp [hz])))) e.symm

theorem vanishes_mod (hc : Short n c) (hn : 1 < n)
    (hp : Small n d P) (hz : φ c ≠ 0) :
    (P.map φ).eval (φ (star c) / φ c) = 0 := by
  have e := map_integralEval φ hp.1 hz
  rw [vanishes hc hn hp.1 hp.2,map_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_right (pow_ne_zero _ hz)

theorem char17 [CharP K 17] (hc : Short n c) :
    φ c ≠ 0 ∧ φ (star c) ≠ 0 := by
  have e := congrArg φ (Zsqrtd.norm_eq_mul_conj c)
  rw [map_intCast,map_mul] at e
  suffices hne : φ c * φ (star c) ≠ 0 from (mul_ne_zero_iff.mp hne)
  rw [← e,Ne,CharP.intCast_eq_zero_iff]
  intro hd
  exact hc.2.1 (Int.natAbs_dvd_natAbs.mpr hd)

def mod17 : GaussianInt →+* ZMod 17 :=
  Zsqrtd.lift (d := -1) ⟨-4, by decide⟩

end
end OMA.A274721.Interpolation.SmallPoly

namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

variable {K : Type*} [Field K] (φ : GaussianInt →+* K)

theorem multiplicity_mod (hc : Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d)
    (hm : m ≤ d+1) (hs : ∀ h < m, SmallAt n d P h) (hz : φ c ≠ 0) :
    (X - C (φ (star c) / φ c)) ^ m ∣ (P.map φ) := by
  rw [X_sub_C_pow_dvd_iff,← taylor_apply,X_pow_dvd_iff]
  intro i hi
  rw [taylor_coeff,← hasse_map]
  exact vanishes_mod φ hc hn ((hs i hi).deriv hd (by omega)) hz

open OMA.S_oeis_a274721

theorem from_reductions (ht : (2:K) ≠ 0) (cover : ∀ n : ℕ, 105000000 < n →
    ∃ d m P Q, Small n d P ∧ Small n m Q ∧ φ (P.coeff d) ≠ 0 ∧
      ∀ x : K, (P.map φ).eval x ≠ 0 ∨ (Q.map φ).eval x ≠ 0) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  obtain ⟨c,hc⟩ := (criterion hn).mp e
  obtain ⟨d,m,P,Q,hp,hq,htop,red⟩ := cover n (exception_large e)
  have h := survives φ hc ht hn hp htop
  exact (red _).elim (· (vanishes_mod φ hc hn hp h)) (· (vanishes_mod φ hc hn hq h))

theorem from_mod_deriv (ht : (2:K) ≠ 0) (cover : ∀ n : ℕ, 105000000 < n →
    ∃ d P, 1 ≤ d ∧ Small n d P ∧ SmallAt n d P 1 ∧ φ (P.coeff d) ≠ 0 ∧
      IsCoprime (P.map φ) (derivative (P.map φ))) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  apply from_reductions φ ht
  intro n hn
  obtain ⟨d,P,hd,hp,ha,htop,cop⟩ := cover n hn
  refine ⟨d,d-1,P,derivative P,hp,ordinary_deriv ha hp.1 hd,htop,?_⟩
  rw [← hasseDeriv_one,hasse_map,hasseDeriv_one]
  exact fun x => (cop.map (evalRingHom x)).ne_zero_or_ne_zero

theorem from_mod17 (cover : ∀ n : ℕ, 105000000 < n → ∀ x : ZMod 17, x ≠ 0 →
    ∃ d P, Small n d P ∧ (P.map mod17).eval x ≠ 0) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  obtain ⟨c,hc⟩ := (criterion hn).mp e
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  obtain ⟨h₁,h₂⟩ := char17 (K := ZMod 17) mod17 hc
  obtain ⟨d,P,hp,h⟩ := cover n (exception_large e) _ (div_ne_zero h₂ h₁)
  exact h (vanishes_mod (K := ZMod 17) mod17 hc hn hp h₁)

end
end OMA.A274721.Interpolation.SmallPoly

namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

variable {K : Type*} [Field K] {q : ℕ} {x : K} {Q : K[X]}

theorem residue_sum (hv : X^q - C (x^q) ∣ Q) (r : ℕ) :
    ∑ j ∈ Finset.range (Q.natDegree+1),
      (if (j : ZMod q) = (r : ZMod q) then Q.coeff j * x^j else 0) = 0 := by
  classical
  let f : K →+* AddMonoidAlgebra K (ZMod q) := AddMonoidAlgebra.singleZeroRingHom
  let y : AddMonoidAlgebra K (ZMod q) := AddMonoidAlgebra.single 1 x
  have he (j : ℕ) : y^j = AddMonoidAlgebra.single (j : ZMod q) (x^j) := by
    rw [show y = AddMonoidAlgebra.single (1 : ZMod q) x from rfl,
      AddMonoidAlgebra.single_pow,nsmul_eq_mul,mul_one]
  have hf (z : K) : f z = AddMonoidAlgebra.single 0 z := rfl
  have hd := map_dvd (eval₂RingHom f y) hv
  rw [map_sub,map_pow,show eval₂RingHom f y X = y from eval₂_X _ _,
    show eval₂RingHom f y (C (x^q)) = f (x^q) from eval₂_C _ _,he,ZMod.natCast_self,hf,sub_self,
    zero_dvd_iff] at hd
  change eval₂ f y Q = 0 at hd
  rw [eval₂_eq_sum_range] at hd
  have hh := congrArg (fun a : AddMonoidAlgebra K (ZMod q) => a.coeff (r : ZMod q)) hd
  simp only [he,hf,AddMonoidAlgebra.single_mul_single,zero_add,
    AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply] at hh
  exact hh

end
end OMA.A274721.Interpolation.SmallPoly

namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

theorem collision {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {Q : K[X]} {x : K} {s r : ℕ} (hx : x ≠ 0) (hv : (X - C x)^(p^s) ∣ Q)
    (hr : Q.coeff r ≠ 0) : ∃ j ≠ r, j ≡ r [MOD p^s] ∧ Q.coeff j ≠ 0 := by
  rw [sub_pow_char_pow (p := p),← map_pow] at hv
  have h := residue_sum hv r
  by_contra! hn
  have hmem : r ∈ Finset.range (Q.natDegree+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero hr))
  rw [Finset.sum_eq_single_of_mem r hmem,if_pos rfl] at h
  · exact mul_ne_zero hr (pow_ne_zero _ hx) h
  · intro i _ hi
    split
    next e => rw [hn i hi ((ZMod.natCast_eq_natCast_iff _ _ _).mp e),zero_mul]
    next => rfl

def Isolated (P : GaussianInt[X]) (s r : ℕ) : Prop :=
  mod17 (P.coeff r) ≠ 0 ∧ ∀ j ≠ r, j ≡ r [MOD 17^s] → mod17 (P.coeff j) = 0

theorem no_isolated (hc : Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d)
    {s r : ℕ} (hm : 17^s ≤ d+1) (hs : ∀ h < 17^s, SmallAt n d P h) :
    ¬ Isolated P s r := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  obtain ⟨h₁,h₂⟩ := char17 (K := ZMod 17) mod17 hc
  have hv := multiplicity_mod (K := ZMod 17) mod17 hc hn hd hm hs h₁
  rintro ⟨hr,hi⟩
  have hr' : (P.map mod17).coeff r ≠ 0 := by rwa [coeff_map]
  obtain ⟨j,hj,he,hne⟩ := collision (div_ne_zero h₂ h₁) hv hr'
  exact hne (by rw [coeff_map,hi j hj he])

open OMA.S_oeis_a274721

theorem from_isolated (cover : ∀ n : ℕ, 105000000 < n →
    ∃ d P s r, P.natDegree ≤ d ∧ 17^s ≤ d+1 ∧ (∀ h < 17^s, SmallAt n d P h) ∧
      Isolated P s r) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  obtain ⟨c,hc⟩ := (criterion hn).mp e
  obtain ⟨d,P,s,r,hd,hm,hs,hi⟩ := cover n (exception_large e)
  exact no_isolated hc hn hd hm hs hi

end
end OMA.A274721.Interpolation.SmallPoly
#print axioms OMA.A274721.Interpolation.SmallPoly.nonzero
#print axioms OMA.A274721.Interpolation.SmallPoly.dist_eq
#print axioms OMA.A274721.Interpolation.SmallPoly.map_integralEval
#print axioms OMA.A274721.Interpolation.SmallPoly.vanishing_of_eval
#print axioms OMA.A274721.Interpolation.SmallPoly.vanishes
#print axioms OMA.A274721.Interpolation.SmallPoly.vanishes_complex
#print axioms OMA.A274721.Interpolation.SmallPoly.common_root
#print axioms OMA.A274721.Interpolation.SmallPoly.from_pair
#print axioms OMA.A274721.Interpolation.SmallPoly.weight_deriv
#print axioms OMA.A274721.Interpolation.SmallPoly.hasse_map
#print axioms OMA.A274721.Interpolation.SmallPoly.commute
#print axioms OMA.A274721.Interpolation.SmallPoly.SmallAt.deriv
#print axioms OMA.A274721.Interpolation.SmallPoly.multiplicity
#print axioms OMA.A274721.Interpolation.SmallPoly.ordinary_deriv
#print axioms OMA.A274721.Interpolation.SmallPoly.from_derivative
#print axioms OMA.A274721.Interpolation.SmallPoly.projective
#print axioms OMA.A274721.Interpolation.SmallPoly.homogeneous_top
#print axioms OMA.A274721.Interpolation.SmallPoly.survives
#print axioms OMA.A274721.Interpolation.SmallPoly.vanishes_mod
#print axioms OMA.A274721.Interpolation.SmallPoly.char17
#print axioms OMA.A274721.Interpolation.SmallPoly.multiplicity_mod
#print axioms OMA.A274721.Interpolation.SmallPoly.from_reductions
#print axioms OMA.A274721.Interpolation.SmallPoly.from_mod_deriv
#print axioms OMA.A274721.Interpolation.SmallPoly.from_mod17
#print axioms OMA.A274721.Interpolation.SmallPoly.residue_sum
#print axioms OMA.A274721.Interpolation.SmallPoly.collision
#print axioms OMA.A274721.Interpolation.SmallPoly.no_isolated
#print axioms OMA.A274721.Interpolation.SmallPoly.from_isolated
