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

namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

def binary {R : Type*} [CommRing R] (Q : R[X]) (d : ℕ) (u v : R[X]) :=
  ∑ i ∈ Finset.range (d+1), C (Q.coeff i) * u^i * v^(d-i)

theorem eval_binary {Q u v : ℂ[X]} (hd : Q.natDegree ≤ d) {x : ℂ} (hx : v.eval x ≠ 0) :
    (binary Q d u v).eval x = Q.eval (u.eval x / v.eval x) * v.eval x ^ d := by
  rw [binary,eval_finsetSum,eval_eq_sum_range' (Nat.lt_succ_of_le hd),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [eval_mul,eval_mul,eval_C,eval_pow,eval_pow,div_pow]
  conv_rhs => arg 2; rw [← Nat.add_sub_of_le hi',pow_add]
  field_simp

theorem binary_taylor {Q : ℂ[X]} (hd : Q.natDegree ≤ d) (u v : ℂ[X])
    (hv : v ≠ 0) (a : ℂ) :
    binary Q d u v = binary (taylor a Q) d (u-C a*v) v := by
  apply mul_right_cancel₀ hv
  apply Polynomial.funext
  intro x
  rw [eval_mul,eval_mul]
  by_cases hx : v.eval x = 0
  · simp [hx]
  have hd' : (taylor a Q).natDegree ≤ d := by rwa [natDegree_taylor]
  rw [eval_binary hd hx,eval_binary hd' hx,taylor_eval,eval_sub,eval_mul,eval_C,sub_div,
    mul_div_cancel_right₀ _ hx,sub_add_cancel]

theorem coeff_affine {R : Type*} [CommRing R] (a b : R) (d h : ℕ) :
    ((C a + C b * X)^d).coeff h = a^(d-h) * ↑(d.choose h) * b^h := by
  rw [← coeff_X_add_C_pow,← comp_C_mul_X_coeff,pow_comp,add_comp,X_comp,C_comp,add_comm]

theorem coeff_binary_const (Q : ℂ[X]) (a b z : ℂ) (d h : ℕ) :
    (binary Q d (C z) (C a + C b * X)).coeff h =
      ∑ i ∈ Finset.range (d+1), Q.coeff i * z^i *
        (a^(d-i-h) * ↑((d-i).choose h) * b^h) := by
  rw [binary,finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← C_pow,← C_mul,coeff_C_mul,coeff_affine]

def transformed (n d : ℕ) (c : GaussianInt) (P : GaussianInt[X]) : GaussianInt[X] :=
  binary P d (C (star c) + C (J^n) * X) (C c + C ((star J)^n) * X)

theorem map_transformed (n d : ℕ) (c : GaussianInt) (P : GaussianInt[X]) :
    (transformed n d c P).map ι =
      binary (P.map ι) d (C (ι (star c)) + C (ι J ^ n) * X)
        (C (ι c) + C (ι (star J) ^ n) * X) := by
  simp [transformed,binary,Polynomial.map_sum]

end
end OMA.A274721.Interpolation.SmallPoly

namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

def offset (n : ℕ) (c : GaussianInt) := ι (star c) - α^n * ι c

theorem offset_length (hc : Short n c) :
    ‖offset n c‖ * (Real.sqrt 17)^n = 2 := by
  have e : offset n c = (beta c - α^n) * ι c := by
    rw [offset,beta,sub_mul,div_mul_cancel₀]
    exact (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr (nonzero hc)
  have h := dist_eq hc
  rw [map_mul,map_pow,norm_mul,norm_pow,length_eq,mul_comm ((Real.sqrt 17)^n)] at h
  rwa [e,norm_mul,mul_assoc]

theorem shift_nonzero (hc : Short n c) :
    C (ι c) + C (ι (star J) ^ n) * X ≠ 0 := by
  intro e
  have he := congrArg (Polynomial.eval (0 : ℂ)) e
  simp only [eval_add,eval_C,eval_mul,eval_X,mul_zero,add_zero,eval_zero] at he
  exact ((map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr (nonzero hc)) he

theorem shifted_expansion (hc : Short n c) (hd : P.natDegree ≤ d) :
    (transformed n d c P).map ι =
      binary (taylor (α^n) (P.map ι)) d (C (offset n c))
        (C (ι c) + C (ι (star J) ^ n) * X) := by
  rw [map_transformed,binary_taylor (natDegree_map_le.trans hd) _ _ (shift_nonzero hc) (α^n)]
  have e : α^n * ι (star J)^n = ι J ^ n := by
    rw [α,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ pibar_ne)]
  rw [offset,map_sub,map_mul,← e,map_mul]
  congr 1
  ring

def orderWeight (n d h : ℕ) (Q : ℂ[X]) :=
  ∑ i ∈ Finset.range (d+1), ‖Q.coeff i‖ * 2^i *
    ((5:ℝ)^n)^(d-i-h) * ((d-i).choose h : ℝ) * ((Real.sqrt 17)^n)^(2*h)

theorem scaled {L R x y u : ℝ} {i : ℕ} (hx : x * L = 2) (hy : L * y ≤ R)
    (hu : 0 ≤ u) (hy' : 0 ≤ y) (hl : 0 ≤ L) (hi : i ≤ d) :
    u * x^i * (y^(d-i-h) * ((d-i).choose h : ℝ) * L^h) * L^d ≤
    u * 2^i * R^(d-i-h) * ((d-i).choose h : ℝ) * L^(2*h) := by
  by_cases hh : h ≤ d-i
  · calc
      _ = u * (x*L)^i * (L*y)^(d-i-h) * ((d-i).choose h : ℝ) * L^(2*h) := by
        conv_lhs => arg 2; rw [show d = i+(d-i-h)+h by omega,pow_add,pow_add]
        rw [mul_pow,mul_pow,two_mul,pow_add]
        ring
      _ ≤ _ := by rw [hx]; gcongr
  · simp [Nat.choose_eq_zero_of_lt (by omega : d-i < h)]

end
end OMA.A274721.Interpolation.SmallPoly

namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

theorem bound_transform (hc : Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d) (h : ℕ) :
    ‖ι ((transformed n d c P).coeff h)‖ * ((Real.sqrt 17)^n)^d ≤
      orderWeight n d h (taylor (α^n) (P.map ι)) := by
  rw [← coeff_map,shifted_expansion hc hd,coeff_binary_const]
  apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans
  rw [Finset.sum_mul,orderWeight]
  apply Finset.sum_le_sum
  intro i hi
  have hy := length_bound hc hn
  rw [map_mul,map_pow,norm_mul,norm_pow,length_eq] at hy
  simp only [norm_mul,norm_pow,Complex.norm_natCast,length_star,length_eq]
  exact scaled (offset_length hc) hy (norm_nonneg _) (norm_nonneg _) (by positivity)
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

def Tight (n d : ℕ) (P : GaussianInt[X]) (h : ℕ) : Prop :=
  orderWeight n d h (taylor (α^n) (P.map ι)) < ((Real.sqrt 17)^n)^d

theorem Tight.zero (hw : Tight n d P h) (hc : Short n c) (hn : 1 < n)
    (hd : P.natDegree ≤ d) : (transformed n d c P).coeff h = 0 := by
  by_contra hne
  have hl := mag_lb hne
  change 1 ≤ ‖ι _‖ at hl
  exact hw.not_ge ((le_mul_of_one_le_left (by positivity) hl).trans
    (bound_transform hc hn hd h))

theorem Tight.basic (hw : Tight n d P 0) :
    size n d P < (Real.sqrt 17 ^ n)^d := by
  simpa [Tight,size,weight,orderWeight] using hw

theorem coeff_binary_initial (Q : ℂ[X]) (a b z : ℂ) (hh : h ≤ d)
    (hv : ∀ j < h, Q.coeff j = 0) :
    (binary Q d (C z * X) (C a + C b * X)).coeff h =
      Q.coeff h * z^h * a^(d-h) := by
  rw [binary,finsetSum_coeff,Finset.sum_eq_single_of_mem h
    (Finset.mem_range.mpr (by omega : h < d+1))]
  · rw [mul_pow,mul_assoc (C (Q.coeff h)),mul_assoc,← C_pow,
      coeff_C_mul,coeff_C_mul,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,
      coeff_zero_eq_eval_zero]
    simp [mul_assoc]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hj' | hj'
    · simp [hv j hj']
    · rw [mul_pow,mul_assoc (C (Q.coeff j)),mul_assoc,← C_pow,
        coeff_C_mul,coeff_C_mul,coeff_X_pow_mul',if_neg (by omega)]
      simp

end
end OMA.A274721.Interpolation.SmallPoly

namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

def slope (n : ℕ) (c : GaussianInt) := ι J^n - beta c * ι (star J)^n

theorem slope_ne (hc : Short n c) : slope n c ≠ 0 := by
  intro e
  have he : beta c = α^n := by
    rw [α,div_pow,eq_div_iff (pow_ne_zero _ pibar_ne)]
    exact (sub_eq_zero.mp e).symm
  have hf := dist_eq hc
  simp [he] at hf

theorem centered_expansion (hc : Short n c) (hd : P.natDegree ≤ d) :
    (transformed n d c P).map ι =
      binary (taylor (beta c) (P.map ι)) d (C (slope n c)*X)
        (C (ι c) + C (ι (star J) ^ n) * X) := by
  rw [map_transformed,binary_taylor (natDegree_map_le.trans hd) _ _ (shift_nonzero hc) (beta c)]
  have e : beta c * ι c = ι (star c) := by
    rw [beta,div_mul_cancel₀]
    exact (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr (nonzero hc)
  congr 1
  rw [slope,map_sub,map_mul,← e,map_mul]
  ring

theorem order_zero (hc : Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d)
    (hm : m ≤ d+1) (hw : ∀ i < m, Tight n d P i) (h : ℕ) (hh : h < m) :
    (taylor (beta c) (P.map ι)).coeff h = 0 := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    have e := congrArg ι ((hw h hh).zero hc hn hd)
    rw [map_zero,← coeff_map,centered_expansion hc hd,
      coeff_binary_initial _ _ _ _ (by omega : h ≤ d)
        (fun j hj => ih j hj (hj.trans hh))] at e
    have hne := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr (nonzero hc)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right
      (pow_ne_zero _ hne))).resolve_right (pow_ne_zero _ (slope_ne hc))

theorem order_dvd (hc : Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d)
    (hm : m ≤ d+1) (hw : ∀ i < m, Tight n d P i) :
    (X - C (beta c)) ^ m ∣ (P.map ι) := by
  rw [X_sub_C_pow_dvd_iff,← taylor_apply,X_pow_dvd_iff]
  exact order_zero hc hn hd hm hw

theorem order_integral (hc : Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d)
    (hm : m ≤ d+1) (hw : ∀ i < m, Tight n d P i) (hh : h < m) :
    integralEval (hasseDeriv h P) (d-h) c = 0 := by
  have e := order_zero hc hn hd hm hw h hh
  rw [taylor_coeff,← hasse_map] at e
  have hne := (map_ne_zero_iff ι GaussianInt.toComplex_injective).mpr (nonzero hc)
  have hd' := (natDegree_hasseDeriv_le P h).trans (Nat.sub_le_sub_right hd h)
  apply GaussianInt.toComplex_injective
  change ι _ = ι _
  rw [map_integralEval ι hd' hne,← beta,e,zero_mul,map_zero]

end
end OMA.A274721.Interpolation.SmallPoly

namespace OMA.A274721.Interpolation.SmallPoly
noncomputable section
open Polynomial
variable {n d h m : ℕ} {c : GaussianInt} {P : GaussianInt[X]}

theorem order_dvd_mod {K : Type*} [Field K] (φ : GaussianInt →+* K)
    (hc : Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d)
    (hm : m ≤ d+1) (hw : ∀ i < m, Tight n d P i) (hz : φ c ≠ 0) :
    (X - C (φ (star c) / φ c)) ^ m ∣ (P.map φ) := by
  rw [X_sub_C_pow_dvd_iff,← taylor_apply,X_pow_dvd_iff]
  intro i hi
  rw [taylor_coeff,← hasse_map]
  have hd' := (natDegree_hasseDeriv_le P i).trans (Nat.sub_le_sub_right hd i)
  have e := map_integralEval φ hd' hz
  rw [order_integral hc hn hd hm hw hi,map_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_right (pow_ne_zero _ hz)

theorem tight_not_isolated (hc : Short n c) (hn : 1 < n) (hd : P.natDegree ≤ d)
    {s r : ℕ} (hm : 17^s ≤ d+1) (hs : ∀ h < 17^s, Tight n d P h) :
    ¬ Isolated P s r := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  obtain ⟨h₁,h₂⟩ := char17 (K := ZMod 17) mod17 hc
  have hv := order_dvd_mod (K := ZMod 17) mod17 hc hn hd hm hs h₁
  rintro ⟨hr,hi⟩
  have hr' : (P.map mod17).coeff r ≠ 0 := by rwa [coeff_map]
  obtain ⟨j,hj,he,hne⟩ := collision (div_ne_zero h₂ h₁) hv hr'
  exact hne (by rw [coeff_map,hi j hj he])

open OMA.S_oeis_a274721

theorem from_tight (cover : ∀ n : ℕ, 105000000 < n →
    ∃ d P s r, P.natDegree ≤ d ∧ 17^s ≤ d+1 ∧ (∀ h < 17^s, Tight n d P h) ∧
      Isolated P s r) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  have e : Exception n := ⟨hn,bad⟩
  obtain ⟨c,hc⟩ := (criterion hn).mp e
  obtain ⟨d,P,s,r,hd,hm,hs,hi⟩ := cover n (exception_large e)
  exact tight_not_isolated hc hn hd hm hs hi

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
#print axioms OMA.A274721.Interpolation.SmallPoly.eval_binary
#print axioms OMA.A274721.Interpolation.SmallPoly.binary_taylor
#print axioms OMA.A274721.Interpolation.SmallPoly.coeff_affine
#print axioms OMA.A274721.Interpolation.SmallPoly.coeff_binary_const
#print axioms OMA.A274721.Interpolation.SmallPoly.map_transformed
#print axioms OMA.A274721.Interpolation.SmallPoly.offset_length
#print axioms OMA.A274721.Interpolation.SmallPoly.shift_nonzero
#print axioms OMA.A274721.Interpolation.SmallPoly.shifted_expansion
#print axioms OMA.A274721.Interpolation.SmallPoly.scaled
#print axioms OMA.A274721.Interpolation.SmallPoly.bound_transform
#print axioms OMA.A274721.Interpolation.SmallPoly.Tight.zero
#print axioms OMA.A274721.Interpolation.SmallPoly.Tight.basic
#print axioms OMA.A274721.Interpolation.SmallPoly.coeff_binary_initial
#print axioms OMA.A274721.Interpolation.SmallPoly.slope_ne
#print axioms OMA.A274721.Interpolation.SmallPoly.centered_expansion
#print axioms OMA.A274721.Interpolation.SmallPoly.order_zero
#print axioms OMA.A274721.Interpolation.SmallPoly.order_dvd
#print axioms OMA.A274721.Interpolation.SmallPoly.order_integral
#print axioms OMA.A274721.Interpolation.SmallPoly.order_dvd_mod
#print axioms OMA.A274721.Interpolation.SmallPoly.tight_not_isolated
#print axioms OMA.A274721.Interpolation.SmallPoly.from_tight
