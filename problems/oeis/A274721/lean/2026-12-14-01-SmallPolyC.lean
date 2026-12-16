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

namespace OMA.A274721.Tilt
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (cn svd Frame cap cap_pos frame_up frame_bound product_formula comp_coeff
  two expand Index Take left)
variable {N K n Q d i h e : ℕ}

def τ : ℝ := 28/25

theorem τ_pos : 0 < τ := by norm_num [τ]
theorem τ_ge : 1 ≤ τ := by norm_num [τ]
theorem ratio_ge : 1 ≤ 91/τ := by norm_num [τ]
theorem τ_ne : (τ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ_pos.ne'

theorem shear {a b : ℂ} (hu : ‖a‖^2+‖b‖^2 = 1) (hb : ‖b‖ ≤ 1/136) :
    ‖a/(τ:ℂ)‖^2 + ‖b/91‖^2 < 1 ∧
    ‖91*b‖^2 + ‖(τ:ℂ)*a‖^2 + (‖a/(τ:ℂ)‖^2 + ‖b/91‖^2) ≤ 5/2 := by
  have h : ‖b‖^2 ≤ (1/136:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
  simp only [norm_mul,norm_div,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
    τ]
  constructor <;> nlinarith [sq_nonneg ‖b‖]

theorem scaling (N i h : ℕ) (hi : i ≤ N) (a b : ℂ) :
    ((91:ℂ)/(τ:ℂ))^i * (τ:ℂ)^N * (T N i a b).coeff h =
    (Rotation.block N i (91*b) (a/(τ:ℂ)) ((τ:ℂ)*a) (b/91)).coeff h *
      (91*(τ:ℂ))^h := by
  let g := Rotation.block N i (91*b) (a/(τ:ℂ)) ((τ:ℂ)*a) (b/91)
  have t : C (((91:ℂ)/(τ:ℂ))^i * (τ:ℂ)^N) * T N i a b =
      g.comp (C (91*(τ:ℂ)) * X) := by
    have hs : ((91:ℂ)/(τ:ℂ))^i * (τ:ℂ)^N = 91^i * (τ:ℂ)^(N-i) := by
      rw [div_pow]
      conv_lhs => arg 2; rw [← Nat.add_sub_of_le hi,pow_add]
      have := τ_ne
      field_simp
    rw [hs]
    simp only [g,Rotation.block,T,mul_comp,pow_comp,lin,add_comp,mul_comp,C_comp,X_comp]
    have h1 : C (a/(τ:ℂ)) * (C (91*(τ:ℂ)) * X) = C ((91:ℂ)*a) * X := by
      rw [← mul_assoc,← map_mul]
      have := τ_ne
      congr 2
      field_simp
    have h2 : C (b/91) * (C (91*(τ:ℂ)) * X) = C ((τ:ℂ)*b) * X := by
      rw [← mul_assoc,← map_mul]
      congr 2
      ring
    rw [h1,h2]
    simp only [map_mul,map_pow]
    rw [mul_mul_mul_comm,← mul_pow,← mul_pow]
    congr 2 <;> ring
  have e := congrArg (fun p : ℂ[X] => p.coeff h) t
  rw [coeff_C_mul] at e
  exact e.trans (comp_coeff _ _ _)

end
end OMA.A274721.Tilt

namespace OMA.A274721.Tilt
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (cn svd Frame cap cap_pos frame_up frame_bound product_formula comp_coeff
  two expand Index Take left)
variable {N K n Q d i h e : ℕ}
structure Factors (N d : ℕ) where
  U : Fin (N+1) → Fin (N+1) → ℂ
  V : Fin (N+1) → ℕ → ℂ
  ub : ∀ i j, W N i.val * ‖U i j‖ ≤ W N j.val * cap N d j.val / ((91/τ)^i.val*τ^N)
  vb : ∀ j h, h ≤ N → W N j.val * ‖V j h‖ ≤ W N h * (91*τ)^h
  identity : ∀ (i : Fin (N+1)) h, (T N i.val ((1+A₀)/2) ((1-A₀)/2)).coeff h = ∑ j, U i j * V j h

theorem exists_factors (hd : 2*d ≤ N) : Nonempty (Factors N d) := by
  let a := (1+A₀)/2
  let b := (1-A₀)/2
  have ua : ‖a‖^2+‖b‖^2=1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add,← cn,← cn,Complex.ofReal_one]
    have x : conj A₀ * A₀ = 1 := by rw [cn,unit_a,one_pow,Complex.ofReal_one]
    simp [a,b,div_eq_mul_inv,map_ofNat]
    linear_combination x / 2
  have e : ‖91*b*(b/91)-(a/(τ:ℂ))*((τ:ℂ)*a)‖ = 1 := by
    rw [show 91*b*(b/91)-(a/(τ:ℂ))*((τ:ℂ)*a) = -A₀ by
      have := τ_ne
      unfold a b
      field_simp
      ring,norm_neg,unit_a]
  obtain ⟨y,t⟩ := shear ua a_bounds.2.2
  obtain ⟨L,u,w,hL,hu,hf⟩ := svd _ _ _ _ e y t
  have tp := τ_pos
  let X (i : Fin (N+1)) := Rotation.block N i.val
    (91*b*u+(a/(τ:ℂ))*w) (-(91*b)*conj w+(a/(τ:ℂ))*conj u)
    ((τ:ℂ)*a*u+b/91*w) (-((τ:ℂ)*a)*conj w+b/91*conj u)
  let Y (j : Fin (N+1)) := Rotation.block N j.val (-w) u (conj u) (conj w)
  refine ⟨⟨fun i j => (X i).coeff j.val / (((91:ℂ)/(τ:ℂ))^i.val*(τ:ℂ)^N),fun j h => (Y j).coeff h * (91*(τ:ℂ))^h,
    ?_,?_,?_⟩⟩
  · intro i j
    rw [norm_div,norm_mul,norm_pow,norm_pow,norm_div,Complex.norm_ofNat,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos τ_pos,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (frame_up hf hL (by omega) (by omega) hd) (by positivity)
  · intro j h hh
    have hf' : Frame (-w) u (conj u) (conj w) 1 1 := by
      simp only [Frame,map_neg,starRingEnd_self_apply]
      refine ⟨?_,?_,?_⟩
      · linear_combination hu
      · linear_combination hu
      · ring
    have g := frame_bound (l:=1) (r:=1) (by simpa using hf') (show j.val ≤ N by omega) hh
    simp only [one_pow,mul_one] at g
    rw [norm_mul,norm_pow,norm_mul,Complex.norm_ofNat,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos τ_pos,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_of_sq_le_sq g (wp hh).le) (by positivity)
  · intro i h
    change (T N i.val a b).coeff h = _
    have tn := τ_ne
    have rn := div_ne_zero (by norm_num : (91:ℂ) ≠ 0) tn
    apply mul_left_cancel₀ (show ((91:ℂ)/(τ:ℂ))^i.val * (τ:ℂ)^N ≠ 0 from
      mul_ne_zero (pow_ne_zero _ rn) (pow_ne_zero _ tn))
    rw [scaling _ _ _ (by omega),product_formula hu _ _ _ _ (by omega),Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (X i).coeff j.val * (Y j).coeff h * (91*(τ:ℂ))^h = _
    field_simp

theorem action {E : ℕ} (g : Factors N d) (he : E ≤ N) (h : ℕ) :
    A₀^E * (Rotation.P N E).coeff h =
      ∑ j, (∑ i : Fin (N+1), (Rotation.P N E).coeff i.val * g.U i j) * g.V j h := by
  rw [transfer he _ _ a_bounds.2.1,
    ← Fin.sum_univ_eq_sum_range (fun i => (Rotation.P N E).coeff i *
      (T N i ((1+A₀)/2) ((1-A₀)/2)).coeff h)]
  simp only [g.identity,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm


end
end OMA.A274721.Tilt

namespace OMA.A274721.Tilt
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (cn svd Frame cap cap_pos frame_up frame_bound product_formula comp_coeff
  two expand Index Take left)
variable {N K n Q d i h e : ℕ}
def mix (g : Factors N d) (E : Col K → ℕ) (err : Col K → ℂ)
    (r : Col K) (h : Fin K) : Option (Index N) → ℂ
  | none => err r * left N E r h
  | some j => (∑ i : Index N, (Rotation.P N (E r)).coeff i.val * g.U i j) * g.V j h.val

def first (g : Factors N d) (E : Col K → ℕ) (err : Col K → ℂ) (s : Pick K N) :=
  two (left N E) (fun r h => mix g E err r h (s h))

theorem step1 (g : Factors N d) (E : Col K → ℕ) (err : Col K → ℂ) (hE : ∀ r, E r ≤ N) :
    (m1 N E (fun r => A₀^E r + err r)).det =
      ∑ s : Pick K N, (first g E err s).det := by
  exact expand (left N E) (fun r h => (A₀^E r + err r)*left N E r h) (mix g E err) (by
    intro r h
    rw [Fintype.sum_option,add_mul,add_comm]
    simp only [mix,left,action g (hE r)])

theorem unique_j {g : Factors N d} {E : Col K → ℕ} {err : Col K → ℂ} {s : Pick K N}
    (ne : (first g E err s).det ≠ 0) : Set.InjOn (pickVal s) (good s) := by
  let base (r : Col K) (h : Fin K) : ℂ := match s h with
    | none => err r * left N E r h
    | some j => ∑ i : Index N, (Rotation.P N (E r)).coeff i.val * g.U i j
  let v : Col K → ℂ := Sum.elim (fun _ => 1) (fun h => (s h).elim 1 (fun j => g.V j h.val))
  have eq : first g E err s = Matrix.of fun r h => v h * two (left N E) base r h := by
    ext r h : 1
    cases h with
    | inl h => simp [first,two,v]
    | inr h =>
      simp only [first,two,v,Matrix.of_apply,Sum.elim_inr,base]
      cases s h <;> simp [mix,mul_comm]
  rw [eq,Matrix.det_mul_row] at ne
  intro h hh k hk u
  obtain ⟨i,hi⟩ := take_some hh
  obtain ⟨j,hj⟩ := take_some hk
  simp only [pickVal,hi,hj,Option.elim_some] at u
  have ij : i = j := Fin.ext u
  by_contra hn
  apply (mul_ne_zero_iff.mp ne).2
  apply Matrix.det_zero_of_column_eq (i:=Sum.inr h) (j:=Sum.inr k) (by simpa)
  intro r
  simp [two,base,hi,hj,ij]

def atoms (g : Factors N d) (E : Col K → ℕ) (err : Col K → ℂ)
    (s : Pick K N) (r : Col K) (h : Fin K) (i : Index N) : ℂ :=
  match s h with
  | none => if i = 0 then err r * left N E r h else 0
  | some j => (Rotation.P N (E r)).coeff i.val * g.U i j * g.V j h.val

def second (g : Factors N d) (E : Col K → ℕ) (err : Col K → ℂ) (s : Pick K N) (t : Take K N) :=
  two (left N E) (fun r h => atoms g E err s r h (t h))

theorem step2 (g : Factors N d) (E : Col K → ℕ) (err : Col K → ℂ) (s : Pick K N) :
    (first g E err s).det = ∑ t : Take K N, (second g E err s t).det := by
  exact expand (left N E) _ (atoms g E err s) (by
    intro r h
    unfold atoms
    cases s h <;> simp [mix,Finset.sum_mul])

theorem unique_i {g : Factors N d} {E : Col K → ℕ} {err : Col K → ℂ}
    {s : Pick K N} {t : Take K N} (ne : (second g E err s t).det ≠ 0) :
    (∀ h ∈ good s, K ≤ (t h).val) ∧ Set.InjOn (fun h => (t h).val) (good s) := by
  let base (r : Col K) (h : Fin K) : ℂ := match s h with
    | none => if t h = 0 then err r * left N E r h else 0
    | some _ => (Rotation.P N (E r)).coeff (t h).val
  let v : Col K → ℂ := Sum.elim (fun _ => 1)
    (fun h => (s h).elim 1 (fun j => g.U (t h) j * g.V j h.val))
  have eq : second g E err s t = Matrix.of fun r h => v h * two (left N E) base r h := by
    ext r h : 1
    cases h with
    | inl h => simp [second,two,v]
    | inr h =>
      simp only [second,two,v,Matrix.of_apply,Sum.elim_inr,base,atoms]
      cases s h <;> simp; ring
  rw [eq,Matrix.det_mul_row] at ne
  have b := (mul_ne_zero_iff.mp ne).2
  constructor
  · intro h hh
    obtain ⟨i,hi⟩ := take_some hh
    by_contra! lt
    apply b
    apply Matrix.det_zero_of_column_eq (i:=Sum.inl (⟨(t h).val,lt⟩:Fin K))
      (j:=Sum.inr h) (by simp)
    intro r
    simp [two,base,hi,left]
  · intro h hh k hk u
    obtain ⟨i,hi⟩ := take_some hh
    obtain ⟨j,hj⟩ := take_some hk
    dsimp at u
    by_contra hn
    apply b
    apply Matrix.det_zero_of_column_eq (i:=Sum.inr h) (j:=Sum.inr k) (by simpa)
    intro r
    simp [two,base,hi,hj,u]

theorem i_total {g : Factors N d} {E : Col K → ℕ} {err : Col K → ℂ}
    {s : Pick K N} {t : Take K N} (ne : (second g E err s t).det ≠ 0) :
    ∑ h ∈ good s, (2*d+h.val) ≤ (∑ h ∈ good s, (t h).val) + d*d := by
  obtain ⟨hi,hj⟩ := unique_i ne
  have b := deficit_le (s:=good s) (fun h => (t h).val - K) (by
    intro a ha h hh he
    apply hj ha hh
    have := hi a ha
    have := hi h hh
    dsimp at he ⊢
    omega) d
  have c := deficit_le (s:=good s) (fun h => K-1-h.val) (by
    intro a _ h _ e
    apply Fin.ext
    dsimp at e
    omega) (d-1)
  have a := Finset.sum_le_sum (s:=good s) (f:=fun h => 2*d+h.val)
    (g:=fun h => (t h).val + (d-((t h).val - K)) + (d-1-(K-1-h.val))) (by
      intro h hh
      have := hi h hh
      omega)
  simp only [Finset.sum_add_distrib] at a ⊢
  have t : d*(d+1)+(d-1)*(d-1+1) = 2*(d*d) := by
    cases d with
    | zero => rfl
    | succ d => simp only [Nat.succ_sub_one]; ring
  omega

theorem j_total {g : Factors N d} {E : Col K → ℕ} {err : Col K → ℂ}
    {s : Pick K N} (ne : (first g E err s).det ≠ 0) (hd : 2*d ≤ N) :
    ∑ h ∈ good s, (N-2*min (pickVal s h) d) ≤
      (good s).card*(N-2*d) + d*(d+1) := by
  have a := Finset.sum_le_sum (s:=good s) (f:=fun h => N-2*min (pickVal s h) d)
    (g:=fun h => (N-2*d) + 2*(d-pickVal s h)) (fun h _ => by omega)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,smul_eq_mul] at a
  exact a.trans (Nat.add_le_add_left (deficit_le _ (unique_j ne) d) _)


theorem h_total (s : Pick K N) (d : ℕ) :
    (∑ h ∈ good s, (2*d+2*h.val)) ≤ (good s).card*(2*K)+d*d := by
  have c := deficit_le (s:=good s) (fun h => K-1-h.val) (by
    intro a _ h _ e
    apply Fin.ext
    dsimp at e
    omega) (d-1)
  have a := Finset.sum_le_sum (s:=good s) (f:=fun h => 2*d+2*h.val)
    (g:=fun h => 2*K + 2*(d-1-(K-1-h.val))) (by intro h _; omega)
  conv_rhs at a => rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,← Finset.mul_sum]
  refine a.trans (Nat.add_le_add_left (c.trans ?_) _)
  cases d with
  | zero => decide
  | succ d => exact Nat.mul_le_mul (by omega) (by omega)

end
end OMA.A274721.Tilt

namespace OMA.A274721.Tilt
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (cn svd Frame cap cap_pos frame_up frame_bound product_formula comp_coeff
  two expand Index Take left)
variable {N K n Q d i h e : ℕ}
def ratio (d : ℕ) (s : Pick K N) (t : Take K N) (h : Fin K) :=
  ((91/τ)^(2*d+h.val)/(91/τ)^(t h).val *
    (τ^(2*d+2*h.val) / τ^(2*K))) * (cap N d (pickVal s h) / Real.sqrt 2^(N-2*d))

def weight (d : ℕ) (D : ℝ) (s : Pick K N) (t : Take K N) : Col K → ℝ :=
  Sum.elim (fun _ => 1) (fun h => D * if h ∈ good s then ratio d s t h else 1)

theorem weight_pos {D : ℝ} (hD : 0 < D) (d : ℕ) (s : Pick K N) (t : Take K N)
    (j : Col K) : 0 < weight d D s t j := by
  cases j <;> simp only [weight,Sum.elim_inl,Sum.elim_inr]
  · exact one_pos
  · unfold ratio cap
    have := τ_pos
    split <;> positivity

theorem weight_total {D : ℝ} (hD : 0 < D) {g : Factors N d} {E : Col K → ℕ} {err : Col K → ℂ}
    {s : Pick K N} {t : Take K N} (h1 : (first g E err s).det ≠ 0)
    (h2 : (second g E err s t).det ≠ 0) (hd : 2*d ≤ N) :
    ∏ j, weight d D s t j ≤ D^K * (91^(d*d) * Real.sqrt 2^(d*(d+1))) := by
  rw [Fintype.prod_sum_type]
  simp only [weight,Sum.elim_inl,Sum.elim_inr,Finset.prod_const_one,one_mul,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  unfold ratio cap

  have := τ_pos
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  conv_rhs => rw [show (91:ℝ) = 91/τ*τ by exact (div_mul_cancel₀ _ τ_pos.ne').symm,mul_pow]
  simp only [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,Finset.sum_const,smul_eq_mul]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · apply mul_le_mul _ _ (by positivity) (by positivity)
    · rw [div_le_iff₀ (by positivity),← pow_add,Nat.add_comm (d*d)]
      exact pow_le_pow_right₀ ratio_ge (i_total h2)
    · rw [div_le_iff₀ (by positivity),← pow_add,Nat.add_comm (d*d)]
      exact pow_le_pow_right₀ τ_ge (h_total s d)
  · rw [div_le_iff₀ (by positivity),mul_comm,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (j_total h1 hd)

theorem pair_cost {D : ℝ} (hD : Real.sqrt 2^(N-2*d) * τ^(2*K) ≤ D * 91^(2*d) * τ^N)
    (s : Pick K N) (t : Take K N) (h : Fin K) (j : Index N) (hs : s h = some j) :
    cap N d j.val / ((91/τ)^(t h).val * τ^N) * (91*τ)^h.val ≤ D * ratio d s t h := by
  unfold ratio
  rw [pickVal,hs,Option.elim_some]
  have hp := cap_pos N d j.val
  have tp := τ_pos
  let w := cap N d j.val / ((91/τ)^(t h).val * τ^N) * (91*τ)^h.val /
    (Real.sqrt 2^(N-2*d) * τ^(2*K))
  calc
    _ = Real.sqrt 2^(N-2*d) * τ^(2*K) * w := by unfold w; field_simp
    _ ≤ D * 91^(2*d) * τ^N * w := mul_le_mul_of_nonneg_right hD (by unfold w; positivity)
    _ = _ := by
      unfold w
      simp only [pow_add,div_pow,mul_pow,two_mul h.val,pow_add]
      field_simp

end
end OMA.A274721.Tilt

namespace OMA.A274721.Tilt
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (cn svd Frame cap cap_pos frame_up frame_bound product_formula comp_coeff
  two expand Index Take left)
variable {N K n Q d i h e : ℕ}
theorem atom_bound {D : ℝ} (hD : Real.sqrt 2^(N-2*d) * τ^(2*K) ≤ D * 91^(2*d) * τ^N)
    (g : Factors N d) (s : Pick K N) (t : Take K N) (h : Fin K) (j : Index N)
    (hs : s h = some j) (he : e ≤ N) (hh : h.val ≤ N) :
    W N e * ‖(Rotation.P N e).coeff (t h).val * g.U (t h) j * g.V j h.val‖ ≤
      Z N * W N h.val * (D * ratio d s t h) := by
  have tp := τ_pos
  have hf := wp (show (t h).val ≤ N by have := (t h).isLt; omega)
  have hw := wp hh
  have hz := zp N
  rw [norm_mul,norm_mul,← mul_assoc,← mul_assoc]
  calc
    _ ≤ Z N * W N (t h).val * ‖g.U (t h) j‖ * ‖g.V j h.val‖ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (p_bound he (by omega))
        (norm_nonneg _)) (norm_nonneg _)
    _ = Z N * (W N (t h).val * ‖g.U (t h) j‖) * ‖g.V j h.val‖ := by ring
    _ ≤ Z N * (W N j.val * cap N d j.val / ((91/τ)^(t h).val * τ^N)) * ‖g.V j h.val‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (g.ub _ _) hz.le) (norm_nonneg _)
    _ = Z N * (cap N d j.val / ((91/τ)^(t h).val * τ^N)) * (W N j.val * ‖g.V j h.val‖) := by ring
    _ ≤ Z N * (cap N d j.val / ((91/τ)^(t h).val * τ^N)) * (W N h.val * (91*τ)^h.val) :=
      mul_le_mul_of_nonneg_left (g.vb _ _ hh) (by have := cap_pos N d j.val; positivity)
    _ = Z N * W N h.val * (cap N d j.val / ((91/τ)^(t h).val * τ^N) * (91*τ)^h.val) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pair_cost hD s t h j hs) (by positivity)

theorem coefficient {E : Col K → ℕ} {err : Col K → ℂ} (g : Factors N d)
    {D : ℝ} (hD : 0 < D) (hq : Real.sqrt 2^(N-2*d) * τ^(2*K) ≤ D * 91^(2*d) * τ^N)
    (hk : K ≤ N) (hE : ∀ r, E r ≤ N) (herr : ∀ r, ‖err r‖ ≤ D)
    (s : Pick K N) (t : Take K N) (r j : Col K) :
    W N (E r) * ‖second g E err s t r j‖ ≤ Z N * W N (idx j) * weight d D s t j := by
  cases j with
  | inl h =>
    simpa [second,two,idx,weight,left] using p_bound (hE r) (show h.val ≤ N by omega)
  | inr h =>
    have hh : h.val ≤ N := by omega
    have we := wp (hE r)
    have wh := wp hh
    have z := zp N
    simp only [second,two,Matrix.of_apply,idx,weight,Sum.elim_inr,atoms]
    cases hs : s h with
    | none =>
      have hn : h ∉ good s := by simp [good,hs]
      rw [if_neg hn,mul_one]
      change W N (E r) * ‖if t h = 0 then err r * left N E r h else (0:ℂ)‖ ≤ _
      split
      · simp only [norm_mul]
        calc
          _ = W N (E r) * ‖(Rotation.P N (E r)).coeff h.val‖ * ‖err r‖ := by unfold left;ring
          _ ≤ _ := mul_le_mul (p_bound (hE r) hh) (herr r) (norm_nonneg _) (by positivity)
      · rw [norm_zero,mul_zero]; positivity
    | some i =>
      rw [if_pos (show h ∈ good s by simp [good,hs])]
      exact atom_bound hq g s t h i hs (hE r) hh

open OMA.A274721.Bands (Rows E wprod)
theorem inner {Y : Col K → ℕ} {err : Col K → ℂ} (g : Factors N d)
    {D : ℝ} (hD : 0 < D) (hq : Real.sqrt 2^(N-2*d) * τ^(2*K) ≤ D * 91^(2*d) * τ^N)
    (hd : 2*d ≤ N) (hn : N+1 = 92*Q) (hu : 0 < Q) (hk : K+72=36*Q)
    (f : Col K ↪ Rows Q) (he : Y = E ∘ f)
    (hE : ∀ r, Y r ≤ N) (herr : ∀ r, ‖err r‖ ≤ D)
    (s : Pick K N) (h1 : (first g Y err s).det ≠ 0) (t : Take K N) :
    ‖(second g Y err s t).det‖ ≤ (2*K).factorial *
      (Z N^(2*K+144) / 2^(300*(Q*Q)) * (D^K * (91^(d*d) * Real.sqrt 2^(d*(d+1))))) := by
  have zp' := zp N
  by_cases hne : (second g Y err s t).det = 0
  · rw [hne,norm_zero]; positivity
  have v := Sharp.det_estimate (second g Y err s t) (fun r => Z N / W N (Y r))
    (fun j => W N (idx j) * weight d D s t j) (by
      intro r j
      rw [div_mul_eq_mul_div,le_div_iff₀ (wp (hE r)),mul_comm,← mul_assoc]
      exact coefficient g hD hq (by omega) hE herr s t r j)
  rw [Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    card_col,← mul_assoc (_ / _),div_mul_eq_mul_div] at v
  refine v.trans (mul_le_mul_of_nonneg_left (mul_le_mul ?_ (weight_total hD h1 hne hd)
    (Finset.prod_nonneg fun j _ => (weight_pos hD d s t j).le) (by positivity)) (by positivity))
  have b := wprod hn hu hk f
  rw [div_le_iff₀ (Finset.prod_pos fun i _ => wp (hE i)),pow_add,
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [he]
  refine le_trans (le_of_eq (mul_assoc _ _ _)) ?_
  exact (mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ Z N^(2*K))).trans_eq
    (by simp only [Function.comp_apply];ring)

def cost (N K d Q : ℕ) (D : ℝ) : ℝ :=
  (N+2:ℝ)^(K+K) * ((2*K).factorial *
    (2^(K*(N+1-K)+72*N) / 2^(300*(Q*Q)) * (D^K * (91^(d*d) * Real.sqrt 2^(d*(d+1))))))

theorem det_bound {Y : Col K → ℕ} {err : Col K → ℂ}
    {D : ℝ} (hD : 0 < D) (hq : Real.sqrt 2^(N-2*d) * τ^(2*K) ≤ D * 91^(2*d) * τ^N)
    (hd : 2*d ≤ N) (hn : N+1 = 92*Q) (hu : 0 < Q) (hk : K+72=36*Q)
    (f : Col K ↪ Rows Q) (he : Y = E ∘ f)
    (hE : ∀ r, Y r ≤ N) (herr : ∀ r, ‖err r‖ ≤ D) :
    ‖(m0 Y (fun r => A₀^Y r + err r)).det‖ ≤ cost N K d Q D := by
  obtain ⟨g⟩ := exists_factors hd
  have h (s : Pick K N) : ‖(first g Y err s).det‖ ≤
      (N+1:ℝ)^K * ((2*K).factorial *
        (Z N^(2*K+144) / 2^(300*(Q*Q)) * (D^K * (91^(d*d) * Real.sqrt 2^(d*(d+1)))))) := by
    have := zp N
    by_cases h1 : (first g Y err s).det = 0
    · rw [h1,norm_zero]; positivity
    rw [step2]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (fun t _ => inner g hD hq hd hn hu hk f he hE herr s h1 t)).trans_eq ?_)
    simp [Take,Index]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^(K*(K-1)) by positivity)
  rw [← det_m1 _ _ hE,step1 g _ _ hE]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun s _ => h s)).trans ?_)
  have hc' : Fintype.card (Pick K N) = (N+2)^K := by
    simp [Pick]
  have z : Z N^(2*K+144) = (2:ℝ)^(K*(N+1-K)+72*N)*2^(K*(K-1)) := by
    rw [show 2*K+144 = 2*(K+72) by omega,pow_mul,Z,Real.sq_sqrt (by positivity),
      ← pow_mul,← pow_add]
    congr 1
    have a : K*(N+1-K)+K*(K-1) = K*N := by
      rw [← Nat.mul_add]
      by_cases b : K=0
      · simp [b]
      rw [show N+1-K+(K-1)=N by omega]
    rw [Nat.add_right_comm _ (72*N),a]; ring
  rw [Finset.sum_const,Finset.card_univ,hc',nsmul_eq_mul,z,cost,pow_add (N+2:ℝ)]
  push_cast
  have hh : ((N:ℝ)+1)^K ≤ (N+2:ℝ)^K := by gcongr; linarith
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (by positivity)) (by positivity))
  exact le_of_eq (by ring)


end
end OMA.A274721.Tilt

namespace OMA.A274721.Tilt
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (cn svd Frame cap cap_pos frame_up frame_bound product_formula comp_coeff
  two expand Index Take left)
variable {N K n Q d i h e : ℕ}

def S : ℝ := 2^264 * 3
def B : ℝ := 102187/100000
theorem spos : 0 < S := by unfold S; positivity
theorem bpos : 0 < B := by unfold B; positivity

theorem scale_S (hn : N+1 = 92*Q) (hk : K+72=36*Q) :
    Real.sqrt 2 ^ (N-2*(22*Q)) * τ^(2*K) * S^Q ≤ 91^(2*(22*Q)) * τ^N := by
  have h : Real.sqrt 2 ^ (N-2*(22*Q)) ≤ Real.sqrt 2^(2*(24*Q)) := by
    apply pow_le_pow_right₀ (by norm_num)
    omega
  have tp := τ_pos
  have a := spos
  have h1 : (2:ℝ)^24 * S ≤ 91^44 * τ^20 := by
    unfold τ S
    rw [show 264=24*11 by decide,pow_mul]
    norm_num
  rw [pow_mul,Real.sq_sqrt (by norm_num)] at h
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (pow_nonneg a.le _)) (pow_nonneg tp.le _)).trans ?_
  rw [pow_mul,← mul_pow]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 Q)
    (pow_nonneg tp.le _)).trans
  rw [mul_pow,← pow_mul,← pow_mul,mul_assoc,← pow_add,show 2*(22*Q)=44*Q by omega]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ τ_ge (by omega)) (by positivity)

theorem base_S (hq : 800000 ≤ Q) :
    (22:ℝ)*S^Q ≤ (4123/1000)^(128*Q)*B^(128*Q) := by
  have t := (show (22:ℝ) ≤ 2^5 by norm_num).trans (exp_bound (b:=Q) (by omega))
  have := spos
  refine le_trans (mul_le_mul_of_nonneg_right t (by positivity)) ?_
  rw [pow_mul,pow_mul,← mul_pow,← mul_pow]
  apply pow_le_pow_left₀ (by have := epos; positivity)
  unfold ε B S
  rw [show 264=24*11 by decide,pow_mul (2:ℝ)]
  norm_num

open OMA.A274721.Near (norm_short diff_pow norm_w)

theorem small_error {c : GaussianInt} (sc : (J^(128*Q)*c).im = -1)
    (hr : 800000 ≤ Q) {j : ℕ} (hj : j < 12) :
    ‖twist (128*Q) c ^ j - 1‖ ≤ B^(128*Q) / (S^Q * mag c) := by
  have := spos
  have hc : 0 < mag c := lt_of_lt_of_le zero_lt_one (mag_lb (norm_short sc))
  have t := congrArg (fun z : ℂ => ‖z‖) (delta_identity _ sc)
  simp only [delta,norm_mul,Complex.norm_I,Complex.norm_ofNat,mul_one,map_mul,map_pow,norm_pow] at t
  have e : (4123/1000:ℝ) ≤ ‖ι J‖ := by nlinarith [Near.norm_pi,norm_nonneg (ι J)]
  have v : (j:ℝ) ≤ 11 := by exact_mod_cast (show j ≤ 11 by omega)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (4123/1000)^(128*Q) by positivity)
  refine le_trans ?_ (base_S hr)
  have x := mul_le_mul (pow_le_pow_left₀ (by positivity) e (128*Q))
    (diff_pow _ (norm_w sc) j) (norm_nonneg _) (by positivity)
  calc
    _ = ((4123/1000:ℝ)^(128*Q) * ‖twist (128*Q) c ^ j - 1‖) * (S^Q * mag c) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right x (show 0 ≤ S^Q * mag c by positivity)
    _ = ((j:ℝ) * (‖twist (128*Q) c - 1‖ * (‖ι J‖^(128*Q) * ‖ι c‖))) * S^Q := by
      change _ * (_ * ‖ι c‖) = _
      ring
    _ ≤ _ := by
      rw [t]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)


end
end OMA.A274721.Tilt

namespace OMA.A274721.Tilt
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (cn svd Frame cap cap_pos frame_up frame_bound product_formula comp_coeff
  two expand Index Take left)
variable {N K n Q d i h e : ℕ}
open OMA.A274721.Bands (grid group Rows E osc bounds e_bound pay lower_grid poly_cost s_cost exp1)
theorem upper_grid {c : GaussianInt} (sc : (J^(128*Q)*c).im = -1)
    (hq : 800000 ≤ Q) (hk : K+72=36*Q) (hn : N+1=92*Q)
    (f : Col K ↪ Rows Q) (hc : mag c ≤ B^(128*Q)) :
    ‖((grid (128*Q) Q K c).submatrix f id).det‖ ≤
      cost N K (22*Q) Q (B^(128*Q) / (S^Q * mag c)) := by
  let Y := E ∘ f
  let err (r : Col K) := A₀^Y r * (twist (128*Q) c ^ group (f r).1 - 1)
  have er (r : Col K) : ‖err r‖ ≤ B^(128*Q) / (S^Q * mag c) := by
    rw [show err r = _ from rfl,norm_mul,norm_pow,unit_a,one_pow,one_mul]
    exact small_error sc hq (bounds (f r).1).1
  have eq : (grid (128*Q) Q K c).submatrix f id = m0 Y (fun r => A₀^Y r + err r) := by
    ext r j : 1
    cases j with
    | inl => rfl
    | inr h =>
      simp only [Matrix.submatrix_apply,Bands.grid,id_eq,Matrix.of_apply,m0,Sum.elim_inr,Bands.osc,err,Y,
        Function.comp_apply]
      ring
  rw [eq]
  have hp : 0 < mag c := lt_of_lt_of_le zero_lt_one (mag_lb (Near.norm_short sc))
  have sp := spos
  have tp := τ_pos
  have bp := bpos
  refine det_bound (by positivity) ?_ (by omega) hn (by omega) hk f rfl
    (fun i => e_bound hn (f i)) er
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity),← mul_assoc]
  exact (mul_le_mul (scale_S hn hk) hc hp.le (by positivity)).trans_eq (by ring)

def raw (N K Q : ℕ) :=
  (17:ℝ)^(pay Q) * (B^(128*Q))^(232*Q-K) *
    cost N K (22*Q) Q (1/S^Q)

theorem compare {c : GaussianInt} (sc : (J^(128*Q)*c).im = -1)
    (hq : 800000 ≤ Q) (hk : K+72=36*Q) (hn : N+1=92*Q) (hc : mag c ≤ B^(128*Q)) :
    1 ≤ raw N K Q := by
  obtain ⟨f,hf⟩ := lower_grid sc hq hk rfl
  have h := upper_grid sc hq hk hn f hc
  have hm : 0 < mag c := lt_of_lt_of_le zero_lt_one (mag_lb (Near.norm_short sc))
  have sp := spos
  have hb := bpos
  refine hf.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans ?_)
  unfold raw cost
  rw [show 232*Q-K = (232*Q-2*K)+K by omega,pow_add (mag c),pow_add (B^(128*Q)),
    div_pow,div_pow,mul_pow (S^Q),one_pow]
  field_simp
  gcongr

end
end OMA.A274721.Tilt

namespace OMA.A274721.Tilt
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (cn svd Frame cap cap_pos frame_up frame_bound product_formula comp_coeff
  two expand Index Take left)
variable {N K n Q d i h e : ℕ}
open OMA.A274721.Bands (grid group Rows E osc bounds e_bound pay lower_grid poly_cost s_cost exp1)

theorem power_comparison {x : ℝ} {a b u v : ℕ} (hx : 0 ≤ x) (ha : a ≠ 0)
    (hab : x^a ≤ 2^b) (h : b*u ≤ v*a) : x^u ≤ 2^v := by
  apply (pow_le_pow_iff_left₀ (pow_nonneg hx _) (by positivity) ha).mp
  rw [← pow_mul,← pow_mul,Nat.mul_comm u,pow_mul x]
  apply (pow_le_pow_left₀ (pow_nonneg hx a) hab u).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) h

theorem anchor (hq : 800000 ≤ Q) : (17:ℝ)^pay Q ≤ 2^(3663*(Q*Q)) := by
  apply power_comparison (a:=57) (b:=233) (by norm_num) (by decide) (by norm_num)
  unfold pay
  nlinarith [Nat.mul_le_mul_right Q hq]

theorem r_cost (Q : ℕ) :
    (91:ℝ)^(22*Q*(22*Q)) ≤ 2^(3150*(Q*Q)) := by
  apply power_comparison (a:=61) (b:=397) (by norm_num) (by decide) (by
    rw [show 397=198*2+1 by decide,pow_succ (2:ℝ),pow_mul]; norm_num)
  nlinarith

theorem shift_cost (_hq : 800000 ≤ Q) (hk : K+72=36*Q) :
    (B^(128*Q))^(232*Q-K) ≤ 2^(784*(Q*Q)+288*Q) := by
  have b : B^128 ≤ 2^4 := by unfold B; norm_num
  have bp := bpos
  rw [pow_mul B,← pow_mul (B^128),show 784*(Q*Q)+288*Q = 4*(Q*(232*Q-K)) by
      rw [show 232*Q-K = 196*Q+72 by omega]
      ring,pow_mul (2:ℝ)]
  exact pow_le_pow_left₀ (by positivity) b _

theorem margin (hq : 800000 ≤ Q) (hk : K+72=36*Q) :
    (2:ℝ)^(9859*(Q*Q)+288*Q) < 2^(300*(Q*Q))*(S^Q)^K := by
  have sp := spos
  apply lt_of_pow_lt_pow_left₀ 12 (by positivity)
  rw [mul_pow,← pow_mul (S^Q),← pow_mul S,Nat.mul_comm K 12,← Nat.mul_assoc Q 12 K,
    Nat.mul_comm Q 12,Nat.mul_assoc 12 Q K,pow_mul S]
  have h : (2:ℝ)^(264*12+19) ≤ S^12 := by
    unfold S
    rw [mul_pow,← pow_mul,pow_add]
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h (Q*K)) (by positivity))
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add]
  apply pow_lt_pow_right₀ (by norm_num)
  nlinarith [congrArg (fun i => i*Q) hk,Nat.mul_le_mul_right Q hq]

end
end OMA.A274721.Tilt

namespace OMA.A274721.Tilt
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (cn svd Frame cap cap_pos frame_up frame_bound product_formula comp_coeff
  two expand Index Take left)
variable {N K n Q d i h e : ℕ}
open OMA.A274721.Bands (grid group Rows E osc bounds e_bound pay lower_grid poly_cost s_cost exp1)
set_option maxHeartbeats 800000 in
theorem raw_lt (hq : 800000 ≤ Q) (hk : K+72=36*Q) (hn : N+1=92*Q) :
    raw N K Q < 1 := by
  let p := Q*Q
  have sp := spos
  have hb := bpos
  calc
    _ = ((17:ℝ)^(pay Q) * (B^(128*Q))^(232*Q-K) *
          ((N+2:ℝ)^(K+K) * (2*K).factorial) * 2^(K*(N+1-K)+72*N) *
          91^(22*Q*(22*Q)) * Real.sqrt 2^(22*Q*(22*Q+1))) /
          (2^(300*p)*(S^Q)^K) := by
      unfold raw cost p
      rw [div_pow,one_pow]
      ring
    _ < 1 := by
      rw [div_lt_one (by positivity)]
      have a := mul_le_mul (anchor hq) (shift_cost hq hk) (by positivity) (by positivity)
      have b := mul_le_mul a (poly_cost hq hk hn) (by positivity) (by positivity)
      have c := mul_le_mul b (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (exp1 hq hk hn))
        (by positivity) (by positivity)
      have g := mul_le_mul c (r_cost Q) (by positivity) (by positivity)
      refine lt_of_le_of_lt (mul_le_mul g (s_cost hq) (by positivity) (by positivity)) ?_
      simp only [← pow_add]
      exact lt_of_eq_of_lt (by congr 1; ring) (margin hq hk)

theorem exponential {c : GaussianInt} (sc : (J^(128*Q)*c).im = -1)
    (hq : 800000 ≤ Q) : B^(128*Q) < mag c := by
  have hk : 36*Q-72+72=36*Q := by omega
  have hn : 92*Q-1+1=92*Q := by omega
  by_contra! hc
  exact (raw_lt hq hk hn).not_ge (compare sc hq hk hn hc)


end
end OMA.A274721.Tilt

namespace OMA.A274721.Tilt
noncomputable section
open Polynomial ComplexConjugate OMA.A274721.Rotation OMA.A274721.Interpolation
open OMA.A274721.Split (cn svd Frame cap cap_pos frame_up frame_bound product_formula comp_coeff
  two expand Index Take left)
variable {N K n Q d i h e : ℕ}
def G : ℝ := 102185/100000

theorem absorb (hr : 800000 ≤ Q) (hn : n ≤ 128*Q+127) :
    (5:ℝ)^127 * G^n ≤ B^(128*Q) := by
  have h : (5:ℝ)^127 * G^127 ≤ Real.sqrt ε ^ Q := by
    apply le_of_sq_le_sq _ (by have := epos; positivity)
    rw [← pow_mul,Nat.mul_comm Q 2,pow_mul,Real.sq_sqrt epos.le,← mul_pow,← pow_mul]
    refine le_trans ?_ (exp_bound (a:=3*(127*2)) (by omega))
    rw [pow_mul (2:ℝ) 3]
    exact pow_le_pow_left₀ (by unfold G; positivity) (by unfold G; norm_num) _
  have v : Real.sqrt ε * G^128 ≤ B^128 := by
    apply le_of_sq_le_sq _ (by have := bpos; positivity)
    rw [mul_pow,Real.sq_sqrt epos.le]
    unfold G ε B
    norm_num
  have g : 1 ≤ G := by unfold G; norm_num
  have gp := zero_lt_one.trans_le g
  calc
    _ ≤ (5:ℝ)^127 * G^(128*Q+127) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ g hn) (by positivity)
    _ = (5^127 * G^127) * (G^128)^Q := by rw [pow_add,pow_mul]; ring
    _ ≤ (Real.sqrt ε * G^128)^Q := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := by
      rw [pow_mul B]
      exact pow_le_pow_left₀ (by have := epos; positivity) v _

theorem mag_floor {c : GaussianInt} (sc : (J^n*c).im = -1)
    (hn : 105000000 < n) :
    (102185/100000:ℝ)^n < mag c := by
  let Q := n/128
  have hr : 800000 ≤ Q := by unfold Q; omega
  have hb : n ≤ 128*Q+127 := by unfold Q; omega
  have he : 128*Q+(n-128*Q) = n := by unfold Q; omega
  have sc' : (J^(128*Q)*(J^(n-128*Q)*c)).im = -1 := by
    rw [← mul_assoc,← pow_add,he]; exact sc
  have a := (absorb hr hb).trans_lt (exponential sc' hr)
  rw [mag_mul,show mag (J^(n-128*Q)) = mag J ^ (n-128*Q) by simp [mag]] at a
  have hm : 0 ≤ mag c := norm_nonneg _
  have hj : 0 ≤ mag J := norm_nonneg _
  have ht : mag J ≤ 5 := by
    have : mag J ^ 2 = 17 := Near.norm_pi
    nlinarith
  have j : mag J^(n-128*Q) ≤ 5^127 := (pow_le_pow_left₀ hj ht _).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))
  by_contra! h
  exact a.not_ge (mul_le_mul j h hm (by positivity))

theorem large_root {x n : ℕ} (hn : 105000000 < n) (hd : 17^n ∣ x^2+1) :
    (17 * (102185/100000)^2:ℝ)^n < (x:ℝ)^2 + 1 := by
  obtain ⟨z,hz,⟨c,e⟩,_⟩ := oriented (by omega) hd
  have bn := mag_floor (c:=c) (by rw [← e]; simp [I]) hn
  have eq := norm_quot e
  rw [hz] at eq
  have t : (x:ℝ)^2+1 = 17^n * (c.norm:ℝ) := by
    rw [← GaussianInt.abs_natCast_norm]
    exact_mod_cast eq
  rw [mul_pow,t,← mag_sq]
  rw [← pow_mul, Nat.mul_comm 2 n, pow_mul]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ bn (by positivity) (by decide : (2:ℕ) ≠ 0)) (by positivity)


theorem root_size {x n : ℕ} (hn : 105000000 < n) (hd : 17^n ∣ x^2+1) :
    (4213/1000:ℝ)^n < x := by
  have h := large_root hn hd
  let r : ℝ := 4213/1000
  let b : ℝ := 17 * (102185/100000)^2
  have h1 := Near.power_diff (by unfold r; norm_num : 1 ≤ r^2)
    (show r^2 ≤ b by unfold r b; norm_num) n
  have h2 : (1:ℝ) ≤ n*(b-r^2) := by
    have ht : (105000000:ℝ) < n := by exact_mod_cast hn
    unfold r b
    linarith
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  change (r^n)^2 < (x:ℝ)^2
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  change b^n < _ at h
  linarith


open OMA.S_oeis_a274721

def InWindow (n x : ℕ) : Prop :=
  (4213/1000:ℝ)^n < x ∧ x < limit5 n ∧ 17^n ∣ x^2+1 ∧ ¬17^(n+1) ∣ x^2+1

theorem window_iff : Exception n ↔ 105000000 < n ∧ ∃! x, InWindow n x := by
  constructor
  · intro he
    have hl := exception_large he
    obtain ⟨x,hx,dx,ex⟩ := (exception_iff_short he.1).mp he
    refine ⟨hl,x,⟨root_size hl dx,hx,dx,ex⟩,?_⟩
    rintro y ⟨_,hy,dy,_⟩
    have b := (limit_spec he.1).1
    have p : 2*5^n < (17:ℕ)^n := by
      have w : 2 < (3:ℕ)^n := lt_of_lt_of_le (by decide : 2 < (3:ℕ)^1)
        (Nat.pow_le_pow_right (by decide) (by omega))
      calc
        _ < 3^n * 5^n := Nat.mul_lt_mul_of_pos_right w (by positivity)
        _ ≤ 17^n := by rw [← mul_pow]; exact Nat.pow_le_pow_left (by decide) n
    by_contra ne
    have := root_sum (by decide) (by decide) (by omega) dy dx ne (by omega) (by omega)
    omega
  · rintro ⟨hl,x,⟨_,hx,dx,ex⟩,_⟩
    exact (exception_iff_short (by omega)).mpr ⟨x,hx,dx,ex⟩

theorem small_limit (hn : 1 < n) (h : (limit5 n : ℝ) ≤ (4213/1000:ℝ)^n) :
    a n = A034939 n ∨ a n = 5^n - A034939 n := by
  by_contra bad
  obtain ⟨_,x,⟨l,u,_⟩,_⟩ := window_iff.mp ⟨hn,bad⟩
  exact l.not_ge ((show (x:ℝ) < limit5 n by exact_mod_cast u).le.trans h)

theorem from_window (cover : ∀ n x : ℕ, 105000000 < n → ¬ InWindow n x) :
    ∀ n : ℕ, 1 < n → a n = A034939 n ∨ a n = 5^n - A034939 n := by
  intro n hn
  by_contra bad
  obtain ⟨l,x,hx,_⟩ := window_iff.mp ⟨hn,bad⟩
  exact cover n x l hx


end
end OMA.A274721.Tilt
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
#print axioms OMA.A274721.Tilt.τ_pos
#print axioms OMA.A274721.Tilt.τ_ge
#print axioms OMA.A274721.Tilt.ratio_ge
#print axioms OMA.A274721.Tilt.τ_ne
#print axioms OMA.A274721.Tilt.shear
#print axioms OMA.A274721.Tilt.scaling
#print axioms OMA.A274721.Tilt.exists_factors
#print axioms OMA.A274721.Tilt.action
#print axioms OMA.A274721.Tilt.step1
#print axioms OMA.A274721.Tilt.unique_j
#print axioms OMA.A274721.Tilt.step2
#print axioms OMA.A274721.Tilt.unique_i
#print axioms OMA.A274721.Tilt.i_total
#print axioms OMA.A274721.Tilt.j_total
#print axioms OMA.A274721.Tilt.h_total
#print axioms OMA.A274721.Tilt.weight_pos
#print axioms OMA.A274721.Tilt.weight_total
#print axioms OMA.A274721.Tilt.pair_cost
#print axioms OMA.A274721.Tilt.atom_bound
#print axioms OMA.A274721.Tilt.coefficient
#print axioms OMA.A274721.Tilt.inner
#print axioms OMA.A274721.Tilt.det_bound
#print axioms OMA.A274721.Tilt.spos
#print axioms OMA.A274721.Tilt.bpos
#print axioms OMA.A274721.Tilt.scale_S
#print axioms OMA.A274721.Tilt.base_S
#print axioms OMA.A274721.Tilt.small_error
#print axioms OMA.A274721.Tilt.upper_grid
#print axioms OMA.A274721.Tilt.compare
#print axioms OMA.A274721.Tilt.power_comparison
#print axioms OMA.A274721.Tilt.anchor
#print axioms OMA.A274721.Tilt.r_cost
#print axioms OMA.A274721.Tilt.shift_cost
#print axioms OMA.A274721.Tilt.margin
#print axioms OMA.A274721.Tilt.raw_lt
#print axioms OMA.A274721.Tilt.exponential
#print axioms OMA.A274721.Tilt.absorb
#print axioms OMA.A274721.Tilt.mag_floor
#print axioms OMA.A274721.Tilt.large_root
#print axioms OMA.A274721.Tilt.root_size
#print axioms OMA.A274721.Tilt.window_iff
#print axioms OMA.A274721.Tilt.small_limit
#print axioms OMA.A274721.Tilt.from_window
