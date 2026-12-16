import Mathlib
namespace OMA.S_oeis_a262944

/-- The condition in the name of A262944 on a tuple, for a given n. -/
def P (n : ℕ) (x y : ℕ) : Prop :=
  0 < y ∧
  ∃ k : ℕ, x ^ 4 + y * (y + 1) / 2 + k ^ 2 = n ∨ x ^ 4 + y * (y + 1) / 2 + k * (3 * k - 1) / 2 = n

/-- A262944: the number of representations of n described in the OEIS name. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {t : ℕ × ℕ | P n t.1 t.2}

end OMA.S_oeis_a262944
open OMA.S_oeis_a262944
namespace QuarticShift
lemma triIdentity (y : ℕ) : (2*(y:ℤ)+1)^2 = 8*((y*(y+1)/2:ℕ):ℤ)+1 := by
  have h2 := Nat.mul_div_cancel' (Nat.even_mul_succ_self y).two_dvd
  zify at h2 ⊢
  linarith

lemma finitePairs (n : ℕ) : Set.Finite {t : ℕ × ℕ | P n t.1 t.2} := by
  apply (Set.finite_Iic (n,n)).subset
  rintro ⟨x,y⟩ ⟨hy,k,hk⟩
  change x ≤ n ∧ y ≤ n
  have hx : x ≤ x^4 := Nat.le_self_pow (by decide) _
  have ht : 2*y ≤ y*(y+1) := by nlinarith
  rcases hk with h|h <;> dsimp at h <;> omega


namespace Progressions

def R (x k v : ℕ) := x^4+k^2+2*v^2+v

lemma Rcongr {m x k v a b c : ℕ} (hx : x ≡ a [MOD m])
    (hk : k ≡ b [MOD m]) (hv : v ≡ c [MOD m]) :
    R x k v ≡ R a b c [MOD m] :=
  (((hx.pow 4).add (hk.pow 2)).add ((hv.pow 2).mul_left 2)).add hv

def Regular (p n x : ℕ) : Prop := 8*((n:ZMod p)-(x:ZMod p)^4)+1 ≠ 0

open Polynomial in
lemma primeStart (p n : ℕ) (hp : p.Prime) :
    ∃ x k v, Regular p n x ∧ R x k v ≡ n [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hp.eq_two_or_odd with rfl|hp2
  · clear this
    refine ⟨0,0,n,?_,?_⟩
    · unfold Regular
      rw [show (8:ZMod 2) = 0 by decide]
      simp
    · simp [Nat.ModEq,R,Nat.add_mod]
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (n := 2) (R := ZMod p),Ne,ZMod.natCast_eq_zero_iff]
    exact fun h => (hp.mod_two_eq_one_iff_ne_two.mp hp2)
      ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  obtain ⟨x,hx⟩ : ∃ x, Regular p n x := by
    by_cases h0 : Regular p n 0
    · exact ⟨0,h0⟩
    · refine ⟨1,?_⟩
      unfold Regular at *
      simp at h0 ⊢
      intro hf
      apply (pow_ne_zero 3 h2)
      linear_combination h0 - hf
  obtain ⟨k,v,h⟩ := FiniteField.exists_root_sum_quadratic
    (degree_quadratic (b := (0 : ZMod p)) (c := 0) one_ne_zero)
    (degree_quadratic (b := 1) (c := (x:ZMod p)^4-n) h2)
    (by rw [ZMod.card]; exact hp2)
  refine ⟨x,k.val,v.val,hx,?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  unfold R
  push_cast
  rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  simp at h
  linear_combination h

lemma correction {p n x k v : ℕ} (hp : p.Prime) (hr : Regular p n x)
    (h : R x k v ≡ n [MOD p]) (a : ℤ) :
    ∃ i j : ℕ, (p:ℤ) ∣ a-2*k*i-(4*(v:ℤ)+1)*j := by
  have : Fact p.Prime := ⟨hp⟩
  have hd : (2:ZMod p)*k ≠ 0 ∨ (4:ZMod p)*v+1 ≠ 0 := by
    by_contra! hf
    rw [← ZMod.natCast_eq_natCast_iff] at h
    unfold R at h
    push_cast at h
    apply hr
    rw [← h]
    linear_combination 4*(k:ZMod p)*hf.1 + (4*(v:ZMod p)+1)*hf.2
  rcases hd with hi | hj
  · refine ⟨((a:ZMod p)/(2*k)).val,0,?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, mul_div_cancel₀ _ hi]
    ring
  · refine ⟨0,((a:ZMod p)/(4*v+1)).val,?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, mul_div_cancel₀ _ hj]
    ring

lemma liftOne {p n x k v m : ℕ} (hp : p.Prime) (hr : Regular p n x)
    (hd : p ∣ m) (h : R x k v ≡ n [MOD m]) :
    ∃ u w, R x u w ≡ n [MOD m*p] := by
  obtain ⟨a,ha⟩ := Nat.modEq_iff_dvd.mp h
  obtain ⟨i,j,c,hc⟩ := correction hp hr (h.of_dvd hd) a
  obtain ⟨z,hz⟩ := hd
  refine ⟨k+m*i,v+m*j,Nat.modEq_iff_dvd.mpr ⟨c-z*((i:ℤ)^2+2*(j:ℤ)^2),?_⟩⟩
  unfold R at ha ⊢
  push_cast at ha ⊢
  zify at hz
  linear_combination ha + (m:ℤ)*hc - m*((i:ℤ)^2+2*(j:ℤ)^2)*hz

lemma primePower (p n e : ℕ) (hp : p.Prime) : ∃ x k v, R x k v ≡ n [MOD p^e] := by
  obtain ⟨x,k,v,hr,h⟩ := primeStart p n hp
  have hall (s : ℕ) : ∃ u w, R x u w ≡ n [MOD p^(s+1)] := by
    induction s with
    | zero => exact ⟨k,v,by simpa using h⟩
    | succ s ih =>
      obtain ⟨u,w,hw⟩ := ih
      rw [pow_succ]
      exact liftOne hp hr (dvd_pow_self _ (by omega)) hw
  cases e with
  | zero => exact ⟨0,0,0,by simp [Nat.ModEq,Nat.mod_one]⟩
  | succ s => exact ⟨x,hall s⟩

lemma allModuli (m n : ℕ) (hm : 0 < m) : ∃ x k v, R x k v ≡ n [MOD m] := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p e hp => exact primePower p n e hp
  | coprime a b ha hb hab ia ib =>
    obtain ⟨u,v,w,he⟩ := ia (by omega)
    obtain ⟨r,s,t,hf⟩ := ib (by omega)
    obtain ⟨x,hx,hx'⟩ := Nat.chineseRemainder hab u r
    obtain ⟨k,hk,hk'⟩ := Nat.chineseRemainder hab v s
    obtain ⟨y,hy,hy'⟩ := Nat.chineseRemainder hab w t
    exact ⟨x,k,y,(Nat.modEq_and_modEq_iff_modEq_mul hab).mp
      ⟨(Rcongr hx hk hy).trans he,(Rcongr hx' hk' hy').trans hf⟩⟩

def rotated (m x k v : ℕ) := x^4+(1+8*m^2)*(k^2+2*v^2+v)+m^2

lemma rotateDouble (m x k v : ℕ) (h : 2*v+1 < 4*m*k) : 1 < a (rotated m x k v) := by
  apply (Set.one_lt_ncard_iff (finitePairs _)).mpr
  refine ⟨(x,4*m*k+2*v),(x,4*m*k-(2*v+1)),?_,?_,?_⟩
  · refine ⟨by dsimp; omega,((k:ℤ)-m*(4*(v:ℤ)+1)).natAbs,.inl ?_⟩
    dsimp [rotated]
    rw [← Int.natCast_inj]
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    rw [Int.natAbs_sq]
    have ht := triIdentity (4*m*k+2*v)
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at ht
    linarith
  · refine ⟨by dsimp;omega,k+m*(4*v+1),.inl ?_⟩
    dsimp [rotated]
    rw [← Int.natCast_inj]
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    have ht := triIdentity (4*m*k-(2*v+1))
    rw [Nat.cast_sub h.le] at ht
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at ht
    linarith
  · simp only [ne_eq,Prod.mk.injEq]
    omega

lemma rotateMod (m x k v : ℕ) : rotated m x k v ≡ R x k v [MOD m] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  simp [rotated,R,add_assoc]

lemma rotatedBound {m x k v : ℕ} (hx : x < m) (hk : k < 2*m) (hv : v < m) :
    rotated m x k v < 65*m^4 := by
  have h1 := Nat.pow_lt_pow_left hx (by decide : 4 ≠ 0)
  have h2 := Nat.pow_lt_pow_left hk (by decide : 2 ≠ 0)
  have h3 := Nat.pow_lt_pow_left hv (by decide : 2 ≠ 0)
  have h4 : v ≤ v^2 := Nat.le_self_pow (by decide) _
  have h5 : m^2 ≤ m^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h6 : k^2+2*v^2+v < 7*m^2 := by nlinarith
  have h7 : 1+8*m^2 ≤ 9*m^2 := by omega
  unfold rotated
  nlinarith [Nat.mul_le_mul h7 h6.le]

lemma residueDouble (m n : ℕ) (hm : 0 < m) :
    ∃ N < 65*m^4, N ≡ n [MOD m] ∧ 1 < a N := by
  obtain ⟨x,k,v,h⟩ := allModuli m n hm
  have hx := Nat.mod_lt x hm
  have hk := Nat.mod_lt k hm
  have hv := Nat.mod_lt v hm
  refine ⟨rotated m (x%m) (m+k%m) (v%m),rotatedBound hx (by omega) hv,?_,?_⟩
  · exact (rotateMod ..).trans ((Rcongr (Nat.mod_modEq x m)
      (Nat.add_modEq_left.trans (Nat.mod_modEq k m)) (Nat.mod_modEq v m)).trans h)
  · apply rotateDouble
    nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) m,Nat.zero_le (m*(k%m))]


lemma frequentDouble (m n L : ℕ) (hm : 0 < m) :
    ∃ N > L, N ≡ n [MOD m] ∧ 1 < a N := by
  obtain ⟨x,k,v,h⟩ := allModuli m n hm
  have hv := Nat.mod_lt v hm
  let z := (L+1)*m+x
  have hz : L < z := by unfold z; nlinarith
  have hzm : z ≡ x [MOD m] := by simp [z,Nat.ModEq,Nat.add_mod]
  refine ⟨rotated m z (m+k) (v%m),?_,?_,?_⟩
  · unfold rotated
    have := Nat.le_self_pow (by decide : 4 ≠ 0) z
    omega
  · exact (rotateMod ..).trans ((Rcongr hzm Nat.add_modEq_left (Nat.mod_modEq v m)).trans h)
  · apply rotateDouble
    nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) m,Nat.zero_le (m*k)]

end Progressions
