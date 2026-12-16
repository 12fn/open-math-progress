import Totals
namespace A282161.Sum
open Finset
lemma short (m : ℕ) (a b c : ℤ) (ha : 0<a) (he : a*c-b^2=5) (hb : a ≤ m) :
    ∃ x y : ℤ, Binary a b c x y=1 ∨ Binary a b c x y=2 := by
  induction m generalizing a b c with
  | zero => omega
  | succ m ih =>
    let j := -((2*b+a)/(2*a))
    let d := b+a*j
    let f := c+2*b*j+a*j^2
    have hd : -a ≤ 2*d ∧ 2*d ≤ a := by
      have h1 := Int.emod_add_mul_ediv (2*b+a) (2*a)
      have h2 := Int.emod_nonneg (2*b+a) (by omega : 2*a ≠ 0)
      have h3 := Int.emod_lt_of_pos (2*b+a) (by omega : 0 < 2*a)
      unfold d j
      constructor <;> linarith
    have he' : a*f-d^2=5 := by unfold d f; linear_combination he
    by_cases h : f < a
    · have hf : 0 < f := by nlinarith [sq_nonneg d]
      obtain ⟨x,y,hxy⟩ := ih f d a hf (by linarith) (by omega)
      refine ⟨y+j*x,x,?_⟩
      rw [show Binary a b c (y+j*x) x = Binary f d a x y by unfold Binary d f;ring]
      exact hxy
    have hsmall : a = 1 ∨ a = 2 := by
      have h₀ : 4*d^2 ≤ a^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hd.2) (show 0 ≤ a+2*d by omega)]
      by_contra! hh
      have hh' : 3 ≤ a := by omega
      nlinarith
    exact ⟨1,0,by simpa [Binary] using hsmall⟩

structure Primitive (q b : ℕ) (r s : ℤ) : Prop where
  eqn : r^2+5*s^2=(q:ℤ)
  prim : IsCoprime r s
  cod : IsCoprime (q:ℤ) s
  root : (q:ℤ) ∣ r-b*s

lemma vector {q b : ℕ} (hq : 0<q) (hb : q ∣ b^2+5) (h5 : q%5=1 ∨ q%5=4) :
    ∃ r s : ℤ, 0 ≤ r ∧ Primitive q b r s := by
  obtain ⟨c,hc⟩ := hb
  zify at hc
  obtain ⟨x,y,hxy⟩ := short q q b c (by omega) (by linarith) le_rfl
  let r := (q:ℤ)*x+b*y
  have e : r^2+5*y^2=q*Binary q b c x y := by
    unfold r Binary
    linear_combination y^2*hc
  have h : Binary q b c x y = 1 := by
    refine hxy.resolve_right ?_
    intro h
    rw [h] at e
    have := residue5 r
    omega
  rw [h,mul_one] at e
  unfold Binary at h
  have hprim : IsCoprime r y :=
    ⟨x,b*x+c*y,by unfold r;linarith⟩
  have hcod : IsCoprime (q:ℤ) y :=
    ⟨x^2,2*b*x+c*y,by linarith⟩
  by_cases hr : 0 ≤ r
  · exact ⟨r,y,hr,e,hprim,hcod,⟨x,by unfold r;ring⟩⟩
  exact ⟨-r,-y,by omega,by simpa using e,⟨-x,-(b*x+c*y),by unfold r;linarith⟩,⟨x^2,-(2*b*x+c*y),by linarith⟩,
    ⟨-x,by unfold r;ring⟩⟩

def Tagged (v : Mark) (u : ℕ) (w : ℤ) : Prop :=
  ∃ r s : ℤ, Primitive ( (r^2+5*s^2).toNat ) v.2 r s ∧
    (u:ℤ)=v.1*r ∧ w=v.1*s ∧ v.2<(r^2+5*s^2).toNat

lemma mark_vector {k : ℕ} {v : Mark} (hv : Fits k v) (h5 : k%5=1 ∨ k%5=4) :
    ∃ u : ℕ, ∃ w : ℤ, (u:ℤ)^2+5*w^2=k ∧ Tagged v u w := by
  obtain ⟨hg,q,rfl,hb,hd⟩ := hv
  have hq : q%5=1 ∨ q%5=4 := by
    rw [Nat.mul_mod,Nat.pow_mod] at h5
    have := Nat.mod_lt v.1 (by decide : 0<5)
    have := Nat.mod_lt q (by decide : 0<5)
    interval_cases v.1%5 <;> norm_num at h5 <;> omega
  obtain ⟨r,s,hr,h⟩ := vector (by omega : 0<q) hd hq
  have he : (r^2+5*s^2).toNat=q := by rw [h.eqn];simp
  refine ⟨v.1*r.toNat,v.1*s,?_,r,s,by rw [he];exact h,by push_cast;rw [Int.toNat_of_nonneg hr],
    rfl,by rwa [he]⟩
  push_cast
  rw [Int.toNat_of_nonneg hr]
  linear_combination (v.1:ℤ)^2*h.eqn
end A282161.Sum
