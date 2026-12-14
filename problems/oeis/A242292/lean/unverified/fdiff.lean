import Mathlib

namespace PrimeCollision.ZeroGrid
open Finset

def delta (d : ℕ) : ℕ → (ℕ → ℤ) → (ℕ → ℤ)
  | 0, f => f
  | r+1, f => delta d r (fun x => f (x+d) - f x)

theorem delta_add (d r : ℕ) (f g : ℕ → ℤ) (x : ℕ) :
    delta d r (fun y => f y + g y) x = delta d r f x + delta d r g x := by
  induction r generalizing f g with
  | zero => rfl
  | succ r ih =>
    rw [delta,delta,delta,← ih]
    congr 2
    funext i
    ring

theorem delta_mul (d r : ℕ) (c : ℤ) (f : ℕ → ℤ) (x : ℕ) :
    delta d r (fun y => c*f y) x = c*delta d r f x := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih =>
    rw [delta,delta,← ih]
    simp only [mul_sub]

theorem delta_sum {ι : Type} (d r : ℕ) (s : Finset ι) (f : ι → ℕ → ℤ) (x : ℕ) :
    delta d r (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, delta d r (f i) x := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih =>
    simp only [delta, ← sum_sub_distrib]
    exact ih (fun i y => f i (y+d)-f i y)

theorem delta_all {d r : ℕ} {M : ℤ} (hd : 0 < d) (f : ℕ → ℤ)
    (h : ∀ x, M ∣ delta d r f x) (hi : ∀ x < d*r, M ∣ f x) :
    ∀ x, M ∣ f x := by
  induction r generalizing f with
  | zero => exact h
  | succ r ih =>
    have he : ∀ x, M ∣ f (x+d)-f x := by
      apply ih (fun x => f (x+d)-f x) h
      intro x hx
      rw [Nat.mul_succ] at hi
      exact dvd_sub (hi _ (by omega)) (hi _ (by omega))
    intro x
    induction x using Nat.strong_induction_on with
    | h x hx =>
      by_cases hxd : x < d
      · exact hi x (hxd.trans_le (Nat.le_mul_of_pos_right _ (by omega)))
      have hh := he (x-d)
      rw [Nat.sub_add_cancel (by omega)] at hh
      exact (dvd_sub_left (hx (x-d) (by omega))).mp hh

def basisSeq (a b x : ℕ) : ℤ := (x:ℤ)^a * 2^(x*b)

theorem basis_step (a b d x : ℕ) :
    basisSeq a b (x+d) - basisSeq a b x =
      ((2:ℤ)^(d*b)-1)*basisSeq a b x +
        ∑ i ∈ range a, ((d:ℤ)^(a-i)*(a.choose i:ℤ)*2^(d*b))*basisSeq i b x := by
  unfold basisSeq
  rw [Nat.add_mul,pow_add,Int.natCast_add,add_pow,sum_range_succ]
  simp only [Nat.sub_self,pow_zero,Nat.choose_self,Int.natCast_one,mul_one]
  rw [add_mul,sum_mul]
  have he : ∑ i ∈ range a, (x:ℤ)^i * (d:ℤ)^(a-i) * (a.choose i:ℤ) * (2^(x*b)*2^(d*b)) =
      ∑ i ∈ range a, ((d:ℤ)^(a-i)*(a.choose i:ℤ)*2^(d*b))*((x:ℤ)^i*2^(x*b)) := by
    apply sum_congr rfl
    intro i _
    ring
  rw [he]
  ring


theorem delta_dvd {p d : ℕ} (hd : (p:ℤ) ∣ 2^d-1)
    (a b w r : ℕ) (hr : a+w ≤ r) (x : ℕ) :
    (p:ℤ)^w ∣ delta d r (basisSeq a b) x := by
  induction r generalizing w a with
  | zero =>
    rw [show w = 0 by omega,pow_zero]
    exact one_dvd _
  | succ r ih =>
    rcases w with _|w
    · simp
    have hpow : (p:ℤ) ∣ 2^(d*b)-1 := by
      rw [pow_mul]
      exact hd.trans (sub_one_dvd_pow_sub_one _ _)
    rw [delta]
    simp_rw [basis_step]
    rw [delta_add,delta_mul,delta_sum]
    apply dvd_add
    · rw [pow_succ']
      exact mul_dvd_mul hpow (ih a w (by omega))
    apply dvd_sum
    intro i hi
    have := mem_range.mp hi
    rw [delta_mul]
    exact dvd_mul_of_dvd_right (ih i (w+1) (by omega)) _

abbrev Coef (T S : ℕ) := Fin T × Fin S → ℤ

def polyVal {T S : ℕ} (c : Coef T S) (x y : ℕ) : ℤ :=
  ∑ i, c i * ((x:ℤ)^(i.1.val) * (y:ℤ)^(i.2.val))

theorem poly_exp {T S : ℕ} (c : Coef T S) (x : ℕ) :
    polyVal c x (2^x) = ∑ i, c i * basisSeq i.1.val i.2.val x := by
  simp [polyVal,basisSeq,pow_mul]

theorem poly_all {T S p w d : ℕ} (hd : (p:ℤ) ∣ 2^d-1) (hd' : 0 < d) (c : Coef T S)
    (hi : ∀ x < d*(T+w), (p:ℤ)^w ∣ polyVal c x (2^x)) :
    ∀ x, (p:ℤ)^w ∣ polyVal c x (2^x) := by
  refine delta_all hd' (fun x => polyVal c x (2^x)) ?_ hi
  intro x
  simp_rw [poly_exp]
  rw [delta_sum]
  apply dvd_sum
  intro i _
  rw [delta_mul]
  exact dvd_mul_of_dvd_right (delta_dvd hd _ _ w _ (Nat.add_le_add_right i.1.isLt.le _) x) _



theorem poly_sub {T S : ℕ} (a b : Coef T S) (x y : ℕ) :
    polyVal (a-b) x y = polyVal a x y - polyVal b x y := by
  simp [polyVal,sub_mul,sum_sub_distrib]

theorem poly_exists {T S p w d Z : ℕ} (hp : 0 < p) (hd : (p:ℤ) ∣ 2^d-1)
    (hd' : 0 < d) (hcard : (p^w)^(d*(T+w)) < Z^(T*S)) :
    ∃ c : Coef T S, c ≠ 0 ∧ (∀ i, (c i).natAbs ≤ Z) ∧
      ∀ x, (p:ℤ)^w ∣ polyVal c x (2^x) := by
  have : NeZero (p^w) := ⟨(pow_pos hp _).ne'⟩
  let liftC (a : Fin T × Fin S → Fin Z) : Coef T S := fun i => ((a i).val:ℤ)
  let F (a : Fin T × Fin S → Fin Z) (i : Fin (d*(T+w))) : ZMod (p^w) :=
    (polyVal (liftC a) i.val (2^i.val) : ℤ)
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by
    simp only [Fintype.card_fun,ZMod.card,Fintype.card_fin,Fintype.card_prod]
    exact hcard)
  refine ⟨liftC a - liftC b,?_,?_,poly_all hd hd' _ ?_⟩
  · intro h
    apply hab
    funext i
    apply Fin.ext
    exact Int.ofNat_injective (congrFun (sub_eq_zero.mp h) i)
  · intro i
    simp only [Pi.sub_apply,liftC]
    omega
  intro x hx
  rw [poly_sub,← Int.natCast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
  exact congrFun he ⟨x,hx⟩

theorem poly_bound {T S x y Z X Y : ℕ} {c : Coef T S}
    (hc : ∀ i, (c i).natAbs ≤ Z) (hx : x ≤ X) (hy : y ≤ Y) (hx' : 0 < X) (hy' : 0 < Y) :
    (polyVal c x y).natAbs ≤ T*S*(Z*(X^T * Y^S)) := by
  refine (Int.natAbs_sum_le _ _).trans ((sum_le_card_nsmul _ _ (Z*(X^T*Y^S)) ?_).trans_eq ?_)
  · intro i _
    simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    exact Nat.mul_le_mul (hc _) (Nat.mul_le_mul
      ((Nat.pow_le_pow_left hx _).trans (Nat.pow_le_pow_right hx' i.1.isLt.le))
      ((Nat.pow_le_pow_left hy _).trans (Nat.pow_le_pow_right hy' i.2.isLt.le)))
  · simp

theorem poly_mod {T S M x y z : ℕ} (c : Coef T S) (h : y ≡ z [MOD M]) :
    polyVal c x y ≡ polyVal c x z [ZMOD (M:ℤ)] := by
  apply Int.ModEq.sum
  intro i _
  exact (((Int.natCast_modEq_iff.mpr h).pow _).mul_left _).mul_left _



end PrimeCollision.ZeroGrid
