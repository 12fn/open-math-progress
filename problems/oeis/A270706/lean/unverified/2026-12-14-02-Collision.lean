import Div
import Progression

namespace A270706

section
variable {R : Type*} [CommRing R]

def cubic (a x : R) := x^3 + (a+1)*x^2 + (a^2+a)*x + a^3+a^2
def quad (a b x : R) := x^2 + (b+a+1)*x + b^2+(a+1)*b+a^2+a

lemma diff₁ {x a : R} (h : x^3*(x+1) = a^3*(a+1)) : (x-a)*cubic a x = 0 := by
  unfold cubic
  linear_combination h

lemma diff₂ {x a b : R} (h : (x-a)*cubic a x = 0) (j : (b-a)*cubic a b = 0) :
    (b-a)*((x-a)*(x-b))*quad a b x = 0 := by
  have e : cubic a x - cubic a b = (x-b)*quad a b x := by unfold cubic quad; ring
  rw [show (b-a)*((x-a)*(x-b))*quad a b x =
      (b-a)*(x-a)*((x-b)*quad a b x) by ring,←e]
  linear_combination (b-a)*h - (x-a)*j

lemma diff₃ {r x a b c : R} (h : r*((x-a)*(x-b))*quad a b x = 0)
    (j : r*((c-a)*(c-b))*quad a b c = 0) :
    (r*((c-a)*(c-b)))*((x-a)*(x-b)*(x-c))*(x+c+b+a+1) = 0 := by
  have e : quad a b x - quad a b c = (x-c)*(x+c+b+a+1) := by unfold quad; ring
  generalize hx : (x-a)*(x-b) = u at *
  generalize hc : (c-a)*(c-b) = v at *
  rw [show r*v*(u*(x-c))*(x+c+b+a+1) =
      r*v*u*((x-c)*(x+c+b+a+1)) by ring,←e]
  linear_combination v*h - u*j

lemma diff₄ {r u v x y z : R} (h : r*v*(y+z) = 0) (j : r*u*(x+z) = 0) :
    r*u*v*(y-x) = 0 := by linear_combination u*h - v*j

lemma five_collision {a b c d e : R}
    (hb : b^3*(b+1) = a^3*(a+1)) (hc : c^3*(c+1) = a^3*(a+1))
    (hd : d^3*(d+1) = a^3*(a+1)) (he : e^3*(e+1) = a^3*(a+1)) :
    (b-a)*((c-a)*(c-b))*((d-a)*(d-b)*(d-c))*((e-a)*(e-b)*(e-c))*(e-d) = 0 := by
  have hc' := diff₂ (diff₁ hc) (diff₁ hb)
  have hd' := diff₃ (diff₂ (diff₁ hd) (diff₁ hb)) hc'
  have he' := diff₃ (diff₂ (diff₁ he) (diff₁ hb)) hc'
  simp only [add_assoc] at hd' he'
  exact diff₄ he' hd'
end


def diffProd (a b c d e : ℕ) :=
  (b-a)*((c-a)*(c-b))*((d-a)*(d-b)*(d-c))*((e-a)*(e-b)*(e-c))*(e-d)

lemma five_nat {a b c d e q P A : ℕ} (h1 : a < b) (h2 : b < c)
    (h3 : c < d) (h4 : d < e) (hc : (4*P).Coprime q)
    (h : ∀ x ∈ ({b,c,d,e} : Finset ℕ), G (A+P*x) ≡ G (A+P*a) [MOD q]) :
    q ∣ diffProd a b c d e := by
  let f := fun x : ℕ => (A : ZMod q)+P*x
  have he (x : ℕ) (hx : x ∈ ({b,c,d,e} : Finset ℕ)) :
      (f x)^3*(f x+1) = (f a)^3*(f a+1) := by
    have h4 : IsUnit (4:ZMod q) := by
      have h' := (Nat.coprime_mul_iff_left.mp hc).1
      simpa using (ZMod.isUnit_iff_coprime 4 q).mpr h'
    apply h4.mul_left_cancel
    have := (ZMod.natCast_eq_natCast_iff _ _ q).mpr (h x hx)
    simpa only [G,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
      f,mul_assoc] using this
  have hm := five_collision (he b (by simp)) (he c (by simp))
    (he d (by simp)) (he e (by simp))
  have sub (x y : ℕ) (xy : y ≤ x) : f x - f y = (P:ZMod q)*((x-y:ℕ):ZMod q) := by
    unfold f
    rw [Nat.cast_sub xy]; ring
  rw [sub _ _ h1.le,sub c a (by omega),sub _ _ h2.le,sub d a (by omega),
    sub d b (by omega),sub _ _ h3.le,sub e a (by omega),sub e b (by omega),
    sub e c (by omega),sub _ _ h4.le] at hm
  rw [← ZMod.natCast_eq_zero_iff]
  have hp := (ZMod.isUnit_iff_coprime P q).mpr (Nat.coprime_mul_iff_left.mp hc).2
  apply (hp.pow 10).mul_left_cancel
  rw [mul_zero]
  unfold diffProd
  simp only [Nat.cast_mul]
  convert hm using 1
  ring

lemma diffProd_bounds {a b c d e : ℕ} (h1 : a < b) (h2 : b < c)
    (h3 : c < d) (h4 : d < e) :
    0 < diffProd a b c d e ∧ diffProd a b c d e ≤ (e-a)^10 := by
  unfold diffProd
  constructor
  · repeat' first | apply Nat.mul_pos | omega
  · have hh (x : ℕ) : x*(x*x)*(x*x*x)*(x*x*x)*x=x^10 := by ring
    rw [←hh]
    gcongr <;> omega


open Finset

lemma tiny_fibre {s : Finset ℕ} {q P A L r : ℕ} (hc : (4*P).Coprime q)
    (hl : L^10 ≤ q) (hs : ∀ x ∈ s, G (A+P*x) ≡ r [MOD q])
    (hclose : ∀ x ∈ s, ∀ y ∈ s, y-x < L) : s.card ≤ 4 := by
  by_contra! h
  let g := s.orderEmbOfFin (rfl : s.card=s.card)
  let f (i : Fin 5) := g ⟨i.val,by omega⟩
  have mem (i : Fin 5) : f i ∈ s := s.orderEmbOfFin_mem rfl _
  have lt (i j : Fin 5) (h : i<j) : f i < f j := g.strictMono h
  have h1 := lt 0 1 (by decide)
  have h2 := lt 1 2 (by decide)
  have h3 := lt 2 3 (by decide)
  have h4 := lt 3 4 (by decide)
  have he : ∀ x ∈ ({f 1,f 2,f 3,f 4} : Finset ℕ),
      G (A+P*x) ≡ G (A+P*f 0) [MOD q] := by
    intro x hx
    apply Nat.ModEq.trans _ (hs _ (mem 0)).symm
    apply hs
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> apply mem
  have hd := five_nat h1 h2 h3 h4 hc he
  obtain ⟨lo,up⟩ := diffProd_bounds h1 h2 h3 h4
  have hlt := Nat.pow_lt_pow_left (hclose _ (mem 0) _ (mem 4)) (by decide : 10 ≠ 0)
  exact (Nat.le_of_dvd lo hd).not_gt (up.trans_lt (hlt.trans_le hl))

lemma fibre_bound {X q P A L : ℕ} (hc : (4*P).Coprime q)
    (hL : 0 < L) (hl : L^10 ≤ q) (r : ℕ) :
    ((range X).filter fun x => G (A+P*x) ≡ r [MOD q]).card ≤ 4*(X/L+1) := by
  rw [←card_range (X/L+1)]
  apply card_le_mul_card_image_of_maps_to (f := fun i => i/L)
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hi).1).le))
  · intro k _
    apply tiny_fibre (r := r) (A := A) hc hl
    · exact fun i hi => (mem_filter.mp (mem_filter.mp hi).1).2
    intro i hi j hj
    have ei := (mem_filter.mp hi).2
    have ej := (mem_filter.mp hj).2
    have hi' := Nat.div_add_mod i L
    have hj' := Nat.div_add_mod j L
    rw [ei] at hi'
    rw [ej] at hj'
    have := Nat.mod_lt j hL
    omega

end A270706
