import Mathlib

/-!
# A262954: Number of ordered pairs (x,y) with x >= 0 and y > 0 such that n - x^4 - y*(y+1)/2 has the form z^2 or 8*z^2.

Source: https://oeis.org/A262954
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A262954 (Zhi-Wei Sun, Oct 05 2015), part (i): a(n) > 0
for all n > 0, and a(n) = 1 only for n = 1, 9, 13, 89, 449, 524, 1049, 2164, 14969, 51334.

Conventions:
* The sequence has offset 1 (data 1, 2, 2, 2, 2, 2, 3, 2, 1, 4, 5, 3, ...). `a n` is the number of
  pairs (x, y) of natural numbers with y > 0 such that n - x^4 - y*(y+1)/2 has the form z^2 or
  8*z^2, exactly as in the OEIS name.
* The condition is written without subtraction as an equation for n, with z a natural number (z
  and -z give the same value). The division by 2 is exact.
* Only part (i) of the conjecture is formalized; the other parts are different statements.
* The set of such tuples is finite for every n, so `Set.ncard` is its number of elements.
* The `a(n) = 1 only for` part is rendered literally as an only-if: a(n) = 1 implies that n is one
  of the listed values.
-/

namespace OMA.S_oeis_a262954

/-- The condition in the name of A262954 on a tuple, for a given n. -/
def P (n : ℕ) (x y : ℕ) : Prop :=
  0 < y ∧ ∃ z : ℕ, x ^ 4 + y * (y + 1) / 2 + z ^ 2 = n ∨ x ^ 4 + y * (y + 1) / 2 + 8 * z ^ 2 = n

/-- A262954: the number of representations of n described in the OEIS name. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {t : ℕ × ℕ | P n t.1 t.2}

end OMA.S_oeis_a262954
open OMA.S_oeis_a262954
namespace A262954

def exceptions : Finset ℕ := {1, 9, 13, 89, 449, 524, 1049, 2164, 14969, 51334}

def GoalAt (n : ℕ) := (0 < n → 0 < a n) ∧ (a n = 1 → n ∈ exceptions)

theorem finitePairs (n : ℕ) : Set.Finite {p : ℕ × ℕ | P n p.1 p.2} := by
  apply ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset
  rintro ⟨x,y⟩ ⟨hy,z,hz⟩
  change x ≤ n ∧ y ≤ n
  change x ^ 4 + y * (y + 1) / 2 + z ^ 2 = n ∨ x ^ 4 + y * (y + 1) / 2 + 8 * z ^ 2 = n at hz
  have hx := Nat.le_self_pow (n := 4) (by decide) x
  have ht : 2 * y ≤ y * (y + 1) := by nlinarith
  omega

theorem ofTwo {n x y u v : ℕ} (h : P n x y) (k : P n u v) (d : x ≠ u ∨ y ≠ v) :
    GoalAt n := by
  have ha : 1 < a n := (Set.one_lt_ncard (finitePairs n)).mpr
    ⟨(x,y), h, (u,v), k, by simp; tauto⟩
  exact ⟨fun _ => by omega, fun _ => by omega⟩

theorem prime_sqrt_lt {p : ℕ} (hp : p.Prime) : p.sqrt ^ 2 < p := by
  have h := hp.two_le
  have hs : p.sqrt < p := Nat.sqrt_lt.mpr (by nlinarith)
  rw [sq]
  refine (Nat.sqrt_le p).lt_of_ne fun he => ?_
  have hd : p ∣ p.sqrt := or_self_iff.mp (hp.dvd_mul.mp (dvd_of_eq he.symm))
  exact hs.not_ge (Nat.le_of_dvd (by nlinarith) hd)

theorem small_multiple {p : ℕ} (hp : p.Prime) (hr : IsSquare (-2 : ZMod p)) :
    ∃ u v : ℕ, 0 < u^2 + 2*v^2 ∧ u^2 + 2*v^2 < 3*p ∧ p ∣ u^2 + 2*v^2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := hr
  let f : Fin (p.sqrt+1) × Fin (p.sqrt+1) → ZMod p :=
    fun t => t.1.val + r * t.2.val
  obtain ⟨⟨a,b⟩, ⟨c,d⟩, hn, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simpa only [Fintype.card_prod, Fintype.card_fin, ZMod.card] using Nat.lt_succ_sqrt p)
  let x : ℤ := (a.val : ℤ) - c.val
  let y : ℤ := (b.val : ℤ) - d.val
  have hx : x.natAbs ≤ p.sqrt := by unfold x; omega
  have hy : y.natAbs ≤ p.sqrt := by unfold y; omega
  refine ⟨x.natAbs,y.natAbs,?_,?_,?_⟩
  · by_cases h : x.natAbs = 0
    · have k : y.natAbs ≠ 0 := by
        intro k
        apply hn
        unfold x at h
        unfold y at k
        have hac : a = c := Fin.ext (by omega)
        have hbd : b = d := Fin.ext (by omega)
        rw [hac,hbd]
      positivity
    · positivity
  · have ha := Nat.pow_le_pow_left hx 2
    have hb := Nat.pow_le_pow_left hy 2
    have hc := prime_sqrt_lt hp
    omega
  · have hxy : (x : ZMod p) = -r * (y : ZMod p) := by
      dsimp [x,y]
      push_cast
      dsimp [f] at he
      linear_combination he
    apply Int.natCast_dvd_natCast.mp
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.natCast_natAbs,
      sq_abs, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hxy]
    linear_combination -(y : ZMod p)^2 * hr

def NormTwo (n : ℕ) := ∃ u v : ℕ, n = u^2 + 2*v^2

theorem prime_norm {p : ℕ} (hp : p.Prime) (h : p%8 = 1 ∨ p%8 = 3) : NormTwo p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,v,hpos,hlt,k,hk⟩ := small_multiple hp
    ((ZMod.exists_sq_eq_neg_two_iff (by omega)).mpr h)
  have hk' : k = 1 ∨ k = 2 := by
    have hk₁ : k ≠ 0 := by intro e; rw [e, mul_zero] at hk; omega
    have hk₂ : k < 3 := by
      apply lt_of_mul_lt_mul_left _ (Nat.zero_le p)
      nlinarith
    omega
  rcases hk' with rfl | rfl
  · exact ⟨u,v,by omega⟩
  · have hu : 2 ∣ u := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ u^2 by omega)
    obtain ⟨w,rfl⟩ := hu
    exact ⟨v,w,by nlinarith⟩

theorem norm_mul {m n : ℕ} (hm : NormTwo m) (hn : NormTwo n) : NormTwo (m*n) := by
  obtain ⟨a,b,rfl⟩ := hm
  obtain ⟨c,d,rfl⟩ := hn
  refine ⟨((a : ℤ)*c - 2*b*d).natAbs, a*d+b*c, ?_⟩
  zify
  simp only [sq_abs]
  ring

def Allowed (b r : ℕ) := ∀ p : ℕ, p.Prime → p ∣ b → p%8 = 1 ∨ p%8 = r

theorem allowed_induction {r : ℕ} {R : ℕ → Prop} (h₀ : R 0) (h₁ : R 1)
    (hm : ∀ m n, R m → R n → R (m*n))
    (hp : ∀ p : ℕ, p.Prime → (p%8 = 1 ∨ p%8 = r) → R p)
    {b : ℕ} (hb : Allowed b r) : R b := by
  induction b using induction_on_primes with
  | zero => exact h₀
  | one => exact h₁
  | prime_mul p n h ih =>
    exact hm p n (hp p h (hb p h (dvd_mul_right p n)))
      (ih (fun q hq hd => hb q hq (dvd_mul_of_dvd_right hd p)))

theorem allowed_norm {b : ℕ} (h : Allowed b 3) : NormTwo b :=
  allowed_induction ⟨0,0,rfl⟩ ⟨1,0,rfl⟩ (fun _ _ => norm_mul)
    (fun _ => prime_norm) h

def NormOne (n : ℕ) := ∃ u v : ℕ, n = u^2 + v^2

theorem normOne_mul {m n : ℕ} (hm : NormOne m) (hn : NormOne n) : NormOne (m*n) := by
  obtain ⟨a,b,ha⟩ := hm
  obtain ⟨c,d,hc⟩ := hn
  exact Nat.sq_add_sq_mul ha hc

theorem allowed_one {b : ℕ} (h : Allowed b 5) : NormOne b := by
  refine allowed_induction (R := NormOne) ⟨0,0,rfl⟩ ⟨1,0,rfl⟩ (fun _ _ => normOne_mul) ?_ h
  intro p hp hp'
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,v,e⟩ := Nat.Prime.sq_add_sq (show p%4 ≠ 3 by omega)
  exact ⟨u,v,e.symm⟩

theorem square_cases (a : ℕ) :
    (a^2%8 = 0 ∧ a%4 = 0) ∨ (a^2%8 = 1 ∧ a%2 = 1) ∨ (a^2%8 = 4 ∧ a%4 = 2) := by
  rw [Nat.pow_mod]
  have : a%8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases h : a%8 <;> norm_num <;> omega

theorem five_form {m : ℕ} (h : NormOne m) (hm : m%8 = 5) :
    ∃ a b : ℕ, Odd a ∧ Odd b ∧ m = a^2 + (2*b)^2 := by
  obtain ⟨a,b,rfl⟩ := h
  have ha := square_cases a
  have hb := square_cases b
  by_cases e : a%2 = 1
  · exact ⟨a,b/2,Nat.odd_iff.mpr e,Nat.odd_iff.mpr (by omega), by rw [show 2*(b/2)=b by omega]⟩
  · exact ⟨b,a/2,Nat.odd_iff.mpr (by omega),Nat.odd_iff.mpr (by omega),
      by rw [show 2*(a/2)=a by omega, add_comm]⟩

theorem five_product {p q : ℕ} (hp : NormOne p) (hq : NormOne q)
    (hp' : p%8 = 5) (hq' : q%8 = 5) : ∃ u z : ℕ, p*q = u^2 + 64*z^2 := by
  obtain ⟨a,b,ha,hb,rfl⟩ := five_form hp hp'
  obtain ⟨c,d,hc,hd,rfl⟩ := five_form hq hq'
  have h₁ := Nat.odd_iff.mp (ha.mul hd)
  have h₂ := Nat.odd_iff.mp (hb.mul hc)
  by_cases h : 4 ∣ a*d+b*c
  · obtain ⟨z,hz⟩ := h
    refine ⟨((a : ℤ)*c-4*b*d).natAbs,z,?_⟩
    zify at hz ⊢
    rw [sq_abs]
    linear_combination 4*(a*d+b*c+4*z) * hz
  · have h' : (4 : ℤ) ∣ (a : ℤ)*d - (b : ℤ)*c := by
      have h₃ : (a : ℤ)*d = ((a*d : ℕ) : ℤ) := by norm_cast
      have h₄ : (b : ℤ)*c = ((b*c : ℕ) : ℤ) := by norm_cast
      rw [h₃,h₄]
      omega
    obtain ⟨z,hz⟩ := h'
    refine ⟨a*c+4*b*d,z.natAbs,?_⟩
    zify
    rw [sq_abs]
    linear_combination 4*(a*d-b*c+4*z) * hz

theorem p_of_odd {n x u z : ℕ} (ho : Odd u) (hu : 3 ≤ u)
    (he : 8*n+1 = 8*x^4+u^2+8*z^2) : P n x (u/2) := by
  obtain ⟨y,rfl⟩ := ho
  have ht := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self y)
  rw [show (2*y+1)/2 = y by omega]
  exact ⟨by omega,z,.inl (by nlinarith)⟩


def denom (t : ℕ) : ℕ := 1+8*t^2

def realPart (a b t : ℕ) := (8*t^2-1)*a-16*t*b

def imagPart (a b t : ℕ) := (8*t^2-1)*b+2*t*a

theorem real_pos {a b t : ℕ} (ha : 0 < a) (ht : 4*b+3 < t) :
    3 ≤ realPart a b t ∧ realPart a b t + 16*t*b + a = 8*t^2*a := by
  have ht' : 1 ≤ 8*t^2 := by nlinarith
  have hx : 3 + 16*t*b ≤ (8*t^2-1)*a := by
    apply le_trans _ (Nat.le_mul_of_pos_right _ ha)
    have : 4 + 16*t*b ≤ 8*t^2 := by nlinarith
    omega
  have h : (8*t^2-1)*a+a = 8*t^2*a := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one, Nat.sub_add_cancel ht']
  unfold realPart
  omega

theorem rotate_eq {a b t : ℕ} (ha : 0 < a) (ht : 4*b+3 < t) :
    realPart a b t ^ 2 + 8*imagPart a b t ^ 2 = denom t ^ 2 * (a^2+8*b^2) := by
  have hu := (real_pos ha ht).2
  have hv : imagPart a b t + b = 8*t^2*b + 2*t*a := by
    unfold imagPart
    rw [add_right_comm,← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by nlinarith : 1 ≤ 8*t^2)]
  unfold denom
  zify at hu hv ⊢
  linear_combination (realPart a b t + 8*t^2*a-16*t*b-a)*hu +
    8*(imagPart a b t + 8*t^2*b + 2*t*a - b)*hv

theorem rotate_lt {a b t s : ℕ} (ha : 0 < a) (ht : 4*b+3 < t) (hs : t < s) :
    realPart a b t * denom s < realPart a b s * denom t := by
  have hu := (real_pos ha ht).2
  have hv := (real_pos (a := a) (b := b) (t := s) ha (by omega)).2
  have eq : realPart a b s * denom t + 16*s*b + 16*t*(a*(s+t)+8*b*s*t) =
      realPart a b t * denom s + 16*t*b + 16*s*(a*(s+t)+8*b*s*t) := by
    unfold denom
    linear_combination (1+8*t^2)*hv - (1+8*s^2)*hu
  have h : b < a*(s+t)+8*b*s*t := by
    have := Nat.le_mul_of_pos_left (s+t) ha
    omega
  nlinarith only [eq, mul_lt_mul_of_pos_left h (Nat.sub_pos_of_lt hs),
    Nat.sub_add_cancel hs.le, show s*b = (s-t)*b + t*b by rw [← add_mul,Nat.sub_add_cancel hs.le],
    show s*(a*(s+t)+8*b*s*t) = (s-t)*(a*(s+t)+8*b*s*t)+t*(a*(s+t)+8*b*s*t) by
      rw [← add_mul,Nat.sub_add_cancel hs.le]]

theorem wheel_family {J a b : ℕ} (hJ : 0 < J) (ha : 0 < a) (L : ℕ) :
    ∃ K : ℕ, K ≡ 1 [MOD 8*J] ∧ ∃ U V : Fin L → ℕ, StrictMono U ∧
      ∀ i, 3 ≤ U i ∧ U i ^ 2 + 8*V i ^ 2 = K^2*(a^2+8*b^2) := by
  let t : Fin L → ℕ := fun i => J*(4*b+4+i.val)
  have ht (i : Fin L) : 4*b+3 < t i := by
    unfold t
    have := Nat.le_mul_of_pos_left (4*b+4+i.val) hJ
    omega
  let K := ∏ i : Fin L, denom (t i)
  have hk : 0 < K := Finset.prod_pos fun i _ => by unfold denom; omega
  have hd (i : Fin L) : denom (t i) ∣ K :=
    Finset.dvd_prod_of_mem (fun j => denom (t j)) (Finset.mem_univ i)
  let c (i : Fin L) := K / denom (t i)
  have hc (i : Fin L) : c i * denom (t i) = K := Nat.div_mul_cancel (hd i)
  have hc' (i : Fin L) : 0 < c i := Nat.pos_of_mul_pos_right ((hc i).symm ▸ hk : 0 < c i * denom (t i))
  refine ⟨K,?_,fun i => c i * realPart a b (t i),fun i => c i * imagPart a b (t i),?_,?_⟩
  · have h : ∀ i ∈ (Finset.univ : Finset (Fin L)), denom (t i) ≡ 1 [MOD 8*J] := by
      intro i _
      symm
      apply (Nat.modEq_iff_dvd' (show 1 ≤ denom (t i) by unfold denom; omega)).mpr
      rw [denom,Nat.add_sub_cancel_left]
      exact mul_dvd_mul_left 8 (dvd_pow (show J ∣ t i from dvd_mul_right _ _) (by decide))
    simpa only [Finset.prod_const_one] using Nat.ModEq.prod h
  · intro i j hij
    have hs : t i < t j := Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left hij _) hJ
    have e := Nat.mul_lt_mul_of_pos_left (rotate_lt ha (ht i) hs) hk
    apply Nat.lt_of_mul_lt_mul_right (a := denom (t i)*denom (t j))
    dsimp only
    calc
      _ = K * (realPart a b (t i)*denom (t j)) := by rw [← hc i]; ring
      _ < K * (realPart a b (t j)*denom (t i)) := e
      _ = _ := by rw [← hc j]; ring
  · intro i
    dsimp only
    refine ⟨le_trans (real_pos ha (ht i)).1 (Nat.le_mul_of_pos_left _ (hc' i)),?_⟩
    rw [← hc i,mul_pow,mul_pow,mul_pow]
    linear_combination (c i)^2 * rotate_eq ha (ht i)

theorem choose_residue (J r : ℕ) (hJ : 0 < J) :
    ∃ x w : ℕ, w.Coprime (8*J) ∧ 8*x^4+w ≡ 8*r+1 [MOD 8*J] := by
  let A := ((8*J).primeFactors.filter fun p => ¬p ∣ 8*r+1)
  let x := ∏ p ∈ A, p
  let w := 8*(J-1)*x^4+(8*r+1)
  have he : 8*x^4+w = 8*r+1+(8*J)*x^4 := by
    have h : 8*(J-1)+8 = 8*J := by omega
    unfold w
    linear_combination (x^4)*h
  have he' : 8*x^4+w ≡ 8*r+1 [MOD 8*J] := by rw [he]; simp [Nat.ModEq]
  refine ⟨x,w,?_,he'⟩
  apply Nat.coprime_of_dvd
  intro p hp hd hd'
  have hf : p ∈ (8*J).primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd',by omega⟩
  by_cases h₁ : p ∣ 8*r+1
  · have h₂ := (he'.dvd_iff hd').mpr h₁
    have h₃ := (Nat.dvd_add_left hd).mp h₂
    have hxp : p ∣ x := by
      rcases hp.dvd_mul.mp h₃ with h|h
      · have := h₁
        exact False.elim (hp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left h r)).mp this))
      · exact hp.dvd_of_dvd_pow h
    obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff (S := A) (fun q => q)).mp hxp
    obtain ⟨hq',hq''⟩ := Finset.mem_filter.mp hq
    have heq := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq')).mp hpq
    exact hq'' (heq ▸ h₁)
  · have hxp : p ∣ x := Finset.dvd_prod_of_mem (fun i => i) (Finset.mem_filter.mpr ⟨hf,h₁⟩)
    exact h₁ ((he'.dvd_iff hd').mp (dvd_add (dvd_mul_of_dvd_right (dvd_pow hxp (by decide)) _) hd))

theorem prime_base (J r : ℕ) (hJ : 0 < J) :
    ∃ x u v : ℕ, 0 < u ∧ 8*x^4+(u^2+8*v^2) ≡ 8*r+1 [MOD 8*J] := by
  obtain ⟨x,w,hc,he⟩ := choose_residue J r hJ
  obtain ⟨p,_,hp,hp'⟩ := Nat.forall_exists_prime_gt_and_modEq 1 (by omega : 8*J ≠ 0) hc
  have h : 8*x^4+p ≡ 8*r+1 [MOD 8*J] := (hp'.add_left _).trans he
  have h8 : p%8 = 1 := by
    have hh := h.of_dvd (dvd_mul_right 8 J)
    unfold Nat.ModEq at hh
    omega
  obtain ⟨u,b,hb⟩ := prime_norm hp (.inl h8)
  have h₁ := square_cases u
  have h₂ := square_cases b
  have h₃ : p = u^2+8*(b/2)^2 := by nlinarith [show 2*(b/2) = b by omega]
  exact ⟨x,u,b/2,by omega,by rwa [← h₃]⟩

theorem unbounded_progression (J r L : ℕ) (hJ : 0 < J) :
    ∃ n : ℕ, n ≡ r [MOD J] ∧ L ≤ a n := by
  obtain ⟨x,u,v,hu,he⟩ := prime_base J r hJ
  obtain ⟨K,hk,U,V,hmono,hf⟩ := wheel_family hJ hu L
  let M := 8*x^4 + K^2*(u^2+8*v^2)
  have hm : M ≡ 8*r+1 [MOD 8*J] := by
    have h := ((hk.pow 2).mul_right (u^2+8*v^2)).add_left (8*x^4)
    simp only [one_pow,one_mul] at h
    exact h.trans he
  have h₈ : M%8 = 1 := by
    have h := hm.of_dvd (dvd_mul_right 8 J)
    unfold Nat.ModEq at h
    omega
  let n := M/8
  have hn : 8*n+1 = M := by unfold n; omega
  refine ⟨n,?_,?_⟩
  · rw [← hn] at hm
    exact Nat.ModEq.mul_left_cancel' (by decide : 8 ≠ 0) (Nat.ModEq.add_right_cancel' _ hm)
  have hp (i : Fin L) : 8*n+1 = 8*x^4+(U i)^2+8*(V i)^2 := by
    rw [hn,add_assoc,(hf i).2]
  have hodd (i : Fin L) : Odd (U i) := by
    have := hp i
    have := square_cases (U i)
    rw [Nat.odd_iff]
    omega
  let f : Fin L → ℕ × ℕ := fun i => (x,U i/2)
  have hi : Function.Injective f := by
    intro i j hij
    have h : U i/2 = U j/2 := congrArg Prod.snd hij
    have := Nat.odd_iff.mp (hodd i)
    have := Nat.odd_iff.mp (hodd j)
    exact hmono.injective (by omega)
  have hs : Set.range f ⊆ {p : ℕ × ℕ | P n p.1 p.2} := by
    rintro _ ⟨i,rfl⟩
    exact p_of_odd (hodd i) (hf i).1 (hp i)
  simpa only [Set.ncard_range_of_injective hi,Nat.card_fin,a] using
    Set.ncard_le_ncard hs (finitePairs n)
#print axioms unbounded_progression
