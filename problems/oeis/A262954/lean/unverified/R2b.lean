import R2a
open OMA.S_oeis_a262954
namespace A262954

namespace Local
open Finset Wave DivSum ArithmeticFunction
open scoped ComplexConjugate
noncomputable section

def red (d : ℕ) := {a ∈ range d | d.Coprime a}

theorem mem_red {d a : ℕ} : a ∈ red d ↔ a < d ∧ d.Coprime a := by simp [red]

theorem fiber_gcd {d g : ℕ} (hd : 0 < d) (hg : g ∣ d)
    (f : ℕ → ℕ → ℂ)
    (hf : ∀ k > 0, ∀ d a, f (k*d) (k*a) = f d a) :
    ∑ a ∈ red (d/g), f (d/g) a = ∑ a ∈ range d with d.gcd a = g, f d a := by
  have h₀ := Nat.pos_of_dvd_of_pos hg hd
  have h₁ := Nat.mul_div_cancel' hg
  apply sum_bij (fun a _ => g*a)
  · intro a ha
    obtain ⟨ha,he⟩ := mem_red.mp ha
    refine mem_filter.mpr ⟨mem_range.mpr ((Nat.mul_lt_mul_of_pos_left ha h₀).trans_eq h₁),?_⟩
    rw [← h₁,Nat.gcd_mul_left,he.gcd_eq_one,mul_one]
  · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left h₀ he
  · intro a ha
    obtain ⟨ha,he⟩ := mem_filter.mp ha
    have h : g ∣ a := he ▸ Nat.gcd_dvd_right d a
    refine ⟨a/g,mem_red.mpr ⟨(Nat.div_lt_div_right h₀.ne' h hg).mpr (mem_range.mp ha),?_⟩,
      Nat.mul_div_cancel' h⟩
    rw [← he]
    exact Nat.coprime_div_gcd_div_gcd (by omega)
  · intro a _
    exact (h₁ ▸ hf g h₀ (d/g) a).symm

theorem denom_sum {d : ℕ} (hd : 0 < d) (f : ℕ → ℕ → ℂ)
    (hf : ∀ k > 0, ∀ d a, f (k*d) (k*a) = f d a) :
    ∑ e ∈ d.divisors, ∑ a ∈ red e, f e a = ∑ a ∈ range d, f d a := by
  have hs := Nat.sum_divisorsAntidiagonal' (n := d) (fun _ e => ∑ a ∈ red e, f e a)
  rw [← hs,Nat.sum_divisorsAntidiagonal (fun _ e => ∑ a ∈ red e, f e a)]
  have h (a : ℕ) (_ : a ∈ range d) : d.gcd a ∈ d.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hd.ne'⟩
  exact (sum_congr rfl fun _ hg => fiber_gcd hd (Nat.mem_divisors.mp hg).1 f hf).trans
    (sum_fiberwise_of_maps_to h (f d))


def chord (d a x y : ℕ) := psi d (a*x) * conj (psi d (a*y))
def ram (d x y : ℕ) := ∑ a ∈ red d, chord d a x y

theorem chord_cancel {k : ℕ} (hk : 0 < k) (d a x y : ℕ) :
    chord (k*d) (k*a) x y = chord d a x y := by
  simp only [chord,mul_assoc,psi_cancel hk]

theorem chord_sum {d : ℕ} (hd : 0 < d) (x y : ℕ) :
    ∑ a ∈ range d, chord d a x y = if x ≡ y [MOD d] then (d:ℂ) else 0 := by
  rw [← ortho hd x y]
  apply sum_congr rfl
  intro a _
  unfold chord psi
  rw [← e_sub]
  push_cast
  ring_nf

theorem ram_all {d : ℕ} (hd : 0 < d) (x y : ℕ) :
    ∑ e ∈ d.divisors, ram e x y = if x ≡ y [MOD d] then (d:ℂ) else 0 :=
  (denom_sum hd (fun d a => chord d a x y) (fun _ hk d a => chord_cancel hk d a x y)).trans
    (chord_sum hd x y)

theorem ram_formula {d : ℕ} (hd : 0 < d) (x y : ℕ) :
    ram d x y = ∑ e ∈ d.divisors, (moebius (d/e):ℂ) *
      (if x ≡ y [MOD e] then (e:ℂ) else 0) := by
  have he := (sum_eq_iff_sum_mul_moebius_eq (f := fun e => ram e x y)
    (g := fun e => if x ≡ y [MOD e] then (e:ℂ) else 0)).mp
    (fun _ h => ram_all h x y) d hd
  rw [← he,Nat.sum_divisorsAntidiagonal'
    (fun i e => (moebius i:ℂ) * (if x ≡ y [MOD e] then (e:ℂ) else 0))]


def rootsOn (s : Finset ℕ) (n e : ℕ) :=
  {x ∈ s | 8*x^4 ≡ 8*n+1 [MOD e]}

def traceR (s : Finset ℕ) (n d : ℕ) :=
  ∑ x ∈ s, ram d (8*x^4) (8*n+1)

theorem trace_eq (s : Finset ℕ) (n : ℕ) {d : ℕ} (hd : 0 < d) :
    traceR s n d = ∑ e ∈ d.divisors,
      (moebius (d/e):ℂ) * ((e:ℂ) * (rootsOn s n e).card) := by
  unfold traceR
  simp_rw [ram_formula hd]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_comm _ (e:ℂ)]
  rfl

theorem trace_block {s : Finset ℕ} {n d : ℕ} (hd : 0 < d)
    (hs : ∀ x ∈ s, d^2 < res n x) :
    traceR s n d = ∑ e ∈ d.divisors,
      (moebius (d/e):ℂ) * ((e:ℂ) * (block n e s).card) := by
  rw [trace_eq s n hd]
  refine sum_congr rfl fun e he => ?_
  have hl := Nat.pow_le_pow_left (Nat.le_of_dvd hd (Nat.mem_divisors.mp he).1) 2
  have hb : block n e s = rootsOn s n e := by
    apply filter_congr
    exact fun x hx => and_iff_right (hl.trans_lt (hs x hx))
  rw [hb]

theorem periodic_sum {d e : ℕ} (hd : 0 < d) (he : e ∣ d)
    (f : ℕ → ℂ) (hf : ∀ i j, i ≡ j [MOD e] → f i = f j) :
    ∑ x ∈ range d, f x = (↑(d/e):ℂ)*∑ x ∈ range e, f x := by
  have h₀ := Nat.pos_of_dvd_of_pos he hd
  obtain ⟨k,rfl⟩ := he
  have hk : 0 < k := Nat.pos_of_mul_pos_left hd
  have hi (i : ℕ) (hi : i < e) (j : ℕ) (hj : j < k) (l : ℕ) (hl : l < e)
      (m : ℕ) (hm : m < k) (h : i+e*j ≡ l+e*m [MOD e*k]) : i=l ∧ j=m := by
    have hh := h.eq_of_lt_of_lt (digit_lt hi hj) (digit_lt hl hm)
    have h₁ := congrArg (· % e) hh
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hl] at h₁
    rw [h₁] at hh
    exact ⟨h₁,Nat.eq_of_mul_eq_mul_left h₀ (Nat.add_left_cancel hh)⟩
  rw [sum_rect h₀ hk f (fun _ _ h => hf _ _ (h.of_dvd (dvd_mul_right ..)))
    (fun i j => i+e*j) hi, Nat.mul_div_cancel_left _ h₀,mul_sum]
  apply sum_congr rfl
  intro i _
  simp_rw [show ∀ j, f (i+e*j) = f i from fun j => hf _ _ (digit_mod ..)]
  rw [sum_const,card_range,nsmul_eq_mul]


theorem roots_period {d e : ℕ} (hd : 0 < d) (he : e ∣ d) (n : ℕ) :
    ((rootsOn (range d) n e).card:ℂ) = (↑(d/e):ℂ)*(Sift.blocked n e).card := by
  let f (x : ℕ) : ℂ := if 8*x^4 ≡ 8*n+1 [MOD e] then 1 else 0
  have hf (i j : ℕ) (h : i ≡ j [MOD e]) : f i = f j := by
    have he := (h.pow 4).mul_left 8
    have he' : 8*i^4 ≡ 8*n+1 [MOD e] ↔ 8*j^4 ≡ 8*n+1 [MOD e] :=
      ⟨he.symm.trans,he.trans⟩
    simp only [f,he']
  have h := periodic_sum hd he f hf
  simp only [f,sum_boole] at h
  exact h

def primitive (n d : ℕ) := ∑ e ∈ d.divisors,
  (moebius (d/e):ℤ) * (Sift.blocked n e).card

theorem trace_full {d : ℕ} (hd : 0 < d) (n : ℕ) :
    traceR (range d) n d = (d:ℂ)*primitive n d := by
  rw [trace_eq _ n hd,primitive]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun e he => ?_
  have h := (Nat.mem_divisors.mp he).1
  rw [roots_period hd h,← mul_assoc (e:ℂ),← Nat.cast_mul,Nat.mul_div_cancel' h]
  ring

def coeff (c n d : ℕ) (s : Finset ℕ) :=
  ∑ a ∈ red d, (∑ x ∈ s, chord d a (8*x^4) (8*n+1)) * G d a * G d (a*c)

theorem coeff_exact {c d : ℕ} (hc : c = 1 ∨ c = 2) (hd : d%2 = 1) (n : ℕ) (s : Finset ℕ) :
    coeff c n d s = (chi c d:ℂ)*d*traceR s n d := by
  unfold coeff traceR ram
  rw [sum_comm (s := s),mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [mul_assoc,G_pair hc hd (mem_red.mp ha).2,mul_comm]

theorem coeff_full {c d : ℕ} (hc : c = 1 ∨ c = 2) (hd : d%2 = 1) (n : ℕ) :
    coeff c n d (range d) = (chi c d:ℂ)*d^2*primitive n d := by
  rw [coeff_exact hc hd,trace_full (by omega)]
  ring


theorem primitive_pow {p : ℕ} (hp : p.Prime) (k n : ℕ) :
    primitive n (p^(k+1)) =
      ((Sift.blocked n (p^(k+1))).card:ℤ) - (Sift.blocked n (p^k)).card := by
  unfold primitive
  rw [Nat.sum_divisors_prime_pow hp,sum_range_succ,sum_range_succ]
  rw [sum_eq_zero (s := range k) (by
    intro i hi
    have hi := mem_range.mp hi
    rw [Nat.pow_div (by omega) hp.pos,moebius_apply_prime_pow hp (by omega),
      if_neg (by omega),zero_mul])]
  rw [Nat.pow_div (by omega) hp.pos,Nat.pow_div (by omega) hp.pos]
  simp [moebius_apply_prime hp]
  ring

theorem coeff_power {c p : ℕ} (hc : c = 1 ∨ c = 2) (hp : p.Prime) (h₂ : p ≠ 2) (k n : ℕ) :
    coeff c n (p^(k+1)) (range (p^(k+1))) =
      (chi c (p^(k+1)):ℂ)*(p^(k+1):ℕ)^2*
        ((Sift.blocked n (p^(k+1))).card - ((Sift.blocked n (p^k)).card:ℂ)) := by
  have h := hp.eq_two_or_odd.resolve_left h₂
  rw [coeff_full hc (Nat.odd_iff.mp ((Nat.odd_iff.mpr h).pow)),primitive_pow hp]
  push_cast
  rfl

end
end Local

namespace Local
open Finset Wave Sift
noncomputable section

theorem pow_split {p a b : ℤ} (hp : Prime p) (u v : ℕ) (h : p^(u+v+1) ∣ a*b) :
    p^(u+1) ∣ a ∨ p^(v+1) ∣ b := by
  induction u generalizing a with
  | zero =>
    by_cases ha : p ∣ a
    · left; simpa
    · right
      exact hp.pow_dvd_of_dvd_mul_left _ ha (by simpa using h)
  | succ u ih =>
    by_cases ha : p ∣ a
    · obtain ⟨c,rfl⟩ := ha
      have hh : p^(u+v+1) ∣ c*b := by
        rw [Nat.succ_add,pow_succ',mul_assoc] at h
        exact (mul_dvd_mul_iff_left hp.ne_zero).mp h
      rcases ih hh with hc|hb
      · exact Or.inl (by rw [pow_succ']; exact mul_dvd_mul_left _ hc)
      · exact Or.inr hb
    · exact Or.inr (hp.pow_dvd_of_dvd_mul_left _ ha
        (dvd_trans (pow_dvd_pow _ (by omega : v+1 ≤ u.succ+v+1)) h))

def close (d x : ℕ) :=
  {y : ℕ | (d:ℤ) ∣ (y:ℤ)-x ∨ (d:ℤ) ∣ (y:ℤ)+x}

theorem square_close {p : ℕ} (hp : p.Prime) (u x y : ℕ)
    (h : (p:ℤ)^(u+u+1) ∣ (y:ℤ)^2-(x:ℤ)^2) :
    y ∈ close (p^(u+1)) x := by
  rw [sq_sub_sq] at h
  simp only [close,Set.mem_ofPred_eq,Nat.cast_pow]
  exact (pow_split (Nat.prime_iff_prime_int.mp hp) u u h).symm

theorem fourth_close {p k n x y : ℕ} (hp : p.Prime) (h₂ : p ≠ 2)
    (u : ℕ) (hu : 4*u+1 ≤ k) (hx : x ∈ blocked n (p^k))
    (hy : y ∈ blocked n (p^k)) (hh : y ∉ close (p^(u+1)) x) :
    (p:ℤ)^(u+u+1) ∣ (y:ℤ)^2+(x:ℤ)^2 := by
  have hc : (p^k).Coprime 8 :=
    ((Nat.coprime_primes hp Nat.prime_two).mpr h₂).pow_left k |>.pow_right 3
  have he := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  have ht := Nat.modEq_iff_dvd.mp (Nat.ModEq.cancel_left_of_coprime hc he)
  push_cast at ht
  rw [show (y:ℤ)^4-x^4 = ((y:ℤ)^2+x^2)*(y^2-x^2) by ring] at ht
  have hd := dvd_trans (pow_dvd_pow _ (show (u+u)+(u+u)+1 ≤ k by omega)) ht
  exact (pow_split (Nat.prime_iff_prime_int.mp hp) _ _ hd).resolve_right
    (fun h => hh (square_close hp _ _ _ h))


theorem class_size {s : Finset ℕ} {d m : ℕ} (hd : 0 < d)
    (hb : ∀ x ∈ s, x < d*m) (hc : ∀ x ∈ s, ∀ y ∈ s, x ≡ y [MOD d]) :
    s.card ≤ m := by
  conv_rhs => rw [← card_range m]
  apply card_le_card_of_injOn (fun x => x/d)
  · intro x hx
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr (by rw [mul_comm]; exact hb x hx))
  · intro x hx y hy e
    have hh := hc x hx y hy
    change x%d = y%d at hh
    change x/d = y/d at e
    exact (Nat.mod_add_div x d).symm.trans (by rw [hh,e,Nat.mod_add_div])

open Classical in
theorem close_size {s : Finset ℕ} {d m : ℕ} (hd : 0 < d)
    (hb : ∀ x ∈ s, x < d*m) (x : ℕ) :
    #{y ∈ s | y ∈ close d x} ≤ 2*m := by
  let T : Finset ℕ := s.filter (fun y : ℕ => (d:ℤ) ∣ (y:ℤ)-x)
  let U : Finset ℕ := s.filter (fun y : ℕ => (d:ℤ) ∣ (y:ℤ)+x)
  have ht := class_size (s := T) hd (fun _ h => hb _ (mem_filter.mp h).1)
    (fun _ h _ h' => Nat.modEq_iff_dvd.mpr (by
      simpa using dvd_sub (mem_filter.mp h').2 (mem_filter.mp h).2))
  have hu := class_size (s := U) hd (fun _ h => hb _ (mem_filter.mp h).1)
    (fun _ h _ h' => Nat.modEq_iff_dvd.mpr (by
      simpa using dvd_sub (mem_filter.mp h').2 (mem_filter.mp h).2))
  rw [show {y ∈ s | y ∈ close d x} = T ∪ U by
    ext y; rw [mem_filter,mem_union]; simp [T,U,close,and_or_left]]
  exact (card_union_le ..).trans (by omega)

theorem root_bound {p k : ℕ} (hp : p.Prime) (h₂ : p ≠ 2)
    (n u : ℕ) (hu : 4*u+1 ≤ k) :
    (blocked n (p^k)).card ≤ 4*p^(k-(u+1)) := by
  classical
  let s := blocked n (p^k)
  let d := p^(u+1)
  have hd : 0 < d := pow_pos hp.pos _
  have hb (y : ℕ) (hy : y ∈ s) : y < d*p^(k-(u+1)) := by
    rw [show d = p^(u+1) by rfl,← pow_add,Nat.add_sub_of_le (by omega)]
    exact mem_range.mp (mem_filter.mp hy).1
  rcases s.eq_empty_or_nonempty with he|⟨x,hx⟩
  · rw [show blocked n (p^k) = ∅ from he,card_empty]; omega
  have ht := close_size hd hb x
  have hh := card_filter_add_card_filter_not (s := s) (fun y => y ∈ close d x)
  change s.card ≤ _
  rcases ({y ∈ s | y ∉ close d x}).eq_empty_or_nonempty with he|⟨z,hz⟩
  · rw [he,card_empty] at hh; omega
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  have h₀ := fourth_close hp h₂ u hu hx hz he
  have hs : {y ∈ s | y ∉ close d x} ⊆ {y ∈ s | y ∈ close d z} := by
    intro y hy
    obtain ⟨hy,h⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨hy,square_close hp u z y ?_⟩
    simpa using dvd_sub (fourth_close hp h₂ u hu hx hy h) h₀
  have := (card_le_card hs).trans (close_size hd hb z)
  omega


theorem simple_root {p d x n : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (hv : ¬p ∣ 8*n+1)
    (hd : p ∣ d) (hx : x ∈ blocked n d) :
    ∃! j : ℕ, j < p ∧ 8*(x+d*j)^4 ≡ 8*n+1 [MOD d*p] := by
  have : Fact p.Prime := ⟨hp⟩
  have he := (mem_filter.mp hx).2
  have hd' : 0 < (d:ℤ) := by exact_mod_cast Nat.zero_lt_of_lt (mem_range.mp (mem_filter.mp hx).1)
  have hx' : (x:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun h => hv ((he.dvd_iff hd).mp (dvd_mul_of_dvd_right (dvd_pow h (by decide)) _))
  have ht : (32:ZMod p)*x^3 ≠ 0 := by
    rw [show (32:ZMod p) = 2^5 by norm_num]
    exact mul_ne_zero (pow_ne_zero _ (nonzero_two hp h₂)) (pow_ne_zero _ hx')
  obtain ⟨b,hb⟩ := Nat.modEq_iff_dvd.mp he
  push_cast at hb
  have h (j : ℕ) : 8*(x+d*j)^4 ≡ 8*n+1 [MOD d*p] ↔
      (j:ZMod p) = b/(32*x^3:ZMod p) := by
    rw [Nat.modEq_iff_dvd]
    push_cast
    rw [show 8*(n:ℤ)+1-8*(x+d*j)^4 =
      d*(b-32*x^3*j-d*(48*x^2*j^2+32*d*x*j^3+8*d^2*j^4)) by linear_combination hb,
      mul_dvd_mul_iff_left hd'.ne',← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [(ZMod.natCast_eq_zero_iff ..).mpr hd,zero_mul,sub_zero,sub_eq_zero,
      eq_div_iff ht,mul_comm (j:ZMod p),eq_comm]
  let a := (b:ZMod p)/(32*x^3)
  refine ⟨a.val,⟨ZMod.val_lt _,(h _).mpr (ZMod.natCast_zmod_val _)⟩,?_⟩
  rintro j ⟨hj,hj'⟩
  rw [show a = (j:ZMod p) from ((h j).mp hj').symm,ZMod.val_natCast,Nat.mod_eq_of_lt hj]


theorem unique_lift {p d n : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (hv : ¬p ∣ 8*n+1)
    (hd : p ∣ d) (hd' : 0 < d) :
    (blocked n (d*p)).card = (blocked n d).card := by
  have hm (x : ℕ) (hx : x ∈ blocked n (d*p)) : x%d ∈ blocked n d := by
    have he := (mem_filter.mp hx).2.of_dvd (dvd_mul_right d p)
    have hh : x%d ≡ x [MOD d] := Nat.mod_mod _ _
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd'),((hh.pow 4).mul_left 8).trans he⟩
  have hl (x : ℕ) (hx : x ∈ blocked n (d*p)) :
      x/d < p ∧ 8*(x%d+d*(x/d))^4 ≡ 8*n+1 [MOD d*p] := by
    rw [Nat.mod_add_div,Nat.div_lt_iff_lt_mul hd',mul_comm p]
    exact (mem_filter.mp hx).imp_left mem_range.mp
  apply card_bij (fun x _ => x%d) hm
  · intro x hx y hy h
    have he := hl x hx
    rw [h] at he
    have hi := (simple_root hp h₂ hv hd (hm y hy)).unique he (hl y hy)
    calc x = x%d+d*(x/d) := (Nat.mod_add_div ..).symm
         _ = y := by rw [h,hi,Nat.mod_add_div]
  · intro y hy
    obtain ⟨j,⟨hj,he⟩,_⟩ := simple_root hp h₂ hv hd hy
    have hl := mem_range.mp (mem_filter.mp hy).1
    exact ⟨y+d*j,mem_filter.mpr ⟨mem_range.mpr (digit_lt hl hj),he⟩,
      by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl]⟩

end
end Local
end A262954
