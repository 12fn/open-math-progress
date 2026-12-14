import TailLog
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

namespace Prior
variable {c v s d : ℕ} (h : Prior c v s d)
include h

theorem prime_to_ten (hc : c.Coprime 10) : s.Coprime 10 := by
  apply Nat.Coprime.of_dvd_left h.divisor
  have hr := h.room
  rw [show c = c-10+10 by omega, Nat.coprime_add_self_left] at hc
  exact hc

omit h in
theorem next_coprime (hc : c.Coprime 10) : (c+10*(s-1)).Coprime 10 := by
  rw [Nat.coprime_add_mul_left_left]
  exact hc

theorem project {k m z : ℕ} (he : (k+10*m)*v = m*c+z) :
    s ∣ z+(k+10*m)*d+10*m ∧
    (k+10*m)*(v+d+s) = m*(c+10*(s-1)) + (z+(k+10*m)*d+10*m+k*s) := by
  have hr := h.room
  have hn := h.nontriv
  constructor
  · have hv := dvd_mul_of_dvd_right h.val (k+10*m)
    have hx := dvd_mul_of_dvd_right h.divisor m
    rw [show (k+10*m)*(v+d) = m*(c-10)+(z+(k+10*m)*d+10*m) by
      rw [Nat.mul_sub_left_distrib]
      have hh : m*10 ≤ m*c := Nat.mul_le_mul_left m (by omega)
      linarith only [he, Nat.sub_add_cancel hh]] at hv
    exact (Nat.dvd_add_iff_right hx).mpr hv
  · have hh : m*1 ≤ m*s := Nat.mul_le_mul_left m (by omega)
    have hs : m*(s-1)+m=m*s := by rw [Nat.mul_sub_left_distrib]; simpa using Nat.sub_add_cancel hh
    linarith only [he,hs]

theorem mod_three (hc : 3 ∣ c) :
    d+v%3 < 3 ∧ (s%3 = 2 ∨ (s%3 = 1 ∧ d+v%3 < 2 ∧
      (v+d+s)%3 = d+v%3+1 ∧ 3 ∣ c+10*(s-1))) := by
  have h1 := h.clear_run 3 (by decide) hc
  have h2 : ¬3 ∣ s := by
    intro hs
    have := hs.trans h.divisor
    have := h.room
    omega
  refine ⟨h1,?_⟩
  by_cases hs : s%3=2
  · exact Or.inl hs
  have hv : s%3=1 := by omega
  have hm : 3 ∣ c+10*(s-1) := by omega
  have h3 : ¬3 ∣ v+d+s := by
    intro hh
    exact h2 (h.exact_gcd ▸ Nat.dvd_gcd hh hm)
  exact Or.inr ⟨hv,by omega,by omega,hm⟩

end Prior


def CleanThree (n : ℕ) := ∀ s, s ∣ n → s.Coprime 10 → s%3 = 1

theorem CleanThree.of_pow {n a : ℕ} (h : n ∣ 10^a) : CleanThree n := by
  intro s hs hc
  rw [(hc.pow_right a).eq_one_of_dvd (hs.trans h)]

theorem CleanThree.of_prime {n : ℕ} (hp : n.Prime) (hn : n%3=1) : CleanThree n := by
  intro s hs _
  rcases (Nat.dvd_prime hp).mp hs with rfl|rfl
  · decide
  · exact hn

theorem CleanThree.mul {a b : ℕ} (ha : CleanThree a) (hb : CleanThree b) :
    CleanThree (a*b) := by
  intro s hs hc
  obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp hs
  rw [Nat.mul_mod,ha x hx (hc.of_dvd_left (dvd_mul_right x y)),
    hb y hy (hc.of_dvd_left (dvd_mul_left y x))]

structure BlockedSlope (k m : ℕ) : Prop where
  smooth : ∃ e : ℕ, m ∣ 10^e
  mod3 : 3 ∣ k+10*m
  prime : (k+20*m).Prime
  residue : (k+20*m)%3=1
  even_case : CleanThree (k+15*m)
  odd_case : CleanThree (k*(k+20*m+1)+30*m)

theorem BlockedSlope.forbid {k m c v : ℕ} (h : BlockedSlope k m) (hc : c.Coprime 10)
    (hm : 3 ∣ c) (he : (k+10*m)*v = m*c) : ¬ Trace c v 2 := by
  rw [Trace]
  rintro ⟨s,d,hp,ht⟩
  obtain ⟨hs,he'⟩ := hp.project (k:=k) (m:=m) (z:=0) (by simpa using he)
  obtain ⟨hd,h3⟩ := hp.mod_three hm
  have hn := hp.nontriv
  have hcop := hp.prime_to_ten hc
  have hd2 : d < 3 := by omega
  interval_cases d
  · simp only [mul_zero,zero_add] at hs
    obtain ⟨e,he⟩ := h.smooth
    have hv := (hcop.pow_right (e+1)).eq_one_of_dvd (hs.trans (by
      rw [pow_succ']; exact mul_dvd_mul_left _ he))
    omega
  · rw [show 0+(k+10*m)*1+10*m=k+20*m by ring] at hs he'
    have hv := (Nat.dvd_prime h.prime).mp hs
    have hv' : s=k+20*m := by omega
    have hu := h.residue
    obtain ⟨_,_,hz,hh⟩ := h3.resolve_left (by omega)
    rw [Trace] at ht
    obtain ⟨t,e,hq,_⟩ := ht
    obtain ⟨he0,ht3⟩ := hq.mod_three hh
    have h2 : t%3 = 2 := ht3.resolve_right (by omega)
    have heq : e=0 := by omega
    subst e
    have hdv := (hq.project he').1
    rw [show k+20*m+k*s+(k+10*m)*0+10*m=k*(k+20*m+1)+30*m by rw [hv'];ring] at hdv
    have := h.odd_case t hdv (hq.prime_to_ten (Prior.next_coprime hc))
    omega
  · rw [show 0+(k+10*m)*2+10*m=2*(k+15*m) by ring] at hs
    have ht2 : CleanThree 2 := CleanThree.of_pow (a:=1) (by decide)
    have := (ht2.mul h.even_case) s hs hcop
    omega

theorem Cycle.no_slope {b n i k m : ℕ} (h : Cycle b n) (hi : b < i) (hin : i ≤ n)
    (hj : 2 ≤ K b i) (hs : BlockedSlope k m) {r : ℕ} (hk : X i = k*r) (hm : a i = m*r) :
    False := by
  have he : C i = (k+10*m)*r := by rw [C,hk,hm]; ring
  have hc : (C i).Coprime 10 := by rw [C,Nat.coprime_add_mul_left_left,X,add_comm,
    Nat.coprime_add_mul_left_left]; decide
  apply hs.forbid hc _ _ (h.has_trace hi hin hj)
  · rw [he]; exact dvd_mul_of_dvd_left hs.mod3 _
  · rw [he,hm]; ring

end ZeroSpacing


