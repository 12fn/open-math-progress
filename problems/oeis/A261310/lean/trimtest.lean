import Mathlib
namespace OMA.S_oeis_a261310

/-- The sequence A261310: `a 1 = 1` and `a (n + 1) = |a n - gcd (a n) (10 * n + 9)|` for `n ≥ 1`. -/
def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => if n = 0 then 1 else Int.natAbs ((a n : ℤ) - (Nat.gcd (a n) (10 * n + 9) : ℤ))
end OMA.S_oeis_a261310
open OMA.S_oeis_a261310

namespace ZeroSpacing

def X (t : ℕ) := 10 * t + 9
def C (t : ℕ) := X t + 10 * a t
def r (c : ℕ) := if 3 ∣ c then 4 else 0

theorem step {t : ℕ} (ht : 1 ≤ t) (hv : 0 < a t) :
    a (t+1) + Nat.gcd (a t) (X t) = a t := by
  have h := Nat.gcd_le_left (X t) hv
  unfold X at *
  rw [a.eq_2, if_neg (by omega), ← Int.natCast_sub h]
  simpa using Nat.sub_add_cancel h

theorem reset {t : ℕ} (ht : 1 ≤ t) (hv : a t = 0) : a (t+1) = X t := by
  rw [a.eq_2, if_neg (by omega), hv]
  simp only [Nat.gcd_zero_left, Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast]
  rfl

theorem charge {t g c : ℕ} (h : 1 < g) (hd : g ∣ X t)
    (he : c + 10*g = C t + 10) (hc : g ∣ C t) :
    7 + r c ≤ g + r (C t) := by
  have h2 : g ≠ 2 := by rintro rfl; unfold X at hd; omega
  have h4 : g ≠ 4 := by rintro rfl; unfold X at hd; omega
  have h5 : g ≠ 5 := by rintro rfl; unfold X at hd; omega
  have h6 : g ≠ 6 := by rintro rfl; unfold X at hd; omega
  have h8 : g ≠ 8 := by rintro rfl; unfold X at hd; omega
  have h10 : g ≠ 10 := by rintro rfl; unfold X at hd; omega
  have h3 : g = 3 ∨ g = 9 → 3 ∣ C t := by
    rintro (rfl | rfl) <;> omega
  unfold r
  split_ifs <;> omega

theorem dec_mod {u q : ℕ} (hq : 1 < q) (h : ¬ q ∣ (u+1)) :
    (u+1) % q = u % q + 1 := by
  rw [← Nat.mod_add_mod]
  have hlt := Nat.mod_lt u (show 0 < q by omega)
  apply Nat.mod_eq_of_lt
  by_contra hge
  apply h
  apply Nat.dvd_of_mod_eq_zero
  rw [← Nat.mod_add_mod, show u % q + 1 = q by omega, Nat.mod_self]

theorem budget {b : ℕ} (hb : 1 ≤ b) (hz : a b = 0)
    {t : ℕ} (ht : b + 1 ≤ t) (hn : ∀ i, b < i → i < t → a i ≠ 0) :
    ∀ q, 1 < q → q ∣ C t →
    13*(t-(b+1)) + 7*a t + r (C t) + 6*(a t % q) ≤ 7*X b + 4 + 6*(q-1) := by
  induction t, ht using Nat.le_induction with
  | base =>
    intro q hq _
    rw [reset hb hz]
    have := Nat.mod_lt (X b) (show 0 < q by omega)
    unfold r
    split <;> omega
  | succ t ht ih =>
    specialize ih (fun i hi hit => hn i hi (by omega))
    let g := Nat.gcd (a t) (X t)
    have hp : 0 < a t := Nat.pos_of_ne_zero (hn t ht (by omega))
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hp
    have hs : a (t+1) + g = a t := step (by omega) hp
    have he : C (t+1) + 10*g = C t + 10 := by unfold C X; omega
    have hx : g ∣ X t := Nat.gcd_dvd_right _ _
    have hv : g ∣ a t := Nat.gcd_dvd_left _ _
    have hc : g ∣ C t := dvd_add hx (dvd_mul_of_dvd_right hv 10)
    intro q hq hd
    by_cases hu : g = 1
    · have eq : C (t+1) = C t := by omega
      rw [eq] at hd ⊢
      have hnd : ¬ q ∣ a t := by
        intro h
        have hX := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right h 10)).mpr hd
        have hh : q ∣ g := Nat.dvd_gcd h hX
        rw [hu] at hh
        have := Nat.eq_one_of_dvd_one hh
        omega
      rw [hu] at hs
      have hmod := dec_mod (u := a (t+1)) hq (hs.symm ▸ hnd)
      rw [hs] at hmod
      specialize ih q hq hd
      omega
    · have hgt : 1 < g := by omega
      have hr := charge hgt hx he hc
      specialize ih g hgt hc
      rw [Nat.mod_eq_zero_of_dvd hv] at ih
      have := Nat.mod_lt (a (t+1)) (show 0 < q by omega)
      omega

theorem small_gap {b n : ℕ} (hb : 1 ≤ b) (hz : a b = 0)
    (ht : b < n) (hn : ∀ i, b < i → i < n → a i ≠ 0)
    (hzero : a n = 0) (hcomp : ¬ (X n).Prime) :
    13*(n-(b+1)) + 2 + r (X n) ≤ 7*X b + 6*(X n).sqrt := by
  have hs := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (show 0 < X n by unfold X; omega) hcomp)
  have hp := (Nat.minFac_prime (show X n ≠ 1 by unfold X; omega)).one_lt
  have hc : C n = X n := by simp [C, hzero]
  have h := budget hb hz ht hn (X n).minFac hp (hc.symm ▸ Nat.minFac_dvd (X n) : (X n).minFac ∣ C n)
  rw [hc, hzero] at h
  omega

def g (t : ℕ) := Nat.gcd (a t) (X t)
def H (t : ℕ) := X t - a t

structure Cycle (b n : ℕ) : Prop where
  pos : 1 ≤ b
  start : a b = 0
  lt : b < n
  mid : ∀ i, b < i → i < n → a i ≠ 0
  stop : a n = 0

namespace Cycle

variable {b n : ℕ} (h : Cycle b n)
include h

theorem pos_g {i : ℕ} (lo : b < i) (hi : i < n) : 0 < g i :=
  Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (h.mid i lo hi))

theorem advance {i : ℕ} (lo : b < i) (hi : i < n) :
    a (i+1) + g i = a i :=
  step (by omega) (Nat.pos_of_ne_zero (h.mid i lo hi))

theorem decrease {i j : ℕ} (lo : b < i) (ij : i ≤ j) (hi : j ≤ n) :
    a j + (j-i) ≤ a i := by
  induction j, ij using Nat.le_induction with
  | base => omega
  | succ j ij ih =>
    have := h.advance (lo.trans_le ij) hi
    have := h.pos_g (lo.trans_le ij) hi
    specialize ih (by omega)
    omega

theorem size {i : ℕ} (lo : b < i) (hi : i ≤ n) :
    a i < X i ∧ X i ≤ 12 * X b := by
  have hs := reset h.pos h.start
  have hb := h.pos
  have := h.decrease (i := b+1) (by omega) lo hi
  unfold X at *
  omega

theorem hstep {i : ℕ} (lo : b < i) (hi : i < n) :
    H (i+1) = H i + g i + 10 ∧ g i ≤ H i := by
  have h1 := (h.size lo hi.le).1
  have h2 := h.advance lo hi
  have hd : g i ∣ H i := Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  refine ⟨?_, Nat.le_of_dvd (Nat.sub_pos_of_lt h1) hd⟩
  unfold H X at *
  omega

theorem separation {i j : ℕ} (lo : b < i) (ij : i < j) (hi : j < n) :
    g i * g j ≤ X i * (H j - (H i + g i)) := by
  have hu := h.advance lo (ij.trans hi)
  have hv : a j ≤ a (i+1) := by
    have := h.decrease (i := i+1) (by omega) ij hi.le
    omega
  have hxi : a (i+1) ≤ X i := by have := (h.size lo (ij.trans hi).le).1; omega
  have hxj : a j < X j := (h.size (lo.trans ij) hi.le).1
  have hxx : X i < X j := by unfold X; omega
  have hpos := Nat.pos_of_ne_zero (h.mid j (lo.trans ij) hi)
  have hdiv : g i ∣ a (i+1) :=
    (Nat.dvd_add_iff_left (dvd_refl (g i))).mpr (hu.symm ▸ (Nat.gcd_dvd_left (a i) (X i) : g i ∣ a i))
  have hD : g i * g j ∣ a (i+1) * X j - X i * a j :=
    Nat.dvd_sub (Nat.mul_dvd_mul hdiv (Nat.gcd_dvd_right _ _))
      (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have hlt : X i * a j < a (i+1) * X j := by
    rw [mul_comm (X i)]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hxx hpos) (Nat.mul_le_mul_right _ hv)
  have he : H j - (H i + g i) = (X j - X i) + (a (i+1) - a j) := by
    have := (h.size lo (ij.trans hi).le).1
    unfold H
    omega
  refine (Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hD).trans ?_
  rw [he, Nat.mul_add]
  have heq : a (i+1) * X j - X i * a j =
      a (i+1) * (X j - X i) + X i * (a (i+1) - a j) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, mul_comm (a (i+1)) (X i)]
    have h₁ := Nat.mul_le_mul_left (X i) hv
    have h₂ := Nat.mul_le_mul_left (a (i+1)) hxx.le
    rw [mul_comm (a (i+1)) (X i)] at h₂
    omega
  rw [heq]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hxi) _

end Cycle

def J : ℕ → ℕ
  | 0 => 0
  | t+1 => J t + if 1 < g t then 1 else 0

theorem jmono : Monotone J :=
  monotone_nat_of_le_succ (fun t => by rw [J]; omega)

def K (b n : ℕ) := J n - J (b+1)

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

end Cycle
namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h
theorem previous {t : ℕ} (ht : b+1 ≤ t) (hi : t ≤ n) :
    ∃ u, b+1 ≤ u ∧ u ≤ t ∧ J u = J t ∧ H t = H u + 11*(t-u) ∧
      (u = b+1 ∨ ∃ i, b < i ∧ 1 < g i ∧ u = i+1) ∧
      ∀ q, 1 < q → q ∣ C t → t-u + a t % q < q := by
  induction t, ht using Nat.le_induction with
  | base =>
    refine ⟨b+1, le_rfl, le_rfl, rfl, by simp, .inl rfl, ?_⟩
    intro q hq _
    simpa using Nat.mod_lt (a (b+1)) (show 0 < q by omega)
  | succ t ht ih =>
    by_cases hg : 1 < g t
    · refine ⟨t+1, by omega, le_rfl, rfl, by simp, .inr ⟨t, ht, hg, rfl⟩, ?_⟩
      intro q hq _
      simpa using Nat.mod_lt (a (t+1)) (show 0 < q by omega)
    obtain ⟨u, hlo, hut, hj, he, hcase, hq⟩ := ih (by omega)
    have h1 : g t = 1 := by have := h.pos_g ht hi; omega
    have hs := h.advance ht hi
    have hv := (h.hstep ht hi).1
    refine ⟨u, hlo, by omega, by rw [J, if_neg hg, Nat.add_zero, hj], by clear hcase; omega, hcase, ?_⟩
    clear hcase
    intro q hgt hd
    have eq : C (t+1) = C t := by unfold C X; omega
    rw [eq] at hd
    have hnd : ¬ q ∣ a t := by
      intro hqv
      have hX := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hqv 10)).mpr hd
      have hh : q ∣ g t := Nat.dvd_gcd hqv hX
      rw [h1] at hh
      have := Nat.eq_one_of_dvd_one hh
      omega
    rw [h1] at hs
    have hmod := dec_mod (u := a (t+1)) hgt (hs.symm ▸ hnd)
    rw [hs] at hmod
    specialize hq q hgt hd
    omega

end Cycle

structure Prior (c v r d : ℕ) : Prop where
  nontriv : 1 < r
  divisor : r ∣ c-10
  val : r ∣ v+d
  room : 11*(v+d)+r+20 ≤ c
  exact_gcd : (v+d+r).gcd (c+10*(r-1)) = r
  clear_run : ∀ q, 1 < q → q ∣ c → d+v%q < q

def Trace (c v : ℕ) : ℕ → Prop
  | 0 => True
  | k+1 => ∃ r d, Prior c v r d ∧ Trace (c+10*(r-1)) (v+d+r) k

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem last_jump {t : ℕ} (ht : b < t) (htn : t ≤ n) (hk : 0 < K b t) :
    ∃ i d, b < i ∧ i < t ∧ K b t = K b i + 1 ∧ Prior (C t) (a t) (g i) d ∧
      C i = C t + 10*(g i-1) ∧ a i = a t+d+g i := by
  obtain ⟨u,hbu,hut,hj,hH,hcase,hq⟩ := h.previous ht htn
  rcases hcase with rfl | ⟨i,hbi,hg,rfl⟩
  · unfold K at hk
    omega
  let d := t-(i+1)
  have hs := h.advance hbi (hut.trans htn)
  have hv := h.decrease (i := b+1) (j := i) (by omega) hbi (by omega)
  rw [reset h.pos h.start] at hv
  have he : a (i+1) = a t+d := by
    have := (h.size ht htn).1
    have := (h.size hbu (hut.trans htn)).1
    unfold H X at *
    unfold d
    omega
  have hvg : a i = a t+d+g i := by omega
  have hcg : C i = C t+10*(g i-1) := by unfold C X; unfold d at hvg; omega
  have hk' : K b t = K b i + 1 := by
    have := jmono (show b+1 ≤ i from hbi)
    rw [J, if_pos hg] at hj
    unfold K
    omega
  refine ⟨i,d,hbi,hut,hk',?_,hcg,hvg⟩
  have hdiv : g i ∣ a t+d :=
    (Nat.dvd_add_iff_left (dvd_refl (g i))).mpr (by rw [← hvg]; exact Nat.gcd_dvd_left _ _)
  refine ⟨hg,?_,hdiv,?_,?_,hq⟩
  · rw [show C t-10=X i+10*(a t+d) by unfold C X d; omega]
    exact dvd_add (Nat.gcd_dvd_right _ _) (dvd_mul_of_dvd_right hdiv 10)
  · unfold C X d at *
    omega
  · rw [← hcg, ← hvg]
    unfold C g
    exact Nat.gcd_add_mul_right_right (a i) (X i) 10


theorem has_trace {t k : ℕ} (ht : b < t) (htn : t ≤ n) (hk : k ≤ K b t) :
    Trace (C t) (a t) k := by
  induction k generalizing t with
  | zero => trivial
  | succ k ih =>
    obtain ⟨i,d,hi,hit,he,hp,hc,hv⟩ := h.last_jump ht htn (by omega)
    rw [Trace]
    refine ⟨g i, d, hp, ?_⟩
    rw [← hc, ← hv]
    exact ih hi (by omega) (by omega)

theorem zero_trace {k : ℕ} (hk : k ≤ K b n) : Trace (X n) 0 k := by
  simpa [C, h.stop] using h.has_trace h.lt le_rfl hk

end Cycle


theorem two_moves {n j : ℕ} (h3 : 3 ∣ X n) (ht : Trace (X n) 0 (j+2)) :
    ∃ r k s d, X n = k*r+10 ∧ 1 < r ∧ 1 < k ∧
      1 < s ∧ 0 < d ∧ d < k+10 ∧ d < r ∧ s ∣ r+d ∧ s ∣ (k+10)*d+10 ∧
      Prior ((k+10)*r) r s d ∧ Trace ((k+10)*r+10*(s-1)) (r+d+s) j := by
  rw [Trace] at ht
  obtain ⟨r,u,hr,ht⟩ := ht
  have hr2 := hr.nontriv
  have hc := hr.room
  have hr3 : 3 ≤ r := by
    by_contra! hneg
    have := hr.divisor
    rw [show r=2 by omega] at this
    unfold X at *
    omega
  have hu := hr.clear_run 3 (by decide) h3
  have hz : u = 0 := by
    by_contra hn
    have := Nat.le_of_dvd (show 0 < 0+u by omega) hr.val
    omega
  subst u
  obtain ⟨k,hk⟩ := hr.divisor
  rw [mul_comm] at hk
  have hx : X n = k*r+10 := by omega
  have hk' : 1 < k := by
    by_contra! hs
    have := Nat.mul_le_mul_right r hs
    omega
  rw [show X n + 10*(r-1) = (k+10)*r by rw [Nat.add_mul]; omega, zero_add, zero_add, Trace] at ht
  obtain ⟨s,d,hs,ht⟩ := ht
  have hd1 := hs.clear_run (k+10) (by omega) (dvd_mul_right _ _)
  have hd2 := hs.clear_run r hr2 (dvd_mul_left _ _)
  have hds : s ∣ (k+10)*d+10 := by
    have hv := dvd_mul_of_dvd_right hs.val (k+10)
    have he := hs.divisor
    have hh := hs.room
    rw [show (k+10)*(r+d)=((k+10)*r-10)+((k+10)*d+10) by rw [Nat.mul_add]; omega] at hv
    exact (Nat.dvd_add_iff_right he).mpr hv
  have hd0 : 0 < d := by
    by_contra! hh
    rw [show d=0 by omega, Nat.mul_zero, zero_add] at hds
    have hsr := hs.val
    rw [show d=0 by omega, Nat.add_zero] at hsr
    have hsn : s ∣ X n := by rw [hx]; exact dvd_add (dvd_mul_of_dvd_right hsr _) hds
    have h9 := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hds n)).mpr hsn
    have he := Nat.eq_one_of_dvd_one (Nat.dvd_sub hds h9)
    have := hs.nontriv
    omega
  exact ⟨r,k,s,d,hx,hr2,hk',hs.nontriv,hd0,by omega,by omega,hs.val,hds,hs,ht⟩



theorem preceding_mod_three {n r k s d : ℕ} (hx : X n = k*r+10) (h3 : 3 ∣ X n)
    (hr : r%3 = 1) (hs : Prior ((k+10)*r) r s d) (hd : 0 < d) :
    d = 1 ∧ s%3 = 2 ∧ s ∣ r+1 ∧ s ∣ k+20 := by
  have hdiv : 3 ∣ (k+10)*r := by rw [Nat.add_mul]; omega
  have hu := hs.clear_run 3 (by decide) hdiv
  have hd1 : d = 1 := by omega
  subst d
  have hv := hs.val
  have h1 : s%3 ≠ 0 := by
    intro he
    have := (Nat.dvd_of_mod_eq_zero he).trans hv
    omega
  have h2 : s%3 ≠ 1 := by
    intro he
    have hz := Nat.dvd_gcd (show 3 ∣ r+1+s by omega)
      (show 3 ∣ (k+10)*r+10*(s-1) by omega)
    rw [hs.exact_gcd] at hz
    omega
  have hm := dvd_mul_of_dvd_right hv (k+10)
  have hv' := hs.divisor
  have ht := hs.room
  rw [show (k+10)*(r+1) = ((k+10)*r-10)+(k+20) by rw [Nat.mul_add, mul_one]; omega] at hm
  exact ⟨rfl,by omega,hv,(Nat.dvd_add_iff_right hv').mpr hm⟩

theorem no_seven {n k s d : ℕ} (hx : X n = k*7+10) (h3 : 3 ∣ X n)
    (hs : Prior ((k+10)*7) 7 s d) (hd : 0 < d) : False := by
  obtain ⟨_,_,h8,_⟩ := preceding_mod_three hx h3 (by decide) hs hd
  have hu := hs.divisor
  have hne := hs.nontriv
  obtain ⟨m,hm,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2) (m := 3) (i := s)).mp h8
  have hm0 : m ≠ 0 := by rintro rfl; simp at hne
  have := (dvd_pow (dvd_refl 2) hm0).trans hu
  unfold X at hx
  omega


theorem exclude_trace (m j : ℕ) (hp : Nat.Prime (1020*m+917)) :
    ¬ Trace (X (714*m+642)) 0 (j+2) := by
  let n := 714*m+642
  let q := 1020*m+917
  have h3 : 3 ∣ X n := by unfold X n; omega
  have he : X n = 7*q+10 := by unfold X n q; omega
  intro ht
  obtain ⟨r,k,s,d,hx,hr,hk,_,hd,_,_,_,_,hs,_⟩ := two_moves h3 ht
  have hmul : k*r = 7*q := by omega
  have hr' : r < 7*q := by
    rw [← hmul]
    simpa using Nat.mul_lt_mul_of_pos_right hk (show 0 < r by omega)
  have hdvd : r ∣ 7*q := hmul ▸ dvd_mul_left r k
  obtain ⟨x,y,hdx,hdy,hxy⟩ := Nat.dvd_mul.mp hdvd
  have hcases : r = 7 ∨ r = q := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hdx with rfl|rfl <;>
      rcases (Nat.dvd_prime (show Nat.Prime q from hp)).mp hdy with rfl|rfl <;> omega
  rcases hcases with rfl | heq
  · exact no_seven hx h3 hs hd
  · rw [heq] at hmul hs
    have hk7 : k = 7 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) hmul
    rw [hk7] at hs
    have := hs.clear_run 17 (by decide) (dvd_mul_right 17 q)
    have hr17 : q%17=16 := by unfold q; omega
    omega




def Run (c v d : ℕ) := ∀ q, 1 < q → q ∣ c → d+v%q < q

def History (p c v : ℕ) : ℕ → Prop
  | 0 => c = 11*p+10 ∧ v ≤ p ∧ Run c v (p-v)
  | k+1 => ∃ r d, Prior c v r d ∧ History p (c+10*(r-1)) (v+d+r) k

theorem Prior.measure {c v r d : ℕ} (h : Prior c v r d) :
    (c+10*(r-1)-10*(v+d+r)) + 10*(d+1) = c-10*v := by
  have := h.room
  have := h.nontriv
  omega

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem history {t : ℕ} (ht : b < t) (htn : t ≤ n) :
    History (X b) (C t) (a t) (K b t) := by
  induction he : K b t generalizing t with
  | zero =>
    obtain ⟨u,hbu,hut,hj,hH,hcase,hq⟩ := h.previous ht htn
    rcases hcase with rfl | ⟨i,hbi,hg,rfl⟩
    · have h0 := reset h.pos h.start
      have hz := (h.size ht htn).1
      have hv : X b = a t + (t-(b+1)) := by unfold H X at *; omega
      rw [History]
      exact ⟨by unfold C X at *; omega,by omega,by
        rw [show X b-a t = t-(b+1) by omega]
        exact hq⟩
    · have := jmono (show b+1 ≤ i from hbi)
      rw [J, if_pos hg] at hj
      unfold K at he
      omega
  | succ k ih =>
    obtain ⟨i,d,hi,hit,hk,hp,hc,hv⟩ := h.last_jump ht htn (by omega)
    rw [History]
    refine ⟨g i,d,hp,?_⟩
    rw [← hc,← hv]
    exact ih hi (by omega) (by omega)

theorem complete_history : History (X b) (X n) 0 (K b n) := by
  simpa [C,h.stop] using h.history h.lt le_rfl
end Cycle


theorem Run.go {t v d : ℕ} (ht : 1 ≤ t) (ha : a t = v+d)
    (hr : Run (X t+10*(v+d)) v d) : a (t+d) = v := by
  induction d generalizing t with
  | zero => simpa using ha
  | succ d ih =>
    let q := (a t).gcd (X t)
    have hx : q ∣ X t := Nat.gcd_dvd_right _ _
    have hv : q ∣ v+(d+1) := ha ▸ (Nat.gcd_dvd_left (a t) (X t) : q ∣ a t)
    have hq : q = 1 := by
      have hp : 0 < q := Nat.gcd_pos_of_pos_left _ (by omega)
      by_contra hne
      have hle := hr q (by omega) (dvd_add hx (dvd_mul_of_dvd_right hv _))
      have hz := Nat.mod_eq_zero_of_dvd hv
      rw [← Nat.mod_add_mod] at hz
      rw [Nat.mod_eq_of_lt (show v%q+(d+1)<q by omega)] at hz
      omega
    have hs : a (t+1)+q=a t := step ht (by omega)
    rw [show t+(d+1)=t+1+d by omega]
    apply ih (by omega) (by omega)
    rw [show X (t+1)+10*(v+d) = X t+10*(v+(d+1)) by unfold X; omega]
    exact fun z hz hd => by have := hr z hz hd; omega

theorem History.replay {p c v k t b : ℕ} (h : History p c v k)
    (hb : 1 ≤ b) (hz : a b = 0) (hp : p = X b) (hx : c = X t+10*v) : a t = v := by
  subst p
  induction k generalizing c v t with
  | zero =>
    rw [History] at h
    obtain ⟨hc,hl,hr⟩ := h
    have ht : b+1+(X b-v)=t := by unfold X at *; omega
    rw [← ht]
    apply Run.go (by omega) (by rw [reset hb hz]; omega)
    rw [show X (b+1)+10*(v+(X b-v))=c by unfold X at *; omega]
    exact hr
  | succ k ih =>
    rw [History] at h
    obtain ⟨r,d,hr,hh⟩ := h
    have hroom := hr.room
    have hn := hr.nontriv
    let i := t-(d+1)
    have hi : 1 ≤ i := by unfold X at hx; unfold i; omega
    have he : c+10*(r-1) = X i+10*(v+d+r) := by unfold i X at *; omega
    have hv := ih he hh
    have hg := hr.exact_gcd
    rw [he, Nat.gcd_add_mul_right_right, ← hv] at hg
    have hs := step hi (by omega)
    rw [hg] at hs
    rw [show t=i+1+d by unfold i; omega]
    apply Run.go (by omega) (by omega)
    rw [show X (i+1)+10*(v+d)=c by unfold X at *; omega]
    exact hr.clear_run



inductive Touches : ℕ → ℕ → Prop
  | near {c v : ℕ} : c ≤ 12*v → Touches c v
  | jump {c v r d : ℕ} : Prior c v r d →
      Touches (c+10*(r-1)) (v+d+r) → Touches c v

theorem Prior.composite {c v r d : ℕ} (h : Prior c v r d) :
    ¬ (c+10*(r-1)).Prime := by
  have := h.nontriv
  have := h.room
  apply Nat.not_prime_of_dvd_of_lt (m := r) _ h.nontriv (by omega)
  rw [show c+10*(r-1)=c-10+10*r by omega]
  exact dvd_add h.divisor (dvd_mul_left _ _)

theorem History.touches {p c v k : ℕ} (h : History p c v k) (hp : 20000 ≤ p)
    (hc : ¬ c.Prime) : Touches c v := by
  induction k generalizing c v with
  | zero =>
    rw [History] at h
    obtain ⟨he,hv,hr⟩ := h
    apply Touches.near
    have hmin := (Nat.minFac_prime (show c ≠ 1 by omega)).one_lt
    have ht := hr c.minFac hmin (Nat.minFac_dvd _)
    have hs := Nat.minFac_sq_le_self (by omega) hc
    have hb : 12*c.minFac+10 ≤ p := by
      by_contra! hneg
      have hm := Nat.mul_le_mul hneg.le hneg.le
      nlinarith only [he,hm,hs,Nat.mul_le_mul_right p hp, hp, Nat.zero_le c.minFac,
        show c.minFac ≤ p by
          by_contra! hgt
          nlinarith only [he,hs,Nat.mul_lt_mul_of_lt_of_lt hgt hgt,
            Nat.mul_le_mul_right p hp,hp]]
    omega
  | succ k ih =>
    rw [History] at h
    obtain ⟨r,d,hr,hh⟩ := h
    exact .jump hr (ih hh hr.composite)


inductive Reach (q : ℕ) : ℕ → ℕ → ℕ → Prop
  | start : Reach q q 0 0
  | step {c v m r d : ℕ} : Reach q c v m → Prior c v r d →
      Reach q (c+10*(r-1)) (v+d+r) (max m r)

theorem prior_scale {c v r d : ℕ} (hr : Prior c v r d) (ho : c%2 = 1) :
    3*r ≤ c+10*(r-1)-10*(v+d+r) := by
  have h1 := hr.nontriv
  have h2 := hr.room
  let y := c+10*(r-1)-10*(v+d+r)
  have hv : r ∣ c+10*(r-1) := by
    exact hr.exact_gcd.symm.dvd.trans (Nat.gcd_dvd_right _ _)
  have hw : r ∣ v+d+r := by
    exact hr.exact_gcd.symm.dvd.trans (Nat.gcd_dvd_left _ _)
  have hd : r ∣ y := Nat.dvd_sub hv (dvd_mul_of_dvd_right hw 10)
  have hy : y%2 = 1 := by unfold y; omega
  have hl : r < y := by unfold y; omega
  obtain ⟨k,hk⟩ := hd
  have hk3 : 3 ≤ k := by
    by_contra! h
    interval_cases k <;> omega
  change 3*r ≤ y
  rw [hk,mul_comm r]
  exact Nat.mul_le_mul_right r hk3

theorem Reach.bounds {q c v m : ℕ} (h : Reach q c v m) (hq : q%2 = 1) :
    c%2 = 1 ∧ q ≤ c ∧ c-10*v ≤ q ∧ 3*m ≤ q ∧ q+10*m ≤ c+10 := by
  induction h with
  | start => omega
  | @step c v m r d h hr ih =>
    have := prior_scale hr ih.1
    have := hr.measure
    have := hr.nontriv
    omega

theorem Touches.large_rest {q c v m : ℕ} (h : Touches c v) (a : Reach q c v m)
    (hq : q%2 = 1) :
    ∃ x y z, Reach q x y z ∧ x ≤ 12*y ∧ q ≤ 36*(y-z)+30 := by
  induction h generalizing m with
  | near hx =>
    have := a.bounds hq
    exact ⟨_,_,_,a,hx,by omega⟩
  | jump hp _ ih => exact ih (a.step hp)



#print axioms ZeroSpacing.Touches.large_rest
