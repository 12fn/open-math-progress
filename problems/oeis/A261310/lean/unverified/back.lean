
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



