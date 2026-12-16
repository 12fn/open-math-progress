import Base

namespace A282161
open OMA.S_oeis_a282161

lemma ternary {r s t n : ℕ} (ht : 0 < t) (he : r^2+s^2+t^2=n) :
    (0,r,s,t) ∈ reps n := by
  change P n 0 r s t
  refine ⟨ht, ⟨0,by simp⟩, ⟨5*(r:ℤ)-10*s, by simp [pow_two]⟩, by simpa using he⟩

lemma unique_rep {n : ℕ} (h : a n = 1) {v v' : Quad} (hv : v ∈ reps n)
    (hv' : v' ∈ reps n) : v = v' := by
  change (reps n).ncard = 1 at h
  obtain ⟨u,hu⟩ := Set.ncard_eq_one.mp h
  rw [hu] at hv hv'
  exact (Set.mem_singleton_iff.mp hv).trans (Set.mem_singleton_iff.mp hv').symm

lemma pos_last {n : ℕ} (hn : 0 < n) (h : ∃ r s t : ℕ, r^2+s^2+t^2=n) :
    ∃ r s t : ℕ, 0 < t ∧ r^2+s^2+t^2=n := by
  obtain ⟨r,s,t,e⟩ := h
  by_cases ht : 0 < t
  · exact ⟨r,s,t,ht,e⟩
  by_cases hs : 0 < s
  · exact ⟨r,t,s,hs,by omega⟩
  exact ⟨s,t,r,by by_contra! h; simp_all, by omega⟩

lemma unique_shape {n r s t : ℕ} (h : a n = 1) (ht : 0 < t) (e : r^2+s^2+t^2=n) :
    ∃ k : ℕ, (k = 0 ∨ k = 1) ∧ n = (k*t)^2+(k*t)^2+t^2 := by
  have h1 := unique_rep h (ternary ht e) (ternary (r := s) (s := r) ht (by omega))
  have hrs : r = s := congrArg (fun v : Quad => v.2.1) h1
  subst s
  by_cases hr : r = 0
  · exact ⟨0, Or.inl rfl, by simpa [hr] using e.symm⟩
  have h2 := unique_rep h (ternary ht e)
    (ternary (r := t) (s := r) (Nat.pos_of_ne_zero hr) (by omega))
  have hrt : r = t := congrArg (fun v : Quad => v.2.1) h2
  exact ⟨1,Or.inr rfl,by simpa [hrt] using e.symm⟩

lemma unique_coord {n j t : ℕ} (h : a n = 1) (ht : 0 < t) (e : j^2+j^2+t^2=n)
    {x y z : ℕ} (hs : x^2+y^2+z^2=n) : x = j ∨ x = t := by
  by_cases hz : 0 < z
  · exact Or.inl (congrArg (fun v : Quad => v.2.1) (unique_rep h (ternary hz hs) (ternary ht e)))
  by_cases hy : 0 < y
  · exact Or.inl (congrArg (fun v : Quad => v.2.1) (unique_rep h
      (ternary (r := x) (s := z) hy (by omega)) (ternary ht e)))
  have hx : 0 < x := by
    by_contra! h0
    have hpos : 0 < t^2 := by positivity
    simp [show x=0 by omega, show y=0 by omega, show z=0 by omega] at hs
    omega
  exact Or.inr (congrArg (fun v : Quad => v.2.2.2) (unique_rep h
    (ternary (r := y) (s := z) hx (by omega)) (ternary ht e)))

lemma odd_factor {t : ℕ} (ht : 2 < t) (hd : ¬ 4 ∣ t) :
    ∃ p m : ℕ, p.Prime ∧ Odd p ∧ 0 < m ∧ t = p*m := by
  have aux (s : ℕ) (hs : 1 < s) (ho : ¬2 ∣ s) (hst : s ∣ t) :
      ∃ p m : ℕ, p.Prime ∧ Odd p ∧ 0 < m ∧ t = p*m := by
    obtain ⟨p,hp,he⟩ := Nat.exists_prime_and_dvd hs.ne'
    have hop := hp.odd_of_ne_two (by rintro rfl; exact ho he)
    obtain ⟨m,hm⟩ := he.trans hst
    exact ⟨p,m,hp,hop,by by_contra! h; simp [show m=0 by omega] at hm; omega,hm⟩
  by_cases he : 2 ∣ t
  · obtain ⟨s,h⟩ := he
    exact aux s (by omega) (by omega) ⟨2,by omega⟩
  exact aux t (by omega) he (dvd_refl _)

lemma vector {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    ∃ a b c : ℤ, a^2+b^2+c^2=2*p ∧ -(p:ℤ) < a^2-p ∧ a^2-p < p ∧ a^2-p ≠ 0 := by
  have h2 : 2*p % 4 = 2 := by rw [Nat.odd_iff] at ho; omega
  have hbad : ¬∃ i j : ℕ, 2*p = 4^i*(8*j+7) := by
    rintro ⟨i,j,h⟩
    cases i with
    | zero => omega
    | succ i => rw [pow_succ',mul_assoc] at h; omega
  obtain ⟨a,b,c,e⟩ := ThreeSquares.three_squares (2*p) hbad
  obtain ⟨b,c,a,ha,e⟩ := pos_last (by have := hp.pos; positivity : 0 < 2*p) ⟨a,b,c,e⟩
  have hlt : a^2 < 2*p := by have := square8 a; omega
  have hne : a^2 ≠ p := fun he => hp.prime.not_isSquare ⟨a,by rw [← he, pow_two]⟩
  have e' : (a:ℤ)^2+b^2+c^2=2*p := by exact_mod_cast (by omega : a^2+b^2+c^2=2*p)
  have hl : (a:ℤ)^2 < 2*p := by exact_mod_cast hlt
  have he : (a:ℤ)^2 ≠ p := by exact_mod_cast hne
  exact ⟨a,b,c,e',by have : 0 < (a:ℤ)^2 := (by positivity); omega, by omega, by omega⟩

lemma reflect {p : ℕ} (hp : p.Prime) (ho : Odd p) (k : ℕ) (hk01 : k=0 ∨ k=1) :
    ∃ x y z : ℕ, x^2+y^2+z^2=(k*p)^2+(k*p)^2+p^2 ∧ x ≠ k*p ∧ x ≠ p := by
  obtain ⟨a,b,c,e,h₁,h₂,h₃⟩ := vector hp ho
  let A := a^2-(p:ℤ)
  let B := a*(b+c)*k
  have choose : ∃ j : ℤ, j^2 = 1 ∧ (A*j+B).natAbs ≠ p := by
    by_cases h : (A*1+B).natAbs = p
    · refine ⟨-1, by decide, ?_⟩
      intro h'
      unfold A at *
      simp only [mul_one, mul_neg_one] at h h'
      omega
    · exact ⟨1,by decide,h⟩
  obtain ⟨j,hj,hjp⟩ := choose
  let d := a*j+b*k+c*k
  let X := a*d-(p:ℤ)*j
  let Y := b*d-(p:ℤ)*k
  let Z := c*d-(p:ℤ)*k
  have eX : X = A*j+B := by unfold X A B d; ring
  have en : X^2+Y^2+Z^2=((k:ℤ)*p)^2+(k*p:ℤ)^2+(p:ℤ)^2 := by
    unfold X Y Z d
    linear_combination (a*j+b*k+c*k)^2*e + (p:ℤ)^2*hj
  have en' : X.natAbs^2+Y.natAbs^2+Z.natAbs^2=(k*p)^2+(k*p)^2+p^2 := by
    apply Int.natCast_inj.mp
    push_cast [sq_abs]
    exact en
  refine ⟨X.natAbs,Y.natAbs,Z.natAbs,en',?_,by rw [eX]; exact hjp⟩
  intro h
  by_cases hk : k=0
  · have hx : X = 0 := by simp [hk] at h; exact h
    rw [eX,show B=0 by simp [B,hk],add_zero] at hx
    rcases mul_eq_zero.mp hx with h | h
    · exact h₃ h
    · simp [h] at hj
  · rw [eX, hk01.resolve_left hk, one_mul] at h
    exact hjp h

lemma unique_small {n t k : ℕ} (h : a n = 1) (ht : 0 < t)
    (hd : ¬16 ∣ n) (hk : k=0 ∨ k=1) (e : n=(k*t)^2+(k*t)^2+t^2) : n = 1 := by
  by_cases hle : t ≤ 2
  · have hn : n = 1 ∨ n = 3 ∨ n = 4 ∨ n = 12 := by
      have h' : t=1 ∨ t=2 := by omega
      rcases h' with rfl|rfl <;> rcases hk with rfl|rfl <;> norm_num at e <;> omega
    have hu (y z w i j l : ℕ) (hl : 0 < l) (he : i^2+j^2+l^2=n)
        (hp : P n 1 y z w) : False := by
      have heq := unique_rep h (v := (1,y,z,w)) hp (ternary hl he)
      simp at heq
    rcases hn with rfl|rfl|rfl|rfl
    · rfl
    · exact (hu 1 0 1 1 1 1 (by decide) (by decide)
        ⟨by decide,⟨1,by decide⟩,⟨13,by decide⟩,by decide⟩).elim
    · exact (hu 1 1 1 0 0 2 (by decide) (by decide)
        ⟨by decide,⟨1,by decide⟩,⟨13,by decide⟩,by decide⟩).elim
    · exact (hu 1 1 3 2 2 2 (by decide) (by decide)
        ⟨by decide,⟨1,by decide⟩,⟨13,by decide⟩,by decide⟩).elim
  have h4 : ¬4 ∣ t := by
    rintro ⟨s,rfl⟩
    exact hd ⟨(k*s)^2+(k*s)^2+s^2,by rw [e]; ring⟩
  obtain ⟨p,m,hp,ho,hm,rfl⟩ := odd_factor (lt_of_not_ge hle) h4
  obtain ⟨x,y,z,hs,hx,hx'⟩ := reflect hp ho k hk
  have hs' : (x*m)^2+(y*m)^2+(z*m)^2=n := by
    rw [e]
    linear_combination m^2 * hs
  rcases unique_coord h ht e.symm hs' with he | he
  · rw [← mul_assoc] at he
    exact (hx (Nat.eq_of_mul_eq_mul_right hm he)).elim
  · exact (hx' (Nat.eq_of_mul_eq_mul_right hm he)).elim

theorem easy {n : ℕ} (hn : 0 < n) (hd : ¬16 ∣ n) (h : ¬Hard n) :
    0 < a n ∧ (a n = 1 → n=1) := by
  have hgood : ¬∃ i j : ℕ, n = 4^i*(8*j+7) := by
    rintro ⟨i,j,rfl⟩
    unfold Hard at h
    match i with
    | 0 => omega
    | 1 => omega
    | i+2 => exact hd ⟨4^i*(8*j+7),by rw [pow_add];ring⟩
  obtain ⟨r,s,t,ht,e⟩ := pos_last hn (ThreeSquares.three_squares _ hgood)
  refine ⟨(Set.ncard_pos (finite_reps n)).mpr ⟨_,ternary ht e⟩,?_⟩
  intro h1
  obtain ⟨k,hk,he⟩ := unique_shape h1 ht e
  exact unique_small h1 ht hd hk he

end A282161
