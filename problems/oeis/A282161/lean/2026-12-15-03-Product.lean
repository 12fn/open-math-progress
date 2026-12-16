import Reduction

namespace A282161
open OMA.S_oeis_a282161
open scoped NumberTheorySymbols

def NoSmallInert (K : ℕ) : Prop := ∀ p : ℕ, Inert p → p^2 ≤ K → ¬p ∣ K

lemma root_test {K : ℕ} (h5 : K%5=1 ∨ K%5=4) (h8 : K%8=5 ∨ K%8=6)
    (h : ¬Blocked K) : RootUpToSquare K := by
  obtain ⟨q,g,rfl,hq⟩ := Nat.sq_mul_squarefree K
  have hj := symbol_one h5 h8
  have hg : g ≠ 0 := by intro e; simp [e] at h5
  rw [jacobiSym.mul_right' _ (pow_ne_zero _ hg) hq.ne_zero,jacobiSym.pow_right] at hj
  have hqj : J(-5 | q) = 1 := by
    rcases jacobiSym.trichotomy (-5) g with e|e|e
    · simp [e] at hj
    · simpa [e] using hj
    · simpa [e] using hj
  refine ⟨g,q,mul_comm _ _,?_⟩
  by_contra he
  obtain ⟨p,r,hpr⟩ := two_bad_primes hq hqj he
  exact h ⟨g,q,p,r,rfl,hq,hpr⟩

lemma not_blocked {K : ℕ} (hpos : 0 < K) (h : NoSmallInert K) : ¬Blocked K := by
  rintro ⟨g,q,p,r,hk,hq,hp,hr,_,hd⟩
  have hd' : p*r ∣ K := hk.symm ▸ dvd_mul_of_dvd_right hd _
  have hle := Nat.le_of_dvd hpos hd'
  rcases le_total p r with hpr|hrp
  · exact h p hp (by nlinarith) ((dvd_mul_right _ _).trans hd')
  · exact h r hr (by nlinarith) ((dvd_mul_left _ _).trans hd')

lemma pos_norm {K u w : ℕ} (h8 : K%8=5 ∨ K%8=6) (h : u^2+5*w^2=K) :
    0 < w := by
  by_contra! he
  have := square8 u
  simp [show w=0 by omega] at h
  omega

lemma wide_norm {K D : ℕ} (h5 : K%5=1 ∨ K%5=4)
    (hroot : RootUpToSquare K)
    (hwide : 5*(K/5).sqrt^2+4*D^2 ≤ K) :
    ∃ u w : ℕ, u^2+5*w^2=K ∧ 2*D ≤ u := by
  obtain ⟨u,w,he⟩ := norm_of_root h5 hroot
  have hw : w ≤ (K/5).sqrt := Nat.le_sqrt'.mpr (by omega)
  exact ⟨u,w,he,by nlinarith [Nat.pow_le_pow_left hw 2]⟩

lemma even_sum_norm {x y : ℕ} (h : 2 ∣ x^2+5*y^2) : x%2=y%2 := by
  have h1 : x^2%2=x%2 := by
    rw [Nat.pow_mod]; have := Nat.mod_lt x (by decide : 0<2)
    interval_cases x%2 <;> decide
  have h2 : y^2%2=y%2 := by
    rw [Nat.pow_mod]; have := Nat.mod_lt y (by decide : 0<2)
    interval_cases y%2 <;> decide
  omega

lemma parity {a b x y : ℕ} (hab : a%2=b%2) (hxy : x%2=y%2) :
    2 ∣ a*x+5*b*y ∧ 2 ∣ ((a:ℤ)*y-b*x).natAbs := by
  have hax : (a*x)%2=(b*y)%2 := by rw [Nat.mul_mod,hab,hxy,← Nat.mul_mod]
  have hay : (a*y)%2=(b*x)%2 := by rw [Nat.mul_mod,hab,← hxy,← Nat.mul_mod]
  have h' : (a:ℤ)*y-b*x=(↑(a*y:ℕ):ℤ)-↑(b*x:ℕ) := by push_cast; rfl
  rw [h',mul_assoc]
  omega

lemma product_norm {a b e m j D : ℕ} (he : e=1 ∨ e=2) (hm : a^2+5*b^2=e*m)
    (hwide : 4*D^2*e ≤ min (a^2) (5*b^2)*j)
    (h5 : (e*j)%5=1 ∨ (e*j)%5=4) (hroot : RootUpToSquare (e*j)) :
    ∃ u w : ℕ, u^2+5*w^2=m*j ∧ 2*D ≤ u := by
  obtain ⟨x,y,hn⟩ := norm_of_root h5 hroot
  have hd : e ∣ a*x+5*b*y ∧ e ∣ ((a:ℤ)*y-b*x).natAbs := by
    rcases he with rfl|rfl
    · simp
    exact parity (even_sum_norm ⟨m,hm⟩) (even_sum_norm ⟨j,hn⟩)
  obtain ⟨⟨u,hu⟩,⟨w,hw⟩⟩ := hd
  have hprod : (a*x+5*b*y)^2+5*((a:ℤ)*y-b*x).natAbs^2 =
      (a^2+5*b^2)*(x^2+5*y^2) := by
    apply Int.natCast_inj.mp
    push_cast [sq_abs]
    ring
  have hp : 0 < e := by omega
  refine ⟨u,w,?_,?_⟩
  · rw [hm,hn,hu,hw] at hprod
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp 2)
    linear_combination hprod
  · let l := min (a^2) (5*b^2)
    have h1 : l*x^2 ≤ a^2*x^2 := Nat.mul_le_mul_right _ (min_le_left _ _)
    have h2 : l*(5*y^2) ≤ 5*b^2*(5*y^2) := Nat.mul_le_mul_right _ (min_le_right _ _)
    have h3 : l*(x^2+5*y^2) ≤ (a*x+5*b*y)^2 := by
      nlinarith [show 0 ≤ a*x*b*y by positivity]
    rw [hn,hu] at h3
    have h4 : e^2*(2*D)^2 ≤ e^2*u^2 := by
      change 4*D^2*e ≤ l*j at hwide
      nlinarith [Nat.mul_le_mul_left e hwide]
    have h5' := Nat.le_of_mul_le_mul_left h4 (pow_pos hp 2)
    nlinarith

def FactorTest (K D : ℕ) : Prop :=
  ∃ a b e m j : ℕ, K=m*j ∧ (e=1 ∨ e=2) ∧ a^2+5*b^2=e*m ∧
    4*D^2*e ≤ min (a^2) (5*b^2)*j ∧
    ((e*j)%5=1 ∨ (e*j)%5=4) ∧ RootUpToSquare (e*j)

def Pass (n t D : ℕ) : Prop :=
  0 < t ∧ Pair t D ∧ ∃ K : ℕ, 5*t^4+D^2+K=5*n ∧ (K%8=5 ∨ K%8=6) ∧
    (((K%5=1 ∨ K%5=4) ∧ ¬Blocked K ∧ 5*(K/5).sqrt^2+4*D^2 ≤ K) ∨ FactorTest K D)

lemma pass_code {n t D : ℕ} (h : Pass n t D) :
    ∃ c ∈ codes n, (c.1,c.2.1.natAbs)=(t,D) := by
  obtain ⟨ht,hp,K,he,h8,hc⟩ := h
  have hgood : ∃ u w : ℕ, u^2+5*w^2=K ∧ 2*D ≤ u := by
    rcases hc with ⟨h5,hb,hw⟩|⟨a,b,e,m,j,rfl,he,hm,hw,h5,hr⟩
    · exact wide_norm h5 (root_test h5 h8 hb) hw
    · exact product_norm he hm hw h5 hr
  obtain ⟨u,w,hu,hb⟩ := hgood
  obtain ⟨d,hd⟩ := choose_sign ht hp (pos_norm h8 hu) hb (by rw [hu,he])
  have he' := hd.2.2.2.2.2.2
  unfold shift at he'
  have hd' : d.natAbs = D := Nat.mul_self_inj.mp (by rw [← sq, ← sq]; omega)
  exact ⟨(t,d,u,w),hd,by simp [hd']⟩

lemma pass_two {n t D t' D' : ℕ} (hh : Hard n) (h : Pass n t D) (h' : Pass n t' D')
    (hne : (t,D) ≠ (t',D')) : 1 < a n := by
  obtain ⟨v,hv,hv'⟩ := pass_code h
  obtain ⟨w,hw,hw'⟩ := pass_code h'
  rw [count_codes hh]
  exact (Set.one_lt_ncard (finite_codes hh)).mpr
    ⟨v,hv,w,hw,by rintro rfl; exact hne (hv'.symm.trans hw')⟩

theorem reduce_to_two (h : ∀ n ≥ 8388608, Hard n →
    ∃ t D t' D' : ℕ, Pass n t D ∧ Pass n t' D' ∧ (t,D) ≠ (t',D')) :
    ∀ n : ℕ, 0 < n → GoalAt n := by
  apply tail_iff.mpr
  intro n hn hh
  obtain ⟨_,_,_,_,hp,hp',hne⟩ := h n hn hh
  exact pass_two hh hp hp' hne
end A282161
