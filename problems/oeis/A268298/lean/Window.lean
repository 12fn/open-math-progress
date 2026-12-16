import Strip
open Finset OMA.S_oeis_a268298
namespace A268298

lemma ratio_exclude {k M f₀ g₀ D l : ℕ} (hM : 1 < M) (h3 : ¬3 ∣ M)
    (hd : 128 ≤ D) (hP : 3^(k+1)*M = D*l) (hl : 3*D ≤ 2*l)
    (hf : 1 < f₀) (he : f₀*g₀ = M) (htop : min (3^(k+1)*g₀) f₀ = D)
    (h : ∀ f g : ℕ, f*g=M → 1 < f →
      min (3^(k+1)*g) f ≤ D ∧
        (min (3^(k+1)*g) f = D ∨ 20*min (3^(k+1)*g) f ≤ l)) :
    a (3^k*M) ≠ 1 := by
  by_cases h1 : 9*D ≤ l
  · apply sparse hM h3
    intro f g ha hb
    rw [hP]
    nlinarith [Nat.pow_le_pow_left (h f g ha hb).1 2,Nat.mul_le_mul_left D h1]
  by_cases h2 : 5*D ≤ 2*l
  · apply factor_gap hM h3 (by omega : 2 ≤ D) hP h2 hf he htop
    intro f g ha hb
    rcases (h f g ha hb).2 with h|h
    · exact Or.inl h
    · exact Or.inr (by omega)
  apply wide_gap hM h3 hd hP hl (by omega) hf he htop
  intro f g ha hb
  rcases (h f g ha hb).2 with h|h
  · exact Or.inl h
  · exact Or.inr (by omega)

lemma pure_spaced {p k r j : ℕ} (hp : p.Prime) (hp20 : 20 ≤ p) (hj : j ≤ r)
    (f g : ℕ) (he : f*g=p^r) :
    min (3^(k+1)*g) f = min (3^(k+1)*p^(r-j)) (p^j) ∨
      20*min (3^(k+1)*g) f ≤ max (3^(k+1)*p^(r-j)) (p^j) := by
  obtain ⟨i,hi,hif⟩ := (Nat.dvd_prime_pow hp).mp (show f ∣ p^r from ⟨g,he.symm⟩)
  subst f
  have hp0 := hp.pos
  have hg : g=p^(r-i) := by
    apply Nat.mul_left_cancel (by positivity : 0 < p^i)
    rw [he,← pow_add,Nat.add_sub_of_le hi]
  subst g
  rcases lt_trichotomy i j with h|h|h
  · right
    apply le_trans _ (le_max_right _ _)
    calc
      _ ≤ p*p^i := Nat.mul_le_mul hp20 (min_le_right _ _)
      _ ≤ p^j := by rw [← pow_succ'];exact Nat.pow_le_pow_right hp0 h
  · rw [h];exact Or.inl rfl
  · right
    apply le_trans _ (le_max_left _ _)
    calc
      _ ≤ p*(3^(k+1)*p^(r-i)) := Nat.mul_le_mul hp20 (min_le_left _ _)
      _ ≤ _ := by
        rw [mul_left_comm,← pow_succ']
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp0 (by omega))

theorem pure_window {p k r : ℕ} (hp : p.Prime) (hp20 : 20 ≤ p)
    (hr : 3 ≤ r) (ha : a (3^k*p^r) = 1) :
    4*p ≤ 3^(k+1) ∧ ∃ b m : ℕ, r=b+2*m ∧ 2*3^(k+1)<3*p^b ∧ 2*p^b<3*3^(k+1) := by
  let t := 3^(k+1)
  have ht : 4*p ≤ t := by
    by_contra! hh
    exact prime_power_strip hp (by omega) (by omega) hh ha
  refine ⟨ht,?_⟩
  have hp0 := hp.pos
  have h3 : ¬3 ∣ p^r := fun hd => (by omega : p ≠ 3)
    ((hp.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow hd)).resolve_left (by decide)).symm
  let Z := fun i => min (t*p^(r-i)) (p^i)
  have h2 : 2 ∈ Icc 1 r := mem_Icc.mpr ⟨by decide,by omega⟩
  obtain ⟨j,hj,hmax⟩ := (Icc 1 r).exists_max_image Z ⟨2,h2⟩
  obtain ⟨hj0,hjr⟩ := mem_Icc.mp hj
  let l := max (t*p^(r-j)) (p^j)
  have hd : 128 ≤ Z j := by
    apply le_trans _ (hmax _ h2)
    have h1 : 20^2 ≤ p^2 := Nat.pow_le_pow_left hp20 _
    have h2' : p ≤ p^(r-2) := Nat.le_of_dvd (by positivity) (dvd_pow_self _ (by omega))
    exact le_min (by nlinarith) (by omega)
  have hP : t*p^r = Z j*l := by
    unfold Z l
    rcases le_total (t*p^(r-j)) (p^j) with h|h
    · rw [min_eq_left h,max_eq_right h,mul_assoc,← pow_add,Nat.sub_add_cancel hjr]
    · rw [min_eq_right h,max_eq_left h,mul_comm (p^j),mul_assoc,← pow_add,Nat.sub_add_cancel hjr]
  have hl : 2*l < 3*Z j := by
    by_contra! hb
    apply ratio_exclude (one_lt_pow₀ hp.one_lt (by omega : r ≠ 0)) h3 hd hP hb
      (one_lt_pow₀ hp.one_lt (by omega : j ≠ 0))
      (show p^j*p^(r-j) = p^r by rw [← pow_add,Nat.add_sub_of_le hjr]) rfl _ ha
    intro f g he hf
    refine ⟨?_,pure_spaced hp hp20 hjr f g he⟩
    obtain ⟨i,hi,hif⟩ := (Nat.dvd_prime_pow hp).mp (show f ∣ p^r from ⟨g,he.symm⟩)
    subst f
    have hi0 : 1 ≤ i := by
      by_contra! h;rw [show i=0 by omega,pow_zero] at hf;omega
    have hg : g=p^(r-i) := by
      apply Nat.mul_left_cancel (by positivity : 0 < p^i)
      rw [he,← pow_add,Nat.add_sub_of_le hi]
    rw [hg]
    exact hmax i (mem_Icc.mpr ⟨hi0,hi⟩)
  have h1 : 2*(t*p^(r-j)) < 3*p^j := by dsimp [l,Z] at hl;omega
  have h2' : 2*p^j < 3*(t*p^(r-j)) := by dsimp [l,Z] at hl;omega
  have hj' : r-j ≤ j := by
    by_contra! h
    have hle := Nat.pow_le_pow_right hp0 h.le
    have h0 : 0 < p^j := by positivity
    nlinarith
  refine ⟨j-(r-j),r-j,by omega,?_,?_⟩
  · apply (Nat.mul_lt_mul_right (by positivity : 0 < p^(r-j))).mp
    rw [mul_assoc,mul_assoc 3,← pow_add,Nat.sub_add_cancel hj']
    exact h1
  · apply (Nat.mul_lt_mul_right (by positivity : 0 < p^(r-j))).mp
    rw [mul_assoc,mul_assoc 3,← pow_add,Nat.sub_add_cancel hj']
    exact h2'

theorem pure_cubic {p k r : ℕ} (hp : p.Prime) (hp20 : 20 ≤ p) (hr : 0 < r)
    (hu : 3*3^(k+1) ≤ 2*p^3) : a (3^k*p^r) ≠ 1 := by
  intro ha
  by_cases hr' : 3 ≤ r
  · obtain ⟨ht,b,m,he,hb,hb'⟩ := pure_window hp hp20 hr' ha
    have hb2 : b < 3 := by
      by_contra! hn
      have hh := Nat.pow_le_pow_right hp.pos hn
      omega
    have hb0 : 2 ≤ b := by
      by_contra! hn
      have hh : p^b ≤ p := by simpa using Nat.pow_le_pow_right hp.pos (by omega : b ≤ 1)
      omega
    have hr2 : r = 2*(m+1) := by omega
    rw [hr2] at ha
    obtain ⟨v,hv,hv0,hvp,hd⟩ := pure_even_obstruction hp (by omega) (by omega)
      (by omega : 0 < m+1) ha
    have h1 := Nat.le_of_dvd (by omega : 0 < v+1) hd
    have h2 := Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ m+1)
    have h3 : p^2*p ≤ p^(m+1)*(v+1) := Nat.mul_le_mul h2 h1
    have h4 := Nat.mul_le_mul_right v h2
    nlinarith [Nat.mul_le_mul_left (p^2) h1]
  · interval_cases r
    · rw [pow_one] at ha;exact prime_cofactor hp (by omega) k ha
    · exact cofactor_prime_square hp (by omega) k ha
#print axioms pure_window
#print axioms pure_cubic
