import Proper
open Finset OMA.S_oeis_a268298
namespace A268298

def closePair (t M : ℕ) : Prop :=
  ∃ f g : ℕ, 1 < f ∧ 0 < g ∧ f*g=M ∧ 2*f < 3*(t*g) ∧ 2*(t*g) < 3*f

def crossing (t M : ℕ) : Prop :=
  ∃ x y : ℕ, x ∣ M ∧ y ∣ M ∧ 1 < x ∧ x^2 < t*M ∧ t*M < y^2 ∧ y < 20*x

lemma max_opposite {D l z : ℕ} (hz : z < D) (hc : cutoff D l < z) :
    l < 20*z := by
  rw [cutoff] at hc
  split_ifs at hc <;> omega

lemma cross_sign {x y z w t M : ℕ} (ho : Odd M) (ht : Odd t) (ht3 : 3 ∣ t)
    (h3 : ¬3 ∣ M) (hx : 1 < x) (hz : 1 < z) (hxy : x*y=M) (hzw : z*w=M)
    (hne : G (t*y) x * G (t*w) z < 0) :
    (x < t*y ∧ t*w < z) ∨ (z < t*w ∧ t*y < x) := by
  have aux {a b : ℕ} (ha : 1 < a) (hab : a*b=M) :
      (a < t*b ∧ 0 < G (t*b) a) ∨ (t*b < a ∧ G (t*b) a < 0) := by
    obtain ⟨ha',hb'⟩ := Nat.odd_mul.mp (hab.symm ▸ ho)
    have h0 := Nat.le_mul_of_pos_right t hb'.pos
    have h1 := Nat.le_of_dvd ht.pos ht3
    rcases lt_trichotomy a (t*b) with h|h|h
    · exact Or.inl ⟨h,G_odd_pos (ht.mul hb') ha' ha h⟩
    · exact (h3 (dvd_trans (show 3 ∣ a by rw [h];exact dvd_mul_of_dvd_left ht3 _) ⟨b,hab.symm⟩)).elim
    · right
      rw [G_swap]
      exact ⟨h,neg_neg_of_pos (G_odd_pos ha' (ht.mul hb') (by omega) h)⟩
  rcases aux hx hxy with h|h <;> rcases aux hz hzw with h'|h'
  · exact (not_lt_of_ge (mul_pos h.2 h'.2).le hne).elim
  · exact Or.inl ⟨h.1,h'.1⟩
  · exact Or.inr ⟨h'.1,h.1⟩
  · exact (not_lt_of_ge (mul_pos_of_neg_of_neg h.2 h'.2).le hne).elim

lemma cross_intro {x y z w t M : ℕ} (hx : 1 < x) (hz : 1 < z)
    (hxy : x*y=M) (hzw : z*w=M) (h1 : x < t*y) (h2 : t*w < z)
    (h3 : z < 20*x) : crossing t M := by
  refine ⟨x,z,⟨y,hxy.symm⟩,⟨w,hzw.symm⟩,hx,?_,?_,h3⟩
  · rw [← hxy];nlinarith [Nat.mul_lt_mul_of_pos_left h1 (by omega : 0 < x)]
  · rw [← hzw];nlinarith [Nat.mul_lt_mul_of_pos_left h2 (by omega : 0 < z)]

theorem odd_crossing {k M : ℕ} (hM : 1 < M) (ho : Odd M) (h3 : ¬3 ∣ M)
    (he : a (3^k*M)=1) : closePair (3^(k+1)) M ∨ crossing (3^(k+1)) M := by
  let t := 3^(k+1)
  have ht : 3 ≤ t := by dsimp [t];rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have ht3 : 3 ∣ t := dvd_pow_self _ (by omega)
  have hM3 : 3 ≤ M := by obtain ⟨v,hv⟩ := ho;omega
  let Z := fun z : ℕ × ℕ => min (t*z.2) z.1
  have h0 : (M,1) ∈ M.divisorsAntidiagonal :=
    Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _,by omega⟩
  obtain ⟨⟨f,g⟩,hj,hm⟩ := M.divisorsAntidiagonal.exists_max_image Z ⟨_,h0⟩
  have hfg : f*g=M := (Nat.mem_divisorsAntidiagonal.mp hj).1
  have hg : 0 < g := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hj)
  let D := min (t*g) f
  let l := max (t*g) f
  have hD : 3 ≤ D := (show 3 ≤ Z (M,1) by simp [Z,ht,hM3]).trans (hm _ h0)
  have hf : 1 < f := by dsimp [D] at hD;omega
  have hP : t*M = D*l := by
    rw [← hfg]
    unfold D l
    rcases le_total (t*g) f with h|h
    · rw [min_eq_left h,max_eq_right h];ring
    · rw [min_eq_right h,max_eq_left h];ring
  by_cases hl : 2*l < 3*D
  · left
    refine ⟨f,g,hf,hg,hfg,?_⟩
    change 2*f < 3*(t*g) ∧ 2*(t*g) < 3*f
    dsimp [D,l] at hl
    omega
  right
  obtain ⟨x,y,hx,hy,hxy,hn,hc⟩ := opposition h3 he hf hg hfg (rfl : min (t*g) f = D)
    hP hD (by omega)
  have hi : (x,y) ∈ M.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨hxy,by omega⟩
  have hz : Z (x,y) < D := by
    apply lt_of_le_of_ne (hm _ hi)
    intro hx'
    have hh : (x,y)=(f,g) := min_inj (by omega) ht3 h3 hi hj hx'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
    exact (not_lt_of_ge (mul_self_nonneg _)) hn
  have hu := max_opposite hz hc
  change max (t*g) f < 20*min (t*y) x at hu
  rcases cross_sign ho ((show Odd 3 by decide).pow) ht3 h3 hx hf hxy hfg hn with h|h
  · exact cross_intro hx hf hxy hfg h.1 h.2 (by omega)
  · apply cross_intro hf hx hfg hxy h.1 h.2
    have hu' : t*g < 20*(t*y) := by omega
    have hle : g < 20*y := (Nat.mul_lt_mul_left (by omega : 0 < t)).mp (by nlinarith)
    exact (Nat.mul_lt_mul_right hy).mp (by nlinarith [Nat.mul_lt_mul_of_pos_left hle (by omega : 0 < f)])
#print axioms odd_crossing
