import Gap
open Finset OMA.S_oeis_a268298
namespace A268298

lemma F_two (d : ℕ) {e : ℕ} (he : 0 < e) :
    F d (2*e) = -(↑(d.choose (2*e-1)) : ℤ) := by
  have ho : Odd (2*e-1) := ⟨e-1,by omega⟩
  rw [F,ho.neg_one_pow,neg_one_mul]

lemma F_upper (d e : ℕ) : F d e ≤ (d.choose (e-1) : ℤ) := by
  have he : |F d e| = (d.choose (e-1) : ℤ) := by simp [F,abs_mul]
  exact (le_abs_self _).trans_eq he

lemma even_start {l f : ℕ} (hf : 0 < f) (hl : 5*f ≤ l) :
    G (2*l) f + G l (2*f) < 0 := by
  have h : 2*(2*l).choose (f-1) ≤ l.choose (2*f-1) := by
    have hh := last_term (by omega : 2 ≤ 2*f) (by omega : 5*(2*f) ≤ 2*l)
    rw [Nat.mul_div_cancel_left f (by decide : 0 < 2),
      mag_prod hf (show 2*f*l=f*(2*l) by ring),mag_prod (by omega : 0 < 2*f) rfl] at hh
    exact hh
  have hp := Nat.choose_pos (by omega : f-1 ≤ 2*l)
  have hu := F_upper (2*l) f
  have h1 : F f (2*l) = 0 := by simp [F,Nat.choose_eq_zero_of_lt (by omega : f < 2*l-1)]
  have h2 : F (2*f) l = 0 := by simp [F,Nat.choose_eq_zero_of_lt (by omega : 2*f < l-1)]
  rw [G,G,B,B,h1,h2,F_two l hf, if_neg (by omega : 2*l ≠ 1),
    if_neg (by omega : 2*f ≠ 1),if_neg (by omega : l ≠ 1)]
  split <;> omega

lemma even_neg {d e : ℕ} (hd : 1 < d) (he : 0 < e)
    (h : Odd d ∨ 2*e < d-1) : G d (2*e) ≤ 0 := by
  have hf : 0 ≤ F (2*e) d := by
    rcases h with h|h
    · rw [F_odd _ h];positivity
    · simp [F,Nat.choose_eq_zero_of_lt h]
  rw [G,B,F_two d he,if_neg (by omega : 2*e ≠ 1),if_neg hd.ne']
  omega

lemma even_block_neg {t f g r : ℕ} (ht : Odd t) (ht3 : 3 ≤ t)
    (hf : 0 < f) (hg : Odd g) (hl : 5*f ≤ t*g*2^r)
    (h : f*g*2^(r+1) < 4*t) :
    ∑ j ∈ range (r+1+1), G (t*g*2^(r+1-j)) (f*2^j) < 0 := by
  rw [sum_range_succ',sum_range_succ']
  simp only [Nat.sub_zero,Nat.add_sub_cancel,zero_add,pow_zero,mul_one,pow_one]
  rw [show t*g*2^(r+1)=2*(t*g*2^r) by ring,mul_comm f 2,add_assoc,add_comm (G _ (2*f))]
  apply add_neg_of_nonpos_of_neg _ (even_start hf hl)
  apply sum_nonpos
  intro j hj
  have hj' := mem_range.mp hj
  have hg0 := hg.pos
  have ht0 := ht.pos
  rw [show f*2^(j+1+1)=2*(f*2^(j+1)) by ring]
  have hd : t ≤ t*g*2^(r+1-(j+1+1)) := (Nat.le_mul_of_pos_right _ hg0).trans
    (Nat.le_mul_of_pos_right _ (by positivity))
  apply even_neg (by omega) (by positivity)
  by_cases hz : r+1-(j+1+1)=0
  · left;rw [hz,pow_zero,mul_one];exact ht.mul hg
  right
  have hd' : 2*t ≤ t*g*2^(r+1-(j+1+1)) := by
    rw [mul_comm 2]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hg0)
      (show 2^1 ≤ 2^(r+1-(j+1+1)) from Nat.pow_le_pow_right (by decide) (by omega))
  have hu : f*2^(j+1+1+1) ≤ f*g*2^(r+1) := by
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hg0)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have he : 2*(f*2^(j+1)) < 2*t := by
    rw [show f*2^(j+1+1+1)=2*(2*(f*2^(j+1))) by ring] at hu
    omega
  omega

lemma even_reduce {k L r : ℕ} (hL : Odd L) (h3 : ¬3 ∣ L*2^(r+1))
    (h : ∀ f g : ℕ, f*g=L → 0 < f → Odd g →
      ∑ j ∈ range (r+1+1), G (3^(k+1)*g*2^(r+1-j)) (f*2^j) < 0) :
    a (3^k*(L*2^(r+1))) < 1 := by
  have hL0 := hL.pos
  apply sub_neg.mp
  rw [residual (by positivity) h3, sum_prime_factor Nat.prime_two
    (Nat.coprime_two_right.mpr hL) _ (fun f g => G (3^(k+1)*g) f)]
  apply sum_neg
  · intro z hz
    have he := (Nat.mem_divisorsAntidiagonal.mp hz).1
    have hf := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
    have hg := (Nat.odd_mul.mp (he.symm ▸ hL : Odd (z.1*z.2))).2
    simp_rw [← mul_assoc (3^(k+1))]
    exact h z.1 z.2 he hf hg
  · exact ⟨(L,1),Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _,hL0.ne'⟩⟩

theorem even_high {k L r : ℕ} (hL : Odd L) (h3 : ¬3 ∣ L*2^(r+1))
    (hl : 5*L ≤ 3^(k+1)*2^r) (h : L*2^(r+1) ≤ 4*3^(k+1)) :
    a (3^k*(L*2^(r+1))) < 1 := by
  have ht : 3 ≤ 3^(k+1) := by rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have hu : L*2^(r+1) < 4*3^(k+1) := by
    apply lt_of_le_of_ne h
    intro hh
    exact h3 (hh.symm ▸ dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega : k+1 ≠ 0)) 4)
  apply even_reduce hL h3
  intro f g he hf hg
  apply even_block_neg ((show Odd 3 by decide).pow) ht hf hg _ (by rwa [he])
  have hh := (Nat.le_mul_of_pos_right f hg.pos).trans_eq he
  exact (Nat.mul_le_mul_left 5 hh).trans (hl.trans
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hg.pos)))

theorem high_four {k M : ℕ} (hM : 0 < M) (h3 : ¬3 ∣ M) (hd : 4 ∣ M)
    (h : 5*M ≤ 8*3^(k+1)) : a (3^k*M) < 1 := by
  obtain ⟨u,hu⟩ := hd
  have hu0 : 0 < u := by omega
  obtain ⟨r,L,ho,hr⟩ := Nat.exists_eq_two_pow_mul_odd hu0.ne'
  have he : M = L*2^(r+1+1) := by rw [hu,hr];ring
  rw [he] at h3 h ⊢
  apply even_high ho h3 _ (by omega)
  have h1 := Nat.le_mul_of_pos_right L (by positivity : 0 < 2^r)
  have h2 := Nat.le_mul_of_pos_right (3^(k+1)) (by positivity : 0 < 2^r)
  rw [show L*2^(r+1+1)=4*(L*2^r) by ring] at h
  rw [pow_succ 2,← mul_assoc]
  omega

theorem high_eight {k M : ℕ} (hM : 0 < M) (h3 : ¬3 ∣ M) (hd : 8 ∣ M)
    (h : M ≤ 4*3^(k+1)) : a (3^k*M) < 1 := by
  obtain ⟨u,hu⟩ := hd
  have hu0 : 0 < u := by omega
  obtain ⟨r,L,ho,hr⟩ := Nat.exists_eq_two_pow_mul_odd hu0.ne'
  have he : M = L*2^(r+2+1) := by rw [hu,hr];ring
  rw [he] at h3 h ⊢
  apply even_high ho h3 _ h
  have h1 := Nat.le_mul_of_pos_right L (by positivity : 0 < 2^r)
  have h2 := Nat.le_mul_of_pos_right (3^(k+1)) (by positivity : 0 < 2^r)
  rw [show L*2^(r+2+1)=8*(L*2^r) by ring] at h
  rw [pow_add 2,← mul_assoc]
  omega

lemma middle_odd {x y : ℕ} (hx : 3 ≤ x) (ho : Odd x) (ho' : Odd y)
    (hy : x < y) (hu : y < 2*x) :
    G (2*x) y + G x (2*y) < 0 := by
  have hh : (2*x).choose (y-1) + 1 < (2*y).choose (x-1) := by
    by_cases h : 5 ≤ x
    · have hb := middle_gap h hy (by omega)
      unfold U at hb
      nlinarith
    have he : x=3 := by obtain ⟨v,hv⟩ := ho;omega
    have hf : y=5 := by obtain ⟨v,hv⟩ := ho';omega
    rw [he,hf];decide
  have hg : F y (2*x) ≥ -1 := by
    rw [F_two y (by omega)]
    rcases lt_or_eq_of_le (by omega : y ≤ 2*x-1) with hz|hz
    · simp [Nat.choose_eq_zero_of_lt hz]
    · simp [hz]
  rw [G,G,B,B,F_odd _ ho',F_odd _ ho,F_two x (by omega),
    if_neg (by omega : 2*x ≠ 1),if_neg (by omega : 2*y ≠ 1),
    if_neg (by omega : x ≠ 1),if_neg (by omega : y ≠ 1)]
  omega

theorem twice_middle {k L : ℕ} (ho : Odd L) (h3 : ¬3 ∣ L*2)
    (h : 3^(k+1) < L) (h' : L < 2*3^(k+1)) : a (3^k*(L*2)) < 1 := by
  have ht : 3 ≤ 3^(k+1) := by rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  apply even_reduce (r := 0) ho h3
  intro f g he hf hg
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.sub_zero,Nat.sub_self,pow_zero,
    pow_one,mul_one,mul_comm f 2,mul_comm (3^(k+1)*g) 2]
  by_cases h1 : g = 1
  · rw [h1,mul_one] at he
    rw [he,h1,mul_one]
    exact middle_odd ht ((show Odd 3 by decide).pow) ho h h'
  have hg0 := hg.pos
  have hn : g ≠ 3 := by
    intro hq
    apply h3
    rw [← he,hq]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hg5 : 5 ≤ g := by obtain ⟨v,hv⟩ := hg;omega
  apply even_start hf
  nlinarith
#print axioms twice_middle
#print axioms high_four
#print axioms high_eight
