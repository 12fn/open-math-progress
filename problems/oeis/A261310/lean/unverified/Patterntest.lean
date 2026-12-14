import Double

open OMA.S_oeis_a261310
namespace ZeroSpacing.Power

def pattern : List ℕ → ℕ → ℕ → Prop
  | [], _, n => n=1
  | e::l, B, n => ∃ p v, p.Prime ∧ B < p ∧ v < p ∧ pattern l B v ∧ n=p^e*v

structure Weighted (E u W n : ℕ) : Prop where
  total : n ≡ (10^u)^W [MOD F E]
  parts : ∀ d, d ∣ n → ∃ i ≤ W, d ≡ (10^u)^i [MOD F E] ∧
    (i=0 → d=1) ∧ (i=W → d=n)

variable {E u W V n m p b B : ℕ}

theorem Weighted.unit (E u : ℕ) : Weighted E u 0 1 := by
  constructor
  · simp; rfl
  · intro d hd
    obtain rfl := Nat.eq_one_of_dvd_one hd
    exact ⟨0,le_rfl,by simp; rfl,by simp⟩

theorem Weighted.times (hn : Weighted E u W n) (hm : Weighted E u V m) :
    Weighted E u (W+V) (n*m) := by
  constructor
  · rw [pow_add]; exact hn.total.mul hm.total
  · intro d hd
    obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨i,hi,h1,h2,h3⟩ := hn.parts _ hx
    obtain ⟨j,hj,h4,h5,h6⟩ := hm.parts _ hy
    refine ⟨i+j,by omega,by rw [pow_add]; exact h1.mul h4,?_,?_⟩
    · intro he; rw [h2 (by omega),h5 (by omega),one_mul]
    · intro he; rw [h3 (by omega),h6 (by omega)]

theorem Weighted.power {a : ℕ} (hp : p.Prime) (ha : 0 < a) (b : ℕ)
    (hc : p ≡ (10^u)^a [MOD F E]) : Weighted E u (a*b) (p^b) := by
  constructor
  · rw [pow_mul]; exact hc.pow _
  · intro d hd
    obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
    refine ⟨a*j,Nat.mul_le_mul_left _ hj, by rw [pow_mul]; exact hc.pow _,?_,?_⟩
    · intro he; rw [show j=0 from (Nat.eq_of_mul_eq_mul_left ha (he.trans (Nat.mul_zero a).symm)),pow_zero]
    · intro he; rw [Nat.eq_of_mul_eq_mul_left ha he]


theorem auxiliary_prime (E u B : ℕ) : ∃ p > B, p.Prime ∧
    p ≡ 1 [MOD 60] ∧ p ≡ (10^u)^2 [MOD F E] := by
  obtain ⟨z,hz,hz'⟩ := Nat.chineseRemainder (coprime E).symm 1 ((10^u)^2)
  have h1 := coprime_transfer hz (Nat.coprime_one_left _)
  have h2 := coprime_transfer hz'
    ((((coprime E).symm.of_dvd_left (by decide : 10 ∣ 60)).pow_left u).pow_left 2)
  have hf := positive E
  obtain ⟨p,hp,hpr,he⟩ := Nat.forall_exists_prime_gt_and_modEq B (by positivity) (h1.mul_right h2)
  exact ⟨p,hp,hpr,(he.of_dvd (dvd_mul_right _ _)).trans hz,(he.of_dvd (dvd_mul_left _ _)).trans hz'⟩

theorem pattern_tail (l : List ℕ) (E u B : ℕ) :
    ∃ n, pattern l B n ∧ Weighted E u (2*l.sum) n ∧ n ≡ 1 [MOD 60] := by
  induction l with
  | nil => exact ⟨1,rfl,by simpa using Weighted.unit E u,Nat.ModEq.refl _⟩
  | cons e l ih =>
    obtain ⟨v,hv,hw,h1⟩ := ih
    obtain ⟨p,hp,hpr,h2,h3⟩ := auxiliary_prime E u (B+v)
    refine ⟨p^e*v,⟨p,v,hpr,by omega,by omega,hv,rfl⟩,?_,?_⟩
    · rw [List.sum_cons,Nat.mul_add]
      exact (Weighted.power hpr (by decide : 0 < 2) e h3).times hw
    · simpa using (h2.pow e).mul h1

theorem weighted_exclusion {e N : ℕ} (he : 0 < e) (hu : Odd u) (hi : e*u ≡ 1 [MOD 2^e])
    (hw : Weighted e u e N) (hn : 6 ≤ n) (hx : X (n-1) = N)
    (h3 : 3 ∣ X n) : a n ≠ 0 := by
  intro hz
  have hrough : ∀ d, 1 < d → d < 3 → ¬ d ∣ X (n-1) := by
    intro d h h'
    rw [show d=2 by omega]
    unfold X
    omega
  obtain ⟨d,hd,hd',hdvd,hc⟩ := terminal_condition hn (by decide : 1 < 3) hn h3 hrough hz
  rw [hx] at hd' hdvd
  obtain ⟨i,hle,hp,h0,hN⟩ := hw.parts _ hdvd
  have hit : i < e := by omega
  obtain ⟨q,hq,hqf,hqd⟩ := blocked (e := e) hu (Nat.ModEq.refl (10^u)) (by omega : 0 < i) hit
  have hd1 := ((hp.add_right 1).dvd_iff hqf).mpr hqd
  have h10 : 10 ≤ N := by unfold X at hx; omega
  have hf := (Nat.modEq_iff_dvd' h10).mp
    (hw.total.trans (residue he hi (Nat.ModEq.refl (10^u)))).symm
  have hq' : q ∣ X (n-2) := by
    rw [show X (n-2)=N-10 by unfold X at *; omega]
    exact hqf.trans hf
  have := Nat.dvd_gcd hd1 hq'
  rw [hc.gcd_eq_one] at this
  have := Nat.eq_one_of_dvd_one this
  omega


theorem patterned {e : ℕ} (he : Odd e) (l : List ℕ) (B : ℕ) :
    ∃ n > B, n % 2 = 0 ∧ 3 ∣ X n ∧ pattern (e::l) B (X (n-1)) ∧ a n ≠ 0 := by
  let E := e + 2*l.sum
  have hoe : Odd E := by
    obtain ⟨m,hm⟩ := he
    exact ⟨m+l.sum,by unfold E; omega⟩
  obtain ⟨u,hu,hi⟩ := inverse hoe
  obtain ⟨v,hv,hw,hm⟩ := pattern_tail l E u B
  obtain ⟨p,hp,hpr,h59,hr⟩ := getprime (e := E) (u := u) (10*B+60+v)
  have hd : 60 ∣ p+1 := by unfold Nat.ModEq at h59; omega
  have hd' : 60 ∣ p^e+1 := hd.trans (by simpa using he.nat_add_dvd_pow_add_pow p 1)
  have hne : e ≠ 0 := by rintro rfl; simp at he
  let N := p^e*v
  have hnv : 0 < v := by unfold Nat.ModEq at hm; omega
  have hpe : p ≤ p^e := by simpa using Nat.pow_le_pow_right hpr.pos (show 1 ≤ e by omega)
  have hN : p ≤ N := hpe.trans (Nat.le_mul_of_pos_right _ hnv)
  have hn60 : 60 ∣ N+1 := by
    have hm' : N+1 ≡ p^e+1 [MOD 60] := by
      simpa [N] using (hm.mul_left (p^e)).add_right 1
    exact (hm'.dvd_iff (dvd_refl _)).mpr hd'
  have hw' : Weighted E u E N := by
    have heq : p ≡ (10^u)^1 [MOD F E] := by rw [pow_one]; exact hr
    have he' := (Weighted.power hpr (by decide : 0 < 1) e heq).times hw
    rwa [one_mul] at he'
  let n := (N+1)/10
  have hn : 6 ≤ n := by unfold n; omega
  have hx : X (n-1) = N := by unfold X n; omega
  have h3 : 3 ∣ X n := by unfold X n; omega
  refine ⟨n,by unfold n; omega,by unfold n; omega,h3,?_,
    weighted_exclusion (by unfold E; omega) hu hi hw' hn hx h3⟩
  rw [hx]
  exact ⟨p,v,hpr,by omega,by omega,hv,rfl⟩

end ZeroSpacing.Power


#print axioms ZeroSpacing.Power.patterned
