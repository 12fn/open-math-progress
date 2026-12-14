
namespace Power
def F : ℕ → ℕ
  | 0 => 1
  | k+1 => F k * (10^(2^k)+1)

theorem positive (k : ℕ) : 0 < F k := by
  induction k with
  | zero => decide
  | succ k ih => rw [F]; positivity

theorem divides {j k : ℕ} (h : j < k) : 10^(2^j)+1 ∣ F k := by
  induction k, h using Nat.le_induction with
  | base => rw [F]; exact dvd_mul_left _ _
  | succ k _ ih => rw [F]; exact dvd_mul_of_dvd_left ih _

theorem order (k : ℕ) : 10^(2^k) ≡ 1 [MOD F k] := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [F, pow_succ, pow_mul]
    have hp := Nat.one_le_pow (2^k) 10 (by decide)
    have hd := (Nat.modEq_iff_dvd' hp).mp ih.symm
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mpr
    rw [show (10^(2^k))^2-1=(10^(2^k)-1)*(10^(2^k)+1) by
      generalize 10^(2^k) = x at *
      cases x with
      | zero => omega
      | succ x => rw [Nat.succ_sub_one, sq]; exact Nat.sub_eq_of_eq_add (by ring)]
    exact Nat.mul_dvd_mul hd (dvd_refl _)

theorem coprime_transfer {x y m : ℕ} (he : x ≡ y [MOD m]) (hc : y.Coprime m) :
    x.Coprime m := by
  apply Nat.coprime_of_dvd'
  intro k _ hk hm
  have := Nat.dvd_gcd ((he.dvd_iff hm).mp hk) hm
  rwa [hc.gcd_eq_one] at this

theorem coprime (k : ℕ) : (F k).Coprime 60 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [F]
    apply ih.mul_left
    have hm (t : ℕ) : 10^t ≡ 1 [MOD 60] ∨ 10^t ≡ 10 [MOD 60] ∨ 10^t ≡ 40 [MOD 60] := by
      induction t with
      | zero => exact .inl (by decide)
      | succ t ih =>
        rw [pow_succ]
        rcases ih with h | h | h
        · exact .inr (.inl ((h.mul_right 10).trans (by decide)))
        · exact .inr (.inr ((h.mul_right 10).trans (by decide)))
        · exact .inr (.inr ((h.mul_right 10).trans (by decide)))
    rcases hm (2^k) with h | h | h
    · have h1 := Nat.two_pow_pos k
      have hd : 2 ∣ 10^(2^k) := dvd_pow (by decide) h1.ne'
      have := (h.dvd_iff (by decide : 2 ∣ 60)).mp hd
      omega
    · exact coprime_transfer (h.add_right 1) (by decide)
    · exact coprime_transfer (h.add_right 1) (by decide)


theorem inverse {e : ℕ} (he : Odd e) :
    ∃ u, Odd u ∧ e*u ≡ 1 [MOD 2^e] := by
  have hx : e ≠ 0 := by rintro rfl; simp at he
  obtain ⟨z,hz,hz'⟩ := Nat.chineseRemainder ((Nat.coprime_two_right.mpr he).pow_right e) 0 1
  obtain ⟨u,rfl⟩ := Nat.dvd_of_mod_eq_zero (show z % e = 0 by simpa [Nat.ModEq] using hz)
  refine ⟨u, Nat.coprime_two_right.mp ?_, hz'⟩
  have hp := coprime_transfer hz' (Nat.coprime_one_left _)
  exact (hp.of_dvd_left (dvd_mul_left u e)).of_dvd_right (dvd_pow (dvd_refl 2) hx)

theorem residue {e u p : ℕ} (he : 0 < e) (hi : e*u ≡ 1 [MOD 2^e])
    (hp : p ≡ 10^u [MOD F e]) : p^e ≡ 10 [MOD F e] := by
  have heu : 1 ≤ e*u := by
    have hd : 2 ∣ 2^e := dvd_pow (dvd_refl _) he.ne'
    have hx := hi.of_dvd hd
    unfold Nat.ModEq at hx
    omega
  obtain ⟨r,hr⟩ := (Nat.modEq_iff_dvd' heu).mp hi.symm
  apply (hp.pow e).trans
  rw [← pow_mul, mul_comm u e, show e*u=2^e*r+1 by omega, pow_succ, pow_mul]
  simpa using ((order e).pow r).mul_right 10

theorem getprime {e u : ℕ} (N : ℕ) : ∃ p > N, p.Prime ∧
    p ≡ 59 [MOD 60] ∧ p ≡ 10^u [MOD F e] := by
  obtain ⟨z,hz,hz'⟩ := Nat.chineseRemainder (coprime e).symm 59 (10^u)
  have h1 := coprime_transfer hz (by decide)
  have h2 := coprime_transfer hz' (((coprime e).symm.of_dvd_left (by decide : 10 ∣ 60)).pow_left u)
  have hf := positive e
  obtain ⟨p,hp,hpr,he⟩ := Nat.forall_exists_prime_gt_and_modEq N (by positivity) (h1.mul_right h2)
  exact ⟨p,hp,hpr,(he.of_dvd (dvd_mul_right _ _)).trans hz,(he.of_dvd (dvd_mul_left _ _)).trans hz'⟩


theorem blocked {e u p i : ℕ} (hu : Odd u) (hp : p ≡ 10^u [MOD F e])
    (hi : 0 < i) (hle : i < e) : ∃ q, 1 < q ∧ q ∣ F e ∧ q ∣ p^i+1 := by
  obtain ⟨j,m,hm,hij⟩ := Nat.exists_eq_two_pow_mul_odd hi.ne'
  have hpos : m ≠ 0 := by rintro rfl; simp at hm
  have hj : j < e := by
    have hj' := Nat.lt_two_pow_self (n := j)
    have ht := Nat.le_mul_of_pos_right (2^j) (Nat.pos_of_ne_zero hpos)
    omega
  have hd := divides hj
  have hpos10 : 0 < 10^(2^j) := by positivity
  refine ⟨10^(2^j)+1, by omega, hd, ?_⟩
  apply (((hp.pow i).add_right 1).dvd_iff hd).mpr
  rw [← pow_mul, hij, show u*(2^j*m)=2^j*(u*m) by ring, pow_mul]
  simpa using (hu.mul hm).nat_add_dvd_pow_add_pow (10^(2^j)) 1

theorem exclude {e p n u : ℕ} (hn : 6 ≤ n) (hp : p.Prime) (hx : X (n-1) = p^e)
    (h3 : 3 ∣ X n) (hu : Odd u) (hi : e*u ≡ 1 [MOD 2^e])
    (hr : p ≡ 10^u [MOD F e]) : a n ≠ 0 := by
  intro hz
  have hrough : ∀ d, 1 < d → d < 3 → ¬ d ∣ X (n-1) := by
    intro d h h'
    rw [show d=2 by omega]
    unfold X
    omega
  obtain ⟨d,hd,hd',hdvd,hc⟩ := terminal_condition hn (by decide : 1 < 3) hn h3 hrough hz
  rw [hx] at hd' hdvd
  obtain ⟨i,hie,rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hi0 : 0 < i := Nat.pos_of_ne_zero (by rintro rfl; simp at hd)
  have hit := lt_of_le_of_ne hie (by rintro rfl; omega)
  obtain ⟨q,hq,hqf,hqd⟩ := blocked hu hr hi0 hit
  have h10 : 10 ≤ p^e := by unfold X at hx; omega
  have hf := (Nat.modEq_iff_dvd' h10).mp (residue (by omega) hi hr).symm
  have hq' : q ∣ X (n-2) := by
    rw [show X (n-2)=p^e-10 by unfold X at *; omega]
    exact hqf.trans hf
  have := Nat.dvd_gcd hqd hq'
  rw [hc.gcd_eq_one] at this
  have := Nat.eq_one_of_dvd_one this
  omega


theorem infinite_exclusions {e : ℕ} (he : Odd e) (N : ℕ) :
    ∃ n > N, n % 2 = 0 ∧ 3 ∣ X n ∧ (∃ p, p.Prime ∧ X (n-1) = p^e) ∧ a n ≠ 0 := by
  obtain ⟨u,hu,hi⟩ := inverse he
  obtain ⟨p,hp,hpr,h59,hr⟩ := getprime (e := e) (u := u) (10*N+60)
  have hd : 60 ∣ p+1 := by unfold Nat.ModEq at h59; omega
  have h60 : 60 ∣ p^e+1 := hd.trans (by simpa using he.nat_add_dvd_pow_add_pow p 1)
  have hpos : e ≠ 0 := by rintro rfl; simp at he
  have hlarge : p ≤ p^e := by simpa using Nat.pow_le_pow_right hpr.pos (show 1 ≤ e by omega)
  let n := (p^e+1)/10
  have hn : 6 ≤ n := by unfold n; omega
  have hx : X (n-1) = p^e := by unfold X n; omega
  have h3 : 3 ∣ X n := by unfold X n; omega
  exact ⟨n, by unfold n; omega, by unfold n; omega, h3, ⟨p,hpr,hx⟩,
    exclude hn hpr hx h3 hu hi hr⟩

end Power


