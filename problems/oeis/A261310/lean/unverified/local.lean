
theorem smaller {t : ℕ} (ht : 1 ≤ t) : a t < X t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    by_cases hz : a t = 0
    · rw [reset ht hz]; unfold X; omega
    · have := step ht (Nat.pos_of_ne_zero hz)
      unfold X at *
      omega

theorem terminal_big {n p : ℕ} (hn : 6 ≤ n) (hp : 1 < p) (hl : 2*p ≤ n)
    (hd : p ∣ X n) (hrough : ∀ d, 1 < d → d < p → ¬ d ∣ X (n-1))
    (hz : a n = 0) : 1 < a (n-1) := by
  by_contra! hsmall
  have back (j : ℕ) (hj : 1 ≤ j) (hjp : j ≤ p) : a (n-j) = j := by
    induction j, hj using Nat.le_induction with
    | base =>
      by_contra hne
      have h0 : a (n-1) = 0 := by omega
      have := reset (by omega) h0
      rw [show n-1+1=n by omega, hz] at this
      unfold X at this
      omega
    | succ j hj ih =>
      specialize ih (by omega)
      let t := n-(j+1)
      have ht : 1 ≤ t := by unfold t; omega
      have hnext : a (t+1) = j := by rw [show t+1=n-j by unfold t; omega, ih]
      have hv : 0 < a t := by
        by_contra! he
        have := reset ht (by omega)
        unfold X t at *
        omega
      let z := (a t).gcd (X t)
      have he : a (t+1) + z = a t := step ht hv
      rw [hnext] at he
      have hpz : 0 < z := Nat.gcd_pos_of_pos_left _ hv
      have hjz : z ∣ j := (Nat.dvd_add_iff_left (dvd_refl z)).mpr
        (by rw [he]; exact Nat.gcd_dvd_left _ _)
      have hzj := Nat.le_of_dvd hj hjz
      have hdz : z ∣ X (n-1) := by
        rw [show X (n-1) = X t + 10*j by unfold X t; omega]
        exact dvd_add (Nat.gcd_dvd_right _ _) (dvd_mul_of_dvd_right hjz 10)
      have heq : z = 1 := by
        by_contra hneq
        exact hrough z (by omega) (by omega) hdz
      change a t = _
      omega
  have hb := back p (by omega) le_rfl
  have h1 := back (p-1) (by omega) (by omega)
  have hh := step (t := n-p) (by omega) (by omega)
  rw [show n-p+1=n-(p-1) by omega, hb, h1] at hh
  have hd' : p ∣ X (n-p) := by
    rw [show X (n-p) = X n - 10*p by unfold X; omega]
    exact Nat.dvd_sub hd (dvd_mul_left _ _)
  rw [Nat.gcd_eq_left hd'] at hh
  omega

theorem terminal_condition {n p : ℕ} (hn : 6 ≤ n) (hp : 1 < p) (hl : 2*p ≤ n)
    (hd : p ∣ X n) (hrough : ∀ d, 1 < d → d < p → ¬ d ∣ X (n-1))
    (hz : a n = 0) :
    ∃ d, 1 < d ∧ d < X (n-1) ∧ d ∣ X (n-1) ∧ (d+1).Coprime (X (n-2)) := by
  have hd1 := terminal_big hn hp hl hd hrough hz
  have hs := step (t := n-1) (by omega) (by omega)
  rw [show n-1+1=n by omega, hz, zero_add] at hs
  have hdd : a (n-1) ∣ X (n-1) := by rw [← hs]; exact Nat.gcd_dvd_right _ _
  refine ⟨a (n-1), hd1, smaller (by omega), hdd, ?_⟩
  have hv : 0 < a (n-2) := by
    by_contra! hneg
    have hh := reset (t := n-2) (by omega) (by omega)
    rw [show n-2+1=n-1 by omega] at hh
    rw [hh] at hdd
    have h10 : X (n-2) ∣ 10 := by
      rw [show X (n-1) = X (n-2) + 10 by unfold X; omega] at hdd
      exact (Nat.dvd_add_iff_right (dvd_refl _)).mpr hdd
    have := Nat.le_of_dvd (by decide : 0 < 10) h10
    unfold X at this
    omega
  let z := (a (n-2)).gcd (X (n-2))
  have he : a (n-2+1) + z = a (n-2) := step (by omega) hv
  rw [show n-2+1=n-1 by omega] at he
  have hd' : z ∣ a (n-1) := (Nat.dvd_add_iff_left (dvd_refl z)).mpr
    (by rw [he]; exact Nat.gcd_dvd_left _ _)
  have hx := hd'.trans hdd
  have hz' : z ∣ X (n-2) := Nat.gcd_dvd_right _ _
  have h10 : z ∣ 10 := by
    have := Nat.dvd_sub hx hz'
    rwa [show X (n-1)-X (n-2)=10 by unfold X; omega] at this
  have h9 := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left h10 (n-2))).mpr hz'
  have h1 : z = 1 := Nat.eq_one_of_dvd_one (Nat.dvd_sub h10 h9)
  rw [h1] at he
  rw [he]
  exact h1

theorem exclude_residue (m : ℕ) (hp : (9660*m+1103).Prime) :
    a (12558*m+1434) ≠ 0 := by
  let n := 12558*m+1434
  let q := 9660*m+1103
  have hn : 6 ≤ n := by unfold n; omega
  have h3 : 3 ∣ X n := by unfold X n; omega
  have h13 : Nat.Prime 13 := by decide
  have hq : Nat.Prime q := hp
  have hx : X (n-1) = 13*q := by unfold X n q; omega
  have h7 : 7 ∣ X (n-2) := by unfold X n; omega
  have h23 : 23 ∣ X (n-2) := by unfold X n; omega
  intro hz
  have hrough : ∀ d, 1 < d → d < 3 → ¬ d ∣ X (n-1) := by
    intro d h h'
    rw [show d=2 by omega]
    unfold X
    omega
  obtain ⟨d, hd, hd', hdvd, hc⟩ := terminal_condition hn (by decide : 1 < 3) hn h3 hrough hz
  rw [hx] at hdvd hd'
  obtain ⟨x,y,hdx,hdy,hxy⟩ := Nat.dvd_mul.mp hdvd
  have hcases : d = 13 ∨ d = q := by
    rcases (Nat.dvd_prime h13).mp hdx with rfl|rfl <;>
      rcases (Nat.dvd_prime hq).mp hdy with rfl|rfl <;> omega
  rcases hcases with rfl | rfl
  · have := Nat.dvd_gcd (show 7 ∣ 13+1 by decide) h7
    rw [hc.gcd_eq_one] at this
    omega
  · have := Nat.dvd_gcd (show 23 ∣ q+1 by unfold q; omega) h23
    rw [hc.gcd_eq_one] at this
    omega


theorem arbitrarily_large_exclusions (N : ℕ) :
    ∃ n > N, n % 2 = 0 ∧ ¬ (X n).Prime ∧ ¬ (X (n-1)).Prime ∧ a n ≠ 0 := by
  obtain ⟨q,hq,hp,he⟩ := Nat.forall_exists_prime_gt_and_modEq N
    (by decide : 9660 ≠ 0) (by decide : Nat.Coprime 1103 9660)
  unfold Nat.ModEq at he
  let m := q / 9660
  have hm : q = 9660*m+1103 := by unfold m; omega
  refine ⟨12558*m+1434, by omega, by omega, ?_, ?_, exclude_residue m (hm ▸ hp)⟩
  · intro h
    have h3 : 3 ∣ X (12558*m+1434) := by unfold X; omega
    have := (Nat.dvd_prime h).mp h3
    unfold X at *
    omega
  · intro h
    have h13 : 13 ∣ X (12558*m+1434-1) := by unfold X; omega
    have := ((Nat.dvd_prime h).mp h13).resolve_left (by decide)
    clear * - this
    change 13 = 10 * (12558 * m + 1434 - 1) + 9 at this
    omega


