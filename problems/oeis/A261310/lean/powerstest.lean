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


#print axioms ZeroSpacing.Power.infinite_exclusions
