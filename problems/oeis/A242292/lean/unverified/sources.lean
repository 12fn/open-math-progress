theorem modulus_structure {n k p D T : ℕ} (hk : 0 < k) (hkn : k < n)
    (hpk : p ∣ 2^k - k) (hpn : p ∣ 2^n - n)
    (hN : n ≤ T*D) (hD : 3 ≤ D)
    (hlarge : 2^D*n^T < p) :
    (¬ ∃ j : ℕ, n = 2^j) ∧ Related n k := by
  have hn := hk.trans hkn
  have hT : 0 < T := Nat.pos_of_mul_pos_right (hn.trans_le hN)
  have hD0 : 0 < D := by omega
  by_cases hsmall : k < D
  · exfalso
    apply hlarge.not_ge
    calc
      p ≤ 2^k - k := Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hpk
      _ ≤ 2^k := Nat.sub_le _ _
      _ ≤ 2^D := Nat.pow_le_pow_right (by decide) hsmall.le
      _ ≤ _ := Nat.le_mul_of_pos_right _ (pow_pos hn T)
  have hkd := le_of_not_gt hsmall
  obtain ⟨a,b,e,ha,haT,hb,hbT,he,hr⟩ := short_relation hkd hkn hD0 hN
  have hka : k^a ≤ n^T :=
    (Nat.pow_le_pow_left hkn.le a).trans (Nat.pow_le_pow_right hn haT)
  have hnb : n^b ≤ n^T := Nat.pow_le_pow_right hn hbT
  have hu : n^T < p := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^D)).trans_lt hlarge
  have hw := Nat.pow_le_pow_right (by decide : 0 < 2) he.le
  have hk3 := hD.trans hkd
  have hneg : ∀ d, b*n = a*k+d → n^b ≠ 2^d*k^a := fun _ => negative_shift_ne hk3 hkn hb
  rcases hr with hr|hr
  · have hh := (shift_mod (pow_congr hpk) (pow_congr hpn) hr).eq_of_lt_of_lt
      (hka.trans_lt hu) ((Nat.mul_le_mul hw hnb).trans_lt hlarge)
    rcases Nat.eq_zero_or_pos e with rfl|he'
    · exact (hneg 0 (by omega) (by simpa using hh.symm)).elim
    have hrel : Related n k := ⟨hk3,hkn,a,b,e,ha,hb,he',hr,hh⟩
    exact ⟨no_power_two hrel hlarge hkd hN hpk hpn, hrel⟩
  · exact (hneg e hr ((shift_mod (pow_congr hpn) (pow_congr hpk) hr).eq_of_lt_of_lt
      (hnb.trans_lt hu) ((Nat.mul_le_mul hw hka).trans_lt hlarge))).elim



def overlap (n k : ℕ) := Nat.gcd (2^n-n) (2^k-k)

theorem overlap_pos (n k : ℕ) : 0 < overlap n k :=
  Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt Nat.lt_two_pow_self)

def hugeOverlaps (n B : ℕ) := (Ico 1 n).filter fun k => B < overlap n k

theorem total_huge (hc : okRelations = true) {n T D : ℕ} (hn : 0 < n)
    (hN : n ≤ T*D) (hD : 3 ≤ D) :
    ∏ k ∈ hugeOverlaps n (2^D*n^T), overlap n k ≤ 2^(n/2) := by
  let S := hugeOverlaps n (2^D*n^T)
  have hrel : ∀ k ∈ S, (¬ ∃ j : ℕ, n = 2^j) ∧ Related n k := by
    intro k hk
    obtain ⟨hx,hg⟩ := mem_filter.mp hk
    obtain ⟨h0,h1⟩ := mem_Ico.mp hx
    exact modulus_structure h0 h1 (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _) hN hD hg
  have hsum : 2 * ∑ k ∈ S, k ≤ n := by
    rcases S.eq_empty_or_nonempty with h|⟨i,hi⟩
    · simp [h]
    · exact sum_bound hc hn (hrel i hi).1 (fun k hk => (hrel k hk).2)
  calc
    _ ≤ ∏ k ∈ S, 2^k := prod_le_prod' fun k _ =>
      (Nat.gcd_le_right _ (Nat.sub_pos_of_lt Nat.lt_two_pow_self)).trans (Nat.sub_le _ _)
    _ = 2^(∑ k ∈ S, k) := prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

open scoped Classical in
noncomputable def suppliers (n A B : ℕ) :=
  (Ico 1 n).filter fun k => overlap n k ≤ B ∧ ∃ p : ℕ, A < p ∧ p ∣ 2^n-n ∧ Prim k p

def rad (m : ℕ) := ∏ p ∈ m.primeFactors, p


theorem rad_covered {n A B : ℕ} (hn : 0 < n) (h : ¬∃ p : ℕ, Prim n p) :
    rad (2^n-n) ∣ primorial A * (∏ k ∈ hugeOverlaps n B, overlap n k)
      * ∏ k ∈ suppliers n A B, overlap n k := by
  classical
  apply prod_primes_dvd _ (fun p hp => Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors hp))
  intro p hp
  obtain ⟨hp,hpn,_⟩ := Nat.mem_primeFactors.mp hp
  by_cases hsmall : p ≤ A
  · have hm : p ∈ (range (A+1)).filter Nat.Prime :=
      mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_prod_of_mem (fun q => q) hm) _) _
  let P := fun k : ℕ => 0 < k ∧ p ∣ 2^k-k
  have hex : ∃ k, P k := ⟨n,hn,hpn⟩
  let k := Nat.find hex
  obtain ⟨hk,hpk⟩ := Nat.find_spec hex
  have hprim : Prim k p := ⟨hp,hpk,fun i hi hik hpi => Nat.find_min hex hik ⟨hi,hpi⟩⟩
  have hkn : k < n := lt_of_le_of_ne (Nat.find_min' hex ⟨hn,hpn⟩)
    fun he => h ⟨p,he ▸ hprim⟩
  have hp' : p ∣ overlap n k := Nat.dvd_gcd hpn hpk
  have hmem : k ∈ Ico 1 n := mem_Ico.mpr ⟨hk,hkn⟩
  rcases lt_or_ge B (overlap n k) with hgt|hle
  · have hs : k ∈ hugeOverlaps n B := mem_filter.mpr ⟨hmem,hgt⟩
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp'.trans (dvd_prod_of_mem _ hs)) _) _
  · have hs : k ∈ suppliers n A B :=
      mem_filter.mpr ⟨hmem,hle,p,by omega,hpn,hprim⟩
    exact dvd_mul_of_dvd_right (hp'.trans (dvd_prod_of_mem _ hs)) _


theorem rad_bound (hc : okRelations = true) {n L D T : ℕ} (A : ℕ)
    (hn : 0 < n) (hL : n ≤ 2^L) (hN : n ≤ T*D) (hD : 3 ≤ D)
    (h : ¬∃ p : ℕ, Prim n p) :
    rad (2^n-n) ≤ 2^(2*A + n/2 + (D+L*T)*(suppliers n A (2^D*n^T)).card) := by
  classical
  let B := 2^D*n^T
  have hpos : ∀ S : Finset ℕ, 0 < ∏ k ∈ S, overlap n k :=
    fun S => prod_pos fun k _ => overlap_pos _ _
  have hsup : ∏ k ∈ suppliers n A B, overlap n k ≤
      2^((D+L*T)*(suppliers n A B).card) := by
    calc
      _ ≤ ∏ _k ∈ suppliers n A B, 2^(D+L*T) := by
        apply prod_le_prod'
        intro k hk
        apply (show overlap n k ≤ B from (mem_filter.mp hk).2.1).trans
        rw [pow_add,pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL T)
      _ = _ := by rw [prod_const,pow_mul 2 (D+L*T)]
  have hpr : primorial A ≤ 2^(2*A) := by
    rw [pow_mul]; exact primorial_le_four_pow _
  rw [pow_add, pow_add 2 (2*A)]
  exact (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (primorial_pos A) (hpos _)) (hpos _))
    (rad_covered hn h)).trans (Nat.mul_le_mul (Nat.mul_le_mul hpr (total_huge hc hn hN hD)) hsup)

theorem many_suppliers (hc : okRelations = true) {n L D T : ℕ}
    (hn : 0 < n) (hL : n ≤ 2^L) (hN : n ≤ T*D) (hD : 3 ≤ D)
    (hr : 2^(7*n) ≤ rad (2^n-n)^8) (h : ¬∃ p : ℕ, Prim n p) :
    n ≤ 4*(D+L*T)*(suppliers n (n/16) (2^D*n^T)).card := by
  have hb := hr.trans (Nat.pow_le_pow_left (rad_bound hc (n/16) hn hL hN hD h) 8)
  rw [← pow_mul] at hb
  have he := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hb
  rw [mul_assoc 4]
  omega

