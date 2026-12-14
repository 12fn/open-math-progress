namespace PrimeCollision

def checkUp (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | r+1 => f (r+1) && checkUp f r

def goodA (l t i h A : ℕ) : Bool :=
  if A ≤ 1 ∨ h % A ≠ 0 then true else
    let k := 2^i*A
    let n := (l*k-h)/t
    decide (k < 3 ∨ n ≤ k ∨ l*k ≠ t*n+h ∨ k^l ≠ 2^h*n^t)

def goodJ (l t i j : ℕ) : Bool :=
  let h := l*i-t*j
  if h < 3^t ∨ h % 2^min i j ≠ 0 then true
  else checkUp (goodA l t i h) h

def okRelations : Bool :=
  checkUp (fun l => checkUp (fun t => if l ≤ t then true else
    checkUp (fun i => checkUp (fun j => goodJ l t i (j-1)) 25) 24) 5) 15

theorem checkUp_spec {f : ℕ → Bool} {m i : ℕ} (h : checkUp f m = true)
    (hi : 0 < i) (hle : i ≤ m) : f i = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [checkUp, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hle with rfl|hlt
    · exact h.1
    · exact ih h.2 (by omega)

theorem checked_ne (hc : okRelations = true)
    {l t i j h A k n : ℕ}
    (hl : l ≤ 15) (ht : 0 < t) (ht5 : t ≤ 5) (htl : t < l)
    (hi : 0 < i) (hi24 : i ≤ 24) (hj : j ≤ 24)
    (hh : h = l*i-t*j) (hb : 3^t ≤ h) (hd : 2^min i j ∣ h)
    (ha : 1 < A) (had : A ∣ h) (hk : k = 2^i*A)
    (hk3 : 3 ≤ k) (hkn : k < n) (hr : l*k = t*n+h) : k^l ≠ 2^h*n^t := by
  unfold okRelations at hc
  have h1 := checkUp_spec hc (ht.trans htl) hl
  have h2 := checkUp_spec h1 ht ht5
  rw [if_neg (not_le.mpr htl)] at h2
  have h3 := checkUp_spec h2 hi hi24
  have h4 := checkUp_spec h3 (Nat.succ_pos j) (Nat.succ_le_succ hj)
  change goodJ l t i j = true at h4
  unfold goodJ at h4
  dsimp only at h4
  rw [← hh, if_neg (by simp [hb.not_gt, Nat.mod_eq_zero_of_dvd hd])] at h4
  have h5 := checkUp_spec h4 (by omega : 0 < A) (Nat.le_of_dvd
    ((by positivity : 0 < 3^t).trans_le hb) had)
  unfold goodA at h5
  have hn : (l*k-h)/t = n := by rw [hr,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ ht]
  simp only [if_neg (by simp [ha.not_ge, Nat.mod_eq_zero_of_dvd had] :
    ¬(A ≤ 1 ∨ h % A ≠ 0)), ← hk, hn, decide_eq_true_eq] at h5
  exact ((h5.resolve_left hk3.not_gt).resolve_left hkn.not_ge).resolve_left (not_not.mpr hr)

theorem factor_bound {n q L : ℕ} (hn : 0 < n) (hq : q.Prime)
    (hb : n ≤ q^L) : n.factorization q ≤ L :=
  (Nat.pow_le_pow_iff_right hq.one_lt).mp
    ((Nat.le_of_dvd hn (Nat.ordProj_dvd n q)).trans hb)

theorem no_small_relation (hc : okRelations = true) {n k q : ℕ}
    (hr : Related n k) (hq : q.Prime) (hq2 : ¬q ∣ 2) (hd : q ∣ n)
    (hN : n ≤ 2^24) : False := by
  obtain ⟨ht,htl,h,hh,h1,h2⟩ := normalize_relation hr hq hq2 hd
  let t := k.factorization q
  let l := n.factorization q
  let i := k.factorization 2
  let j := n.factorization 2
  let A := k / 2^i
  change l*k = t*n+h at h1
  change k^l = 2^h*n^t at h2
  have hl : 0 < l := ht.trans htl
  have hk3 := hr.1
  have hkn := hr.2.1
  have hk : 0 < k := by omega
  have hn := hk.trans hkn
  have hi24 : i ≤ 24 := factor_bound hk Nat.prime_two (hkn.le.trans hN)
  have hj24 : j ≤ 24 := factor_bound hn Nat.prime_two hN
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    have : q ≠ 2 := fun he => hq2 (by rw [he])
    omega
  have hl15 : l ≤ 15 := by
    by_contra! hbad
    have hz : 3^16 ≤ (2:ℕ)^24 := calc
      _ ≤ 3^l := Nat.pow_le_pow_right (by decide) hbad
      _ ≤ q^l := Nat.pow_le_pow_left hq3 l
      _ ≤ n := Nat.le_of_dvd hn (Nat.ordProj_dvd n q)
      _ ≤ _ := hN
    exact (by decide : ¬3^16 ≤ (2:ℕ)^24) hz
  have hv : l*i = h + t*j := by
    have hm := congrArg (fun x : ℕ => x.factorization 2) h2
    simp only [Nat.factorization_mul (by positivity : (2:ℕ)^h ≠ 0)
      (by positivity : n^t ≠ 0), Nat.factorization_pow, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul, Nat.Prime.factorization Nat.prime_two,
      Finsupp.single_eq_same, mul_one] at hm
    exact hm
  have hi : 0 < i := Nat.pos_of_mul_pos_left (by rw [hv]; omega : 0 < l*i)
  have hqk : q^t ∣ k := Nat.ordProj_dvd k q
  have hqn : q^t ∣ n := (Nat.pow_dvd_pow q htl.le).trans (Nat.ordProj_dvd n q)
  have hdiv {d : ℕ} (hd1 : d ∣ k) (hd2 : d ∣ n) : d ∣ h := by
    rw [show h = l*k-t*n by omega]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)
  have hb : 3^t ≤ h := (Nat.pow_le_pow_left hq3 t).trans (Nat.le_of_dvd hh (hdiv hqk hqn))
  have ht5 : t ≤ 5 := by
    by_contra! hbad
    have hbad' := (Nat.pow_le_pow_right (by decide : 0 < 3) (show 6 ≤ t from hbad)).trans hb
    have := Nat.mul_le_mul hl15 hi24
    omega
  have hd' : 2^min i j ∣ h := hdiv
    ((Nat.pow_dvd_pow 2 (min_le_left _ _)).trans (Nat.ordProj_dvd k 2))
    ((Nat.pow_dvd_pow 2 (min_le_right _ _)).trans (Nat.ordProj_dvd n 2))
  have hw : A ∣ k := Nat.ordCompl_dvd k 2
  have hcop : A.Coprime 2 := (Nat.coprime_ordCompl Nat.prime_two hk.ne').symm
  have hdn : A ∣ n := by
    have hh' := pow_dvd_pow_of_dvd hw l
    rw [h2] at hh'
    have hdn' := ((hcop.pow_left l).pow_right h).dvd_of_dvd_mul_left hh'
    exact (Nat.pow_dvd_pow_iff hl.ne').mp (hdn'.trans (Nat.pow_dvd_pow n htl.le))
  have heq : k = 2^i * A := (Nat.ordProj_mul_ordCompl_eq_self k 2).symm
  have ha : 1 < A := by
    have hqk' := dvd_trans (dvd_pow_self q ht.ne') hqk
    rw [heq] at hqk'
    have hx : q ∣ A := (hq.dvd_mul.mp hqk').resolve_left fun hd2 => hq2 (hq.dvd_of_dvd_pow hd2)
    exact hq.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_mul_pos_left (heq ▸ hk : 0 < 2^i*A)) hx)
  exact checked_ne hc hl15 ht ht5 htl hi hi24 hj24 (show h = l*i-t*j by omega) hb hd' ha
    (hdiv hw hdn) heq hk3 hkn h1 h2


theorem log_fifth_estimate {d : ℕ} (hd : 24 ≤ d) : (d+1)^5 < 2^d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [pow_succ 2]
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 2))
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hd
    ring_nf
    omega

theorem sum_bound (hc : okRelations = true) {n : ℕ} (hn : 0 < n)
    (hpow : ¬ ∃ j : ℕ, n = 2^j) {s : Finset ℕ} (hs : ∀ k ∈ s, Related n k) :
    2 * ∑ k ∈ s, k ≤ n := by
  by_cases hN : n ≤ 2^24
  · obtain ⟨q,hq,hq2,hd⟩ : ∃ q : ℕ, q.Prime ∧ ¬q ∣ 2 ∧ q ∣ n := by
      by_contra! h
      refine hpow ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn.ne' ?_⟩
      intro q hq hd
      exact ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp (by by_contra hh; exact h q hq hh hd)).symm
    have hempty : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk =>
      no_small_relation hc (hs k hk) hq hq2 hd hN
    simp [hempty]
  · have hd := Nat.le_log_of_pow_le (by decide : 1 < 2) (le_of_not_ge hN)
    exact related_sum_sharp hn hpow (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
      (by omega) ((log_fifth_estimate hd).trans_le (Nat.pow_log_le_self 2 hn.ne')) hs


open OMA.S_oeis_a242292 Finset

theorem uniform_mass (hc : okRelations = true) {n D T : ℕ} (hn : 0 < n)
    (hN : n ≤ T*D) (hD : 3 ≤ D) (hT : T ≤ n)
    (h : ¬ ∃ p : ℕ, Prim n p) :
    2^n-n ≤ 2^(n/2) * (2^D*n^T) ^ smallCount (2^n-n) (2^D*n^T) := by
  classical
  let s := (range n).filter fun k => Related n k ∧ ¬∃ j : ℕ, n = 2^j
  have hs : 2 * ∑ k ∈ s, k ≤ n := by
    by_cases hpow : ∃ j : ℕ, n = 2^j
    · simp [s,hpow]
    · exact sum_bound hc hn hpow (fun k hk => (mem_filter.mp hk).2.1)
  let A := ∏ k ∈ s, (2^k-k)
  have hA : 0 < A := prod_pos fun k _ => Nat.sub_pos_of_lt Nat.lt_two_pow_self
  have hAb : A ≤ 2^(n/2) := calc
    _ ≤ ∏ k ∈ s, 2^k := prod_le_prod' fun k _ => Nat.sub_le _ _
    _ = 2^(∑ k ∈ s, k) := prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  refine le_trans (cover_estimate (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hA ?_)
    (Nat.mul_le_mul_right _ hAb)
  intro p v hp hpB hpn hpv
  obtain ⟨k,hk,hkn,hpk⟩ : ∃ k : ℕ, 0 < k ∧ k < n ∧ p ∣ 2^k-k := by
    by_contra! hh
    exact h ⟨p,hp,hpn,hh⟩
  obtain ⟨hpow,hrel,hlift⟩ := large_prime_structure hk hkn hpk hpn hN hD hp hT hpB
  exact (hlift v hpv).trans (Finset.dvd_prod_of_mem (fun k => 2^k-k)
    (show k ∈ s from mem_filter.mpr ⟨mem_range.mpr hkn,hrel,hpow⟩))



theorem uniform_count (hc : okRelations = true) {n L D T : ℕ} (hn : 0 < n)
    (hL : n ≤ 2^L)
    (hN : n ≤ T*D) (hD : 3 ≤ D) (hT : T ≤ n)
    (h : ¬ ∃ p : ℕ, Prim n p) :
    n ≤ n/2 + (D+L*T) * smallCount (2^n-n) (2^D*n^T) + 1 := by
  let r := smallCount (2^n-n) (2^D*n^T)
  have hm := uniform_mass hc hn hN hD hT h
  have h4 : 2*n ≤ 2^n := by
    clear * - n
    induction n with
    | zero => decide
    | succ m ih =>
      rw [pow_succ]
      cases m with
      | zero => decide
      | succ m => omega
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ ≤ (2^n-n)*2 := by omega
    _ ≤ 2^(n/2) * (2^D*n^T)^r * 2 := Nat.mul_le_mul_right _ hm
    _ ≤ 2^(n/2) * (2^D*(2^L)^T)^r * 2 := by gcongr
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add, ← pow_succ]


def smallPart (m B : ℕ) : ℕ := ∏ p ∈ smallPrimes m B, p ^ m.factorization p

theorem cover_part {m B A : ℕ} (hm : 0 < m) (hA : 0 < A)
    (h : ∀ p v : ℕ, p.Prime → B < p → p ∣ m → p^v ∣ m → p^v ∣ A) :
    m ≤ A * smallPart m B := by
  let s := smallPrimes m B
  let F (p : ℕ) := p ^ m.factorization p
  have hd : m ∣ A * ∏ p ∈ s, F p := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p v hp hv
    rcases Nat.eq_zero_or_pos v with rfl|hv'
    · simp
    have hpm := dvd_trans (dvd_pow_self p hv'.ne') hv
    by_cases hB : B < p
    · exact dvd_mul_of_dvd_left (h p v hp hB hpm hv) _
    have hps : p ∈ s := mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp,hpm,hm.ne'⟩, le_of_not_gt hB⟩
    exact dvd_mul_of_dvd_right
      ((Nat.pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hm.ne').mp hv)).trans
      (Finset.dvd_prod_of_mem F hps)) _
  have hpos : 0 < ∏ p ∈ s, F p := prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _
  exact Nat.le_of_dvd (Nat.mul_pos hA hpos) hd

theorem uniform_part (hc : okRelations = true) {n D T : ℕ} (hn : 0 < n)
    (hN : n ≤ T*D) (hD : 3 ≤ D) (hT : T ≤ n)
    (h : ¬ ∃ p : ℕ, Prim n p) :
    2^n-n ≤ 2^(n/2) * smallPart (2^n-n) (2^D*n^T) := by
  classical
  let s := (range n).filter fun k => Related n k ∧ ¬∃ j : ℕ, n = 2^j
  have hs : 2 * ∑ k ∈ s, k ≤ n := by
    by_cases hpow : ∃ j : ℕ, n = 2^j
    · simp [s,hpow]
    · exact sum_bound hc hn hpow (fun k hk => (mem_filter.mp hk).2.1)
  let A := ∏ k ∈ s, (2^k-k)
  have hA : 0 < A := prod_pos fun k _ => Nat.sub_pos_of_lt Nat.lt_two_pow_self
  have hAb : A ≤ 2^(n/2) := calc
    _ ≤ ∏ k ∈ s, 2^k := prod_le_prod' fun k _ => Nat.sub_le _ _
    _ = 2^(∑ k ∈ s, k) := prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  refine le_trans (cover_part (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hA ?_)
    (Nat.mul_le_mul_right _ hAb)
  intro p v hp hpB hpn hpv
  obtain ⟨k,hk,hkn,hpk⟩ : ∃ k : ℕ, 0 < k ∧ k < n ∧ p ∣ 2^k-k := by
    by_contra! hh
    exact h ⟨p,hp,hpn,hh⟩
  obtain ⟨hpow,hrel,hlift⟩ := large_prime_structure hk hkn hpk hpn hN hD hp hT hpB
  exact (hlift v hpv).trans (Finset.dvd_prod_of_mem (fun k => 2^k-k)
    (show k ∈ s from mem_filter.mpr ⟨mem_range.mpr hkn,hrel,hpow⟩))



