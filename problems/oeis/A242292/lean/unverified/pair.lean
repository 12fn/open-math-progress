
def strips (n k : ℕ) :=
  let W := ∏ j ∈ Ico 1 k, overlap n j
  overlap n k / Nat.gcd (overlap n k) (W^n)

def freshDistant (n : ℕ) :=
  ((Ico 1 n) \ nearSet n (denomLimit n) (bandWidth n)).filter fun k => n/32 < strips n k

theorem prime_survives {p n k : ℕ} (h : Prim k p) (hd : p ∣ 2^n-n) :
    p ∣ strips n k := by
  let W := ∏ j ∈ Ico 1 k, overlap n j
  let g := Nat.gcd (overlap n k) (W^n)
  have h1 : ¬ p ∣ g := by
    intro hp
    have h2 : p ∣ W := h.1.dvd_of_dvd_pow (hp.trans (Nat.gcd_dvd_right _ _))
    obtain ⟨j,hj,hdiv⟩ := ((Nat.prime_iff.mp h.1).dvd_finsetProd_iff
      (S := Ico 1 k) (overlap n)).mp h2
    exact h.2.2 j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2 (hdiv.trans (Nat.gcd_dvd_right _ _))
  have h2 : p ∣ g * strips n k := by
    change p ∣ g * (overlap n k / g)
    rw [Nat.mul_div_cancel' (show g ∣ overlap n k from Nat.gcd_dvd_left _ _)]
    exact Nat.dvd_gcd hd h.2.1
  exact (h.1.dvd_mul.mp h2).resolve_left h1

theorem many_fresh (hc : okRelations = true) {n : ℕ} (hn : 65536 < n)
    (hr : 2^(7*n) ≤ rad (2^n-n)^8) (h : ¬∃ p, Prim n p) :
    n ≤ 4*(gapLimit n+bits n*orderLimit n)*(freshDistant n).card := by
  classical
  obtain ⟨hL,hN,hD,_,hH,hR,hsize⟩ := param_bounds hn
  apply (many_far hc (by omega : 0 < n) hL hN hD hH hR hsize hr h).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro k hk
  obtain ⟨hk,hfar⟩ := mem_sdiff.mp hk
  obtain ⟨hx,_,p,hp,hpn,hprim⟩ := mem_filter.mp hk
  have hs : 0 < strips n k := by
    unfold strips
    dsimp only
    have hg := Nat.gcd_pos_of_pos_left ((∏ j ∈ Ico 1 k, overlap n j)^n) (overlap_pos n k)
    exact Nat.div_pos (Nat.gcd_le_left _ (overlap_pos n k)) hg
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,hfar⟩,
    hp.trans_le (Nat.le_of_dvd hs (prime_survives hprim hpn))⟩


structure Rows (n k a b c d r s : ℕ) : Prop where
  first : a*k = b*n+r
  second : d*n = c*k+s
  det : a*d = b*c+1

theorem Rows.swap {n k a b c d r s : ℕ} (w : Rows n k a b c d r s) :
    Rows k n d c b a s r :=
  ⟨w.second,w.first,by rw [mul_comm d, w.det, mul_comm b]⟩

theorem Rows.linear {n k a b c d r s : ℕ} (w : Rows n k a b c d r s) :
    k = r*d+s*b := by
  have h1 := congrArg (fun i : ℕ => i*d) w.first
  have h2 := congrArg (fun i : ℕ => i*b) w.second
  have h3 := congrArg (fun i : ℕ => i*k) w.det
  linarith only [h1,h2,h3]

theorem Rows.recover {n k a b c d r s M : ℕ} (w : Rows n k a b c d r s)
    (hc : M.Coprime k)
    (h1 : k^a ≡ 2^r*n^b [MOD M]) (h2 : n^d ≡ 2^s*k^c [MOD M]) :
    M ∣ 2^k-k := by
  have ht : k^(a*d) ≡ 2^(r*d+s*b)*k^(b*c) [MOD M] := by
    calc
      _ ≡ (2^r*n^b)^d [MOD M] := by rw [pow_mul]; exact h1.pow _
      _ = 2^(r*d)*(n^d)^b := by rw [mul_pow,← pow_mul,← pow_mul,← pow_mul, mul_comm b d]
      _ ≡ 2^(r*d)*(2^s*k^c)^b [MOD M] := (h2.pow b).mul_left _
      _ = _ := by rw [mul_pow,← pow_mul,← pow_mul, mul_comm c b, pow_add, mul_assoc]
  rw [w.det,← w.linear,pow_succ'] at ht
  apply (Nat.modEq_iff_dvd' Nat.lt_two_pow_self.le).mp
  exact Nat.ModEq.cancel_right_of_coprime (hc.pow_right _).gcd_eq_one ht

theorem Rows.test {n k a b c d r s M : ℕ} (w : Rows n k a b c d r s)
    (hk : M.Coprime k) (hn : M.Coprime n) :
    M ∣ overlap n k ↔ (k^a ≡ 2^r*n^b [MOD M]) ∧ (n^d ≡ 2^s*k^c [MOD M]) := by
  constructor
  · intro h
    have h1 := pow_congr (h.trans (Nat.gcd_dvd_right _ _))
    have h2 := pow_congr (h.trans (Nat.gcd_dvd_left _ _))
    exact ⟨shift_mod h1 h2 w.first,shift_mod h2 h1 w.second⟩
  · rintro ⟨h1,h2⟩
    exact Nat.dvd_gcd (w.swap.recover hn h2 h1) (w.recover hk h1 h2)


theorem Rows.step {n k a b c d r s : ℕ} (w : Rows n k a b c d r s)
    (hrs : s ≤ r) : Rows n k (a+c) (b+d) c d (r-s) s := by
  refine ⟨?_,w.second,?_⟩
  · rw [add_mul,add_mul,w.first,w.second]
    omega
  · rw [add_mul,add_mul,w.det, mul_comm c d]; omega

theorem Rows.limits {n k a b c d r s H : ℕ} (w : Rows n k a b c d r s)
    (hr : H ≤ r) (hs : H ≤ s) : (a+c)*H ≤ n ∧ (b+d)*H ≤ k := by
  have h1 := w.linear
  have h2 := w.swap.linear
  rw [add_mul,add_mul, mul_comm a H, mul_comm c H, mul_comm b H, mul_comm d H]
  constructor
  · exact (Nat.add_le_add (Nat.mul_le_mul_right a hs) (Nat.mul_le_mul_right c hr)).trans h2.ge
  · exact (Nat.add_le_add (Nat.mul_le_mul_right b hs) (Nat.mul_le_mul_right d hr)).trans
      (by rw [add_comm]; exact h1.ge)

theorem descend_rows {n k H : ℕ} (hkn : k < n) (hH : 0 < H)
    (z a b c d r s : ℕ) (hz : r+s ≤ z) (w : Rows n k a b c d r s)
    (ha : a*H ≤ n) (hb : b*H ≤ n) (hc : c*H ≤ n) (hd : d*H ≤ n) :
    ∃ a b c d r s : ℕ, Rows n k a b c d r s ∧
      a*H ≤ n ∧ b*H ≤ n ∧ c*H ≤ n ∧ d*H ≤ n ∧ (r < H ∨ s < H) := by
  induction z generalizing a b c d r s with
  | zero => exact ⟨_,_,_,_,_,_,w,ha,hb,hc,hd,by omega⟩
  | succ z ih =>
    by_cases ht : r < H ∨ s < H
    · exact ⟨_,_,_,_,_,_,w,ha,hb,hc,hd,ht⟩
    obtain ⟨h1,h2⟩ := w.limits (by omega : H ≤ r) (by omega)
    rcases le_total s r with hle|hle
    · exact ih _ _ _ _ _ _ (by show r-s+s ≤ z; omega)
        (w.step hle) h1 (h2.trans hkn.le) hc hd
    · exact ih _ _ _ _ _ _ (by show r+(s-r) ≤ z; omega)
        (w.swap.step hle).swap ha hb (by rw [add_comm]; exact h1)
        (by rw [add_comm]; exact h2.trans hkn.le)

theorem short_rows {n k H : ℕ} (hkn : k < n) (hH : 0 < H) (hHn : H ≤ n) :
    ∃ a b c d r s : ℕ, Rows n k a b c d r s ∧
      a*H ≤ n ∧ b*H ≤ n ∧ c*H ≤ n ∧ d*H ≤ n ∧ (r < H ∨ s < H) :=
  descend_rows hkn hH (k+n) 1 0 0 1 k n le_rfl
    ⟨by simp,by simp,by simp⟩ (by simpa) (by simp) (by simp) (by simpa)


theorem bounded_rows {n k R H : ℕ} (hk : 0 < k) (hkn : k < n)
    (hH : 0 < H) (hR : 0 < R) (hsize : H*R ≤ n) (hf : k ∉ nearSet n R H) :
    ∃ a b c d r s : ℕ, Rows n k a b c d r s ∧
      a ≤ n/H ∧ b ≤ n/H ∧ c ≤ n/H ∧ d ≤ n/H ∧
      r ≤ n/R ∧ s ≤ n/R ∧ (r < H ∨ s < H) := by
  have hHn := (Nat.le_mul_of_pos_right H hR).trans hsize
  obtain ⟨a,b,c,d,r,s,w,ha,hb,hc,hd,ht⟩ := short_rows hkn hH hHn
  have hh : H ≤ n/R := (Nat.le_div_iff_mul_le hR).mpr hsize
  have hdet := w.det
  have hap : 0 < a := Nat.pos_of_mul_pos_right (by omega : 0 < a*d)
  have hdp : 0 < d := Nat.pos_of_mul_pos_left (by omega : 0 < a*d)
  have hmn : ∀ j, 1 ≤ j → j ≤ R → H ≤ j*k%n ∧ j*k%n+H ≤ n := by
    intro j h1 h2
    have hh : ¬ (j*k%n < H ∨ n < j*k%n+H) := fun h => hf
      (mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨h1,h2⟩,mem_filter.mpr ⟨mem_Ico.mpr ⟨hk,hkn⟩,h⟩⟩)
    exact ⟨le_of_not_gt fun h => hh (Or.inl h),le_of_not_gt fun h => hh (Or.inr h)⟩
  refine ⟨_,_,_,_,_,_,w,(Nat.le_div_iff_mul_le hH).mpr ha,(Nat.le_div_iff_mul_le hH).mpr hb,
    (Nat.le_div_iff_mul_le hH).mpr hc,(Nat.le_div_iff_mul_le hH).mpr hd,?_,?_,ht⟩
  · rcases ht with h|h
    · exact h.le.trans hh
    have hc0 : 0 < c := by
      by_contra! h0
      have he := w.second
      rw [Nat.eq_zero_of_le_zero h0,zero_mul,zero_add] at he
      have := Nat.le_mul_of_pos_left n hdp
      omega
    have hrc : R ≤ c := by
      by_contra! hle
      obtain ⟨h1,h2⟩ := hmn c hc0 hle.le
      have hmod : (c*k%n+s)%n = 0 := by
        rw [Nat.mod_add_mod,← w.second,Nat.mul_mod_left]
      have hl : c*k%n+s < n := by omega
      rw [Nat.mod_eq_of_lt hl] at hmod
      omega
    apply (Nat.le_div_iff_mul_le hR).mpr
    exact (Nat.mul_le_mul_left r hrc).trans ((Nat.le_add_left _ _).trans w.swap.linear.ge)
  · rcases ht with h|h
    · have hra : R ≤ a := by
        by_contra! hle
        have h1 := (hmn a hap hle.le).1
        rw [w.first,add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (h.trans_le hHn)] at h1
        omega
      apply (Nat.le_div_iff_mul_le hR).mpr
      exact (Nat.mul_le_mul_left s hra).trans ((Nat.le_add_right _ _).trans w.swap.linear.ge)
    · exact h.le.trans hh


def diffNat (x y : ℕ) : ℕ := x-y+(y-x)

theorem diffNat_mod {x y M : ℕ} : M ∣ diffNat x y ↔ x ≡ y [MOD M] := by
  unfold diffNat
  rcases le_total x y with he|he
  · rw [Nat.sub_eq_zero_of_le he, zero_add,Nat.modEq_iff_dvd' he]
  · rw [Nat.sub_eq_zero_of_le he, add_zero, Nat.ModEq.comm,Nat.modEq_iff_dvd' he]

def pairedGcd (n k a b c d r s : ℕ) :=
  Nat.gcd (diffNat (k^a) (2^r*n^b)) (diffNat (n^d) (2^s*k^c))

theorem hit_coprime {M k : ℕ} (h : M ∣ 2^k-k) (hc : M.Coprime 2) :
    M.Coprime k := by
  apply Nat.coprime_of_dvd
  intro p hp hpm hpk
  have hd : p ∣ 2^k := by
    have hh := Nat.dvd_add (hpm.trans h) hpk
    rwa [Nat.sub_add_cancel Nat.lt_two_pow_self.le] at hh
  have hh := Nat.dvd_gcd hpm (hp.dvd_of_dvd_pow hd)
  rw [hc.gcd_eq_one] at hh
  exact hp.not_dvd_one hh

theorem Rows.odd_pair {n k a b c d r s M : ℕ} (w : Rows n k a b c d r s) :
    M ∣ oddPart (overlap n k) ↔ M.Coprime (2*k*n) ∧ M ∣ pairedGcd n k a b c d r s := by
  let G := overlap n k
  have hg : 0 < G := overlap_pos _ _
  have hd : oddPart G ∣ G := Nat.ordCompl_dvd G 2
  have hcop : (oddPart G).Coprime 2 := (Nat.coprime_ordCompl Nat.prime_two hg.ne').symm
  unfold pairedGcd
  rw [Nat.dvd_gcd_iff, diffNat_mod,diffNat_mod,Nat.coprime_mul_iff_right,
    Nat.coprime_mul_iff_right]
  constructor
  · intro h
    have hm := h.trans hd
    have h2 := hcop.coprime_dvd_left h
    have hk := hit_coprime (hm.trans (Nat.gcd_dvd_right _ _)) h2
    have hn := hit_coprime (hm.trans (Nat.gcd_dvd_left _ _)) h2
    exact ⟨⟨⟨h2,hk⟩,hn⟩,(w.test hk hn).mp hm⟩
  · rintro ⟨⟨⟨h2,hk⟩,hn⟩,hc⟩
    apply (h2.pow_right (G.factorization 2)).dvd_of_dvd_mul_left
    change M ∣ 2^G.factorization 2 * (G / 2^G.factorization 2)
    rw [Nat.mul_div_cancel' (Nat.ordProj_dvd G 2)]
    exact (w.test hk hn).mpr hc


theorem oddPart_iff {x M : ℕ} (hx : 0 < x) :
    M ∣ oddPart x ↔ M.Coprime 2 ∧ M ∣ x := by
  have hc : (oddPart x).Coprime 2 := (Nat.coprime_ordCompl Nat.prime_two hx.ne').symm
  constructor
  · intro h
    exact ⟨hc.coprime_dvd_left h,h.trans (Nat.ordCompl_dvd x 2)⟩
  · rintro ⟨h,h1⟩
    apply (h.pow_right (x.factorization 2)).dvd_of_dvd_mul_left
    exact (Nat.ordProj_mul_ordCompl_eq_self x 2).symm ▸ h1

theorem Rows.paired_divisor {n k a b c d r s M : ℕ} (w : Rows n k a b c d r s)
    (hodd : M ∣ oddPart (2^n-n)) :
    M ∣ pairedGcd n k a b c d r s ↔ M ∣ 2^k-k := by
  obtain ⟨h2,hpn⟩ := (oddPart_iff (Nat.sub_pos_of_lt Nat.lt_two_pow_self)).mp hodd
  have hn := hit_coprime hpn h2
  unfold pairedGcd
  rw [Nat.dvd_gcd_iff,diffNat_mod,diffNat_mod]
  constructor
  · rintro ⟨h1,h2'⟩
    have ha : 0 < a := Nat.pos_of_mul_pos_right (by rw [w.det]; omega : 0 < a*d)
    have hk : M.Coprime k := by
      apply Nat.coprime_of_dvd
      intro p hp hd hpk
      have he := (h1.of_dvd hd).dvd_iff (dvd_refl p)
      have hpr := he.mp (hpk.trans (dvd_pow_self _ ha.ne'))
      have hc := (h2.pow_right r).mul_right (hn.pow_right b)
      have hbad := Nat.dvd_gcd hd hpr
      rw [hc.gcd_eq_one] at hbad
      exact hp.not_dvd_one hbad
    exact w.recover hk h1 h2'
  · intro hpk
    exact (w.test (hit_coprime hpk h2) hn).mp (Nat.dvd_gcd hpn hpk)

theorem Rows.exact_gcd {n k a b c d r s : ℕ} (w : Rows n k a b c d r s) :
    Nat.gcd (oddPart (2^n-n)) (pairedGcd n k a b c d r s) = oddPart (overlap n k) := by
  apply Nat.dvd_antisymm
  · have h1 := Nat.gcd_dvd_left (oddPart (2^n-n)) (pairedGcd n k a b c d r s)
    have h2 := (w.paired_divisor h1).mp (Nat.gcd_dvd_right _ _)
    obtain ⟨hc,hn⟩ := (oddPart_iff (Nat.sub_pos_of_lt Nat.lt_two_pow_self)).mp h1
    exact (oddPart_iff (overlap_pos _ _)).mpr ⟨hc,Nat.dvd_gcd hn h2⟩
  · obtain ⟨hc,hd⟩ := (oddPart_iff (overlap_pos n k)).mp (dvd_refl _)
    have hn : oddPart (overlap n k) ∣ oddPart (2^n-n) :=
      (oddPart_iff (Nat.sub_pos_of_lt Nat.lt_two_pow_self)).mpr
        ⟨hc,hd.trans (Nat.gcd_dvd_left _ _)⟩
    exact Nat.dvd_gcd hn ((w.paired_divisor hn).mpr (hd.trans (Nat.gcd_dvd_right _ _)))


def rowCompute (n k H : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,a,b,c,d,r,s => pairedGcd n k a b c d r s
  | z+1,a,b,c,d,r,s =>
    if r < H ∨ s < H then pairedGcd n k a b c d r s
    else if s ≤ r then rowCompute n k H z (a+c) (b+d) c d (r-s) s
    else rowCompute n k H z a b (c+a) (d+b) r (s-r)

def pairResult (n H k : ℕ) := rowCompute n k H (n+k) 1 0 0 1 k n

theorem rowCompute_witness {n k a b c d r s : ℕ} (H z : ℕ) (w : Rows n k a b c d r s) :
    ∃ i j l t u v : ℕ, Rows n k i j l t u v ∧
      rowCompute n k H z a b c d r s = pairedGcd n k i j l t u v := by
  induction z generalizing a b c d r s with
  | zero => exact ⟨_,_,_,_,_,_,w,rfl⟩
  | succ z ih =>
    rw [rowCompute]
    split
    · exact ⟨_,_,_,_,_,_,w,rfl⟩
    · split
      · exact ih (w.step (by assumption))
      · exact ih (w.swap.step (by omega)).swap

theorem pairResult_correct {M n H k : ℕ} (hd : M ∣ oddPart (2^n-n)) :
    M ∣ pairResult n H k ↔ M ∣ 2^k-k := by
  obtain ⟨a,b,c,d,r,s,w,he⟩ := rowCompute_witness H (n+k)
    (show Rows n k 1 0 0 1 k n from ⟨by simp,by simp,by simp⟩)
  unfold pairResult
  rw [he]
  exact w.paired_divisor hd

theorem prim_odd_dvd {n p : ℕ} (hn : 2 < n) (hp : Prim n p) :
    p ∣ oddPart (2^n-n) := by
  have he : ¬p ∣ 2 := hp.2.2 2 (by decide) hn
  exact (oddPart_iff (Nat.sub_pos_of_lt Nat.lt_two_pow_self)).mpr
    ⟨hp.1.coprime_iff_not_dvd.mpr he,hp.2.1⟩

def pairProduct (n H : ℕ) := ∏ k ∈ Ico 1 n, pairResult n H k

theorem paired_criterion {n : ℕ} (hn : 2 < n) (H : ℕ) :
    (∃ p, Prim n p) ↔ ¬oddPart (2^n-n) ∣ (pairProduct n H)^n := by
  constructor
  · rintro ⟨p,hp⟩ hd
    have h1 := prim_odd_dvd hn hp
    have h2 := hp.1.dvd_of_dvd_pow (h1.trans hd)
    obtain ⟨k,hk,h3⟩ := ((Nat.prime_iff.mp hp.1).dvd_finsetProd_iff
      (S := Ico 1 n) (pairResult n H)).mp h2
    exact hp.2.2 k (mem_Ico.mp hk).1 (mem_Ico.mp hk).2 ((pairResult_correct h1).mp h3)
  · intro h
    by_contra! hnone
    apply h
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p v hp hd
    rcases Nat.eq_zero_or_pos v with rfl|hv
    · simp
    have hpodd := (dvd_pow_self p hv.ne').trans hd
    have hterm := hd.trans (Nat.ordCompl_dvd (2^n-n) 2)
    have hpn := hpodd.trans (Nat.ordCompl_dvd (2^n-n) 2)
    obtain ⟨k,hk,hkn,hdiv⟩ : ∃ k, 0 < k ∧ k < n ∧ p ∣ 2^k-k := by
      by_contra! hh
      exact hnone p ⟨hp,hpn,hh⟩
    have hpw : p ∣ pairProduct n H := ((pairResult_correct hpodd).mpr hdiv).trans
      (dvd_prod_of_mem (pairResult n H) (mem_Ico.mpr ⟨hk,hkn⟩))
    have hvn := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.pow_le_pow_left hp.two_le v).trans
        ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hterm).trans (Nat.sub_le _ _)))
    exact (Nat.pow_dvd_pow _ hvn).trans (pow_dvd_pow_of_dvd hpw n)


def distantMass (n : ℕ) := ∏ k ∈ freshDistant n, strips n k

theorem distant_cover {n : ℕ} (hn : 65536 < n) (h : ¬∃ p, Prim n p) :
    rad (2^n-n) ∣ primorial (n/32) * (∏ k ∈ relSet n, overlap n k) *
      (∏ k ∈ nearSmall n (bandWidth n) (denomLimit n), overlap n k) * distantMass n := by
  classical
  have hn0 : 0 < n := by omega
  have hH := (param_bounds hn).2.2.2.2.1
  apply prod_primes_dvd _ (fun p hp => Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors hp))
  intro p hp
  obtain ⟨hp,hpn,_⟩ := Nat.mem_primeFactors.mp hp
  by_cases hsmall : p ≤ n/32
  · have hm : p ∈ (range (n/32+1)).filter Nat.Prime :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hsmall),hp⟩
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_prod_of_mem (fun q => q) hm) _) _) _
  let P := fun k : ℕ => 0 < k ∧ p ∣ 2^k-k
  have hex : ∃ k, P k := ⟨n,hn0,hpn⟩
  let k := Nat.find hex
  obtain ⟨hk,hpk⟩ := Nat.find_spec hex
  have hprim : Prim k p := ⟨hp,hpk,fun i hi hik hpi => Nat.find_min hex hik ⟨hi,hpi⟩⟩
  have hkn : k < n := lt_of_le_of_ne (Nat.find_min' hex ⟨hn0,hpn⟩) fun he => h ⟨p,he ▸ hprim⟩
  have hp' : p ∣ overlap n k := Nat.dvd_gcd hpn hpk
  have hmem : k ∈ Ico 1 n := mem_Ico.mpr ⟨hk,hkn⟩
  by_cases he : k ∈ relSet n
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (hp'.trans (dvd_prod_of_mem _ he)) _) _) _
  by_cases hnear : k ∈ nearSet n (denomLimit n) (bandWidth n)
  · have hs : k ∈ nearSmall n (bandWidth n) (denomLimit n) := by
      refine mem_filter.mpr ⟨hnear,le_of_not_gt ?_⟩
      intro hgt
      obtain ⟨hpow,hr⟩ := near_structure hk hkn (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
        hnear hH hgt
      exact he (mem_filter.mpr ⟨hmem,hr,hpow⟩)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp'.trans (dvd_prod_of_mem _ hs)) _) _
  · have hsur := prime_survives hprim hpn
    have hs : 0 < strips n k := by
      unfold strips
      dsimp only
      exact Nat.div_pos (Nat.gcd_le_left _ (overlap_pos n k))
        (Nat.gcd_pos_of_pos_left _ (overlap_pos n k))
    have hfd : k ∈ freshDistant n := mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨hmem,hnear⟩,(lt_of_not_ge hsmall).trans_le (Nat.le_of_dvd hs hsur)⟩
    exact dvd_mul_of_dvd_right (hsur.trans (dvd_prod_of_mem (strips n) hfd)) _

theorem distant_compare {n J : ℕ} (hn : 65536 < n) (h : ¬∃ p, Prim n p)
    (hrel : ∏ k ∈ relSet n, overlap n k ≤ 2^J) :
    rad (2^n-n)^8 ≤ 2^(n+8*J)*distantMass n^8 := by
  obtain ⟨hL,_,_,_,_,hR,hsize⟩ := param_bounds hn
  have hpos : ∀ S : Finset ℕ, 0 < ∏ k ∈ S, overlap n k :=
    fun S => prod_pos fun k _ => overlap_pos _ _
  have hF : 0 < distantMass n := prod_pos fun k hk =>
    lt_of_le_of_lt (Nat.zero_le _) (mem_filter.mp hk).2
  let H := bandWidth n
  let R := denomLimit n
  have hnear : ∏ k ∈ nearSmall n H R, overlap n k ≤ 2^((H+bits n*R)*(4*R*H)) := by
    apply overlap_prod hL
    · exact (card_le_card (filter_subset _ _)).trans (near_card _ hR)
    · exact fun _ h => (mem_filter.mp h).2
  have hpr : primorial (n/32) ≤ 2^(2*(n/32)) := by rw [pow_mul]; exact primorial_le_four_pow _
  have hb := (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (primorial_pos _) (hpos _))
    (hpos _)) hF) (distant_cover hn h)).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hpr hrel) hnear))
  apply (Nat.pow_le_pow_left hb 8).trans
  rw [mul_pow, ← pow_add, ← pow_add, ← pow_mul]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by decide)
  have h2 : 16*((H+bits n*R)*(4*R*H)) ≤ n := by
    rw [show 16*((H+bits n*R)*(4*R*H))=64*R*H*(H+bits n*R) by ring]
    exact hsize
  omega


theorem distant_bound (hc : okRelations = true) {n : ℕ} (hn : 65536 < n)
    (h : ¬∃ p, Prim n p) :
    rad (2^n-n)^8 ≤ 2^(5*n)*distantMass n^8 := by
  apply (distant_compare hn h (all_rel_product hc (by omega))).trans
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem distant_generic {n L : ℕ} (hn : 65536 < n) (hL : n < 2^L)
    (he : n ∉ allExceptional L) (h : ¬∃ p, Prim n p) :
    rad (2^n-n)^8 ≤ 2^n*distantMass n^8 := by
  classical
  have hempty : relSet n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro k hk
    obtain ⟨_,hr,hpow⟩ := mem_filter.mp hk
    exact he (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,hL⟩,hpow,k,hr⟩)
  have h0 : ∏ k ∈ relSet n, overlap n k ≤ 2^0 := by simp [hempty]
  simpa using distant_compare hn h h0

theorem large_distant_mass (hc : okRelations = true) {n : ℕ} (hn : 65536 < n)
    (hr : 2^(7*n) ≤ rad (2^n-n)^8) (h : ¬∃ p, Prim n p) :
    2^n ≤ distantMass n^4 := by
  have h1 := hr.trans (distant_bound hc hn h)
  have h2 : (2^n)^2 ≤ (distantMass n^4)^2 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(5*n))
    rw [← pow_mul,← pow_add,show 5*n+n*2=7*n by ring,← pow_mul]
    exact h1
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp h2

theorem generic_large_mass {n L : ℕ} (hn : 65536 < n) (hL : n < 2^L)
    (he : n ∉ allExceptional L)
    (hr : 2^(7*n) ≤ rad (2^n-n)^8) (h : ¬∃ p, Prim n p) :
    2^(3*n) ≤ distantMass n^4 := by
  have h1 := hr.trans (distant_generic hn hL he h)
  have h2 : (2^(3*n))^2 ≤ (distantMass n^4)^2 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^n)
    rw [← pow_mul,← pow_add,show n+3*n*2=7*n by ring,← pow_mul]
    exact h1
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp h2


def squareBase (z : ℕ) := ∏ p ∈ z.primeFactors, p^(z.factorization p / 2)

theorem squareBase_dvd {z : ℕ} (hz : 0 < z) : squareBase z ^ 2 ∣ z := by
  unfold squareBase
  rw [← prod_pow]
  have he : z = ∏ p ∈ z.primeFactors, p^z.factorization p :=
    Nat.prod_primeFactors_pow_factorization hz.ne'
  conv_rhs => rw [he]
  apply prod_dvd_prod_of_dvd
  intro p _
  rw [← pow_mul]
  exact Nat.pow_dvd_pow _ (Nat.div_mul_le_self _ _)

theorem rad_squareBase {z : ℕ} (hz : 0 < z) : z ≤ rad z * squareBase z ^ 2 := by
  unfold rad squareBase
  rw [← prod_pow, ← prod_mul_distrib]
  have he : z = ∏ p ∈ z.primeFactors, p^z.factorization p :=
    Nat.prod_primeFactors_pow_factorization hz.ne'
  conv_lhs => rw [he]
  apply prod_le_prod'
  intro p hp
  rw [← pow_mul,← pow_succ']
  exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (by omega)

theorem square_if_low {n : ℕ} (hn : 8 ≤ n) (hr : rad (2^n-n)^8 < 2^(7*n)) :
    ∃ q : ℕ, q^2 ∣ 2^n-n ∧ 2^(n-8) < q^16 := by
  let z := 2^n-n
  have hz : 0 < z := Nat.sub_pos_of_lt Nat.lt_two_pow_self
  have hlow : 2^(n-1) ≤ z := by
    have h1 := Nat.lt_two_pow_self (n := n-1)
    have h2 : 2^(n-1)*2 = 2^n := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    unfold z; omega
  refine ⟨_,squareBase_dvd hz,?_⟩
  have h1 := Nat.pow_le_pow_left (hlow.trans (rad_squareBase hz)) 8
  rw [mul_pow,← pow_mul,← pow_mul] at h1
  have h2 : 0 < squareBase z := prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  change 2^(n-8) < squareBase z^16
  apply Nat.lt_of_mul_lt_mul_left (a := 2^(7*n))
  rw [← pow_add,show 7*n+(n-8) = (n-1)*8 by omega]
  exact h1.trans_lt (Nat.mul_lt_mul_of_pos_right hr (pow_pos h2 16))

theorem square_or_mass (hc : okRelations = true) {n : ℕ} (hn : 81920 < n)
    (h : ¬∃ p, Prim n p) :
    2^n ≤ distantMass n^4 ∨ ∃ q : ℕ, q^2 ∣ 2^n-n ∧ 2^(n-8) < q^16 := by
  rcases lt_or_ge (rad (2^n-n)^8) (2^(7*n)) with hr|hr
  · exact Or.inr (square_if_low (by omega) hr)
  · exact Or.inl (large_distant_mass hc (by omega) hr h)


theorem square_or_generic_mass {n L : ℕ} (hn : 81920 < n) (hL : n < 2^L)
    (he : n ∉ allExceptional L) (h : ¬∃ p, Prim n p) :
    2^(3*n) ≤ distantMass n^4 ∨ ∃ q : ℕ, q^2 ∣ 2^n-n ∧ 2^(n-8) < q^16 := by
  rcases lt_or_ge (rad (2^n-n)^8) (2^(7*n)) with hr|hr
  · exact Or.inr (square_if_low (by omega) hr)
  · exact Or.inl (generic_large_mass (by omega) hL he hr h)

theorem tail_by_square_mass (hc : okRelations = true)
    (hs : ∀ n : ℕ, 81920 < n → TailObstruction n →
      (∀ q : ℕ, q^2 ∣ 2^n-n → q^16 ≤ 2^(n-8)) ∧
      (distantMass n^4 < 2^n ∨
        (n ∉ allExceptional (bits n) ∧ distantMass n^4 < 2^(3*n))))
    {n : ℕ} (hn : 81920 < n) : ∃ p, Prim n p := by
  by_contra h
  obtain ⟨hsq,hsize⟩ := hs n hn (tail_obstruction hc (by omega) h)
  have hnot : ¬∃ q : ℕ, q^2 ∣ 2^n-n ∧ 2^(n-8) < q^16 := by
    rintro ⟨q,hd,hq⟩
    exact hq.not_ge (hsq q hd)
  rcases hsize with hlt|⟨he,hlt⟩
  · exact hlt.not_ge ((square_or_mass hc hn h).resolve_right hnot)
  · exact hlt.not_ge ((square_or_generic_mass hn
      (Nat.lt_pow_succ_log_self (by decide) n) he h).resolve_right hnot)
