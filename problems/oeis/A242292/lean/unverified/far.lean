
def nearOne (n a H : ℕ) :=
  (Ico 1 n).filter fun k => a*k%n < H ∨ n < a*k%n+H

def nearSet (n R H : ℕ) := (Icc 1 R).biUnion (fun a => nearOne n a H)

theorem fiber_estimate {S : Finset ℕ} {a H : ℕ} (ha : 0 < a)
    (hd : ∀ x ∈ S, ∀ y ∈ S, a*y ≤ a*x+H) :
    S.card ≤ H/a+1 := by
  rcases S.eq_empty_or_nonempty with he|hs
  · simp [he]
  let b := S.min' hs
  have hsub : S ⊆ Icc b (b+H/a) := by
    intro x hx
    have hb : b ≤ x := min'_le _ _ hx
    have h1 := hd b (min'_mem _ hs) x hx
    have h2 : x-b ≤ H/a := by
      rw [Nat.le_div_iff_mul_le ha, mul_comm, Nat.mul_sub]
      omega
    exact mem_Icc.mpr ⟨hb,by omega⟩
  exact (card_le_card hsub).trans (by rw [Nat.card_Icc]; generalize H/a = r; omega)

theorem one_near_card {a H : ℕ} (n : ℕ) (ha : 0 < a) (hah : a ≤ H) :
    (nearOne n a H).card ≤ 4*H := by
  let f (k : ℕ) := a*k/n
  let L := (Ico 1 n).filter fun k => a*k%n < H
  let U := (Ico 1 n).filter fun k => n < a*k%n+H
  have hm : ∀ k ∈ Ico 1 n, f k ∈ range a := by
    intro k hk
    have hkn := (mem_Ico.mp hk).2
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega : 0 < n)).mpr
      (Nat.mul_lt_mul_of_pos_left hkn ha))
  have hdiff {x y : ℕ} (he : f x = f y) (hd : a*y%n ≤ a*x%n+H) :
      a*y ≤ a*x+H := by
    have h1 := Nat.div_add_mod (a*x) n
    have h2 := Nat.div_add_mod (a*y) n
    unfold f at he
    rw [he] at h1
    omega
  have hl : L.card ≤ 2*H := by
    have hb : ∀ c ∈ range a, (L.filter fun x => f x = c).card ≤ H/a+1 := by
      intro c _
      apply fiber_estimate ha
      intro x hx y hy
      apply hdiff ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      have hh : a*y%n < H := (mem_filter.mp (mem_filter.mp hy).1).2
      omega
    have hv := card_le_mul_card_image_of_maps_to (f := f)
      (fun x (h : x ∈ L) => hm x (mem_filter.mp h).1) _ hb
    rw [card_range, Nat.succ_mul] at hv
    have := Nat.div_mul_le_self H a
    omega
  have hu : U.card ≤ 2*H := by
    have hb : ∀ c ∈ range a, (U.filter fun x => f x = c).card ≤ H/a+1 := by
      intro c _
      apply fiber_estimate ha
      intro x hx y hy
      apply hdiff ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      have hh : n < a*x%n+H := (mem_filter.mp (mem_filter.mp hx).1).2
      have := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hy).1).1).2
      exact (Nat.mod_lt _ (by omega : 0 < n)).le.trans hh.le
    have hv := card_le_mul_card_image_of_maps_to (f := f)
      (fun x (h : x ∈ U) => hm x (mem_filter.mp h).1) _ hb
    rw [card_range, Nat.succ_mul] at hv
    have := Nat.div_mul_le_self H a
    omega
  have hs : nearOne n a H = L ∪ U := by
    ext x
    simp only [nearOne,L,U,mem_filter,mem_union]
    tauto
  rw [hs]
  exact (card_union_le _ _).trans (by omega)

theorem near_card {R H : ℕ} (n : ℕ) (hr : R ≤ H) :
    (nearSet n R H).card ≤ 4*R*H := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _a ∈ Icc 1 R, 4*H := sum_le_sum fun a h =>
      one_near_card n (mem_Icc.mp h).1 ((mem_Icc.mp h).2.trans hr)
    _ = _ := by rw [sum_const,Nat.card_Icc,smul_eq_mul]; simp; ring


theorem no_power_two_ratio {n k p D T : ℕ} (hr : Related n k)
    (hp : 2^D*n^T < p) (hN : n ≤ T*k)
    (hpk : p ∣ 2^k-k) (hpn : p ∣ 2^n-n)
    (hpow : ∃ j : ℕ, n = 2^j) : False := by
  obtain ⟨hk,hnk,a,b,e,ha,_,_,_,hh⟩ := hr
  have hn : 0 < n := by omega
  have hk0 : 0 < k := by omega
  have hd : k ∣ n := by
    obtain ⟨j, hj⟩ := hpow
    have hkp : k ∣ 2^(e+j*b) := by
      rw [pow_add, pow_mul, ← hj, ← hh]
      exact dvd_pow_self _ ha.ne'
    obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hkp
    rw [hi, hj] at hnk ⊢
    exact pow_dvd_pow _ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hnk).le
  let r := n/k
  have hnr : k*r = n := Nat.mul_div_cancel' hd
  have hrT : r ≤ T := Nat.div_le_of_le_mul (hN.trans (by
    rw [mul_comm k T]))
  have hnn : n^T < p := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^D)).trans_lt hp
  have hT : 0 < T := Nat.pos_of_mul_pos_right (hn.trans_le hN)
  have hmod : k^r ≡ n [MOD p] := by
    have hm := (pow_congr hpk).pow r
    rw [← pow_mul, hnr] at hm
    exact hm.trans (pow_congr hpn).symm
  have hx := hmod.eq_of_lt_of_lt
    (((Nat.pow_le_pow_left hnk.le r).trans (Nat.pow_le_pow_right hn hrT)).trans_lt hnn)
    ((Nat.le_self_pow hT.ne' _).trans_lt hnn)
  apply (power_ratio hk hnk).ne
  calc
    n^k = (k^r)^k := congrArg (fun i => i^k) hx.symm
    _ = k^n := by rw [← pow_mul, mul_comm, hnr]



theorem near_short {n k H R : ℕ} (h : k ∈ nearSet n R H) (hkd : H ≤ k) :
    ∃ a b e : ℕ, 0 < a ∧ a ≤ R ∧ 0 < b ∧ b ≤ R ∧ e < H ∧
      (a*k = b*n+e ∨ b*n = a*k+e) := by
  obtain ⟨a,ha,h⟩ := mem_biUnion.mp h
  obtain ⟨ha1,haR⟩ := mem_Icc.mp ha
  obtain ⟨hk,h⟩ := mem_filter.mp h
  have hkn := (mem_Ico.mp hk).2
  have hn : 0 < n := by omega
  have hq := (Nat.div_lt_iff_lt_mul hn).mpr (Nat.mul_lt_mul_of_pos_left hkn ha1)
  have h1 := Nat.div_add_mod (a*k) n
  rw [mul_comm n] at h1
  rcases h with h|h
  · have hb : 0 < a*k/n := by
      by_contra! h0
      rw [Nat.eq_zero_of_le_zero h0,zero_mul] at h1
      have := Nat.le_mul_of_pos_left k ha1
      omega
    exact ⟨a,_,_,ha1,haR,hb,hq.le.trans haR,h,Or.inl h1.symm⟩
  · have hrem := Nat.mod_lt (a*k) hn
    refine ⟨a,a*k/n+1,n-a*k%n,ha1,haR,Nat.succ_pos _,hq.trans_le haR,by omega,Or.inr ?_⟩
    rw [Nat.succ_mul]
    omega


theorem near_structure {n k p D T : ℕ} (hk : 0 < k) (hkn : k < n)
    (hpk : p ∣ 2^k - k) (hpn : p ∣ 2^n - n)
    (hnear : k ∈ nearSet n T D) (hD : 3 ≤ D)
    (hlarge : 2^D*n^T < p) :
    (¬ ∃ j : ℕ, n = 2^j) ∧ Related n k := by
  have hn := hk.trans hkn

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
  obtain ⟨a,b,e,ha,haT,hb,hbT,he,hr⟩ := near_short hnear hkd
  have hT : 0 < T := ha.trans_le haT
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
    have hN : n ≤ T*k :=
      (Nat.le_mul_of_pos_left _ hb).trans ((Nat.le_add_right (b*n) e).trans
        (hr ▸ Nat.mul_le_mul_right k haT : b*n+e ≤ T*k))
    exact ⟨no_power_two_ratio hrel hlarge hN hpk hpn, hrel⟩
  · exact (hneg e hr ((shift_mod (pow_congr hpn) (pow_congr hpk) hr).eq_of_lt_of_lt
      (hnb.trans_lt hu) ((Nat.mul_le_mul hw hka).trans_lt hlarge))).elim





open scoped Classical in
noncomputable def relSet (n : ℕ) :=
  (Ico 1 n).filter fun k => Related n k ∧ ¬ ∃ j : ℕ, n = 2^j

def nearSmall (n H R : ℕ) :=
  (nearSet n R H).filter fun k => overlap n k ≤ 2^H*n^R

theorem all_rel_product (hc : okRelations = true) {n : ℕ} (hn : 0 < n) :
    ∏ k ∈ relSet n, overlap n k ≤ 2^(n/2) := by
  classical
  have hs : 2 * ∑ k ∈ relSet n, k ≤ n := by
    rcases (relSet n).eq_empty_or_nonempty with h|⟨j,hj⟩
    · simp [h]
    · exact sum_bound hc hn (mem_filter.mp hj).2.2 (fun k hk => (mem_filter.mp hk).2.1)
  calc
    _ ≤ ∏ k ∈ relSet n, 2^k := prod_le_prod' fun k _ =>
      (Nat.gcd_le_right _ (Nat.sub_pos_of_lt Nat.lt_two_pow_self)).trans (Nat.sub_le _ _)
    _ = 2^(∑ k ∈ relSet n, k) := prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem prime_sources {n A D T H R : ℕ}
    (hn : 0 < n) (hN : n ≤ T*D) (hD : 3 ≤ D) (hH : 3 ≤ H)
    (h : ¬∃ p, Prim n p) :
    rad (2^n-n) ∣ primorial A * (∏ k ∈ relSet n, overlap n k) *
      (∏ k ∈ nearSmall n H R, overlap n k) *
      ∏ k ∈ suppliers n A (2^D*n^T) \ nearSet n R H, overlap n k := by
  classical
  apply prod_primes_dvd _ (fun p hp => Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors hp))
  intro p hp
  obtain ⟨hp,hpn,_⟩ := Nat.mem_primeFactors.mp hp
  by_cases hsmall : p ≤ A
  · have hm : p ∈ (range (A+1)).filter Nat.Prime :=
      mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_prod_of_mem (fun q => q) hm) _) _) _
  let P := fun k : ℕ => 0 < k ∧ p ∣ 2^k-k
  have hex : ∃ k, P k := ⟨n,hn,hpn⟩
  let k := Nat.find hex
  obtain ⟨hk,hpk⟩ := Nat.find_spec hex
  have hprim : Prim k p := ⟨hp,hpk,fun i hi hik hpi => Nat.find_min hex hik ⟨hi,hpi⟩⟩
  have hkn : k < n := lt_of_le_of_ne (Nat.find_min' hex ⟨hn,hpn⟩) fun he => h ⟨p,he ▸ hprim⟩
  have hp' : p ∣ overlap n k := Nat.dvd_gcd hpn hpk
  have hmem : k ∈ Ico 1 n := mem_Ico.mpr ⟨hk,hkn⟩
  by_cases he : k ∈ relSet n
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (hp'.trans (dvd_prod_of_mem _ he)) _) _) _
  by_cases hnear : k ∈ nearSet n R H
  · have hs : k ∈ nearSmall n H R := by
      refine mem_filter.mpr ⟨hnear,le_of_not_gt ?_⟩
      intro hgt
      obtain ⟨hpow,hr⟩ := near_structure hk hkn (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
        hnear hH hgt
      exact he (mem_filter.mpr ⟨hmem,hr,hpow⟩)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp'.trans (dvd_prod_of_mem _ hs)) _) _
  · have hle : overlap n k ≤ 2^D*n^T := by
      by_contra! hgt
      obtain ⟨hpow,hr⟩ := modulus_structure hk hkn (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
        hN hD hgt
      exact he (mem_filter.mpr ⟨hmem,hr,hpow⟩)
    have hs : k ∈ suppliers n A (2^D*n^T) \ nearSet n R H :=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨hmem,hle,p,by omega,hpn,hprim⟩,hnear⟩
    exact dvd_mul_of_dvd_right (hp'.trans (dvd_prod_of_mem _ hs)) _


theorem overlap_prod {n L D T Z : ℕ} {S : Finset ℕ}
    (hL : n ≤ 2^L) (hz : S.card ≤ Z) (hs : ∀ k ∈ S, overlap n k ≤ 2^D*n^T) :
    ∏ k ∈ S, overlap n k ≤ 2^((D+L*T)*Z) := by
  calc
    _ ≤ ∏ _k ∈ S, 2^(D+L*T) := by
      apply prod_le_prod'
      intro k hk
      rw [pow_add,pow_mul]
      exact (hs k hk).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL T))
    _ = 2^((D+L*T)*S.card) := by rw [prod_const, ← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hz)

theorem split_sources_bound (hc : okRelations = true) {n L D T H R : ℕ} (A : ℕ)
    (hn : 0 < n) (hL : n ≤ 2^L) (hN : n ≤ T*D) (hD : 3 ≤ D) (hH : 3 ≤ H)
    (hR : R ≤ H) (h : ¬∃ p, Prim n p) :
    rad (2^n-n) ≤ 2^(2*A+n/2+(H+L*R)*(4*R*H)+
      (D+L*T)*(suppliers n A (2^D*n^T) \ nearSet n R H).card) := by
  classical
  have hpos : ∀ S : Finset ℕ, 0 < ∏ k ∈ S, overlap n k :=
    fun S => prod_pos fun k _ => overlap_pos _ _
  have hfar : ∏ k ∈ suppliers n A (2^D*n^T) \ nearSet n R H, overlap n k ≤
      2^((D+L*T)*(suppliers n A (2^D*n^T) \ nearSet n R H).card) :=
    overlap_prod hL le_rfl (fun _ hk => (mem_filter.mp (mem_sdiff.mp hk).1).2.1)
  have hnear : ∏ k ∈ nearSmall n H R, overlap n k ≤ 2^((H+L*R)*(4*R*H)) := by
    apply overlap_prod hL
    · exact (card_le_card (filter_subset _ _)).trans (near_card _ hR)
    · exact fun _ h => (mem_filter.mp h).2
  have hpr : primorial A ≤ 2^(2*A) := by
    rw [pow_mul]; exact primorial_le_four_pow _
  rw [pow_add,pow_add 2 (2*A+n/2),pow_add 2 (2*A)]
  exact (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (primorial_pos A) (hpos _))
    (hpos _)) (hpos _)) (prime_sources hn hN hD hH h)).trans
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpr (all_rel_product hc hn)) hnear) hfar)

theorem many_far (hc : okRelations = true) {n L D T H R : ℕ}
    (hn : 0 < n) (hL : n ≤ 2^L) (hN : n ≤ T*D) (hD : 3 ≤ D) (hH : 3 ≤ H)
    (hR : R ≤ H) (hsize : 64*R*H*(H+L*R) ≤ n)
    (hr : 2^(7*n) ≤ rad (2^n-n)^8) (h : ¬∃ p, Prim n p) :
    n ≤ 4*(D+L*T)*(suppliers n (n/32) (2^D*n^T) \ nearSet n R H).card := by
  have hb := hr.trans (Nat.pow_le_pow_left
    (split_sources_bound hc (n/32) hn hL hN hD hH hR h) 8)
  rw [← pow_mul] at hb
  have he := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hb
  have h2 : 16*((H+L*R)*(4*R*H)) ≤ n := by
    rw [show 16*((H+L*R)*(4*R*H))=64*R*H*(H+L*R) by ring]; exact hsize
  rw [mul_assoc 4]
  omega


def bits (n : ℕ) := Nat.log 2 n + 1
def orderLimit (n : ℕ) := Nat.sqrt (n / bits n)
def gapLimit (n : ℕ) := n / orderLimit n + 1
def denomLimit (n : ℕ) := Nat.nthRoot 3 (n / (128 * bits n ^ 2))
def bandWidth (n : ℕ) := bits n * denomLimit n
def primeLimit (n : ℕ) := 2^gapLimit n * n^orderLimit n

def distant (n : ℕ) :=
  ((Ico 1 n) \ nearSet n (denomLimit n) (bandWidth n)).filter fun k => n/32 < overlap n k

theorem sq_log_estimate {d : ℕ} (hd : 16 ≤ d) : 128*(d+1)^2 ≤ 2^d := by
  induction d,hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [pow_succ 2]
    nlinarith

theorem param_bounds {n : ℕ} (hn : 65536 < n) :
    n ≤ 2^bits n ∧ n ≤ orderLimit n * gapLimit n ∧ 3 ≤ gapLimit n ∧ orderLimit n ≤ n ∧
    3 ≤ bandWidth n ∧ denomLimit n ≤ bandWidth n ∧
    64*denomLimit n*bandWidth n*(bandWidth n+bits n*denomLimit n) ≤ n := by
  have hn0 : 0 < n := by omega
  have hd := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^16 ≤ n by omega)
  have hl : 17 ≤ bits n := Nat.succ_le_succ hd
  have hl0 : 0 < bits n := by omega
  have hs : 128*bits n^2 ≤ n := (sq_log_estimate hd).trans (Nat.pow_log_le_self _ hn0.ne')
  have ht : 3 ≤ orderLimit n := by
    apply Nat.le_sqrt.mpr
    apply (Nat.le_div_iff_mul_le hl0).mpr
    nlinarith only [hl,hs]
  have h3t : 3*orderLimit n ≤ n :=
    (Nat.mul_le_mul_right _ ht).trans ((Nat.sqrt_le (n/bits n)).trans (Nat.div_le_self _ _))
  obtain ⟨hN,hD,hT,_⟩ := div_choice (by omega) h3t
  have hu : 1 ≤ denomLimit n := by
    apply (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr
    rw [one_pow]
    exact Nat.div_pos hs (by positivity)
  have hw : bits n ≤ bandWidth n := Nat.le_mul_of_pos_right _ hu
  refine ⟨(Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le, hN,hD,hT,by omega,
    Nat.le_mul_of_pos_left _ hl0,?_⟩
  have hr : denomLimit n^3 ≤ n / (128*bits n^2) := Nat.pow_nthRoot_le (Or.inl (by decide))
  apply le_trans _ ((Nat.le_div_iff_mul_le (by positivity : 0 < 128*bits n^2)).mp hr)
  unfold bandWidth
  exact le_of_eq (by ring)


def TailObstruction (n : ℕ) : Prop :=
  32 ≤ oddCount (2^n-n) ∧
  n ≤ (16*oddCount (2^n-n)^2+4)*bits n + 4*oddCount (2^n-n)+4 ∧
  2^n-n ≤ 2^(n/2)*smallPart (2^n-n) (primeLimit n) ∧
  (rad (2^n-n)^8 < 2^(7*n) ∨ n ≤ 4*(gapLimit n+bits n*orderLimit n)*(distant n).card)

theorem tail_obstruction (hc : okRelations = true) {n : ℕ} (hn : 65536 < n)
    (h : ¬∃ p, Prim n p) : TailObstruction n := by
  classical
  obtain ⟨hL,hN,hD,hT,hH,hR,hsize⟩ := param_bounds hn
  have hr := odd_factors_32 hc hn h
  have hn0 : 0 < n := by omega
  refine ⟨hr,growing_bound hc hn0 hL (by omega) le_rfl h,
    uniform_part hc hn0 hN hD hT h,?_⟩
  rcases lt_or_ge (rad (2^n-n)^8) (2^(7*n)) with hlt|hge
  · exact Or.inl hlt
  right
  apply (many_far hc hn0 hL hN hD hH hR hsize hge h).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro k hk
  obtain ⟨hk,hfar⟩ := mem_sdiff.mp hk
  obtain ⟨hx,_,p,hp,hpn,hprim⟩ := mem_filter.mp hk
  have hd : p ∣ overlap n k := Nat.dvd_gcd hpn hprim.2.1
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,hfar⟩,hp.trans_le
    (Nat.le_of_dvd (overlap_pos _ _) hd)⟩

