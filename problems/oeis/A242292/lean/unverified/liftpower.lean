
theorem short_grid_or_related {n k p v L q h : ℕ} (hnL : n ≤ 2^L) (hk : 0 < k) (hkn : k < n)
    (hp : p.Prime) (hv : 0 < v) (hq : 0 < q) (hnq : n ≤ q*h)
    (hlarge : 2^(80*q*L) < p) (hpk : p ∣ 2^k-k) (hpn : p^v ∣ 2^n-n) :
    (Related n k ∧ p^v ∣ 2^k-k) ∨
    ∃ D f t, IGrid n k v (6*(v*q)) (3*(v*q)) (16*(v*q)*L) (16*(v*q)*L+2*h) D f t := by
  have hn := hk.trans hkn
  have hl : 0 < L := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hnL
    omega
  have hh : 0 < h := Nat.pos_of_mul_pos_left (hn.trans_le hnq)
  have hek : 80*q*L < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (hlarge.trans_le ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hpk).trans
      (Nat.sub_le _ _)))
  have hqL := Nat.le_mul_of_pos_right q hl
  have hqk : q < k := by nlinarith only [hek,hqL,hq]
  have hk3 : 3 ≤ k := by nlinarith only [hek,hqL,hq]
  by_cases hkh : k < h
  · right
    exact multiplied_grid hkn hh hnq hv (show 1 ≤ q from hq) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (by simp) (by nlinarith only [hek,hqL,hq]) hkh
  obtain ⟨a,b,e,ha,haq,hb,hbq,he,hr⟩ := short_relation (le_of_not_gt hkh) hkn hh hnq
  by_cases hde : 16*q*L < e
  · right
    rcases hr with hr|hr
    · exact multiplied_grid hkn hh hnq hv haq (Nat.zero_le _) hbq (Nat.zero_le _)
        (by simpa using hr) hde he
    · exact multiplied_grid hkn hh hnq hv (Nat.zero_le _) haq (Nat.zero_le _) hbq
        (by simpa using hr) hde he
  have hub : 2^e*n^q < p := by
    apply lt_of_le_of_lt _ hlarge
    calc
      _ ≤ 2^e*(2^L)^q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnL _)
      _ = 2^(e+L*q) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith only [hde,hqL,hq])
  have hu : n^q < p := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^e)).trans_lt hub
  have hka := (Nat.pow_le_pow_left hkn.le a).trans (Nat.pow_le_pow_right hn haq)
  have hnb := Nat.pow_le_pow_right hn hbq
  have hpn' := (dvd_pow_self p hv.ne').trans hpn
  have hkp : k < p := hkn.trans ((Nat.le_self_pow hq.ne' _).trans_lt hu)
  left
  rcases hr with hr|hr
  · have h := (shift_mod (pow_congr hpk) (pow_congr hpn') hr).eq_of_lt_of_lt
      (hka.trans_lt hu) ((Nat.mul_le_mul_left _ hnb).trans_lt hub)
    rcases Nat.eq_zero_or_pos e with rfl|he'
    · exact (negative_shift_ne hk3 hkn hb (a := a) (e := 0) (by omega)
        (by simpa using h.symm)).elim
    exact ⟨⟨hk3,hkn,a,b,e,ha,hb,he',hr,h⟩,
      lift_shared hp hkp hk ha ((haq.trans hqk.le).trans_lt hkp) hpk hpn hr h⟩
  · exact (negative_shift_ne hk3 hkn hb hr
      ((shift_mod (pow_congr hpn') (pow_congr hpk) hr).eq_of_lt_of_lt
        (hnb.trans_lt hu) ((Nat.mul_le_mul_left _ hka).trans_lt hub))).elim



theorem lifted_power_bound {n k p v L q h : ℕ} (hnL : n ≤ 2^L) (hk : 0 < k) (hkn : k < n)
    (hp : p.Prime) (hv : 0 < v) (hq : 0 < q) (hnq : n ≤ q*h)
    (hlarge : 2^(80*q*L) < p) (hpk : p ∣ 2^k-k) (hpn : p^v ∣ 2^n-n) :
    (Related n k ∧ p^v ∣ 2^k-k) ∨ p^v ≤ 2^(4*h) := by
  rcases short_grid_or_related hnL hk hkn hp hv hq hnq hlarge hpk hpn with he|⟨D,f,t,hg⟩
  · exact Or.inl he
  right
  have hlo : 2^(80*(v*q)*L) < p^v := by
    rw [show 80*(v*q)*L = (80*q*L)*v by ring,pow_mul]
    exact Nat.pow_lt_pow_left hlarge hv.ne'
  have hek : 80*q*L < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (hlarge.trans_le ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hpk).trans
      (Nat.sub_le _ _)))
  have hl : 2 ≤ L := by
    by_contra! he
    have h := hnL.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : L ≤ 1))
    norm_num at h
    have : k = 1 := by omega
    rw [this] at hpk
    norm_num at hpk
    exact hp.ne_one hpk
  have hcp : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr (by
    intro hd
    have hsmall := Nat.le_of_dvd (by decide : 0 < 2) hd
    have : 0 < 80*q*L := by positivity
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ 80*q*L from this)
    omega)
  have hbn : 80*(v*q)*L < n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (hlo.trans_le ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hpn).trans
      (Nat.sub_le _ _)))
  have hel := Nat.mul_le_mul_left (v*q) hl
  have hu : p^v ≤ 2^(40*(v*q)*L+2*h) :=
    (hg.bound hcp hpk hpn (by nlinarith only [hbn,hel]) hk hkn hnL
      (by nlinarith only [hel])).trans (Nat.pow_le_pow_right (by decide) (by nlinarith only [hel]))
  have hh := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hlo.trans_le hu)
  exact hu.trans (Nat.pow_le_pow_right (by decide) (by nlinarith only [hh]))

#print axioms lifted_power_bound

