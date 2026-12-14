import ExactLocal
namespace A401895.Local
set_option maxRecDepth 10000

/-- Exact factorizations exist at admissible widths with any prescribed
accuracy at the canonical pair of ends. The normalized first factor can
be put in any open subinterval of (0,1) while the two low residues stay fixed. -/
theorem dense_factorizations (k minimum : ℕ) {lo hi : ℝ}
    (lop : 0 < lo) (lh : lo < hi) (one : hi ≤ 1) :
    ∃ L : ℕ, minimum ≤ L ∧ k ≤ L ∧ 297 ∣ L ∧
      ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ 3*x*y+2=2*(10:ℤ)^(2*L) ∧
        x ≡ 777 [ZMOD (10:ℤ)^k] ∧ 2331*y ≡ -2 [ZMOD (10:ℤ)^k] ∧
        lo < (x:ℝ)/((10:ℝ)^L+1) ∧ (x:ℝ)/((10:ℝ)^L+1) < hi := by
  obtain ⟨n,hn⟩ := exists_nat_gt (4*hi/(hi-lo))
  let m := 594*(n+k+minimum+1)
  let T := 10^m
  have km : k ≤ m := by dsimp [m];omega
  have minm : minimum ≤ m := by dsimp [m];omega
  have mp : 0 < m := by dsimp [m];omega
  have nT : n ≤ T := by
    exact (show n ≤ m by dsimp [m];omega).trans
      ((show m < 2^m from Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 10) _))
  have Tp : 1 < T := Nat.one_lt_pow mp.ne' (by decide)
  have ev : Even T := Even.pow_of_ne_zero (by decide : Even (10:ℕ)) mp.ne'
  have tr : 1 < (T:ℝ) := by exact_mod_cast Tp
  have diff : 4*hi < (T:ℝ)*(hi-lo) := by
    apply (div_lt_iff₀ (sub_pos.mpr lh)).mp
    exact hn.trans_le (by exact_mod_cast nT)
  let r := (((T:ℝ)-1)/((T:ℝ)+1))^2
  have base0 : 0 < ((T:ℝ)-1)/((T:ℝ)+1) := div_pos (by linarith) (by linarith)
  have base1 : ((T:ℝ)-1)/((T:ℝ)+1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have r1 : r < 1 := pow_lt_one₀ base0.le base1 (by decide)
  have step : lo < hi*r := by
    dsimp only [r]; rw [div_pow,mul_div_assoc',lt_div_iff₀ (by positivity)]
    have larger := mul_lt_mul_of_pos_right diff (show 0 < (T:ℝ) by linarith)
    nlinarith only [larger,lh,mul_nonneg (sub_nonneg.mpr lh.le) (show 0 ≤ (T:ℝ) by linarith)]
  obtain ⟨p,rlo,rhi⟩ := geometric_interval (z:=777) (by linarith) lop lh
    (show 0 < r from sq_pos_of_pos base0) r1 step
  have base : (2331:ℤ) ∣ (T:ℤ)-1 := by
    have h6 : 6 ∣ m := ⟨99*(n+k+minimum+1), by dsimp [m];ring⟩
    obtain ⟨t,ht⟩ := h6
    have z : (2331:ℤ) ∣ 10^6-1 := by decide
    dsimp only [T];push_cast;rw [ht,pow_mul]; exact z.trans (by simpa using sub_dvd_pow_sub_pow ((10:ℤ)^6) 1 t)
  have tl : 10^k ∣ T := pow_dvd_pow _ km
  obtain ⟨h,_,hp,x,y,xp,yp,eq,ratio,xlow,ylow⟩ := local_factors Tp ev base tl p
  let L := m*h
  have mL : m ≤ L := by dsimp [L];exact Nat.le_mul_of_pos_right _ hp
  have eql : (T:ℤ)^h=(10:ℤ)^L := by dsimp only [L,T];push_cast;exact (pow_mul _ m h).symm
  have eqlR : (T:ℝ)^h=(10:ℝ)^L := by dsimp only [L,T];push_cast;exact (pow_mul _ m h).symm
  have exactRatio : (x:ℝ)/((10:ℝ)^L+1)=777*r^p := by
    have eqr : ((T:ℝ)+1)^(2*p)*(x:ℝ) = 777*((T:ℝ)-1)^(2*p)*((T:ℝ)^h+1) := by exact_mod_cast ratio
    rw [←eqlR]
    apply (div_eq_iff (by positivity)).mpr
    dsimp only [r]
    rw [←pow_mul,div_pow]
    field_simp [show (T:ℝ)+1 ≠ 0 by linarith]
    linear_combination eqr
  refine ⟨L,minm.trans mL,km.trans mL,⟨2*(n+k+minimum+1)*h,by dsimp [m,L];ring⟩,
    x,y,xp,yp,?_,?_,?_,by rwa [exactRatio],by rwa [exactRatio]⟩
  · rwa [eql,←pow_mul,Nat.mul_comm L 2] at eq
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using xlow
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using ylow

end A401895.Local
