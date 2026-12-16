import Combined
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}

def reducedSet (X : ℕ) := (roughSet 2 X).filter fun e => ¬7∣e

theorem odd_iff {d : ℕ} : Rough 2 d ↔ d%2=1 := by
  refine ⟨Straight.rough_odd le_rfl,fun hd p hp h => ?_⟩
  have h₂ := hp.two_le
  by_contra! hh
  have : p=2 := by omega
  subst p
  omega

theorem odd_mem : d ∈ roughSet 2 X ↔ 0<d ∧ d≤X ∧ d%2=1 := by
  rw [mem_rough,odd_iff]

theorem reduced_mem : d ∈ reducedSet X ↔ 0<d ∧ d≤X ∧ d%2=1 ∧ ¬7∣d := by
  rw [reducedSet,mem_filter,odd_mem]
  tauto

theorem odd_product (hd : d%2=1) (he : e%2=1) : (d*e)%2=1 := by
  rw [Nat.mul_mod,hd,he]

theorem seven_odd (k : ℕ) : 7^k%2=1 :=
  Nat.odd_iff.mp ((show Odd (7:ℕ) by decide).pow)

theorem peel_step (f : ℕ → ℝ) (hs : ∀ d, X<d → f d=0) :
    ∑ d ∈ roughSet 2 X,f d =
      (∑ d ∈ reducedSet X, f d) + ∑ d ∈ roughSet 2 X,f (7*d) := by
  have he : ∑ d ∈ roughSet 2 X with 7∣d,f d =
      ∑ d ∈ roughSet 2 X with 7*d≤X,f (7*d) := by
    symm
    apply sum_bij (fun d _ => 7*d)
    · intro d hd
      obtain ⟨hd,hl⟩ := mem_filter.mp hd
      obtain ⟨hp,hu,ho⟩ := odd_mem.mp hd
      exact mem_filter.mpr ⟨odd_mem.mpr ⟨by omega,hl,odd_product (by decide) ho⟩,dvd_mul_right ..⟩
    · intro d hd e he h
      omega
    · intro d hd
      obtain ⟨ha,e,rfl⟩ := mem_filter.mp hd
      obtain ⟨hp,hu,ho⟩ := odd_mem.mp ha
      exact ⟨e,mem_filter.mpr ⟨odd_mem.mpr ⟨by omega,by omega,by omega⟩,hu⟩,rfl⟩
    · intro d _;rfl
  rw [← sum_filter_add_sum_filter_not (roughSet 2 X) (fun d => 7∣d) f,he,add_comm]
  congr 1
  exact sum_subset (filter_subset ..) fun d hd h => hs _ (lt_of_not_ge
    (fun hh => h (mem_filter.mpr ⟨hd,hh⟩)))

theorem peel_all (f : ℕ → ℝ) (hs : ∀ d, X<d → f d=0) (hk : X<7^k) :
    (∑ d ∈ roughSet 2 X,f d) = ∑ e ∈ reducedSet X, ∑ j ∈ range k,f (7^j*e) := by
  induction k generalizing f X with
  | zero =>
    have hh : X=0 := by simpa using hk
    simp [hh,roughSet]
  | succ k ih =>
    have hd : X/7 < 7^k := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      rwa [pow_succ] at hk
    rw [peel_step f hs]
    have ht : (∑ d ∈ roughSet 2 X,f (7*d)) =
        ∑ d ∈ roughSet 2 (X/7),f (7*d) := by
      symm
      apply sum_subset
      · intro d h
        obtain ⟨hp,hl,ho⟩ := odd_mem.mp h
        exact odd_mem.mpr ⟨hp,by omega,ho⟩
      · intro d h hh
        obtain ⟨hp,hl,ho⟩ := odd_mem.mp h
        exact hs _ (by rw [odd_mem] at hh;omega)
    rw [ht,ih (fun d => f (7*d)) (fun d h => hs _ (by omega)) hd]
    simp_rw [sum_range_succ' (n:=k),pow_zero,one_mul,pow_succ',mul_assoc]
    rw [sum_add_distrib,add_comm]
    congr 1
    apply sum_subset
    · intro d h
      obtain ⟨hp,hl,ho,hv⟩ := reduced_mem.mp h
      exact reduced_mem.mpr ⟨hp,by omega,ho,hv⟩
    · intro d h hh
      obtain ⟨hp,hl,ho,hv⟩ := reduced_mem.mp h
      rw [reduced_mem] at hh
      apply sum_eq_zero
      intro j hj
      apply hs
      have ha : d≤7^j*d := Nat.le_mul_of_pos_left _ (by positivity)
      omega

end
end A262954.Wide

namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}

def coeff (c n d : ℕ) : ℝ := (chi c d:ℝ)*(blocked n d).card/d
def primeSum (c n X : ℕ) (w : ℕ → ℝ) := ∑ e ∈ reducedSet X,coeff c n e*w e
def whole (c n X : ℕ) (w : ℕ → ℝ) := ∑ d ∈ roughSet 2 X,(mean c n d).re*w d
def scaled (w : ℕ → ℝ) (e j : ℕ) := w (7^j*e)
def local7 (c n k : ℕ) (w : ℕ → ℝ) (e : ℕ) := seven n c e k (scaled w e)

theorem seven_sign (c k : ℕ) : (chi c (7^k):ℝ) = (-1:ℝ)^k := by
  have he : chi c 7 = -1 := by unfold chi valid;split_ifs <;> norm_num at * <;> split_ifs at * <;> norm_num at *
  induction k with
  | zero => simp [chi,valid]
  | succ k ih =>
    rw [pow_succ,chi_mul c (seven_odd k) (by decide),Int.cast_mul,ih,he,Int.cast_neg,
      Int.cast_one,pow_succ]

theorem coeff_mul (hd : d%2=1) (he : e%2=1) (hc : d.Coprime e) (c n : ℕ) :
    coeff c n (d*e) = coeff c n d * coeff c n e := by
  rw [coeff,coeff,coeff,chi_mul c hd he,Local.blocked_mul (by omega) (by omega) hc]
  push_cast
  ring

theorem coeff_pow (n c k : ℕ) :
    coeff c n (7^k) = (-1:ℝ)^k * (Local.ratio n 7 k:ℝ) := by
  rw [coeff,seven_sign,Local.ratio]
  push_cast
  ring

theorem factor_at (he : e ∈ reducedSet X) (c n j : ℕ) (w : ℕ → ℝ) :
    (mean c n (7^(j+1)*e)).re * w (7^(j+1)*e) =
      -(coeff c n e*((-1:ℝ)^j * (scaled w e (j+1)*Local.ratio n 7 (j+1)))) := by
  obtain ⟨_,_,ho,hg⟩ := reduced_mem.mp he
  have hc := ((show Nat.Prime 7 by decide).coprime_iff_not_dvd.mpr hg).pow_left (j+1)
  have hs : share c n (7^(j+1)*e)=1 := by
    rw [share,if_pos (Or.inr (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : j+1≠0)) _))]
  rw [site_eq (odd_product (seven_odd _) ho),hs,one_mul]
  change coeff c n _ * _ = _
  rw [coeff_mul (seven_odd _) ho hc,coeff_pow,pow_succ (-1:ℝ),scaled]
  ring

theorem extract (hk : X<7^(k+1)) (c n : ℕ) (w : ℕ → ℝ) (hs : ∀ d, X<d → w d=0) :
    whole c n X w = primeSum c n X (local7 c n k w) := by
  rw [whole,peel_all _ (fun d hd => by rw [hs d hd,mul_zero]) hk,primeSum]
  refine sum_congr rfl fun e he => ?_
  rw [sum_range_succ',sum_congr rfl (fun j _ => factor_at he c n j w),sum_neg_distrib,
    ← mul_sum,pow_zero,one_mul,site_eq (reduced_mem.mp he).2.2.1,local7,seven,
    show scaled w e 0 = w e by simp [scaled]]
  unfold coeff
  ring

theorem whole_eq_avg (g : Data n H T) (hi : i < H) (c m : ℕ) :
    (avg c n H T m i).re = whole c n (2*T) (Majority.weight T m (res n i)) := by
  rw [avg,Complex.re_sum,whole]
  refine sum_congr rfl fun d hd => ?_
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    panel_eq g hi (mem_rough.mp hd).1,mul_comm]

theorem weight_stop (m T R d : ℕ) (h : 2*T<d) : Majority.weight T m R d=0 := by
  rw [Majority.weight,if_neg (by omega),if_neg h.not_ge]

theorem weight_anti (ht : 0<T) (hr : R ≤ T^2) (m : ℕ) : Antitone (Majority.weight T m R) := by
  apply antitone_nat_of_succ_le
  intro d
  by_cases h : d<2*T
  · exact decrease ht hr h m
  rw [weight_stop _ _ _ _ (by omega)]
  rcases lt_or_eq_of_le (not_lt.mp h) with hh|hh
  · rw [weight_stop _ _ _ _ hh]
  exact (weight_in ht hr hh.ge m).1

theorem weight_nn (ht : 0<T) (hr : R ≤ T^2) (m d : ℕ) :
    0 ≤ Majority.weight T m R d := by
  by_cases hd : d≤2*T
  · exact (weight_in ht hr hd m).1
  rw [weight_stop _ _ _ _ (by omega)]

end
end A262954.Wide

namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
theorem ratio_pos (n i : ℕ) : 0 ≤ (Local.ratio n 7 i:ℝ) := by
  unfold Local.ratio; positivity

theorem ratio_bound (n i j : ℕ) :
    (Local.ratio n 7 (4*j+i+1):ℝ) ≤ 4 / 7^(j+1) := by
  have hh := Local.root_bound (by decide : Nat.Prime 7) (by decide) n j
    (show 4*j+1≤4*j+i+1 by omega)
  unfold Local.ratio
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have ht := Nat.mul_le_mul_right (7^(j+1)) hh
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel (by omega)] at ht
  exact_mod_cast ht

theorem ratio_block (n j k : ℕ) :
    (∑ i ∈ range (4*k), (Local.ratio n 7 (4*j+i+1):ℝ)) ≤ (8/3)/7^j := by
  induction k generalizing j with
  | zero => simp; positivity
  | succ k ih =>
    have h₁ : (∑ i ∈ range 4, (Local.ratio n 7 (4*j+i+1):ℝ)) ≤
        ∑ _i ∈ range 4, (4:ℝ)/7^(j+1) := sum_le_sum (fun i _ => ratio_bound ..)
    rw [Nat.mul_succ,add_comm (4*k),sum_range_add]
    simp_rw [show ∀ i,4*j+(4+i) = 4*(j+1)+i by intro;omega]
    apply (add_le_add h₁ (ih (j+1))).trans
    simp only [sum_const,card_range,nsmul_eq_mul,pow_succ]
    push_cast
    apply le_of_eq
    ring

theorem ratio_tail (n j k : ℕ) :
    (∑ i ∈ range k, (Local.ratio n 7 (4*j+i+1):ℝ)) ≤ (8/3)/7^j :=
  (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : k ≤ 4*k))
    (fun i _ _ => ratio_pos n (4*j+i+1))).trans (ratio_block ..)

end
end A262954.Wide

namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
open BoxSum

def centered (c n : ℕ) (u : ℝ) (d : ℕ) :=
  (if d%2=1 ∧ ¬7∣d then coeff c n d else 0) - if d=1 then u else 0

theorem center_eq (h : 0<X) (w : ℕ → ℝ) (c n : ℕ) (u : ℝ) :
    BoxSum.block (fun d => w d * centered c n u d) 0 X =
      primeSum c n X w - u*w 1 := by
  have h₁ : 1 ∈ Ioc 0 X := mem_Ioc.mpr ⟨by omega,h⟩
  have he : (Ioc 0 X).filter (fun d => d%2=1 ∧ ¬7∣d) = reducedSet X := by
    ext d;rw [mem_filter,mem_Ioc,reduced_mem];tauto
  unfold centered BoxSum.block
  simp only [mul_sub,mul_ite,mul_zero,sum_sub_distrib,← sum_filter,he]
  have h₂ : (Ioc 0 X).filter (fun d => d=1) = {1} := by ext d;simp;grind
  rw [h₂,sum_singleton,mul_comm _ u,primeSum]
  congr 1
  exact sum_congr rfl fun d _ => mul_comm ..

def near (c n Y X : ℕ) (u ε : ℝ) :=
  ∀ i, Y≤ i → i≤X → |primeSum c n i (fun _ => 1) - u| ≤ ε

theorem compare (hy : 0<Y) (hx : Y≤X) (h : near c n Y X u ε) (w : ℕ → ℝ)
    (hf : ∀ i, 0< i → i≤Y → w i = w Y) (hw : ∀ i, 0≤w i) (ha : Antitone w) :
    |primeSum c n X w - u*w 1| ≤ w 1*ε := by
  have hb (i) (hi : Y≤ i) (ht : i≤X) : |BoxSum.block (centered c n u) 0 i| ≤ ε := by
    have hh := center_eq (hy.trans_le hi) (fun _ => 1) c n u
    simp only [one_mul,mul_one] at hh
    rw [hh];exact h i hi ht
  rw [← center_eq (hy.trans_le hx),hf 1 (by decide) hy]
  exact flat_abel hy hx hf hb (fun i _ _ => hw i) (fun i _ _ => ha (Nat.le_succ i))

end
end A262954.Wide

namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
def onSeven (w : ℕ → ℝ) (j e : ℕ) := scaled w e j

def deviation (c n X : ℕ) (w : ℕ → ℝ) (u : ℝ) (j : ℕ) :=
  primeSum c n X (onSeven w j) - u*scaled w 1 j

theorem prime_local (c n X k : ℕ) (w : ℕ → ℝ) :
    primeSum c n X (local7 c n k w) =
    seven n c 1 k (fun j => primeSum c n X (onSeven w j)) := by
  unfold primeSum local7 seven onSeven
  simp only [mul_sub,mul_sum,sum_sub_distrib]
  rw [sum_comm (s:=reducedSet X) (t:=range k)]
  congr 1
  · apply sum_congr rfl
    intro e he
    have hh : share c n e = share c n 1 := by
      simp [share,(reduced_mem.mp he).2.2.2]
    rw [hh];ring
  · apply sum_congr rfl
    intro j hj
    rw [sum_mul,mul_sum]
    apply sum_congr rfl
    intro e he
    ring

theorem deviation_eq (hk : X<7^(k+1)) (c n : ℕ) (w : ℕ → ℝ) (hs : ∀ d, X<d → w d=0)
    (u : ℝ) :
    whole c n X w - u*local7 c n k w 1 =
      seven n c 1 k (deviation c n X w u) := by
  rw [extract hk c n w hs,prime_local,local7,seven,seven,seven,mul_sub,mul_sum]
  simp only [deviation,sub_mul,mul_sub,sum_sub_distrib]
  have hh : (∑ i ∈ range k, (-1:ℝ)^i *
        (u * scaled w 1 (i+1) * (Local.ratio n 7 (i+1):ℝ))) =
      ∑ i ∈ range k, u*((-1:ℝ)^i * (scaled w 1 (i+1)*Local.ratio n 7 (i+1))) :=
    sum_congr rfl fun i _ => by ring
  rw [hh]
  ring

theorem deviation_near (hy : 0<Y) (hx : Y≤X) (h : near c n Y X u ε) (w : ℕ → ℝ)
    (hf : ∀ i, 0< i → i≤Y → w (7^j*i) = w (7^j*Y)) (hw : ∀ i, 0≤w i) (ha : Antitone w)
    (he : 0 ≤ ε) : |deviation c n X w u j| ≤ w 1*ε :=
  (compare hy hx h (onSeven w j) hf (fun i => hw _)
    (fun _ _ hh => ha (Nat.mul_le_mul_left _ hh))).trans
    (mul_le_mul_of_nonneg_right (ha (by exact Nat.succ_le_of_lt (by positivity) : 1≤7^j*1)) he)

end
end A262954.Wide

namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
theorem bound_interval (f : ℕ → ℝ) (n : ℕ) (hu : 0≤u)
    (hf : ∀ i, i<k → |f (4*j+i+1)| ≤ u) :
    |∑ i ∈ range k, (-1:ℝ)^(4*j+i) *
        (f (4*j+i+1)*(Local.ratio n 7 (4*j+i+1):ℝ))| ≤ u*((8/3)/7^j) := by
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (ratio_tail n j k) hu)
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (ratio_pos ..)]
  exact mul_le_mul_of_nonneg_right (hf i (mem_range.mp hi)) (ratio_pos ..)

theorem control_seven (c n : ℕ) (f : ℕ → ℝ) (hu : 0≤u) (hv : 0≤v)
    (hf : ∀ i, i≤4*j → |f i| ≤ u) (hg : ∀ i, |f i| ≤ v) :
    |seven n c 1 (4*j+k) f| ≤ 11/3*u + (8/3)/7^j*v := by
  have h₀ := share_bounds c n 1
  have h₁ : |share c n 1 * f 0| ≤ u := by
    rw [abs_mul,abs_of_nonneg (show 0≤ share c n 1 by linarith)]
    exact (mul_le_of_le_one_left (abs_nonneg _) h₀.2).trans (hf 0 (by omega))
  have h₂ := bound_interval (j:=0) (k:=4*j) f n hu (fun i hi => hf _ (by omega))
  simp only [Nat.mul_zero,zero_add,pow_zero,div_one] at h₂
  have h₃ := bound_interval (j:=j) (k:=k) f n hv (fun i _ => hg _)
  rw [seven,sum_range_add]
  exact (abs_sub _ _).trans ((add_le_add h₁ ((abs_add_le ..).trans
    (add_le_add h₂ h₃))).trans (by apply le_of_eq; ring))

theorem estimate (hy : 0<Y) (hx : Y≤X) (hk : X<7^(4*j+k+1))
    (he : 0≤ε) (hv : 0≤v) (h : near c n Y X u ε) (h' : near c n 1 X u v)
    (w : ℕ → ℝ) (hs : ∀ d, X<d → w d=0)
    (hf : ∀ i, 0< i → i≤7^(4*j)*Y → w i = w 1) (hw : ∀ i, 0≤w i) (ha : Antitone w) :
    |whole c n X w - u*local7 c n (4*j+k) w 1| ≤
      (11/3*ε + (8/3)/7^j*v)*w 1 := by
  rw [deviation_eq hk c n w hs]
  have hl (i) (hi : i≤4*j) : |deviation c n X w u i| ≤ w 1*ε := by
    apply deviation_near hy hx h w _ hw ha he
    intro a hp hu
    have hh := Nat.pow_le_pow_right (by decide : 0<7) hi
    rw [hf _ (by positivity) (Nat.mul_le_mul hh hu),
        hf _ (by positivity) (Nat.mul_le_mul_right _ hh)]
  have hb (i) : |deviation c n X w u i| ≤ w 1*v := by
    exact deviation_near (by decide) (hy.trans_le hx) h' w
      (fun a hp hu => by rw [show a=1 by omega]) hw ha hv
  exact (control_seven c n _ (mul_nonneg (hw _) he) (mul_nonneg (hw _) hv)
    hl hb).trans (by apply le_of_eq;ring)

end
end A262954.Wide

namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
structure Profile (c n T : ℕ) where
  j : ℕ
  Y : ℕ
  u : ℝ
  ε : ℝ
  v : ℝ
  early : 0<Y
  limit : 2*(7^(4*j)*Y)<T
  positive : 0≤u
  posE : 0≤ε
  posV : 0≤v
  tail : near c n Y (2*T) u ε
  full : near c n 1 (2*T) u v

def Profile.bound (p : Profile c n T) : ℝ :=
  3*p.u/7 - 22*p.ε/3 - 16*p.v/(3*7^p.j)

theorem Profile.floor (p : Profile c n T) (g : Data n H T) (hi : i<H) (m : ℕ) :
    p.bound ≤ (avg c n H T m i).re := by
  let w := Majority.weight T m (res n i)
  let k := 4*p.j+2*T
  have ht := p.limit
  have hp := p.early
  have hy := Nat.le_mul_of_pos_left p.Y (by positivity : 0<7^(4*p.j))
  have hh : 2*T<7^(k+1) := by
    exact lt_of_le_of_lt (by unfold k;omega : 2*T≤k+1) (Nat.lt_pow_self (by decide : 1<7))
  have hf (d) (hd : d≤7^(4*p.j)*p.Y) : w d=2 := by
    unfold w
    rw [Majority.weight,if_pos (by omega)]
  have h₁ : w 1=2 := hf _ (by omega)
  have hr : res n i ≤ T^2 := by unfold res;have := g.upper;omega
  have hwn := weight_nn g.pos hr m
  have hwa := weight_anti g.pos hr m
  have he := estimate hp (by omega) hh p.posE p.posV p.tail p.full w (weight_stop _ _ _)
    (fun d _ hd => (hf d hd).trans h₁.symm) hwn hwa
  have hl : 3/14*w 1 ≤ local7 c n k w 1 := by
    have hh' := (seven_bounds n c 1 k (scaled w 1) (fun i => hwn _)
      (fun i => hwa (Nat.mul_le_mul_right 1 (Nat.pow_le_pow_right
        (by decide : 0<7) (Nat.le_succ i))))).1
    simpa only [local7,scaled,pow_zero,one_mul] using hh'
  rw [h₁] at hl he
  rw [whole_eq_avg g hi,Profile.bound]
  have hg := mul_le_mul_of_nonneg_left hl p.positive
  change p.bound ≤ whole c n (2*T) w
  unfold Profile.bound
  unfold k at hg
  rw [show 16*p.v/(3*7^p.j) = (8/3)/7^p.j*p.v*2 by ring]
  linarith only [hg,(abs_le.mp he).1]

theorem from_profile (hn : 40000000<n) (hf : ¬GoalAt n)
    (a : Profile 1 n (spanT n)) (b : Profile 2 n (spanT n)) (hu : 0≤a.bound+b.bound) :
    ∃ r<height n, locked n r ∧ measure n r (oscillatory n) ≤
      8/(↑(8*n+1:ℕ):ℝ)-length n*(a.bound+b.bound)/216 := by
  apply defeat hn hf hu
  intro i hi
  rw [model,Complex.add_re]
  exact add_le_add (a.floor (setup hn) hi _) (b.floor (setup hn) hi _)

end
end A262954.Wide

namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
variable {l h' : ℝ}

def partialSum (f : ℕ → ℝ) (X : ℕ) := ∑ i ∈ Ioc 0 X, f i

def within (f : ℕ → ℝ) (Y X : ℕ) (l u : ℝ) :=
  ∀ i, Y≤ i → i≤X → l≤partialSum f i ∧ partialSum f i≤u

theorem pref_center (f w : ℕ → ℝ) (u : ℝ) (hx : 0<X) :
    BoxSum.block (fun i => w i * (f i - if i=1 then u else 0)) 0 X =
      partialSum (fun i => w i*f i) X - w 1*u := by
  unfold BoxSum.block partialSum
  simp only [mul_sub,mul_ite,mul_zero,sum_sub_distrib]
  rw [sum_ite_eq',if_pos (mem_Ioc.mpr ⟨Nat.one_pos,hx⟩)]

theorem weighted_within (hy : 0<Y) (hx : Y≤X) {f w : ℕ → ℝ} (h : within f Y X l u)
    (hf : ∀ i, 0< i → i≤Y → w i = w Y) (hw : ∀ i, 0≤w i) (ha : Antitone w) :
    w 1*l ≤ partialSum (fun i => w i*f i) X ∧ partialSum (fun i => w i*f i) X ≤ w 1*u := by
  let z := (l+u)/2
  have hb (i) (hi : Y≤ i) (ht : i≤X) :
      |BoxSum.block (fun i => f i - if i=1 then z else 0) 0 i| ≤ (u-l)/2 := by
    have he := pref_center f (fun _ => 1) z (hy.trans_le hi)
    simp only [one_mul] at he
    rw [he,abs_le]
    unfold z
    constructor <;> linarith only [h i hi ht]
  have hh := BoxSum.flat_abel hy hx hf hb (fun i _ _ => hw i) (fun i _ _ => ha (Nat.le_succ i))
  rw [pref_center _ _ _ (hy.trans_le hx),← hf 1 (by decide) hy,abs_le] at hh
  unfold z at hh
  constructor <;> linarith only [hh]

def reducedCoeff (c n d : ℕ) := if d%2=1 ∧ ¬7∣d then coeff c n d else 0

theorem as_partialSum (c n X : ℕ) (w : ℕ → ℝ) :
    primeSum c n X w = partialSum (fun d => w d * reducedCoeff c n d) X := by
  have he : (Ioc 0 X).filter (fun d => d%2=1 ∧ ¬7∣d) = reducedSet X := by
    ext d;rw [mem_filter,mem_Ioc,reduced_mem];tauto
  unfold partialSum reducedCoeff primeSum
  simp only [mul_ite,mul_zero,← sum_filter,he]
  exact sum_congr rfl fun d _ => mul_comm ..

theorem trim_partialSum (hx : Y≤X) (f : ℕ → ℝ) (hs : ∀ i, Y< i → f i=0) :
    partialSum f X = partialSum f Y := by
  symm
  apply sum_subset (Ioc_subset_Ioc le_rfl hx)
  intro i hi hh
  apply hs i
  rw [mem_Ioc] at hi hh;omega

end
end A262954.Wide

namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
def start (T d : ℕ) := max 1 ((T-1)/(2*d))

theorem start_pos (T d : ℕ) : 0 < start T d := by unfold start;omega

theorem start_le (hd : 0<d) (ht : d≤2*T) : start T d ≤ 2*T/d := by
  apply max_le
  · rw [Nat.le_div_iff_mul_le hd,one_mul];exact ht
  rw [Nat.le_div_iff_mul_le hd]
  have h := Nat.div_mul_le_self (T-1) (2*d)
  rw [← mul_assoc,mul_comm _ 2,mul_assoc] at h
  omega

theorem first_flat (ht : 0<T) (hd : 0<d) (m R : ℕ) (hi : 0< i) (he : i≤ start T d) :
    Majority.weight T m R (d*i) = Majority.weight T m R (d*start T d) := by
  by_cases h : start T d=1
  · rw [show i=start T d by omega]
  have hh : 2*(d*start T d)<T := by
    have hu : start T d ≤ (T-1)/(2*d) := by unfold start at *;omega
    rw [Nat.le_div_iff_mul_le (by positivity)] at hu
    rw [← mul_assoc,mul_comm (2*d)]
    omega
  rw [Majority.weight,Majority.weight,if_pos hh,if_pos (lt_of_le_of_lt
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left d he)) hh)]

def lowerScale (T d : ℕ) (u : ℝ) := if 2*d<T then 2*u else min 0 (2*u)
def upperScale (T d : ℕ) (u : ℝ) := if 2*d<T then 2*u else max 0 (2*u)

theorem scale_compare (ht : 0<T) (hr : R≤T^2) (hu : d≤2*T) (m : ℕ) (u : ℝ) :
    lowerScale T d u ≤ Majority.weight T m R d * u ∧
    Majority.weight T m R d * u ≤ upperScale T d u := by
  unfold lowerScale upperScale
  split
  · rename_i hh;rw [Majority.weight,if_pos hh];exact ⟨le_rfl,le_rfl⟩
  have hv := weight_in ht hr hu m
  rcases le_total 0 u with he|he
  · exact ⟨min_le_of_left_le (mul_nonneg hv.1 he),le_max_of_le_right
      (mul_le_mul_of_nonneg_right hv.2 he)⟩
  exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_right hv.2 he),le_max_of_le_left
    (mul_nonpos_of_nonneg_of_nonpos hv.1 he)⟩

def atScale (c n T m R j : ℕ) :=
  primeSum c n (2*T) (onSeven (Majority.weight T m R) j)

theorem bound_scale (ht : 0<T) (hr : R≤T^2) (hu : 7^j≤2*T) (m : ℕ)
    (h : within (reducedCoeff c n) (start T (7^j)) (2*T/7^j) u v) :
    lowerScale T (7^j) u ≤ atScale c n T m R j ∧
    atScale c n T m R j ≤ upperScale T (7^j) v := by
  have hd : 0<7^j := by positivity
  have he := weighted_within (w:=onSeven (Majority.weight T m R) j)
    (start_pos ..) (start_le hd hu) h (fun _ => first_flat ht hd m R)
    (fun i => weight_nn ht hr _ _) (fun _ _ hi => weight_anti ht hr m (Nat.mul_le_mul_left _ hi))
  simp only [onSeven,scaled,mul_one] at he
  rw [atScale,as_partialSum,trim_partialSum (Nat.div_le_self (2*T) (7^j)) _ (by
    intro i hi
    rw [Nat.div_lt_iff_lt_mul hd,mul_comm i] at hi
    rw [onSeven,scaled,weight_stop _ _ _ _ hi,zero_mul])]
  exact ⟨(scale_compare ht hr hu m u).1.trans he.1, he.2.trans (scale_compare ht hr hu m v).2⟩

end
end A262954.Wide

namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
structure Envelope (c n T : ℕ) where
  lo : ℕ → ℝ
  hi : ℕ → ℝ
  bounds : ∀ j, 7^j ≤ 2*T →
    within (reducedCoeff c n) (start T (7^j)) (2*T/7^j) (lo j) (hi j)

def Envelope.edge (b : Envelope c n T) (j : ℕ) :=
  if 0 ≤ (-1:ℝ)^j then lowerScale T (7^j) (b.lo j) else upperScale T (7^j) (b.hi j)

def Envelope.floor (b : Envelope c n T) :=
  seven n c 1 (Nat.log 7 (2*T)) b.edge

theorem Envelope.sign (b : Envelope c n T) (ht : 0<T) (hr : R≤T^2)
    (hj : 7^j ≤ 2*T) (m : ℕ) :
    (-1:ℝ)^j*b.edge j ≤ (-1:ℝ)^j*atScale c n T m R j := by
  have h := bound_scale ht hr hj m (b.bounds j hj)
  rw [Envelope.edge]
  split
  · exact mul_le_mul_of_nonneg_left h.1 (by assumption)
  exact mul_le_mul_of_nonpos_left h.2 (by linarith)

theorem Envelope.bound (b : Envelope c n T) (g : Data n H T) (hi : i<H) (m : ℕ) :
    b.floor ≤ (avg c n H T m i).re := by
  have ht := g.pos
  have hr : res n i ≤ T^2 := by unfold res;have := g.upper;omega
  rw [whole_eq_avg g hi,extract (Nat.lt_pow_succ_log_self (by decide : 1<7) (2*T)) c n _
    (weight_stop _ _ _),prime_local]
  change b.floor ≤ seven n c 1 _ (atScale c n T m (res n i))
  rw [Envelope.floor,seven,seven]
  apply sub_le_sub
  · have h := b.sign ht hr (by simp;omega : 7^0≤2*T) m
    rw [pow_zero,one_mul,one_mul] at h
    exact mul_le_mul_of_nonneg_left h ((by norm_num : (0:ℝ)≤1/2).trans (share_bounds ..).1)
  apply sum_le_sum
  intro j hj
  have hh : 7^(j+1) ≤ 2*T := (Nat.pow_le_pow_right (by decide : 0<7)
    (show j+1 ≤ Nat.log 7 (2*T) from mem_range.mp hj)).trans (Nat.pow_log_le_self _ (by omega))
  have h := mul_le_mul_of_nonneg_right (b.sign ht hr hh m) (ratio_pos n (j+1))
  rw [pow_succ,mul_neg_one,neg_mul,neg_mul,neg_mul,neg_mul,neg_le_neg_iff] at h
  rwa [← mul_assoc,← mul_assoc]

theorem from_envelope (hn : 40000000<n) (hf : ¬GoalAt n)
    (a : Envelope 1 n (spanT n)) (b : Envelope 2 n (spanT n)) (hu : 0≤a.floor+b.floor) :
    ∃ r<height n, locked n r ∧ measure n r (oscillatory n) ≤
      8/(↑(8*n+1:ℕ):ℝ)-length n*(a.floor+b.floor)/216 := by
  apply defeat hn hf hu
  intro i hi
  rw [model,Complex.add_re]
  exact add_le_add (a.bound (setup hn) hi _) (b.bound (setup hn) hi _)

end
end A262954.Wide

namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
def combined (n d : ℕ) : ℝ :=
  if d%2=1 then (mean 1 n d).re + (mean 2 n d).re else 0

theorem combined_at (hd : d%2=1) (n : ℕ) :
    combined n d = (share 1 n d * (chi 1 d:ℝ) + (chi 2 d:ℝ))*(blocked n d).card/d := by
  rw [combined,if_pos hd,site_eq hd,site_eq hd,show share 2 n d=1 by simp [share]]
  ring

theorem model_eq (hn : 40000000<n) (hi : i<height n) :
    (model n i).re = partialSum
      (fun d => Majority.weight (spanT n) (12*bits n) (res n i) d * combined n d)
      (2*spanT n) := by
  have hh : (Ioc 0 (2*spanT n)).filter (fun d => d%2=1) = roughSet 2 (2*spanT n) := by
    ext d;rw [mem_filter,mem_Ioc,odd_mem];tauto
  rw [model,Complex.add_re,whole_eq_avg (setup hn) hi,whole_eq_avg (setup hn) hi]
  unfold whole partialSum combined
  simp only [mul_ite,mul_zero,← sum_filter,hh,← sum_add_distrib]
  exact sum_congr rfl fun d _ => by ring

theorem range_mean (ht : 2<T) (hr : R≤T^2) (m : ℕ) (f : ℕ → ℝ)
    (h : ∀ d, start T 1 ≤ d → d ≤ 2*T → u ≤ partialSum f d) :
    2*u ≤ partialSum (fun d => Majority.weight T m R d * f d) (2*T) := by
  have hp : 0<T := by omega
  have hy := start_le (by decide : 0<1) (show 1≤2*T by omega)
  rw [Nat.div_one] at hy
  obtain ⟨b,hb,hmax⟩ := exists_max_image (Icc (start T 1) (2*T)) (partialSum f)
    (nonempty_Icc.mpr hy)
  have hh : within f (start T 1) (2*T) u (partialSum f b) :=
    fun d hl hu => ⟨h d hl hu,hmax d (mem_Icc.mpr ⟨hl,hu⟩)⟩
  have he := (weighted_within (w:=Majority.weight T m R) (start_pos ..) hy hh
    (fun i hi hi' => by simpa using first_flat hp (by decide : 0<1) m R hi hi')
    (weight_nn hp hr m) (weight_anti hp hr m)).1
  rwa [show Majority.weight T m R 1 = 2 by rw [Majority.weight,if_pos (by omega)]] at he

theorem joint_bound (hn : 40000000<n) (hi : i<height n)
    (h : ∀ d, start (spanT n) 1 ≤ d → d ≤ 2*spanT n → u ≤ partialSum (combined n) d) :
    2*u ≤ (model n i).re := by
  have hu := (setup hn).upper
  have ht : 2<spanT n := by by_contra! hh;nlinarith
  rw [model_eq hn hi]
  exact range_mean ht (by unfold res;omega) _ _ h

end
end A262954.Wide

namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
def baseTerm (m j : ℕ) (u : ℝ) :=
  u^j*(1-u)^(2*m-j)*(((2*m).choose j:ℝ)*(N m:ℝ))

theorem derivTerm (u : ℝ) (hj : j≤2*m) :
    HasDerivAt (Majority.term m (j+1)) (baseTerm m j u - baseTerm m (j+1) u) u := by
  have ht := ((((hasDerivAt_id' u).pow (j+1)).fun_mul
    (((hasDerivAt_id' u).const_sub 1).pow (N m-(j+1)))).mul_const
    (((N m).choose (j+1)):ℝ))
  have h₁ : ((2*m).choose j:ℝ)*(N m:ℝ) = (((N m).choose (j+1)):ℝ)*(↑(j+1:ℕ):ℝ) := by
    rw [mul_comm];exact_mod_cast Nat.add_one_mul_choose_eq (2*m) j
  have h₂ : ((2*m).choose (j+1):ℝ)*(N m:ℝ) =
      (((N m).choose (j+1)):ℝ)*(↑(N m-(j+1):ℕ):ℝ) := by
    exact_mod_cast Nat.choose_mul_succ_eq (2*m) (j+1)
  rw [baseTerm,baseTerm,h₁,h₂,show 2*m-j=N m-(j+1) by unfold N;omega,
      show 2*m-(j+1)=N m-(j+1)-1 by unfold N;omega]
  convert ht using 1
  all_goals try rfl
  all_goals simp only [Pi.pow_apply,Nat.add_sub_cancel] <;> ring

theorem vote_tail (m : ℕ) (u : ℝ) :
    vote m u = 2*∑ i ∈ range (m+1), Majority.term m (m+i+1) u := by
  rw [vote,show N m+1=m+1+(m+1) by unfold N;omega,sum_range_add]
  rw [sum_eq_zero (s:=range (m+1)) (fun i hi => if_neg
    (not_lt.mpr (Nat.le_of_lt_succ (mem_range.mp hi)))),zero_add]
  congr 1
  exact sum_congr rfl fun i _ => by rw [if_pos (by omega),show m+1+i=m+i+1 by omega]

def steep (m : ℕ) (u : ℝ) :=
  2*((u*(1-u))^m*((2*m).choose m*(N m:ℝ)))

theorem derivVote (m : ℕ) (u : ℝ) : HasDerivAt (vote m) (steep m u) u := by
  have hh := HasDerivAt.fun_sum (u:=range (m+1)) (A:=fun i => Majority.term m (m+i+1))
    (A':=fun i => baseTerm m (m+i) u - baseTerm m (m+i+1) u)
    (fun i hi => derivTerm u (by have := mem_range.mp hi;omega))
  have he := sum_range_sub' (fun i => baseTerm m (m+i) u) (m+1)
  simp only [← Nat.add_assoc,add_zero] at he
  rw [he,show baseTerm m (m+m+1) u = 0 by
    rw [baseTerm,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_mul,mul_zero],sub_zero] at hh
  rw [show vote m = fun u => 2*∑ i ∈ range (m+1), Majority.term m (m+i+1) u from
      funext (vote_tail m)]
  have h : steep m u = 2*baseTerm m m u := by
    rw [steep,baseTerm,show 2*m-m=m by omega,mul_pow]
  rw [h]
  exact hh.const_mul 2

end
end A262954.Wide

namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
def peak (m : ℕ) := steep m (1/2)

theorem peak_formula (m : ℕ) :
    peak m = 2*((1/4:ℝ)^m*(m.centralBinom*(2*(m:ℝ)+1))) := by
  unfold peak steep N Nat.centralBinom
  push_cast
  ring

theorem peak_rec (m : ℕ) :
    (2*(m:ℝ)+2)*peak (m+1)=(2*(m:ℝ)+3)*peak m := by
  have hc : (↑m+1:ℝ)*(m+1).centralBinom = 2*(2*(m:ℝ)+1)*m.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ m
  rw [peak_formula,peak_formula,pow_succ,Nat.cast_add,Nat.cast_one]
  linear_combination ((1/4:ℝ)^m*(2*(m:ℝ)+3)) * hc

theorem peak_bound (m : ℕ) : 3*peak m^2 ≤ 12+16*(m:ℝ) := by
  induction m with
  | zero => norm_num [peak_formula,Nat.centralBinom]
  | succ m ih =>
    have hh := mul_le_mul_of_nonneg_left ih (sq_nonneg (2*(m:ℝ)+3))
    rw [← mul_assoc,mul_right_comm _ 3,← mul_pow,← peak_rec] at hh
    rw [Nat.cast_add,Nat.cast_one]
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<(2*(m:ℝ)+2)^2 by positivity)
    linarith only [hh]

theorem steep_nonneg (hu : 0≤u) (hu' : u≤1) (m : ℕ) : 0 ≤ steep m u := by
  unfold steep
  have : 0≤1-u := by linarith
  positivity

theorem steep_le (hu : 0≤u) (hu' : u≤1)
    (h : u*(1-u) ≤ v*(1-v)) (m : ℕ) : steep m u ≤ steep m v := by
  have : 0 ≤ u*(1-u) := mul_nonneg hu (by linarith)
  unfold steep
  gcongr

theorem steep_peak (hu : 0≤u) (hu' : u≤1) (m : ℕ) : steep m u ≤ peak m :=
  steep_le hu hu' (by nlinarith [sq_nonneg (u-1/2)]) m

theorem peak_nn (m : ℕ) : 0 ≤ peak m := steep_nonneg (by norm_num) (by norm_num) m

end
end A262954.Wide
