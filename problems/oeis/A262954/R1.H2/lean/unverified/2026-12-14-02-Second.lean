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

namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
def incline (m : ℕ) (x : ℝ) := steep m (min x (1/2))
def roll (m : ℕ) (x : ℝ) := ∫ y in (0:ℝ)..x, incline m y
def slack (m : ℕ) (x : ℝ) := roll m x - vote m x

structure Rising (f g : ℝ → ℝ) (P : ℝ) : Prop where
  diff : ∀ x, HasDerivAt f (g x) x
  bounds : ∀ x : ℝ, 0≤x → x≤1 → 0≤g x ∧ g x≤P
  mono : ∀ x y : ℝ, 0≤x → x≤y → y≤1 → g x ≤ g y

theorem rising_roll (m : ℕ) : Rising (roll m) (incline m) (peak m) := by
  constructor
  · intro x
    have hc : Continuous (incline m) := by unfold incline steep;fun_prop
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  · intro x hx hl
    have ha : 0 ≤ min x (1/2) := le_min hx (by norm_num)
    have hb : min x (1/2) ≤ 1 := (min_le_left ..).trans hl
    exact ⟨steep_nonneg ha hb m,steep_peak ha hb m⟩
  · intro x y hx hy hu
    have h₁ := min_le_min_right (1/2:ℝ) hy
    have h₂ : min y (1/2) ≤ 1/2 := min_le_right ..
    unfold incline
    apply steep_le (le_min hx (by norm_num)) (by linarith)
    nlinarith only [h₁,h₂]

theorem rising_slack (m : ℕ) :
    Rising (slack m) (fun x => incline m x - steep m x) (peak m) := by
  constructor
  · intro x
    exact ((rising_roll m).diff x).sub (derivVote m x)
  · intro x hx hl
    have ha := (rising_roll m).bounds x hx hl
    refine ⟨?_,sub_le_self _ (steep_nonneg hx hl m) |>.trans ha.2⟩
    dsimp only [incline]
    rcases le_total x (1/2) with h|h
    · rw [min_eq_left h,sub_self]
    rw [min_eq_right h]
    exact sub_nonneg.mpr (steep_peak hx hl m)
  · intro x y hx hy hu
    rcases le_total x (1/2) with h|h
    · rw [incline,min_eq_left h,sub_self,incline]
      rcases le_total y (1/2) with hh|hh
      · rw [min_eq_left hh,sub_self]
      rw [min_eq_right hh]
      exact sub_nonneg.mpr (steep_peak (hx.trans hy) hu m)
    rw [incline,incline,min_eq_right h,min_eq_right (h.trans hy)]
    exact sub_le_sub_left (steep_le (hx.trans hy) hu (by nlinarith) m) _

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
variable {f g : ℝ → ℝ} {P x y : ℝ}

theorem by_deriv (h : u ≤ v) (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, u ≤ x → x ≤ v → 0 ≤ g x) : f u ≤ f v := by
  have hh : MonotoneOn f (Set.Icc u v) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt)
      (fun x hx => hg x (interior_subset hx).1 (interior_subset hx).2)
  exact hh (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h

theorem Rising.le (b : Rising f g P) (hu : 0≤u) (h : u≤v) (hv : v≤1) :
    f u ≤ f v :=
  by_deriv h b.diff (fun x hx hy => (b.bounds x (hu.trans hx) (hy.trans hv)).1)

theorem Rising.lip (b : Rising f g P) (hu : 0≤u) (h : u≤v) (hv : v≤1) :
    f v - f u ≤ P*(v-u) := by
  have hd (x) : HasDerivAt (fun x => P*x - f x) (P - g x) x := by
    have he := ((hasDerivAt_id' x).const_mul P).sub (b.diff x)
    rw [mul_one] at he
    exact he
  have hc := by_deriv h hd (fun x hx hy =>
    sub_nonneg.mpr (b.bounds x (hu.trans hx) (hy.trans hv)).2)
  linarith only [hc]

theorem Rising.diff_le (b : Rising f g P) (hx : 0≤x) (hy : x≤y)
    (hu : x≤u) (hv : v≤1) (hd : y-x ≤ v-u) :
    f y-f x ≤ f v-f u := by
  let w := y-x
  have he (t) : HasDerivAt (fun t => f (t+w)-f t) (g (t+w)-g t) t := by
    have hh := (b.diff (t+w)).comp t ((hasDerivAt_id' t).add_const w)
    rw [mul_one] at hh
    exact hh.sub (b.diff t)
  have hh := by_deriv hu he (fun t ht ht' => sub_nonneg.mpr <| b.mono t (t+w) (hx.trans ht)
    (by unfold w;linarith) (by unfold w;linarith))
  have ha := b.le (by unfold w;linarith : 0≤u+w) (by unfold w;linarith : u+w≤v) hv
  change f (x+w)-f x ≤ f (u+w)-f u at hh
  rw [show x+w=y by unfold w;ring] at hh
  exact hh.trans (sub_le_sub ha le_rfl)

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
def angle (T R d : ℕ) := if d≤2*T then Majority.pos T R d else 0

theorem start_cut (ht : 2<T) : 2*start T 1<T ∧ T≤2*(start T 1+1) ∧ start T 1<2*T := by
  unfold start;omega

theorem angle_in (ht : 2<T) (hr : R≤T^2) (hd : start T 1 < d) :
    0 ≤ angle T R d ∧ angle T R d ≤ 1 := by
  have := start_cut ht
  rw [angle];split
  · exact pos_in (by omega) hr (by omega) (by assumption)
  norm_num

theorem angle_anti (ht : 2<T) (hr : R≤T^2) (hd : start T 1 < d) :
    angle T R (d+1) ≤ angle T R d := by
  by_cases h : d+1≤2*T
  · have hp := (start_pos T 1).trans hd
    unfold angle Majority.pos
    rw [if_pos h,if_pos (show d≤2*T by omega)]
    gcongr <;> first | positivity | omega
  rw [angle,if_neg h]
  exact (angle_in ht hr hd).1

theorem angle_mono (hu : U≤R) (T d : ℕ) :
    angle T U d ≤ angle T R d := by
  unfold angle Majority.pos
  split
  · gcongr
  exact le_rfl

theorem angle_gap (ht : 2<T) (hu : U≤R) (hd : start T 1 < d) :
    angle T U d - angle T U (d+1) ≤ angle T R d - angle T R (d+1) := by
  by_cases h : d+1≤2*T
  · have hp := (start_pos T 1).trans hd
    have hv : ((R:ℝ)-U)/(↑(d+1:ℕ):ℝ) ≤ ((R:ℝ)-U)/d := by
      have h' : (U:ℝ)≤R := by exact_mod_cast hu
      gcongr <;> first | positivity | omega | linarith
    have hh := div_le_div_of_nonneg_right hv (by positivity : (0:ℝ)≤2*T)
    rw [sub_div,sub_div (R:ℝ) _ (d:ℝ)] at hh
    unfold angle Majority.pos
    rw [if_pos h,if_pos h,if_pos (show d≤2*T by omega),if_pos (show d≤2*T by omega)]
    simp only [sub_div] at *
    linarith only [hh]
  rw [show angle T U (d+1)=0 by simp [angle,h], show angle T R (d+1)=0 by simp [angle,h]]
  exact sub_le_sub (angle_mono hu T d) le_rfl

theorem vote_zero (m : ℕ) : vote m 0 = 0 := by
  rw [vote_tail]
  simp [Majority.term]

theorem as_vote (ht : 2<T) (hd : start T 1 < d) (R m : ℕ) :
    Majority.weight T m R d = vote m (angle T R d) := by
  have := start_cut ht
  rw [Majority.weight,if_neg (by omega),angle]
  split
  · rfl
  exact (vote_zero _).symm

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
def dropAt (f : ℝ → ℝ) (T d R : ℕ) := f (angle T R d) - f (angle T R (d+1))

def plusDrop (T m d R : ℕ) :=
  if d=start T 1 then 2 else dropAt (roll m) T d R

def minusDrop (T m d R : ℕ) :=
  if d=start T 1 then vote m (angle T R (d+1)) else dropAt (slack m) T d R

theorem paired (ht : 2<T) (hd : start T 1 ≤ d) (m R : ℕ) :
    Majority.weight T m R d - Majority.weight T m R (d+1) =
      plusDrop T m d R - minusDrop T m d R := by
  rw [as_vote ht (show start T 1<d+1 by omega),plusDrop,minusDrop]
  split
  · rename_i h
    rw [Majority.weight,if_pos (by rw [h];exact (start_cut ht).1)]
  rw [as_vote ht (by omega)]
  unfold dropAt slack
  ring

theorem drop_mono {f g : ℝ → ℝ} (hf : Rising f g u) (ht : 2<T)
    (hd : start T 1 < d) (hu : U≤R) (hr : R≤T^2) :
    0 ≤ dropAt f T d U ∧ dropAt f T d U ≤ dropAt f T d R := by
  have hh := (angle_in ht (hu.trans hr) (show start T 1<d+1 by omega)).1
  have he := angle_anti ht (hu.trans hr) hd
  exact ⟨sub_nonneg.mpr (hf.le hh he (angle_in ht (hu.trans hr) hd).2),
    hf.diff_le hh he (angle_mono hu T _) (angle_in ht hr hd).2 (angle_gap ht hu hd)⟩

theorem plus_mono (ht : 2<T) (hd : start T 1 ≤ d) (hu : U≤R) (hr : R≤T^2) (m : ℕ) :
    0 ≤ plusDrop T m d U ∧ plusDrop T m d U ≤ plusDrop T m d R := by
  unfold plusDrop
  split
  · norm_num
  exact drop_mono (rising_roll m) ht (by omega) hu hr

theorem minus_mono (ht : 2<T) (hd : start T 1 ≤ d) (hu : U≤R) (hr : R≤T^2) (m : ℕ) :
    0 ≤ minusDrop T m d U ∧ minusDrop T m d U ≤ minusDrop T m d R := by
  unfold minusDrop
  split
  · have ha := angle_in ht (hu.trans hr) (by omega : start T 1<d+1)
    exact ⟨vote_nn ha.1 ha.2 m, vote_mono ha.1 (angle_mono hu ..)
      (angle_in ht hr (by omega : start T 1<d+1)).2 m⟩
  exact drop_mono (rising_slack m) ht (by omega) hu hr

def transition (T : ℕ) := Icc (start T 1) (2*T)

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
theorem mass_identity (f : ℕ → ℝ) (h : a ≤ b) :
    (∑ d ∈ Icc a b, (f d - f (d+1))) = f a - f (b+1) := by
  have he := Finset.sum_Ico_sub f (h.trans (Nat.le_succ b))
  rw [show Ico a (b+1) = Icc a b by ext;simp] at he
  rw [← neg_inj,← sum_neg_distrib]
  simp only [neg_sub,he]

theorem mass_plus (ht : 2<T) (hr : R≤T^2) (m : ℕ) :
    (∑ d ∈ transition T, plusDrop T m d R) ≤ 2+peak m := by
  let l := start T 1
  have hh : l<2*T := (start_cut ht).2.2
  have he : transition T = insert l (Icc (l+1) (2*T)) := by
    ext d;unfold transition l;simp only [mem_insert,mem_Icc];unfold l at hh;omega
  rw [he,sum_insert (by simp)]
  have hu : (∑ d ∈ Icc (l+1) (2*T), plusDrop T m d R) =
      roll m (angle T R (l+1)) - roll m (angle T R (2*T+1)) := by
    rw [← mass_identity (fun d => roll m (angle T R d)) (show l+1 ≤ 2*T from hh)]
    exact sum_congr rfl fun d hd => by
      have hv := mem_Icc.mp hd
      rw [plusDrop,if_neg (by change d≠l;omega),dropAt]
  rw [hu,show plusDrop T m l R=2 by simp [plusDrop,l],add_le_add_iff_left]
  have h₁ := angle_in ht hr (show start T 1<l+1 from Nat.lt_succ_self _)
  rw [show angle T R (2*T+1) = 0 by simp [angle]]
  exact ((rising_roll m).lip le_rfl h₁.1 h₁.2).trans
    (mul_le_of_le_one_right (peak_nn m) (by simpa using h₁.2))

theorem mass_both (ht : 2<T) (hr : R≤T^2) (m : ℕ) :
    (∑ d ∈ transition T, (plusDrop T m d R + minusDrop T m d R)) ≤ 2+2*peak m := by
  have he : (∑ d ∈ transition T, (plusDrop T m d R - minusDrop T m d R)) = 2 := by
    unfold transition
    rw [sum_congr rfl (fun d hd => (paired ht (mem_Icc.mp hd).1 m R).symm)]
    rw [mass_identity (Majority.weight T m R) (start_cut ht).2.2.le,
      weight_stop m T R (2*T+1) (by omega),Majority.weight,if_pos (start_cut ht).1,sub_zero]
  rw [sum_sub_distrib] at he
  rw [sum_add_distrib]
  linarith only [he,mass_plus ht hr m]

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
def segments (f : ℕ → ℝ) (H : ℕ) (ε : ℝ) :=
  ∀ a b, a≤b → b≤H → |∑ i ∈ Ico a b, f i| ≤ ε

variable {f g : ℕ → ℝ}

theorem segments.nn (h : segments f H ε) : 0 ≤ ε := by
  simpa using h 0 0 le_rfl (Nat.zero_le _)

theorem split_floor (hf : segments f H ε) (ha : a≤b) (hb : b≤H) (ht : 0≤t)
    (hh : |∑ i ∈ Ico a b, (g i-t)*f i| ≤ (u-t)*ε) :
    |∑ i ∈ Ico a b, g i*f i| ≤ u*ε := by
  have he : (∑ i ∈ Ico a b, g i*f i) = (∑ i ∈ Ico a b, (g i-t)*f i) +
      t*∑ i ∈ Ico a b, f i := by simp_rw [sub_mul,sum_sub_distrib,← mul_sum];ring
  rw [he]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg ht]
  linarith only [hh,mul_le_mul_of_nonneg_left (hf a b ha hb) ht]

theorem dec_sum (hf : segments f H ε) (ha : a≤b) (hb : b≤H) (hu : 0≤u)
    (hg : ∀ i, a≤ i → i<b → 0≤g i ∧ g i≤u)
    (hm : ∀ i j, a≤ i → i≤j → j<b → g j≤g i) :
    |∑ i ∈ Ico a b, g i*f i| ≤ u*ε := by
  induction b,ha using Nat.le_induction generalizing g u with
  | base => simpa using mul_nonneg hu hf.nn
  | succ b h ih =>
    have he := hg b h (Nat.lt_succ_self _)
    apply split_floor hf (by omega) hb he.1
    rw [sum_Ico_succ_top h,sub_self,zero_mul,add_zero]
    exact ih (g:=fun i => g i-g b) (by omega) (sub_nonneg.mpr he.2)
      (fun i ha hi => ⟨sub_nonneg.mpr (hm i b ha hi.le (Nat.lt_succ_self _)),
        sub_le_sub (hg i ha (by omega)).2 le_rfl⟩)
      (fun i j ha hi hj => sub_le_sub (hm i j ha hi (by omega)) le_rfl)

theorem inc_sum (hf : segments f H ε) (ha : a≤b) (hb : b≤H) (hu : 0≤u)
    (hg : ∀ i, a≤ i → i<b → 0≤g i ∧ g i≤u)
    (hm : ∀ i j, a≤ i → i≤j → j<b → g i≤g j) :
    |∑ i ∈ Ico a b, g i*f i| ≤ u*ε := by
  induction ha using Nat.decreasingInduction generalizing g u with
  | self => simpa using mul_nonneg hu hf.nn
  | of_succ a h ih =>
    have he := hg a le_rfl h
    apply split_floor hf (by omega) hb he.1
    rw [sum_eq_sum_Ico_succ_bot h,sub_self,zero_mul,zero_add]
    exact ih (g:=fun i => g i-g a) (sub_nonneg.mpr he.2)
      (fun i ha hi => ⟨sub_nonneg.mpr (hm a i le_rfl (by omega) hi),
        sub_le_sub (hg i (by omega) hi).2 le_rfl⟩)
      (fun i j ha hi hj => sub_le_sub (hm i j (by omega) hi hj) le_rfl)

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
variable {f : ℕ → ℝ}

theorem location_nn (n i : ℕ) : 0 ≤ coord 1 (height n) i := by rw [location];positivity

theorem location_le (h : i≤j) (n : ℕ) :
    coord 1 (height n) i ≤ coord 1 (height n) j := by rw [location,location];gcongr

theorem coord_upper (hi : i<height n) : coord 1 (height n) i ≤ 1 :=
  (le_abs_self _).trans (coord_le hi)

theorem segments.masked (h : segments f (height n) ε) (hr : r<height n) :
    segments (fun i => square n r i*f i) (height n) ε := by
  intro a b ha hb
  let j := min b (max r a)
  let z := coord 1 (height n) r
  have hl : a ≤ j := by unfold j;omega
  have hu : j ≤ b := by unfold j;omega
  have he : 0 ≤ z := location_nn ..
  have he' : z ≤ 1 := coord_upper hr
  have h₁ : |∑ i ∈ Ico a j, square n r i*f i| ≤ z^2*ε := by
    apply dec_sum h hl (hu.trans hb) (sq_nonneg z)
    · intro i hi hi'
      have hz : coord 1 (height n) i ≤ z := location_le (by unfold j at hi';omega) n
      rw [Wide.square,sub_sq_comm]
      exact ⟨sq_nonneg _,pow_le_pow_left₀ (sub_nonneg.mpr hz)
        (sub_le_self z (location_nn ..)) 2⟩
    intro i k hi hk hk'
    rw [Wide.square,Wide.square,sub_sq_comm,sub_sq_comm _ (coord 1 (height n) r)]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (location_le (by unfold j at hk';omega) n))
      (sub_le_sub le_rfl (location_le hk n)) 2
  have h₂ : |∑ i ∈ Ico j b, square n r i*f i| ≤ (1-z)^2*ε := by
    apply inc_sum h hu hb (sq_nonneg _)
    · intro i hi hi'
      have hz : z ≤ coord 1 (height n) i := location_le (by unfold j at hi;omega) n
      exact ⟨sq_nonneg _,pow_le_pow_left₀ (sub_nonneg.mpr hz)
        (sub_le_sub (coord_upper (hi'.trans_le hb)) le_rfl) 2⟩
    intro i k hi hk hk'
    exact pow_le_pow_left₀ (sub_nonneg.mpr (location_le (by unfold j at hi;omega : r≤ i) n))
      (sub_le_sub (location_le hk n) le_rfl) 2
  rw [← sum_Ico_consecutive _ hl hu]
  apply (abs_add_le ..).trans
  apply (add_le_add h₁ h₂).trans
  rw [← add_mul]
  exact mul_le_of_le_one_left h.nn (by nlinarith only [he,he'])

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
theorem drop_inner (ht : 2<T) (hd : d≤2*T) (m R : ℕ) :
    (∑ b ∈ transition T, if d≤b then plusDrop T m b R-minusDrop T m b R else 0) =
      Majority.weight T m R d := by
  have hl := start_cut ht
  have he : (transition T).filter (fun b => d≤b) = Icc (max d (start T 1)) (2*T) := by
    ext; simp [transition];omega
  rw [← sum_filter,he,sum_congr rfl (fun b hb =>
    (paired ht (le_trans (le_max_right ..) (mem_Icc.mp hb).1) m R).symm),
    mass_identity (Majority.weight T m R) (by omega),
    weight_stop m T R (2*T+1) (by omega),sub_zero]
  rcases le_total d (start T 1) with hh|hh
  · rw [max_eq_right hh,Majority.weight,Majority.weight,if_pos hl.1,if_pos (by omega)]
  rw [max_eq_left hh]

theorem drop_formula (ht : 2<T) (m R : ℕ) (f : ℕ → ℝ) :
    BoxSum.block (fun d => Majority.weight T m R d*f d) 0 (2*T) =
      ∑ b ∈ transition T, (plusDrop T m b R-minusDrop T m b R)*BoxSum.block f 0 b := by
  have he (b) (hb : b ∈ transition T) :
      BoxSum.block f 0 b = ∑ d ∈ Ioc 0 (2*T), if d≤b then f d else 0 := by
    have hh := (mem_Icc.mp hb).2
    rw [← sum_filter,show (Ioc 0 (2*T)).filter (fun d => d≤b) = Ioc 0 b by
      ext; simp only [mem_filter,mem_Ioc];omega]
    rfl
  rw [sum_congr rfl (fun b hb => congrArg (fun s => (plusDrop T m b R-minusDrop T m b R)*s)
    (he b hb))]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun d hd => by
    dsimp only
    rw [← drop_inner ht (mem_Ioc.mp hd).2, sum_mul]
    exact sum_congr rfl fun b _ => by simp only [ite_mul,zero_mul,mul_ite,mul_zero]

theorem span_big (hn : 40000000<n) : 2<spanT n := by
  have := (setup hn).upper;by_contra! hh;nlinarith

def drops (n d i : ℕ) :=
  plusDrop (spanT n) (12*bits n) d (res n i) - minusDrop (spanT n) (12*bits n) d (res n i)

theorem osc_front (hn : 40000000<n) (hi : i<height n) :
    (oscillatory n i).re = ∑ d ∈ transition (spanT n), drops n d i*front n i d := by
  rw [osc_eq hn hi]
  exact drop_formula (span_big hn) _ _ _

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
variable {f g : ℕ → ℝ}

theorem segments.res_weight (hf : segments f H ε) (ht : 8*n+1 ≤ T^2)
    (h : ∀ {U R}, U≤R → R≤T^2 → 0≤g U ∧ g U ≤ g R) :
    segments (fun i => g (res n i)*f i) H (g (8*n+1)*ε) := by
  have h₀ (i) : res n i ≤ 8*n+1 := by unfold res;omega
  intro a b ha hb
  apply dec_sum hf ha hb (h le_rfl ht).1 (fun i _ _ => h (h₀ i) ht)
  intro i j _ hi _
  have hh : res n j ≤ res n i := by unfold res;have := Nat.pow_le_pow_left hi 4;omega
  exact (h hh ((h₀ i).trans ht)).2

def expense (n d : ℕ) := plusDrop (spanT n) (12*bits n) d (8*n+1) +
  minusDrop (spanT n) (12*bits n) d (8*n+1)

theorem segments.at_drop (hn : 40000000<n) (hf : segments f (height n) ε)
    (hd : d ∈ transition (spanT n)) :
    segments (fun i => drops n d i*f i) (height n) (expense n d*ε) := by
  have hh := (mem_Icc.mp hd).1
  have h₁ := hf.res_weight (setup hn).upper
    (g:=plusDrop (spanT n) (12*bits n) d) (fun hu hr => plus_mono (span_big hn) hh hu hr _)
  have h₂ := hf.res_weight (setup hn).upper
    (g:=minusDrop (spanT n) (12*bits n) d) (fun hu hr => minus_mono (span_big hn) hh hu hr _)
  intro a b ha hb
  simp only [drops,sub_mul,sum_sub_distrib,expense,add_mul]
  exact (abs_sub ..).trans (add_le_add (h₁ a b ha hb) (h₂ a b ha hb))

def rectangles (n : ℕ) (ε : ℝ) := ∀ d ∈ transition (spanT n),
  segments (fun i => front n i d) (height n) ε

def cost (n : ℕ) := 2+2*peak (12*bits n)

theorem rect_bound (hn : 40000000<n) (hr : r<height n) (he : 0≤ε) (hf : rectangles n ε) :
    segments (fun i => (mask (square n r) (oscillatory n) i).re) (height n) (cost n*ε) := by
  intro a b ha hb
  have heq (i) (hi : i ∈ Ico a b) : (mask (square n r) (oscillatory n) i).re =
      ∑ d ∈ transition (spanT n), drops n d i * (square n r i * front n i d) := by
    rw [mask,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      osc_front hn ((mem_Ico.mp hi).2.trans_le hb),mul_sum]
    exact sum_congr rfl fun d _ => by ring
  rw [sum_congr rfl heq,sum_comm]
  apply (abs_sum_le_sum_abs ..).trans
  have h : ∑ d ∈ transition (spanT n), expense n d ≤ cost n :=
    mass_both (span_big hn) (setup hn).upper _
  apply le_trans _ (mul_le_mul_of_nonneg_right h he)
  rw [sum_mul]
  exact sum_le_sum fun d hd => ((hf d hd).masked hr).at_drop hn hd a b ha hb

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
theorem cost_upper (n : ℕ) : cost n ≤ 20*Real.sqrt (bits n) := by
  have hb : (1:ℝ) ≤ bits n := by exact_mod_cast (show 1≤bits n by unfold bits;omega)
  have hh : (0:ℝ)≤bits n := by positivity
  have hr := Real.sq_sqrt hh
  have hp := peak_bound (12*bits n)
  push_cast at hp
  have hl : 1 ≤ Real.sqrt (bits n) := by nlinarith only [hr,hb,Real.sqrt_nonneg (bits n)]
  have he : peak (12*bits n) ≤ 9*Real.sqrt (bits n) := by nlinarith only [hl,hp,hr,hb]
  unfold cost
  linarith only [he,hl]

theorem measure_floor (hn : 40000000<n) (hr : r<height n) (he : 0≤ε) (hf : rectangles n ε) :
    -(20*Real.sqrt (bits n)*ε) ≤ measure n r (oscillatory n) := by
  apply smear_lower (grid_pos n) (by rw [zero_add,total])
  intro b hb
  have h := rect_bound hn hr he hf b (b+length n) (by omega) hb
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left] at h
  exact (neg_le_neg (mul_le_mul_of_nonneg_right (cost_upper n) he)).trans (abs_le.mp h).1

def targetSum (n : ℕ) (u : ℝ) := height n*u / (17280*Real.sqrt (bits n))

def surge (n : ℕ) (u : ℝ) := ∃ d ∈ transition (spanT n), ∃ a b, a<b ∧ b≤height n ∧
   targetSum n u < |∑ i ∈ Ico a b, front n i d|

theorem target_nn (n : ℕ) (hu : 0≤u) : 0 ≤ targetSum n u := by unfold targetSum;positivity

theorem detect (hn : 40000000<n) (hf : ¬GoalAt n) (hu : 0≤u)
    (ht : 3456 < (↑(8*n+1:ℕ):ℝ)*length n*u)
    (hm : ∀ i<height n, u ≤ (model n i).re) : surge n u := by
  by_contra hs
  unfold surge at hs
  push Not at hs
  have he := target_nn n hu
  have h : rectangles n (targetSum n u) := by
    intro d hd a b ha hb
    rcases ha.eq_or_lt with rfl | hl
    · simpa using he
    exact hs d hd a b hl hb
  obtain ⟨r,hr,_,h₁⟩ := defeat hn hf hu hm
  have h₂ := (measure_floor hn hr he h).trans h₁
  have hp : 0<bits n := by unfold bits;omega
  have hs' : 0<Real.sqrt (bits n) := by positivity
  have hh : 20*Real.sqrt (bits n)*targetSum n u = height n*u/864 := by
    unfold targetSum
    field_simp
    <;> ring
  rw [hh] at h₂
  have h₃ := mul_le_mul_of_nonneg_right (show (height n:ℝ)≤2*length n by
    exact_mod_cast length_large n) hu
  have h₄ : 8/(↑(8*n+1:ℕ):ℝ)<length n*u/432 := by
    rw [div_lt_iff₀ (by positivity)];linarith only [ht]
  linarith only [h₂,h₃,h₄]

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
def shallow (n X : ℕ) := ∀ p : ℕ, p.Prime → p^5≤X → ¬p^4∣8*n+1

theorem seven_case : GoalAt 123253234 := by
  apply ofTwo (x:=3) (y:=2367) (u:=5) (v:=5712)
  · exact ⟨by decide,10975,Or.inl (by decide)⟩
  · exact ⟨by decide,10341,Or.inl (by decide)⟩
  exact Or.inl (by decide)

theorem prime_large (hn : 40000000<n) (hf : ¬GoalAt n) (hd : d ∈ special)
    (ha : inertBase p d) (hm : 8*n+1=p^4*(8*d+1)) : 11≤p := by
  by_contra! hp
  unfold inertBase at ha
  have hh : p=3 ∨ p=7 := by omega
  simp [special] at hd
  rcases hh with rfl|rfl <;> rcases hd with h|h|h|h|h|h|h <;>
    subst d <;> norm_num at hm <;> try omega
  exact hf (by rw [show n=123253234 by omega];exact seven_case)

theorem special_small (hd : d ∈ special) : 8*d+1<642^2 := by
  simp [special] at hd;omega

theorem prime_ceiling (hp : 11≤p) (hd : d ∈ special)
    (hm : 8*n+1=p^4*(8*d+1)) : 2*spanT n < p^5 := by
  have hh : spanT n ≤ p^2*642 := by
    apply Nat.sqrt_lt'.mpr
    rw [hm,mul_pow,← pow_mul]
    exact Nat.mul_lt_mul_of_pos_left (special_small hd) (by positivity)
  have h₁ := Nat.pow_le_pow_left hp 3
  rw [show p^5=p^2*p^3 by ring]
  have h₂ := Nat.mul_le_mul_left (p^2) h₁
  have : 0<p^2 := by positivity
  norm_num at h₂
  omega

theorem shallow_of (hn : 40000000<n) (hf : ¬GoalAt n) (ha : Remaining.admissible n) :
    shallow n (2*spanT n) := by
  intro p hp hx hm
  rcases ha with ha|⟨q,d,hq,hd,ha,_,hh⟩
  · exact ha p hp.one_lt hm
  by_cases he : p=q
  · subst q
    exact (prime_ceiling (prime_large hn hf hd ha hh) hd hh).not_ge hx
  have hc := ((Nat.coprime_primes hp hq).mpr he).pow 4 4
  rw [hh] at hm
  exact fourth_check hd p hp.one_lt (hc.dvd_of_dvd_mul_left hm)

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
variable {x y : ℕ}

theorem prime_div8 (hp : p.Prime) (h₂ : p ≠ 2) : ¬p ∣ 8 := by
  intro h
  have hh := hp.dvd_of_dvd_pow (show p ∣ 2^3 from h)
  exact h₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh)

theorem root_zero (hp : p.Prime) (h₂ : p ≠ 2) (hd : p∣d) (hv : p∣8*n+1)
    (hx : 8*x^4 ≡ 8*n+1 [MOD d]) : p ∣ x := by
  have h := (hx.dvd_iff hd).mpr hv
  exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp h).resolve_left (prime_div8 hp h₂))

theorem root_no_four (hw : shallow n X) (hm : d*p≤X) (hp : p.Prime) (h₂ : p ≠ 2)
    (hd : p∣d) (hv : p∣8*n+1) (hx : 8*x^4 ≡ 8*n+1 [MOD d]) : ¬p^4∣d := by
  intro ht
  have hh : 0<d := by
    by_contra! h
    rw [show d=0 by omega,Nat.ModEq,Nat.mod_zero,Nat.mod_zero] at hx
    omega
  have he : p^5 ≤ X := by
    rw [show p^5=p^4*p by ring]
    exact (Nat.mul_le_mul_right p (Nat.le_of_dvd hh ht)).trans hm
  exact hw p hp he ((hx.dvd_iff ht).mp
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (root_zero hp h₂ hd hv hx) 4) _))

theorem extend_dvd (hp : p.Prime) (h : ¬p^4∣d) (hx : d∣x) (he : p^4∣x) :
    d*p ∣ x := by
  obtain ⟨t,rfl⟩ := hx
  by_cases ha : p∣t
  · exact Nat.mul_dvd_mul_left _ ha
  exact (h (((hp.coprime_iff_not_dvd.mpr ha).pow_left 4).dvd_of_dvd_mul_right he)).elim

theorem root_congr (hw : shallow n X) (hm : d*p≤X) (hp : p.Prime) (h₂ : p ≠ 2)
    (hd : p∣d) (hv : p∣8*n+1) (hx : 8*x^4 ≡ 8*n+1 [MOD d])
    (hy : 8*y^4 ≡ 8*n+1 [MOD d]) : 8*x^4 ≡ 8*y^4 [MOD d*p] := by
  have ha : p^4∣8*x^4 :=
    dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (root_zero hp h₂ hd hv hx) 4) _
  have hb : p^4∣8*y^4 :=
    dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (root_zero hp h₂ hd hv hy) 4) _
  have hf := root_no_four hw hm hp h₂ hd hv hx
  rcases le_total (8*x^4) (8*y^4) with h|h
  · exact (Nat.modEq_iff_dvd' h).mpr (extend_dvd hp hf
      ((Nat.modEq_iff_dvd' h).mp (hx.trans hy.symm)) (Nat.dvd_sub hb ha))
  exact ((Nat.modEq_iff_dvd' h).mpr (extend_dvd hp hf
    ((Nat.modEq_iff_dvd' h).mp (hy.trans hx.symm)) (Nat.dvd_sub ha hb))).symm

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
open Wave (digit_lt digit_mod)
variable {x y : ℕ}

def children (n d p x : ℕ) := {j ∈ range p | 8*(x+d*j)^4 ≡ 8*n+1 [MOD d*p]}

theorem children_new (hp : p.Prime) (hd : ¬p∣d) (hx : x ∈ blocked n d) :
    (children n d p x).card = (blocked n p).card := by
  have hc := hp.coprime_iff_not_dvd.mpr hd
  let f (j : ℕ) := (x+d*j)%p
  have hmem (j : ℕ) : f j ∈ range p := mem_range.mpr (Nat.mod_lt _ hp.pos)
  have hi : Set.InjOn f (range p) := by
    intro i hi j hj he
    have h : x+d*i ≡ x+d*j [MOD p] := he
    exact ((h.add_left_cancel' x).cancel_left_of_coprime hc).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have onto : (range p).image f = range p := eq_of_subset_of_card_le
    (image_subset_iff.mpr (fun i _ => hmem i)) (card_image_of_injOn hi).ge
  have hh (j : ℕ) : j ∈ children n d p x ↔ j∈range p ∧ f j ∈ blocked n p := by
    have h₀ : f j ≡ x+d*j [MOD p] := Nat.mod_mod ..
    have h₁ := (h₀.pow 4).mul_left 8
    have h₂ := (((digit_mod x d j).pow 4).mul_left 8).trans (mem_filter.mp hx).2
    rw [children,mem_filter,← Nat.modEq_and_modEq_iff_modEq_mul hc.symm,
      and_iff_right h₂,blocked,mem_filter,and_iff_right (hmem j)]
    exact and_congr_right fun _ => ⟨h₁.trans,h₁.symm.trans⟩
  have he : (children n d p x).image f = blocked n p := by
    ext y
    refine ⟨fun hy => ?_,fun hy => ?_⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact ((hh j).mp hj).2
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (show y ∈ (range p).image f by
      rw [onto];exact (mem_filter.mp hy).1)
    exact mem_image.mpr ⟨j,(hh j).mpr ⟨hj,hy⟩,rfl⟩
  rw [← he]
  exact (card_image_of_injOn (hi.mono (filter_subset ..))).symm

theorem children_simple (hp : p.Prime) (h₂ : p≠2) (hd : p∣d) (hv : ¬p∣8*n+1)
    (hx : x ∈ blocked n d) : (children n d p x).card = 1 := by
  obtain ⟨j,hj,hu⟩ := Local.simple_root hp h₂ hv hd hx
  rw [card_eq_one]
  refine ⟨j,?_⟩
  ext i
  rw [children,mem_filter,mem_range,mem_singleton]
  exact ⟨hu i,by rintro rfl;exact hj⟩

theorem children_singular (hw : shallow n X) (hm : d*p≤X) (hp : p.Prime) (h₂ : p ≠ 2)
    (hd : p∣d) (hv : p∣8*n+1) (hx : x ∈ blocked n d) (hy : y ∈ blocked n d) :
    children n d p x = children n d p y := by
  ext j
  have hg := root_congr hw hm hp h₂ hd hv
    ((((digit_mod x d j).pow 4).mul_left 8).trans (mem_filter.mp hx).2)
    ((((digit_mod y d j).pow 4).mul_left 8).trans (mem_filter.mp hy).2)
  rw [children,children,mem_filter,mem_filter]
  exact and_congr_right fun _ => ⟨hg.symm.trans,hg.trans⟩

theorem child_count (hw : shallow n X) (hm : d*p≤X) (hp : p.Prime) (h₂ : p ≠ 2) :
    ∃ k, ∀ x ∈ blocked n d, (children n d p x).card=k := by
  by_cases hd : p∣d
  · by_cases hv : p∣8*n+1
    · rcases (blocked n d).eq_empty_or_nonempty with hh|⟨x,hx⟩
      · exact ⟨0,by simp [hh]⟩
      exact ⟨_,fun y hy => congrArg Finset.card (children_singular hw hm hp h₂ hd hv hy hx)⟩
    exact ⟨1,fun _ hx => children_simple hp h₂ hd hv hx⟩
  exact ⟨_,fun _ hx => children_new hp hd hx⟩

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
open Wave (digit_mod)
variable {f : ℕ → ℂ}

theorem periods (d p : ℕ) (f : ℕ → ℂ) :
    ∑ y ∈ range (d*p), f y = ∑ x ∈ range d, ∑ j ∈ range p, f (x+d*j) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp_rw [sum_range_succ (n:=p),sum_add_distrib]
    exact congrArg (_+·) (sum_congr rfl fun j _ => by rw [add_comm (d*p)])

def repeats (d : ℕ) (f : ℕ → ℂ) := ∀ x y, x ≡ y [MOD d] → f x = f y

theorem root_sum (hf : repeats d f) (h : ∀ x ∈ blocked n d, (children n d p x).card=k) :
    ∑ y ∈ blocked n (d*p), f y = k*∑ x ∈ blocked n d, f x := by
  rw [blocked,blocked,sum_filter,periods,sum_filter,mul_sum]
  refine sum_congr rfl fun x hx => ?_
  have he : (∑ j ∈ range p, if 8*(x+d*j)^4 ≡ 8*n+1 [MOD d*p] then f (x+d*j) else 0) =
      ∑ _j ∈ children n d p x, f x := by
    rw [children,sum_filter]
    exact sum_congr rfl fun j _ => by rw [hf _ _ (digit_mod x d j)]
  rw [he,sum_const,nsmul_eq_mul]
  split
  · rename_i hh
    rw [h x (mem_filter.mpr ⟨hx,hh⟩)]
  rename_i hh
  have hz : children n d p x = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j hj
    have ha := (mem_filter.mp hj).2.of_dvd (dvd_mul_right d p)
    exact hh ((((digit_mod x d j).pow 4).mul_left 8).symm.trans ha)
  simp [hz]

def rootAvg (n d : ℕ) (f : ℕ → ℂ) := (∑ x ∈ blocked n d, f x)/(blocked n d).card

theorem lift_induction (hw : shallow n X) (hq : 0<q) (hm : q*k≤X)
    (ho : k%2=1) (hf : repeats q f) :
    ∑ x ∈ blocked n (q*k), f x = (blocked n (q*k)).card * rootAvg n q f := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k=1
    · rw [h,mul_one,rootAvg]
      by_cases h' : (blocked n q).card=0
      · simp [card_eq_zero.mp h']
      rw [mul_div_cancel₀ _ (by exact_mod_cast h')]
    obtain ⟨p,hp,hpk⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨j,rfl⟩ := hpk
    have h₂ : p≠2 := by intro hp;subst p;omega
    have hj : 0<j := Nat.pos_of_mul_pos_left (by omega : 0<p*j)
    have hj' : j<p*j := by nlinarith [hp.one_lt]
    have hodd : j%2=1 := by
      rw [Nat.mul_mod,Nat.odd_iff.mp (hp.odd_of_ne_two h₂),one_mul,Nat.mod_mod] at ho
      exact ho
    rw [mul_comm p j,← mul_assoc] at hm ⊢
    obtain ⟨l,hl⟩ := child_count hw hm hp h₂
    have hc := root_sum (f:=fun _ => (1:ℂ)) (fun _ _ _ => rfl) hl
    simp only [sum_const,nsmul_eq_mul,mul_one] at hc
    rw [root_sum (f:=f) (fun _ _ hxy => hf _ _ (hxy.of_dvd (dvd_mul_right q j))) hl,hc,
      ih j hj' (by nlinarith [hp.one_lt]) hodd,mul_assoc]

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
open Local (psi chord ram psi_add psi_eq psi_cancel chord_sum mem_red red)
open scoped ComplexConjugate

def projector (N W : ℕ) (F : ℕ → ℂ) (i : ℕ) :=
  (1/(N:ℂ))*∑ h ∈ band N W, ∑ x ∈ range N, chord N h i x * F x

theorem project_mul (N W i : ℕ) (c : ℂ) (F : ℕ → ℂ) :
    projector N W (fun x => c*F x) i = c*projector N W F i := by
  unfold projector
  simp_rw [mul_left_comm (chord ..) c,← mul_sum]
  ring

theorem project_sum {α : Type} (S : Finset α) (F : α → ℕ → ℂ) (N W i : ℕ) :
    projector N W (fun x => ∑ a ∈ S,F a x) i = ∑ a ∈ S, projector N W (F a) i := by
  unfold projector
  rw [← mul_sum,sum_comm (s:=S)]
  congr 1
  exact sum_congr rfl fun h _ => by simp_rw [mul_sum];rw [sum_comm]

def selected (N W a : ℕ) : ℂ := if a%N ∈ band N W then 1 else 0

theorem project_plane (hd : 0<d) (W a i : ℕ) :
    projector d W (fun x => psi d (a*x)) i = selected d W a * psi d (a*i) := by
  have hh (h) (he : h ∈ band d W) :
      (∑ x ∈ range d, chord d h i x * psi d (a*x)) =
        if a%d=h then psi d (a*i)*d else 0 := by
    have hl := mem_range.mp (mem_erase.mp (mem_filter.mp he).1).2
    have ht (x) : chord d h i x * psi d (a*x) =
        psi d (h*i) * chord d x a h := by
      rw [chord,chord,mul_comm x a,mul_comm x h];ring
    simp_rw [ht,← mul_sum,chord_sum hd]
    simp only [show a ≡ h [MOD d] ↔ a%d=h by rw [Nat.ModEq,Nat.mod_eq_of_lt hl]]
    split
    · rename_i hv
      have hx : a ≡ h [MOD d] := by rw [Nat.ModEq,Nat.mod_eq_of_lt hl,hv]
      rw [psi_eq hd (hx.mul_right i)]
    rw [mul_zero]
  rw [projector,sum_congr rfl hh,sum_ite_eq,selected]
  split
  · have : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
  ring

theorem chord_exponential (d h i x : ℕ) :
    chord d h i x = Wave.e (((i:ℝ)-x)*(h/(d:ℝ))) := by
  rw [chord,psi,psi,← Wave.e_sub]
  push_cast;ring_nf

def gateRoot (c n d x : ℕ) : ℂ :=
  if safe c n x ∧ 8*x^4 ≡ 8*n+1 [MOD d] then 1 else 0

theorem tone_project (c n d W i : ℕ) :
    tone (fun k => band k W) c n d i =
      (chi c d:ℂ)*projector (56*d) W (gateRoot c n d) i := by
  unfold tone projector gateRoot
  rw [sum_comm]
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,chord_exponential]
  unfold sites;ring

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
open Local (psi chord ram psi_add psi_eq psi_cancel chord_sum mem_red red)
open scoped ComplexConjugate

theorem band_iff (ha : a<d) :
    a ∈ band d W ↔ a≠0 ∧ W*min a (d-a) < 2*d := by
  have hh : ((a:ℤ).bmod d).natAbs = min a (d-a) := by
    rw [Int.bmod_def,Int.emod_eq_of_lt (by omega) (by exact_mod_cast ha)]
    split <;> omega
  rw [band,mem_filter,mem_erase,mem_range,hh,and_iff_left ha]

theorem selected_scale (hk : 0<k) (hd : 0<d) (W a : ℕ) :
    selected (k*d) W (k*a) = selected d W a := by
  have h₁ := band_iff (W:=W) (Nat.mod_lt (k*a) (Nat.mul_pos hk hd))
  rw [Nat.mul_mod_mul_left,← Nat.mul_sub,Nat.mul_min_mul_left,
      mul_left_comm W k,mul_left_comm 2 k,Nat.mul_lt_mul_left hk,
      mul_ne_zero_iff,and_iff_right hk.ne'] at h₁
  simp only [selected,Nat.mul_mod_mul_left,h₁,band_iff (Nat.mod_lt a hd)]

theorem scaled_projection (hd : 0<d) (hq : q∣d) (r b W i : ℕ) :
    projector (56*d) W (fun x => psi 56 (r*x) * psi q (b*x)) i =
      selected (56*q) W (q*r+56*b)*(psi 56 (r*i)*psi q (b*i)) := by
  have h₁ := Nat.pos_of_dvd_of_pos hq hd
  obtain ⟨k,hk⟩ := hq
  have h₂ : 0<k := by rw [hk] at hd;exact Nat.pos_of_mul_pos_left hd
  have he : 56*d=k*(56*q) := by rw [hk];ring
  have hh (x) : psi 56 (r*x)*psi q (b*x) =
      psi (56*d) ((k*(q*r+56*b))*x) := by
    rw [he,mul_assoc k,psi_cancel h₂,add_mul,mul_assoc,mul_assoc,psi_add,
      psi_cancel (by decide : 0<56),mul_comm 56 q,psi_cancel h₁]
  simp_rw [hh,project_plane (by positivity : 0<56*d)]
  rw [he,selected_scale h₂ (by positivity)]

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
open Local (psi chord ram psi_add psi_eq psi_cancel chord_sum mem_red red)
open scoped ComplexConjugate

def gateAmp (c n r : ℕ) : ℂ :=
  (1/56)*∑ a ∈ permitted c n, conj (psi 56 (r*a))

def rootAmp (n q b : ℕ) := rootAvg n q (fun a => conj (psi q (b*a)))

theorem gate_mod (c n x : ℕ) : x%56 ∈ permitted c n ↔ safe c n x := by
  rw [permitted,mem_filter,mem_range,and_iff_right (Nat.mod_lt _ (by decide))]
  have hh : x%56 ≡ x [MOD 56] := Nat.mod_mod _ _
  unfold safe
  exact or_congr_right <| forall_congr' fun t => not_congr
    ⟨fun h => h.trans ((hh.pow 4).add_right _),fun h => h.trans ((hh.pow 4).symm.add_right _)⟩

theorem gate_expansion (c n x : ℕ) :
    ∑ r ∈ range 56, gateAmp c n r * psi 56 (r*x) =
      if safe c n x then (1:ℂ) else 0 := by
  have he (r) : gateAmp c n r * psi 56 (r*x) =
      1/56 * ∑ a ∈ permitted c n, chord 56 r x a := by
    rw [gateAmp,mul_assoc,sum_mul]
    exact congrArg (_*·) (sum_congr rfl fun a _ => mul_comm ..)
  have hh (a) (ha : a ∈ permitted c n) :
      (∑ r ∈ range 56, chord 56 r x a) = if x%56=a then (56:ℂ) else 0 := by
    have hl := mem_range.mp (mem_filter.mp ha).1
    rw [chord_sum (by decide)]
    simp only [Nat.ModEq,Nat.mod_eq_of_lt hl,Nat.cast_ofNat]
  simp_rw [he,← mul_sum]
  rw [sum_comm,sum_congr rfl hh,sum_ite_eq]
  simp only [gate_mod]
  split <;> norm_num

theorem root_mod (hd : 0<d) (n x : ℕ) : x%d ∈ blocked n d ↔ 8*x^4 ≡ 8*n+1 [MOD d] := by
  rw [blocked,mem_filter,mem_range,and_iff_right (Nat.mod_lt _ hd)]
  have hh := ((show x%d ≡ x [MOD d] from Nat.mod_mod _ _).pow 4).mul_left 8
  exact ⟨hh.symm.trans,hh.trans⟩

theorem root_delta (hd : 0<d) (n x : ℕ) :
    ∑ a ∈ blocked n d, ∑ q ∈ d.divisors, ram q x a =
      if 8*x^4 ≡ 8*n+1 [MOD d] then (d:ℂ) else 0 := by
  have he (a) (ha : a ∈ blocked n d) :
      (∑ q ∈ d.divisors, ram q x a) = if x%d=a then (d:ℂ) else 0 := by
    rw [Local.ram_all hd]
    simp only [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ha).1)]
  rw [sum_congr rfl he,sum_ite_eq]
  simp only [root_mod hd]

theorem phase_lift (hw : shallow n X) (hm : d≤X) (ho : d%2=1) (hq : q∣d) (b x : ℕ) :
    ∑ a ∈ blocked n d, chord q b x a =
      (blocked n d).card*(rootAmp n q b * psi q (b*x)) := by
  have hp := Nat.pos_of_dvd_of_pos hq (show 0<d by omega)
  obtain ⟨k,rfl⟩ := hq
  have hk : k%2=1 := by
    rw [Nat.mul_mod] at ho
    have : q%2=0 ∨ q%2=1 := by omega
    rcases this with h|h <;> rw [h] at ho <;> simp at ho <;> omega
  have hh : repeats q (fun a => conj (psi q (b*a))) :=
    fun _ _ h => congrArg _ (psi_eq hp (h.mul_left b))
  unfold chord rootAmp
  rw [← mul_sum,lift_induction hw hp hm hk hh]
  ring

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
open Local (psi chord ram psi_add psi_eq psi_cancel chord_sum mem_red red)
open scoped ComplexConjugate

def response (n q x : ℕ) :=
  ∑ b ∈ red q, rootAmp n q b * psi q (b*x)

theorem response_eq (hw : shallow n X) (hm : d≤X) (ho : d%2=1) (x : ℕ) :
    (blocked n d).card * (∑ q ∈ d.divisors, response n q x) =
      if 8*x^4 ≡ 8*n+1 [MOD d] then (d:ℂ) else 0 := by
  rw [← root_delta (by omega),sum_comm (s:=blocked n d),mul_sum]
  refine sum_congr rfl fun q hq => ?_
  unfold response ram
  rw [mul_sum,sum_comm]
  exact sum_congr rfl fun b _ => (phase_lift hw hm ho (Nat.mem_divisors.mp hq).1 b x).symm

def mixed (c n q x : ℕ) :=
  ∑ b ∈ red q, ∑ r ∈ range 56, (gateAmp c n r * rootAmp n q b) *
    (psi 56 (r*x)*psi q (b*x))

theorem mixed_eq (c n q x : ℕ) :
    mixed c n q x = (if safe c n x then (1:ℂ) else 0)*response n q x := by
  rw [mixed,← gate_expansion,response,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun r _ => by ring

theorem gateRoot_eq (hw : shallow n X) (hm : d≤X) (ho : d%2=1) (c : ℕ) :
    gateRoot c n d = fun x =>
      ((blocked n d).card/(d:ℂ)) * ∑ q ∈ d.divisors, mixed c n q x := by
  funext x
  have hd : (d:ℂ) ≠ 0 := by exact_mod_cast (by omega : d≠0)
  simp_rw [mixed_eq,← mul_sum]
  rw [gateRoot,div_mul_eq_mul_div,eq_div_iff hd,mul_left_comm,response_eq hw hm ho]
  split_ifs <;> first | ring1 | tauto

def atom (c n W q b r i : ℕ) :=
  (gateAmp c n r * rootAmp n q b) * (selected (56*q) W (q*r+56*b) *
    (psi 56 (r*i)*psi q (b*i)))

def reducedWaves (c n W q i : ℕ) : ℂ :=
  ∑ b ∈ red q, ∑ r ∈ range 56, atom c n W q b r i

theorem mixed_projection (hd : 0<d) (hq : q∣d) (c n W i : ℕ) :
    projector (56*d) W (mixed c n q) i = reducedWaves c n W q i := by
  unfold mixed
  rw [project_sum (red q) (fun b x => ∑ r ∈ range 56,
    (gateAmp c n r * rootAmp n q b)*(psi 56 (r*x)*psi q (b*x)))]
  refine sum_congr rfl fun b _ => ?_
  rw [project_sum (range 56) (fun r x => (gateAmp c n r * rootAmp n q b)*
    (psi 56 (r*x)*psi q (b*x)))]
  refine sum_congr rfl fun r _ => ?_
  rw [project_mul _ _ _ _ (fun x => psi 56 (r*x)*psi q (b*x)),scaled_projection hd hq]
  rfl

theorem tone_shape (hw : shallow n X) (hm : d≤X) (ho : d%2=1) (c W i : ℕ) :
    tone (fun k => band k W) c n d i =
      (coeff c n d:ℂ)*∑ q ∈ d.divisors, reducedWaves c n W q i := by
  rw [tone_project,gateRoot_eq hw hm ho,project_mul _ _ _ _
    (fun x => ∑ q ∈ d.divisors, mixed c n q x),project_sum d.divisors (mixed c n)]
  rw [sum_congr rfl (fun q hq => mixed_projection (show 0<d by omega)
    (Nat.mem_divisors.mp hq).1 c n W i)]
  unfold coeff
  push_cast
  ring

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
open Local (psi chord ram psi_add psi_eq psi_cancel chord_sum mem_red red)
open scoped ComplexConjugate

def multiples (c n D q : ℕ) := ∑ d ∈ roughSet 2 D, if q∣d then coeff c n d else 0

def tracePrefix (c n D W i : ℕ) :=
  ∑ d ∈ roughSet 2 D, tone (fun k => band k W) c n d i

theorem odd_divs (hd : d ∈ roughSet 2 X) :
    d.divisors = (roughSet 2 X).filter (fun q => q∣d) := by
  obtain ⟨hp,hm,ho⟩ := odd_mem.mp hd
  ext q
  rw [Nat.mem_divisors,mem_filter,odd_mem]
  refine ⟨fun hh => ?_,fun hh => ⟨hh.2,hp.ne'⟩⟩
  have he : q%2=1 := by
    by_contra! h
    have hv : 2∣d := dvd_trans (by omega : 2∣q) hh.1
    omega
  exact ⟨⟨Nat.pos_of_dvd_of_pos hh.1 hp,(Nat.le_of_dvd hp hh.1).trans hm,he⟩,hh.1⟩

theorem packed (hw : shallow n X) (hm : d≤X) (c W i : ℕ) :
    tracePrefix c n d W i = ∑ q ∈ roughSet 2 d,
      (multiples c n d q:ℂ)*reducedWaves c n W q i := by
  have hh (j) (hj : j ∈ roughSet 2 d) : tone (fun k => band k W) c n j i =
      ∑ q ∈ roughSet 2 d, ((if q∣j then coeff c n j else 0:ℝ):ℂ)*
        reducedWaves c n W q i := by
    obtain ⟨_,hl,ho⟩ := odd_mem.mp hj
    rw [tone_shape hw (hl.trans hm) ho,odd_divs hj,sum_filter,mul_sum]
    exact sum_congr rfl fun q _ => by split <;> simp
  simp only [tracePrefix,multiples,Complex.ofReal_sum,sum_mul]
  rw [sum_congr rfl hh,sum_comm]

theorem front_trace (n i d : ℕ) : front n i d =
    (tracePrefix 1 n d (grid n) i + tracePrefix 2 n d (grid n) i).re := by
  unfold front BoxSum.block rowTerm tracePrefix
  rw [← sum_filter,← sum_add_distrib,Complex.re_sum,
    show Ioc 0 d = Icc 1 d by ext;simp;omega]
  rfl

def spanWave (c n W q a b : ℕ) := ∑ i ∈ Ico a b, reducedWaves c n W q i
def sumWave (c n W d a b : ℕ) :=
  ∑ q ∈ roughSet 2 d,(multiples c n d q:ℂ)*spanWave c n W q a b

theorem packed_interval (hw : shallow n X) (hm : d≤X) (c W a b : ℕ) :
    ∑ i ∈ Ico a b, tracePrefix c n d W i = sumWave c n W d a b := by
  simp_rw [packed hw hm]
  unfold sumWave spanWave
  simp only [mul_sum]
  rw [sum_comm]

theorem front_interval (hw : shallow n X) (hm : d≤X) (a b : ℕ) :
    ∑ i ∈ Ico a b, front n i d =
      (sumWave 1 n (grid n) d a b + sumWave 2 n (grid n) d a b).re := by
  simp_rw [front_trace]
  rw [← Complex.re_sum,sum_add_distrib,packed_interval hw hm,packed_interval hw hm]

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
open Local (psi chord ram psi_add psi_eq psi_cancel chord_sum mem_red red)
open scoped ComplexConjugate

def clear (c n : ℕ) := ∀ x, safe c n x

theorem clear_two (n : ℕ) : clear 2 n := fun _ => Or.inl rfl

theorem clear_mod (hh : 2≤n%8) (c : ℕ) : clear c n := by
  intro x
  right
  intro t he
  have hv := he.of_dvd (by decide : 8∣56)
  rw [Nat.ModEq,Nat.add_mul_mod_self_left] at hv
  have hd : x=2*(x/2) ∨ x=1+2*(x/2) := by omega
  have hl := fourth_mod_eight (x/2)
  rcases hd with h|h <;> rw [h] at hv <;> omega

theorem permitted_clear (hc : clear c n) : permitted c n = range 56 :=
  filter_true_of_mem (fun i _ => hc i)

theorem gate_clear (hc : clear c n) (hr : r∈range 56) :
    gateAmp c n r = if r=0 then 1 else 0 := by
  rw [gateAmp,permitted_clear hc,← map_sum]
  have he : (∑ a ∈ range 56, psi 56 (r*a)) = if 56∣r then (56:ℂ) else 0 := by
    simpa only [mul_comm r,Nat.cast_ofNat] using Local.psi_ortho (by decide : 0<56) r
  rw [he]
  have : 56∣r ↔ r=0 := by have := mem_range.mp hr;omega
  simp only [this]
  split
  · rw [map_ofNat];norm_num
  norm_num

def simpleWaves (n W q i : ℕ) :=
  ∑ b ∈ red q with b ∈ band q W, rootAmp n q b * psi q (b*i)

theorem simple_shape (hc : clear c n) (hq : 0<q) (W i : ℕ) :
    reducedWaves c n W q i = simpleWaves n W q i := by
  rw [reducedWaves,simpleWaves,sum_filter]
  refine sum_congr rfl fun b hb => ?_
  have h₀ : 0∈range 56 := by simp
  rw [sum_eq_single_of_mem 0 h₀]
  · rw [atom,gate_clear hc h₀,if_pos rfl,mul_zero,zero_add,
      selected_scale (by decide : 0<56) hq,selected,Nat.mod_eq_of_lt (mem_red.mp hb).1]
    split <;> simp
  intro r hr h
  rw [atom,gate_clear hc hr,if_neg h,zero_mul,zero_mul]

theorem reduced_empty (hw : 112*q≤W) (c n i : ℕ) : reducedWaves c n W q i=0 := by
  simp [reducedWaves,atom,selected,band_empty (by omega : 2*(56*q)≤W)]

theorem short_clear (hc : clear c n) (hq : 0<q) (hw : 2*q≤W) (i : ℕ) :
    reducedWaves c n W q i = 0 := by
  rw [simple_shape hc hq]
  simp [simpleWaves,band_empty hw]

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
open Local (psi chord ram psi_add psi_eq psi_cancel chord_sum mem_red red)
open scoped ComplexConjugate

def cutoffWaves (c n W d a b : ℕ) :=
  ∑ q ∈ roughSet 2 d with W < (if c=2 then 2 else 112)*q,
    (multiples c n d q:ℂ)*spanWave c n W q a b

theorem cut_eq (c n W d a b : ℕ) : cutoffWaves c n W d a b = sumWave c n W d a b := by
  apply sum_subset (filter_subset ..)
  intro q hq hh
  rw [mem_filter,and_iff_right hq,not_lt] at hh
  have h : ∀ i, reducedWaves c n W q i=0 := by
    split at hh
    · rename_i he;subst c
      exact short_clear (clear_two n) (odd_mem.mp hq).1 hh
    exact reduced_empty hh c n
  simp [spanWave,h]

def plain (n W d a b : ℕ) :=
  ∑ q ∈ roughSet 2 d with W<2*q, (↑(multiples 1 n d q + multiples 2 n d q):ℂ)*
    ∑ i ∈ Ico a b, simpleWaves n W q i

theorem plain_eq (hn : 2≤n%8) (W d a b : ℕ) :
    plain n W d a b = sumWave 1 n W d a b + sumWave 2 n W d a b := by
  rw [sumWave,sumWave,← sum_add_distrib,plain,sum_filter]
  refine sum_congr rfl fun q hq => ?_
  have hp := (odd_mem.mp hq).1
  by_cases h : W<2*q
  · simp only [if_pos h,spanWave,simple_shape (clear_mod hn _) hp,Complex.ofReal_add,add_mul]
  simp [if_neg h,spanWave,short_clear (clear_mod hn _) hp (not_lt.mp h)]

def packet (n d a b : ℕ) := if 2≤n%8 then plain n (grid n) d a b else
    cutoffWaves 1 n (grid n) d a b + cutoffWaves 2 n (grid n) d a b

theorem packet_eq (hw : shallow n X) (hm : d≤X) (a b : ℕ) :
    (packet n d a b).re = ∑ i ∈ Ico a b, front n i d := by
  rw [front_interval hw hm,packet,cut_eq,cut_eq]
  split
  · rw [plain_eq (by assumption)]
  rfl

def hit (n : ℕ) (u : ℝ) := ∃ d ∈ transition (spanT n), ∃ a b, a<b ∧ b≤height n ∧
   targetSum n u < |(packet n d a b).re|

theorem hit_of (hn : 40000000<n) (hf : ¬GoalAt n) (ha : Remaining.admissible n)
    (hu : 0≤u) (ht : 3456 < (↑(8*n+1:ℕ):ℝ)*length n*u)
    (hm : ∀ i<height n, u ≤ (model n i).re) : hit n u := by
  obtain ⟨d,hd,a,b,h₁,h₂,he⟩ := detect hn hf hu ht hm
  exact ⟨d,hd,a,b,h₁,h₂,by rw [packet_eq (shallow_of hn hf ha) (mem_Icc.mp hd).2];exact he⟩

theorem packed_test (hn : 40000000<n) (hf : ¬GoalAt n) (ha : Remaining.admissible n)
    (hu : 0≤u) (ht : 3456 < (↑(8*n+1:ℕ):ℝ)*length n*u) :
    (∃ d ∈ transition (spanT n), partialSum (combined n) d < u/2) ∨ hit n u := by
  by_cases hh : ∃ d ∈ transition (spanT n), partialSum (combined n) d < u/2
  · exact Or.inl hh
  push Not at hh
  refine Or.inr (hit_of hn hf ha hu ht (fun i hi => ?_))
  have he := joint_bound (u:=u/2) hn hi (fun d hl hd => hh d (mem_Icc.mpr ⟨hl,hd⟩))
  linarith only [he]

end
end A262954.Wide

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}
def shorts (m Y : ℕ) := {d ∈ m.divisors | d≤Y}

theorem short_mem : d ∈ shorts m Y ↔ d ∣ m ∧ m≠0 ∧ d≤Y := by
  rw [shorts,mem_filter,Nat.mem_divisors];tauto

theorem short_one (hm : 0< m) (hy : 0<Y) : 1 ∈ shorts m Y :=
  short_mem.mpr ⟨one_dvd _,hm.ne',hy⟩

theorem first_large (hm : Y< m) (hy : 0<Y) : ∃ p b, p.Prime ∧ b≤Y ∧ p*b∣m ∧ Y<p*b := by
  let S := {d ∈ m.divisors | Y<d}
  have hs : m ∈ S := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩,hm⟩
  let d := S.min' ⟨m,hs⟩
  have hd : d ∈ S := min'_mem .. 
  obtain ⟨hl,hh⟩ := mem_filter.mp hd
  obtain ⟨p,hp,b,hb⟩ := Nat.exists_prime_and_dvd (by omega : d≠1)
  refine ⟨p,b,hp,?_,hb ▸ (Nat.mem_divisors.mp hl).1,hb ▸ hh⟩
  have hv : b∣m := dvd_trans (by rw [hb];exact dvd_mul_left ..) (Nat.mem_divisors.mp hl).1
  by_contra! h
  have h₁ : b ∈ S := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hv,by omega⟩,h⟩
  have h₂ : d ≤ b := min'_le _ _ h₁
  nlinarith [hp.one_lt]

theorem tau_prime (hp : p.Prime) : LogBound.tau p = 2 := by
  simp [LogBound.tau,Nat.Prime.divisors hp,hp.ne_one.symm]

theorem small_control (hm : 0< m) (hy : 0<Y) (hk : m≤Y^k)
    (h : ∀ d ∈ shorts m Y, LogBound.tau d ≤ u) : LogBound.tau m ≤ (2*u)^k := by
  have hu : 1≤u := by simpa [LogBound.tau] using h 1 (short_one hm hy)
  induction k generalizing m with
  | zero =>
    rw [pow_zero] at hk
    rw [show m=1 by omega];simp [LogBound.tau]
  | succ k ih =>
    rcases le_or_gt m Y with hl|hl
    · exact (h m (short_mem.mpr ⟨dvd_refl _,hm.ne',hl⟩)).trans
        ((by linarith only [hu] : u≤2*u).trans (le_self_pow₀ (by linarith) (by omega)))
    obtain ⟨p,b,hp,hb,⟨a,rfl⟩,h₁⟩ := first_large hl hy
    have ha : 0<a := Nat.pos_of_mul_pos_left hm
    have ht : a≤Y^k := by
      rw [pow_succ'] at hk
      exact le_of_mul_le_mul_left ((Nat.mul_le_mul_right a h₁.le).trans hk) hy
    have hv : LogBound.tau b ≤ u := h b (short_mem.mpr
      ⟨dvd_mul_of_dvd_left (dvd_mul_left ..) _,hm.ne',hb⟩)
    rw [pow_succ']
    apply (tau_prod ..).trans
    refine mul_le_mul ((tau_prod p b).trans ?_) (ih ha ht ?_) (tau_pos _) (by linarith only [hu])
    · rw [tau_prime hp];gcongr
    intro d hd
    obtain ⟨hd,_,hd'⟩ := short_mem.mp hd
    exact h d (short_mem.mpr ⟨dvd_mul_of_dvd_right hd _,hm.ne',hd'⟩)

def shortCost (m Y : ℕ) := ∑ d ∈ shorts m Y, LogBound.tau d^4

theorem short_control (hm : 0< m) (hy : 0<Y) (hk : m≤Y^4) :
    LogBound.tau m ≤ 16*shortCost m Y := by
  obtain ⟨b,hb,hmax⟩ := exists_max_image _ LogBound.tau
    (show (shorts m Y).Nonempty from ⟨1,short_one hm hy⟩)
  have he := small_control hm hy hk hmax
  rw [mul_pow] at he
  norm_num at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (single_le_sum (f:=fun d => LogBound.tau d^4) (fun _ _ => by positivity) hb) (by norm_num))

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}
theorem gcd_rest (hw : shallow n X) (hd : d≤X) (ho : d%2=1)
    (hx : 8*x^4 ≡ 8*n+1 [MOD d]) (he : d=g*e) (hg : g=d.gcd (8*n+1)) :
    e.Coprime (8*n+1) := by
  have h₀ : 0<g := by rw [hg];exact Nat.gcd_pos_of_pos_right _ (by omega)
  have h₁ : g∣8*n+1 := by rw [hg];exact Nat.gcd_dvd_right ..
  apply Nat.coprime_of_dvd
  intro p hp hpe hpm
  have h₂ : g*p∣d := he ▸ Nat.mul_dvd_mul_left _ hpe
  have h₃ : p∣d := dvd_trans (dvd_mul_left ..) h₂
  have h₄ : ¬p^4∣g := by
    intro h
    have hm : p^5 ≤ X := by
      rw [pow_succ]
      exact (Nat.le_of_dvd (by omega) (dvd_trans (mul_dvd_mul h (dvd_refl p)) h₂)).trans hd
    exact hw p hp hm (dvd_trans h h₁)
  have h₅ := root_zero hp (by intro h;subst p;omega) h₃ hpm hx
  have h₆ : g∣8*x^4 := (hx.dvd_iff (by rw [hg];exact Nat.gcd_dvd_left ..)).mpr h₁
  have h₇ : g*p∣8*x^4 := Wide.extend_dvd hp h₄ h₆
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h₅ 4) 8)
  have hh : g*p∣g := by
    conv_rhs => rw [hg]
    exact Nat.dvd_gcd h₂ ((hx.dvd_iff h₂).mp h₇)
  exact hp.not_dvd_one ((Nat.mul_dvd_mul_iff_left h₀).mp (by rwa [mul_one]))

theorem clean_roots (ho : e%2=1) (hc : e.Coprime (8*n+1)) :
    (blocked n e).card ≤ e.divisors.card^2 := by
  obtain ⟨s,hs,hm,hh⟩ := Repeat.split_root ho n
  have hv := (Nat.mem_divisors.mp hs).1
  have he : s=1 := by
    by_contra hn
    obtain ⟨p,hp,h⟩ := Nat.exists_prime_and_dvd hn
    exact hp.not_dvd_one ((hc.gcd_eq_one) ▸ (Nat.dvd_gcd (dvd_trans h hv) (hm p hp h)))
  subst s
  have h₀ := (Moment.height_spec (show 0<1 by decide)).1
  rw [mul_one] at hh
  exact (Nat.le_mul_of_pos_left _ h₀).trans hh

def charge (n d : ℕ) : ℝ := LogBound.tau d^4*(blocked n d).card/d

theorem charge_nn (n d : ℕ) : 0 ≤ charge n d := by unfold charge;positivity

theorem charge_mul (hg : 0<g) (he : 0<e) (hc : g.Coprime e) (n : ℕ) :
    charge n (g*e) = charge n g * charge n e := by
  unfold charge LogBound.tau
  rw [hc.card_divisors_mul,Local.blocked_mul hg he hc]
  push_cast;ring

theorem charge_clean (ho : e%2=1) (hc : e.Coprime (8*n+1)) :
    charge n e ≤ LogBound.tau e^6/e := by
  unfold charge
  rw [show LogBound.tau e^6=LogBound.tau e^4*LogBound.tau e^2 by ring]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (by unfold LogBound.tau;exact_mod_cast clean_roots ho hc)
    (by positivity)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}
def badMass (n X M : ℕ) := ∑ g ∈ M.divisors, if g≤X then charge n g else 0

def rootMass (n X : ℕ) := ∑ d ∈ roughSet 2 X, charge n d

theorem bad_nn (n X M : ℕ) : 0 ≤ badMass n X M :=
  sum_nonneg (fun _ _ => by split;exact charge_nn ..;exact le_rfl)

theorem mass_nn (n X : ℕ) : 0 ≤ rootMass n X := sum_nonneg (fun _ _ => charge_nn ..)

theorem mass_mono (h : Y≤X) (n : ℕ) : rootMass n Y ≤ rootMass n X := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => charge_nn ..)
  intro d hd
  obtain ⟨hp,hy,ho⟩ := Wide.odd_mem.mp hd
  exact Wide.odd_mem.mpr ⟨hp,hy.trans h,ho⟩

theorem mass_split (hw : shallow n X) :
    rootMass n X ≤ badMass n X (8*n+1) * av X 6 := by
  let P := (8*n+1).divisors ×ˢ Icc 1 X
  let F (v : ℕ × ℕ) := (if v.1≤X then charge n v.1 else 0) * (LogBound.tau v.2^6/v.2)
  let G (v : ℕ × ℕ) := v.1*v.2
  have hn (v) : 0≤F v := by
    unfold F
    exact mul_nonneg (by split;exact charge_nn ..;exact le_rfl) (by positivity)
  have he : badMass n X (8*n+1) * av X 6 = ∑ v ∈ P,F v := by
    rw [badMass,av,sum_mul,sum_product]
    exact sum_congr rfl fun g _ => by rw [mul_sum]
  rw [he]
  have hh : ∑ d ∈ roughSet 2 X, ∑ v ∈ P with G v=d,F v ≤ ∑ v ∈ P,F v := by
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => hn _)
  apply le_trans _ hh
  apply sum_le_sum
  intro d hd
  obtain ⟨hp,hl,ho⟩ := Wide.odd_mem.mp hd
  rcases (blocked n d).eq_empty_or_nonempty with hz|⟨x,hx⟩
  · rw [charge,hz,card_empty,Nat.cast_zero,mul_zero,zero_div]
    exact sum_nonneg fun _ _ => hn _
  let g := d.gcd (8*n+1)
  obtain ⟨e,he⟩ := (show g∣d from Nat.gcd_dvd_left ..)
  have hc := gcd_rest hw hl ho (mem_filter.mp hx).2 he (show g=d.gcd _ from rfl)
  have hg : g∣8*n+1 := Nat.gcd_dvd_right ..
  have h₀ : g∣d := Nat.gcd_dvd_left ..
  have h₁ : e∣d := by rw [he];exact dvd_mul_left ..
  have hv : (g,e) ∈ P.filter (fun v => G v=d) :=
    mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hg,by omega⟩,mem_Icc.mpr
      ⟨Nat.pos_of_dvd_of_pos h₁ hp,(Nat.le_of_dvd hp h₁).trans hl⟩⟩,he.symm⟩
  apply le_trans _ (single_le_sum (f:=F) (fun _ _ => hn _) hv)
  rw [he,charge_mul (Nat.pos_of_dvd_of_pos h₀ hp) (Nat.pos_of_dvd_of_pos h₁ hp)
    (hc.of_dvd_right hg).symm]
  dsimp only [F]
  rw [if_pos ((Nat.le_of_dvd hp h₀).trans hl)]
  exact mul_le_mul_of_nonneg_left (charge_clean (odd_dvd ho h₁) hc) (charge_nn ..)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}

def bell (x : ℝ) := max 0 x ^ 11

theorem tangent11 (hu : 0≤u) (hv : 0≤v) :
    11*u*v^10 - 10*v^11 ≤ u^11 := by
  rcases hv.eq_or_lt with hv|hv
  · rw [← hv]
    simpa using pow_nonneg hu 11
  have hm := one_add_mul_le_pow (a:=u/v-1)
    (by linarith [div_nonneg hu hv.le]) 11
  rw [add_sub_cancel,div_pow,le_div_iff₀ (by positivity)] at hm
  norm_num at hm
  apply le_trans _ hm
  field_simp
  linarith

theorem compare11 {f g A B : ℝ} (hu : 0≤u) (hv : 0≤v)
    (hf : 0≤f) (hg : 0≤g) (ha : 0<A) (hb : 0≤B) (he : A*f^11 ≤ B*g^10) :
    A*(11*f*u*v^10 - 10*g*v^11) ≤ B*u^11 := by
  rcases hg.eq_or_lt with hg|hg
  · rw [← hg,zero_pow (by decide : 10≠0),mul_zero] at he
    have h : f=0 := by
      by_contra hn
      have := hf.lt_of_ne (Ne.symm hn)
      exact he.not_gt (by positivity)
    rw [← hg,h];simpa using mul_nonneg hb (pow_nonneg hu 11)
  have hm := mul_le_mul_of_nonneg_left (tangent11 (u:=f*u/g) (by positivity) hv)
    (show 0≤A*g by positivity)
  rw [div_pow,mul_pow,← mul_div_assoc (A*g),le_div_iff₀ (by positivity)] at hm
  have h : A*(11*f*u*v^10 - 10*g*v^11)*g^10 ≤ B*u^11*g^10 := by
    apply le_trans _ (show A*f^11*u^11 ≤ B*u^11*g^10 by
      rw [mul_right_comm B]
      exact mul_le_mul_of_nonneg_right he (pow_nonneg hu _))
    apply le_of_mul_le_mul_left _ hg
    calc
      _ = A*g * (11 * (f*u/g) * v^10 - 10*v^11) * g^11 := by field_simp
      _ ≤ _ := hm.trans_eq (by ring)
  exact le_of_mul_le_mul_right h (by positivity)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}

def table : ℕ → List (ℕ × ℕ)
  | 0 => [(100000,100000)]
  | 1 => [(75610,78803),(24390,21181)]
  | 2 => [(61278,65125),(28665,26345),(10057,7994)]
  | 3 => [(50956,54717),(30248,28766),(13467,11343),(5329,3975)]
  | 4 => [(43092,46531),(30253,29420),(15929,13951),(7455,5881),(3271,2324)]
  | 5 => [(36927,39985),(29388,29021),(17540,15796),(9306,7643),(4629,3468),(2210,1510)]
  | 6 => [(30760,33212),(28062,28012),(19200,17719),(11677,9963),(6657,5251),(3644,2658)]
  | 7 => [(25502,27387),(26190,26313),(20172,18960),(13810,12143),(8864,7292),(5462,4204)]
  | 8 => [(20972,22348),(23970,24153),(20547,19577),(15657,14106),(11184,9528),(7670,6179)]
  | 9 => [(17047,17981),(21533,21693),(20400,19629),(17179,15787),(13562,11904),(10279,8617)]
  | 10 => [(13642,14208),(18972,19053),(19788,19164),(18346,17133),(15946,14361),(13306,11556)]
  | 11 => [(10694,10965),(16355,16325),(18760,18229),(19128,18095),(18284,16839),(16779,15044)]
  | _ => []

def leftW (a j : ℕ) := ((table a)[j]?.getD (0,0)).1
def rightW (a j : ℕ) := ((table a)[j]?.getD (0,0)).2

def cert (a N : ℕ) (f g : ℕ → ℕ) : Prop :=
    0<N ∧ ∑ j ∈ range (a+1), f j = N ∧
    ∑ j ∈ range (a+1), g j ≤ N ∧
    250*(∑ j ∈ range (a+1), j*f j) ≤ 61*a*N ∧
    ∀ j ∈ range (a+1), (a+1)*(f j)^11 ≤ (j+1)*N*(g j)^10

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem cert_table (ha : a<12) : cert a 100000 (leftW a) (rightW a) := by
  unfold cert
  interval_cases a <;> decide +kernel

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}

theorem first_eq (k : ℕ) : 2 * (∑ j ∈ range (k+1), (j+1)) = (k+1)*(k+2) := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [sum_range_succ,mul_add,ih];ring

theorem moment_eq (k : ℕ) :
    3 * (∑ j ∈ range (k+1), j*(j+1)) = k*(k+1)*(k+2) := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [sum_range_succ,mul_add,ih];ring

def triangle (a j : ℕ) := if j≤a/3 then j+1 else 0

theorem cut_triangle (a : ℕ) (F : ℕ → ℕ → ℕ) (h : ∀ j, F j 0 = 0) :
    ∑ j ∈ range (a+1), F j (triangle a j) = ∑ j ∈ range (a/3+1), F j (j+1) := by
  rw [← sum_subset (f:=fun j => F j (triangle a j))
    (range_mono (show a/3+1 ≤ a+1 by omega)) (by
      intro j hj hn
      rw [mem_range] at hn
      rw [triangle,if_neg (by omega),h])]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [triangle,if_pos (by omega)]

theorem cert_all (a : ℕ) : ∃ N f g, cert a N f g := by
  rcases lt_or_ge a 12 with ha|ha
  · exact ⟨_,_,_,cert_table ha⟩
  let k := a/3
  let N := ∑ j ∈ range (k+1), (j+1)
  have hk : 4≤k := by unfold k;omega
  have hl : 3*k≤a ∧ a+1≤3*(k+1) := by unfold k;omega
  have hn : 2*N=(k+1)*(k+2) := first_eq k
  have ht : a+1 ≤ N := by nlinarith [hl.2]
  have he : ∑ j ∈ range (a+1), triangle a j = N :=
    cut_triangle a (fun _ v => v) (fun _ => rfl)
  refine ⟨N,triangle a,triangle a,by omega,he,he.le,?_,?_⟩
  · have hr : 3*(∑ j ∈ range (a+1), j*triangle a j) = 2*k*N := by
      rw [cut_triangle a (fun j v => j*v) (fun _ => mul_zero _),moment_eq]
      change k*(k+1)*(k+2)=2*k*N
      rw [mul_assoc,← hn];ring
    have he' := Nat.mul_le_mul_right N hl.1
    linarith only [hr,he',Nat.zero_le (k*N)]
  intro j hj
  rw [triangle];split
  · rw [pow_succ',← mul_assoc,mul_comm (a+1)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht)
  simp

theorem cert_real (a : ℕ) : ∃ f g : ℕ → ℝ,
    (∀ i, 0≤f i ∧ 0≤g i) ∧ ∑ i ∈ range (a+1), f i = 1 ∧
    ∑ i ∈ range (a+1), g i ≤ 1 ∧
    ∑ i ∈ range (a+1), (i:ℝ)*f i ≤ 61/250*a ∧
    ∀ i ∈ range (a+1), (a+1:ℝ)*(f i)^11 ≤ (i+1:ℝ)*(g i)^10 := by
  obtain ⟨N,f,g,hN,hf,hg,hx,he⟩ := cert_all a
  have hp : 0<(N:ℝ) := by positivity
  refine ⟨fun i => f i/(N:ℝ),fun i => g i/(N:ℝ),fun i => ⟨by positivity,by positivity⟩,?_,?_,?_,?_⟩
  · rw [← sum_div,div_eq_iff hp.ne',one_mul]
    exact_mod_cast hf
  · rw [← sum_div,div_le_iff₀ hp,one_mul]
    exact_mod_cast hg
  · simp only [← mul_div_assoc,← sum_div]
    rw [div_le_iff₀ hp]
    have h : 250*(∑ j ∈ range (a+1), (j:ℝ)*f j) ≤ 61*a*N := by exact_mod_cast hx
    linarith
  intro i hi
  rw [div_pow,div_pow,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [pow_succ' (N:ℝ) 10,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_right_comm _ _ (N:ℝ)]
  exact_mod_cast he i hi

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}

theorem local_est (a : ℕ) (z : ℝ) (ht : 0≤t) :
    (a+1:ℝ)*bell (z-61/250*a*t) ≤
      ∑ j ∈ range (a+1), (j+1:ℝ)*bell (z-j*t) := by
  obtain ⟨f,g,hp,hf,hg,hx,he⟩ := cert_real a
  let v := max 0 (z-61/250*a*t)
  let u := fun j : ℕ => max 0 (z-j*t)
  have hm : v ≤ ∑ j ∈ range (a+1), f j*u j := by
    refine max_le (sum_nonneg fun j _ => mul_nonneg (hp j).1 (le_max_left ..)) ?_
    calc
      _ ≤ (∑ j ∈ range (a+1), f j)*z - (∑ j ∈ range (a+1), (j:ℝ)*f j)*t := by
        rw [hf,one_mul]
        exact sub_le_sub_left (mul_le_mul_of_nonneg_right hx ht) _
      _ = ∑ j ∈ range (a+1), f j*(z-j*t) := by
        rw [sum_mul,sum_mul,← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_max_right ..) (hp j).1
  have hv : 0≤v := le_max_left ..
  apply le_trans _ (sum_le_sum (s:=range (a+1)) fun j hj =>
    compare11 (u:=u j) (le_max_left ..) hv (hp j).1 (hp j).2 (by positivity) (by positivity) (he j hj))
  rw [← mul_sum,sum_sub_distrib,← sum_mul,← sum_mul]
  simp only [mul_assoc (11:ℝ),← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change v^11 ≤ _
  linarith only [mul_le_mul_of_nonneg_right hm (pow_nonneg hv 10),
    mul_le_mul_of_nonneg_right hg (pow_nonneg hv 11)]

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}

theorem tau_at (hp : p.Prime) (k : ℕ) : LogBound.tau (p^k) = k+1 := by
  rw [LogBound.tau,Nat.divisors_prime_pow hp,card_map,card_range,Nat.cast_add,Nat.cast_one]

theorem tau_coprime (hc : a.Coprime b) :
    LogBound.tau (a*b)=LogBound.tau a * LogBound.tau b := by
  rw [LogBound.tau,hc.card_divisors_mul,Nat.cast_mul];rfl

theorem shift_bell (hm : 0 < m) (z : ℝ) :
    LogBound.tau m * bell (z-61/250*Real.log m) ≤
      ∑ d ∈ m.divisors, LogBound.tau d * bell (z-Real.log d) := by
  induction m using Nat.recOnPrimeCoprime generalizing z with
  | zero => omega
  | prime_pow p k hp =>
    rw [Nat.sum_divisors_prime_pow hp]
    simp only [tau_at hp,Nat.cast_pow,Real.log_pow,← mul_assoc]
    exact local_est k z (Real.log_nonneg (by exact_mod_cast hp.one_le))
  | coprime a b ha hb hc ih ij =>
    have ha' : 0<a := by omega
    have hb' : 0<b := by omega
    rw [Local.divisor_product hc,tau_coprime hc,Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    calc
      _ = LogBound.tau b * (LogBound.tau a *
        bell (z-61/250*Real.log b-61/250*Real.log a)) := by
          rw [show z-61/250*(Real.log a+Real.log b) =
            z-61/250*Real.log b-61/250*Real.log a by ring];ring
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_left (ih ha' _) (LogBound.tau_pos _)).trans
        rw [mul_sum]
        refine sum_le_sum fun i hi => ?_
        have hi' := (Nat.mem_divisors.mp hi).1
        have pi := Nat.pos_of_dvd_of_pos hi' ha'
        rw [mul_left_comm,sub_right_comm]
        apply (mul_le_mul_of_nonneg_left (ij hb' _) (LogBound.tau_pos _)).trans
        rw [mul_sum]
        apply sum_le_sum
        intro j hj
        have hj' := (Nat.mem_divisors.mp hj).1
        have pj := Nat.pos_of_dvd_of_pos hj' hb'
        rw [tau_coprime (Nat.Coprime.of_dvd hi' hj' hc),Nat.cast_mul,
          Real.log_mul (by positivity) (by positivity),← sub_sub, mul_assoc]

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}

def thinCost (m Y : ℕ) := ∑ d ∈ shorts m Y, LogBound.tau d

theorem thin_control (hm : 0 < m) (hy : 1<Y) (hk : m≤Y^4) :
    LogBound.tau m ≤ 42^11 * thinCost m Y := by
  have hp := Real.log_pos (show (1:ℝ)<Y by exact_mod_cast hy)
  have h₁ := Real.log_le_log (by positivity : (0:ℝ) < m) (by exact_mod_cast hk : (m:ℝ)≤(Y:ℝ)^4)
  rw [Real.log_pow] at h₁
  have h₂ : Real.log Y ≤ 42*max 0 (Real.log Y - 61/250*Real.log m) := by
    norm_num at h₁
    linarith [le_max_right (0:ℝ) (Real.log Y - 61/250*Real.log m)]
  apply le_of_mul_le_mul_right _ (pow_pos hp 11)
  calc
    _ ≤ LogBound.tau m*(42*max 0 (Real.log Y - 61/250*Real.log m))^11 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le h₂ _) (LogBound.tau_pos _)
    _ = 42^11*(LogBound.tau m*bell (Real.log Y - 61/250*Real.log m)) := by
      rw [bell,mul_pow,mul_left_comm]
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply (shift_bell hm (Real.log Y)).trans
      rw [thinCost,sum_mul,← sum_subset (s₁:=shorts m Y) (s₂:=m.divisors)
        (filter_subset _ _) (f:=fun d => LogBound.tau d * bell (Real.log Y-Real.log d)) ?_]

      · refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_left ?_ (LogBound.tau_pos _)
        have hd' := Nat.pos_of_dvd_of_pos (short_mem.mp hd).1 hm
        exact pow_le_pow_left₀ (le_max_left ..)
          (max_le hp.le (sub_le_self _ (Real.log_nonneg (by exact_mod_cast hd')))) _
      intro d hd he
      have hh : Y<d := by
        by_contra! hl
        exact he (mem_filter.mpr ⟨hd,hl⟩)
      have hs := Real.log_le_log (by positivity : (0:ℝ)<Y) (by exact_mod_cast hh.le : (Y:ℝ)≤d)
      rw [bell,max_eq_left (sub_nonpos.mpr hs)]
      norm_num
end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}
def toll (n d : ℕ) : ℝ := LogBound.tau d*(blocked n d).card/d

theorem toll_nn (n d : ℕ) : 0 ≤ toll n d := by unfold toll LogBound.tau;positivity

theorem toll_mul (hg : 0<g) (he : 0<e) (hc : g.Coprime e) (n : ℕ) :
    toll n (g*e) = toll n g * toll n e := by
  unfold toll LogBound.tau
  rw [hc.card_divisors_mul,Local.blocked_mul hg he hc]
  push_cast;ring

theorem toll_clean (ho : e%2=1) (hc : e.Coprime (8*n+1)) :
    toll n e ≤ LogBound.tau e^3/e := by
  unfold toll
  rw [show LogBound.tau e^3=LogBound.tau e*LogBound.tau e^2 by ring]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (by unfold LogBound.tau;exact_mod_cast clean_roots ho hc)
    (LogBound.tau_pos _)

def badLight (n X M : ℕ) := ∑ g ∈ M.divisors, if g≤X then toll n g else 0

def rootLight (n X : ℕ) := ∑ d ∈ roughSet 2 X, toll n d

theorem badLight_nn (n X M : ℕ) : 0 ≤ badLight n X M :=
  sum_nonneg (fun _ _ => by split;exact toll_nn ..;exact le_rfl)

theorem light_nn (n X : ℕ) : 0 ≤ rootLight n X := sum_nonneg (fun _ _ => toll_nn ..)

theorem light_mono (h : Y≤X) (n : ℕ) : rootLight n Y ≤ rootLight n X := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => toll_nn ..)
  intro d hd
  obtain ⟨hp,hy,ho⟩ := Wide.odd_mem.mp hd
  exact Wide.odd_mem.mpr ⟨hp,hy.trans h,ho⟩

theorem light_split (hw : shallow n X) :
    rootLight n X ≤ badLight n X (8*n+1) * av X 3 := by
  let P := (8*n+1).divisors ×ˢ Icc 1 X
  let F (v : ℕ × ℕ) := (if v.1≤X then toll n v.1 else 0) * (LogBound.tau v.2^3/v.2)
  let G (v : ℕ × ℕ) := v.1*v.2
  have hn (v) : 0≤F v := by
    unfold F LogBound.tau
    exact mul_nonneg (by split;exact toll_nn ..;exact le_rfl) (by positivity)
  have he : badLight n X (8*n+1) * av X 3 = ∑ v ∈ P,F v := by
    rw [badLight,av,sum_mul,sum_product]
    exact sum_congr rfl fun g _ => by rw [mul_sum]
  rw [he]
  have hh : ∑ d ∈ roughSet 2 X, ∑ v ∈ P with G v=d,F v ≤ ∑ v ∈ P,F v := by
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => hn _)
  apply le_trans _ hh
  apply sum_le_sum
  intro d hd
  obtain ⟨hp,hl,ho⟩ := Wide.odd_mem.mp hd
  rcases (blocked n d).eq_empty_or_nonempty with hz|⟨x,hx⟩
  · rw [toll,hz,card_empty,Nat.cast_zero,mul_zero,zero_div]
    exact sum_nonneg fun _ _ => hn _
  let g := d.gcd (8*n+1)
  obtain ⟨e,he⟩ := (show g∣d from Nat.gcd_dvd_left ..)
  have hc := gcd_rest hw hl ho (mem_filter.mp hx).2 he (show g=d.gcd _ from rfl)
  have hg : g∣8*n+1 := Nat.gcd_dvd_right ..
  have h₀ : g∣d := Nat.gcd_dvd_left ..
  have h₁ : e∣d := by rw [he];exact dvd_mul_left ..
  have hv : (g,e) ∈ P.filter (fun v => G v=d) :=
    mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hg,by omega⟩,mem_Icc.mpr
      ⟨Nat.pos_of_dvd_of_pos h₁ hp,(Nat.le_of_dvd hp h₁).trans hl⟩⟩,he.symm⟩
  apply le_trans _ (single_le_sum (f:=F) (fun _ _ => hn _) hv)
  rw [he,toll_mul (Nat.pos_of_dvd_of_pos h₀ hp) (Nat.pos_of_dvd_of_pos h₁ hp)
    (hc.of_dvd_right hg).symm]
  dsimp only [F]
  rw [if_pos ((Nat.le_of_dvd hp h₀).trans hl)]
  exact mul_le_mul_of_nonneg_left (toll_clean (odd_dvd ho h₁) hc) (toll_nn ..)


theorem one_bound (hp : p.Prime) (hm : p∣8*n+1) :
    (blocked n p).card ≤ 1 := by
  rw [card_le_one_iff]
  have hz (x) (hx : x ∈ blocked n p) : x=0 := by
    have h₂ : p≠2 := by intro he;subst p;omega
    exact Nat.eq_zero_of_dvd_of_lt (root_zero hp h₂ (dvd_refl p) hm (mem_filter.mp hx).2)
      (mem_range.mp (mem_filter.mp hx).1)
  exact fun x y hx hy => (hz x hx).trans (hz y hy).symm

theorem toll_pp (hp : p.Prime) (hm : p∣8*n+1) (hk : 1≤k) :
    toll n (p^k) ≤ (k+1:ℝ)/p := by
  have h := antitone_nat_of_succ_le (Local.ratio_anti hp n) hk
  have ht : ((blocked n (p^k)).card:ℝ)/(p:ℝ)^k ≤ ((blocked n p).card:ℝ)/p := by
    simpa [Local.ratio] using (Rat.cast_le (K:=ℝ)).mpr h
  rw [toll,tau_at hp,Nat.cast_pow,mul_div_assoc]
  simpa [div_eq_mul_inv] using (mul_le_mul_of_nonneg_left (ht.trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (one_bound hp hm)) (by positivity))) (show (0:ℝ)≤k+1 by positivity))

def rev (M : ℕ) := ∑ d ∈ M.divisors, (1:ℝ)/d

theorem rev_nn (M : ℕ) : 0≤rev M := sum_nonneg fun _ _ => by positivity

theorem rev_low (hp : p.Prime) (hk : 0<k) : 1+1/(p:ℝ) ≤ rev (p^k) := by
  rw [rev,Nat.sum_divisors_prime_pow hp]
  have he : 1+1/(p:ℝ) = ∑ j ∈ range 2, (1:ℝ)/↑(p^j:ℕ) := by simp [sum_range_succ]
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => by positivity

theorem rev_mul (hc : a.Coprime b) : rev (a*b) = rev a * rev b := by
  rw [rev,rev,rev,Local.divisor_product hc,sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [Nat.cast_mul,div_mul_div_comm,one_mul]

theorem light_one (n : ℕ) : toll n 1=1 := by simp [toll,LogBound.tau]

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}

def crop (n X d : ℕ) := if d≤X then toll n d else 0

theorem crop_nn (n X d : ℕ) : 0≤crop n X d := by unfold crop; split;exact toll_nn ..;exact le_rfl

theorem crop_mul (ha : 0<a) (hb : 0<b) (hc : a.Coprime b) (n X : ℕ) :
    crop n X (a*b) ≤ crop n X a * crop n X b := by
  by_cases he : a*b≤X
  · rw [crop,crop,crop,if_pos he,if_pos ((Nat.le_mul_of_pos_right a hb).trans he),
      if_pos ((Nat.le_mul_of_pos_left b ha).trans he),toll_mul ha hb hc]
  rw [crop,if_neg he]
  exact mul_nonneg (crop_nn ..) (crop_nn ..)

theorem crop_bound (hw : shallow n X) (hp : p.Prime) (hk : 0<k) (hd : p^k∣8*n+1) :
    badLight n X (p^k) ≤ 1+14/(p:ℝ) := by
  let f (i : ℕ) : ℝ := if i=0 then 1 else (i+1:ℝ)/p
  have he : ∑ i ∈ range 5, f i = 1+14/(p:ℝ) := by
    norm_num [sum_range_succ,f];ring
  rw [← he,badLight,Nat.sum_divisors_prime_pow hp]
  change ∑ i ∈ range (k+1), crop n X (p^i) ≤ _
  have hh : ∀ i ∈ range (k+1), i ∉ range 5 → crop n X (p^i) = 0 := by
    intro i hi hl
    rw [mem_range] at hi hl
    apply if_neg
    intro h
    exact hw p hp ((Nat.pow_le_pow_right hp.pos (show 5 ≤ i by omega)).trans h)
      (dvd_trans (pow_dvd_pow p (by omega : 4≤k)) hd)
  have hs : range (k+1) ∩ range 5 ⊆ range (k+1) := inter_subset_left
  rw [← sum_subset hs (f:=fun i => crop n X (p^i)) (fun i hi hi' =>
    hh i hi fun h => hi' (mem_inter.mpr ⟨hi,h⟩))]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (inter_subset_right (s₁:=range (k+1)))
    (f:=f) (by intro i _ _;unfold f;split <;> positivity))
  refine sum_le_sum fun i _ => ?_
  unfold crop f
  split
  · by_cases h : i=0
    · simp [h,light_one]
    rw [if_neg h]
    exact toll_pp hp (dvd_trans (dvd_pow_self p hk.ne') hd) (by omega)
  split <;> positivity

theorem bad_bound (hw : shallow n X) (hd : M∣8*n+1) :
    badLight n X M ≤ rev M ^ 14 := by
  induction M using Nat.recOnPrimeCoprime with
  | zero => simp at hd
  | prime_pow p k hp =>
    cases k with
    | zero =>
      simp [badLight,rev,light_one]
      split <;> norm_num
    | succ k =>
      apply (crop_bound hw hp (Nat.succ_pos _) hd).trans
      apply le_trans _ (pow_le_pow_left₀ (by positivity) (rev_low hp (Nat.succ_pos k)) 14)
      simpa [div_eq_mul_inv] using (one_add_mul_le_pow (show -2 ≤ 1/(p:ℝ) by
        linarith [show 0 ≤ 1/(p:ℝ) by positivity]) 14)
  | coprime a b ha hb hc ih ij =>
    rw [rev_mul hc,mul_pow]
    apply le_trans _ (mul_le_mul (ih (dvd_trans (dvd_mul_right ..) hd))
      (ij (dvd_trans (dvd_mul_left ..) hd)) (badLight_nn ..) (pow_nonneg (rev_nn _) _))
    unfold badLight
    rw [Local.divisor_product hc,sum_mul_sum]
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    have h := (Nat.mem_divisors.mp hi).1
    have h' := (Nat.mem_divisors.mp hj).1
    exact crop_mul (Nat.pos_of_dvd_of_pos h (by omega)) (Nat.pos_of_dvd_of_pos h' (by omega))
      (Nat.Coprime.of_dvd h h' hc) _ _

theorem light_bound (hw : shallow n X) :
    rootLight n X ≤ rev (8*n+1)^14 * har X ^ 8 := by
  apply (light_split hw).trans
  exact mul_le_mul (bad_bound hw (dvd_refl _)) (av_le X 3)
    (sum_nonneg fun i _ => by unfold LogBound.tau;positivity) (pow_nonneg (rev_nn _) _)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}

open ArithmeticFunction

theorem rev_log (M : ℕ) :
    ∑ d ∈ M.divisors, Real.log d / d ≤
      (∑ q ∈ M.divisors, Λ q / q) * rev M := by
  let S := M.divisors
  let P := (S ×ˢ S).filter (fun v => v.1 ∣ v.2)
  have he : ∑ d ∈ M.divisors, Real.log d / d =
      ∑ v ∈ P, Λ v.1 / v.2 := by
    rw [sum_filter,sum_product,sum_comm]
    refine sum_congr rfl fun d hd => ?_
    have hv : {q ∈ S | q∣d} = d.divisors := by
      have hd' := Nat.mem_divisors.mp hd
      have hp := Nat.pos_of_dvd_of_pos hd'.1 (Nat.pos_of_ne_zero hd'.2)
      ext q
      simp only [S,mem_filter,Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,hp.ne'⟩,fun h => ⟨⟨dvd_trans h.1 hd'.1,hd'.2⟩,h.1⟩⟩
    simp only [← sum_filter,hv,← sum_div,vonMangoldt_sum]
  rw [he,rev,sum_mul_sum,← sum_product']
  apply MainWeight.majorize (fun w => (w.1,w.1*w.2))
  · intro w hw; exact mul_nonneg (div_nonneg vonMangoldt_nonneg (by positivity)) (by positivity)
  rintro ⟨q,d⟩ h
  obtain ⟨h,⟨j,hj⟩⟩ := mem_filter.mp h
  obtain ⟨hq,hd⟩ := mem_product.mp h
  change d=q*j at hj
  subst d
  have hj : j ∈ M.divisors := by
    obtain ⟨hv,hp⟩ := Nat.mem_divisors.mp hd
    exact Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_left ..) hv,hp⟩
  refine ⟨(q,j),mem_product.mpr ⟨hq,hj⟩,rfl,?_⟩
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

theorem divisors_log (hm : 0<M) (hb : 0<b) (hl : Real.log M ≤ b) :
    ∑ q ∈ M.divisors, Λ q / q ≤ Real.log b + 8 := by
  have hh : ∑ q ∈ M.divisors, Λ q / q ≤
      ∑ q ∈ M.divisors, ((if q≤b then Λ q / q else 0) + Λ q / b) := by
    refine sum_le_sum fun q _ => ?_
    split
    · exact le_add_of_nonneg_right (div_nonneg vonMangoldt_nonneg (by positivity))
    rename_i h
    rw [zero_add]
    exact div_le_div_of_nonneg_left vonMangoldt_nonneg (by positivity) (by exact_mod_cast le_of_not_ge h)
  rw [sum_add_distrib,← sum_filter,← sum_div,vonMangoldt_sum] at hh
  have hs : {q ∈ M.divisors | q≤b} ⊆ Icc 1 b := by
    intro q h
    obtain ⟨hq,ht⟩ := mem_filter.mp h
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hq).1 hm,ht⟩
  apply hh.trans
  have h := (sum_le_sum_of_subset_of_nonneg hs (f:=fun q => Λ q/q)
    (fun _ _ _ => div_nonneg vonMangoldt_nonneg (by positivity))).trans (SplitSieve.mertens_le hb)
  linarith only [h,(div_le_one (by positivity : (0:ℝ)<b)).mpr hl]

theorem rev_core (hm : 0<M) (hb : 0<b) (hl : Real.log M ≤ b)
    (hk : 2*(Real.log b+8) ≤ Real.log (2^k)) : rev M ≤ 2*((k:ℝ)+1) := by
  let c := Real.log b+8
  have hc : 0<c := by
    have := Real.log_nonneg (show 1≤(b:ℝ) by exact_mod_cast hb)
    unfold c;linarith
  have h₁ : (2*c)*rev M ≤
      2*c*(∑ d ∈ M.divisors, if d≤2^k then (1:ℝ)/d else 0) +
      ∑ d ∈ M.divisors, Real.log d/d := by
    rw [rev,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun d hd => ?_
    have hp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hm
    split
    · exact le_add_of_nonneg_right (div_nonneg (Real.log_nonneg (by exact_mod_cast hp)) (by positivity))
    rename_i h
    rw [mul_zero,zero_add,← mul_div_assoc,mul_one]
    apply div_le_div_of_nonneg_right (hk.trans _) (by positivity)
    apply Real.log_le_log (by positivity)
    exact_mod_cast le_of_not_ge h
  have h₂ : ∑ d ∈ M.divisors, (if d≤2^k then (1:ℝ)/d else 0) ≤ k+1 := by
    apply le_trans _ (har_pow k)
    rw [← sum_filter,har_eq]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro d hd
    obtain ⟨hd,hl⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hm,hl⟩
  have h₃ : ∑ d ∈ M.divisors, Real.log d/d ≤ c*rev M :=
    (rev_log M).trans (mul_le_mul_of_nonneg_right (divisors_log hm hb hl) (rev_nn _))
  apply le_of_mul_le_mul_left _ hc
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hc.le,h₃]

theorem rev_bound (n : ℕ) : rev (8*n+1) ≤ 4*(Nat.log 2 (Spectrum.bits n):ℝ)+54 := by
  let b := Spectrum.bits n
  let k := 2*Nat.log 2 b+26
  have hb : 0<b := Nat.succ_pos _
  have hh := Real.log_le_log (by positivity : (0:ℝ)<b)
    (show (b:ℝ)≤2^(Nat.log 2 b+1) by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) b).le)
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at hh
  have hk : 2*(Real.log b+8) ≤ Real.log (2^k) := by
    rw [Real.log_pow]
    unfold k
    push_cast
    linarith only [hh,Real.log_two_gt_d9]
  apply (rev_core (by omega) hb (Moments.scale_bits n) hk).trans
  unfold k b
  push_cast
  linarith

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}

theorem sigma_le (c m : ℕ) : sigma c m ≤ (m.divisors.card:ℤ) := by
  have h : sigma c m ≤ ∑ _ ∈ m.divisors, (1:ℤ) := by
    refine sum_le_sum fun i _ => ?_
    unfold chi;split <;> norm_num
  simpa using h

theorem row_cap (hx : x^4<n) :
    ((atX n x).ncard:ℝ) ≤ LogBound.tau (res n x) := by
  have h : ((atX n x).ncard:ℤ) ≤ (res n x).divisors.card := by
    linarith only [atX_upper hx,sigma_le 1 (res n x),sigma_le 2 (res n x)]
  unfold LogBound.tau
  exact_mod_cast h

theorem thin_form (hx : x^4<n) (Y : ℕ) :
    thinCost (res n x) Y = ∑ d ∈ roughSet 2 Y,
      if 8*x^4 ≡ 8*n+1 [MOD d] then LogBound.tau d else 0 := by
  rw [thinCost,← sum_filter]
  congr 1
  ext d
  have hv : 8*x^4 ≡ 8*n+1 [MOD d] ↔ d ∣ res n x := by
    rw [Nat.modEq_iff_dvd' (by omega),show res n x=8*n+1-8*x^4 by unfold res; omega]
  rw [short_mem,mem_filter,Wide.odd_mem,hv]
  have hp : 0<res n x := by unfold res;omega
  refine ⟨fun ⟨h,_,hl⟩ => ⟨⟨Nat.pos_of_dvd_of_pos h hp,hl,odd_dvd ?_ h⟩,h⟩,
    fun ⟨⟨_,hl,_⟩,h⟩ => ⟨h,hp.ne',hl⟩⟩
  unfold res;omega

theorem thin_sum (hy : 8*n+1≤Y^4) :
    ∑ x ∈ Twist.indices n, thinCost (res n x) Y ≤ 2*Y*rootLight n Y := by
  rw [sum_congr rfl (fun x hx => thin_form (Twist.index_iff.mp hx) Y),sum_comm,rootLight,mul_sum]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hp,hh,_⟩ := Wide.odd_mem.mp hd
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hs : Twist.indices n ⊆ range Y := by
    intro x hx
    have := Twist.index_iff.mp hx
    apply mem_range.mpr
    by_contra! hl
    have := Nat.pow_le_pow_left hl 4
    omega
  have he := (Nat.mul_le_mul_left d
    (card_le_card (filter_subset_filter (fun x => 8*x^4 ≡ 8*n+1 [MOD d]) hs))).trans
    (Moment.class_total hp hh n)
  have hr : (d:ℝ)*(Local.rootsOn (Twist.indices n) n d).card ≤ 2*Y*(blocked n d).card :=
    by exact_mod_cast he
  rw [toll,← mul_div_assoc,le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_right hr (LogBound.tau_pos d) using 1 <;>
    (try unfold Local.rootsOn) <;> ring

def supply (n Y : ℕ) : ℝ := 2*42^11*Y*(har Y)^8*(4*(Nat.log 2 (Spectrum.bits n):ℝ)+54)^14

theorem total_tau (hy : 8*n+1≤Y^4) (hp : 1<Y) (hw : shallow n Y) :
    ∑ x ∈ Twist.indices n, LogBound.tau (res n x) ≤ supply n Y := by
  calc
    _ ≤ ∑ x ∈ Twist.indices n, 42^11*thinCost (res n x) Y :=
      sum_le_sum fun x hx => thin_control (by unfold res;omega) hp (by unfold res;omega)
    _ ≤ _ := by
      rw [← mul_sum]
      apply (mul_le_mul_of_nonneg_left (thin_sum hy) (by norm_num : (0:ℝ)≤42^11)).trans
      have he := (light_bound hw).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (rev_nn _) (rev_bound n) 14) (by positivity))
      unfold supply
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
        (by positivity : (0:ℝ)≤2*Y)) (by norm_num : (0:ℝ)≤42^11)).trans_eq (by ring)

theorem a_bound (hy : 8*n+1≤Y^4) (hp : 1<Y) (hw : shallow n Y) :
    (OMA.S_oeis_a262954.a n:ℝ) ≤ supply n Y := by
  rw [← Twist.atX_sum, Nat.cast_sum]
  exact (sum_le_sum fun _ hx => row_cap (Twist.index_iff.mp hx)).trans (total_tau hy hp hw)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}

def gap (n x : ℕ) := (↑(8*n+1:ℕ) - ↑(8*x^4:ℕ) : ℤ).natAbs

theorem gap_odd (n x : ℕ) : gap n x % 2 = 1 := by unfold gap;omega
theorem gap_pos (n x : ℕ) : 0<gap n x := by have := gap_odd n x; omega

theorem gap_fits (hy : 8*n+1≤U^4) (hx : x<U) : gap n x ≤ (2*U)^4 := by
  have := Nat.pow_le_pow_left hx.le 4
  rw [gap,mul_pow]
  omega

theorem gap_dvd : d ∣ gap n x ↔ 8*x^4 ≡ 8*n+1 [MOD d] := by
  rw [gap,← Int.natCast_dvd,Nat.modEq_iff_dvd]

def snap (n X x : ℕ) := ∑ d ∈ roughSet 2 X,
  if 8*x^4 ≡ 8*n+1 [MOD d] then LogBound.tau d else 0

theorem snap_eq (n X x : ℕ) : snap n X x = thinCost (gap n x) X := by
  rw [snap,← sum_filter,thinCost]
  congr 1
  ext d
  rw [short_mem,mem_filter,Wide.odd_mem,← gap_dvd]
  have hp := gap_pos n x
  exact ⟨fun ⟨⟨_,hl,_⟩,h⟩ => ⟨h,hp.ne',hl⟩,fun ⟨h,_,hl⟩ =>
    ⟨⟨Nat.pos_of_dvd_of_pos h hp,hl,odd_dvd (gap_odd n x) h⟩,h⟩⟩

theorem snap_nn (n X x : ℕ) : 0 ≤ snap n X x :=
  sum_nonneg (fun _ _ => by split;exact LogBound.tau_pos _;exact le_rfl)

theorem snap_sum (hl : X≤U) (n : ℕ) :
    ∑ x ∈ range U, snap n X x ≤ 2*U*rootLight n X := by
  rw [rootLight,mul_sum]
  unfold snap
  rw [sum_comm]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hp,hh,_⟩ := Wide.odd_mem.mp hd
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hr : (d:ℝ)*(Local.rootsOn (range U) n d).card ≤ 2*U*(blocked n d).card :=
    by exact_mod_cast Moment.class_total hp (hh.trans hl) n
  rw [toll,← mul_div_assoc,le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_right hr (LogBound.tau_pos d) using 1 <;>
    (try unfold Local.rootsOn) <;> ring

def tally (n X U : ℕ) :=
  ∑ d ∈ roughSet 2 X, ((Local.rootsOn (range U) n d).card:ℝ)

theorem tally_eq (n X U : ℕ) : tally n X U =
    ∑ x ∈ range U, ((shorts (gap n x) X).card:ℝ) := by
  have he (x : ℕ) : shorts (gap n x) X =
      {d ∈ roughSet 2 X | 8*x^4 ≡ 8*n+1 [MOD d]} := by
    ext d
    rw [short_mem,mem_filter,Wide.odd_mem,← gap_dvd]
    have hp := gap_pos n x
    exact ⟨fun ⟨h,_,hl⟩ => ⟨⟨Nat.pos_of_dvd_of_pos h hp,hl,odd_dvd (gap_odd n x) h⟩,h⟩,
      fun ⟨⟨_,hl,_⟩,h⟩ => ⟨h,hp.ne',hl⟩⟩
  unfold tally Local.rootsOn
  simp_rw [he,← sum_boole]
  rw [sum_comm]

theorem short_count (hm : 0 < m) (X : ℕ) :
    ((shorts m X).card:ℝ) ≤ thinCost m X := by
  calc
    _ = ∑ _ ∈ shorts m X, (1:ℝ) := by simp
    _ ≤ _ := by
      refine sum_le_sum fun d hd => ?_
      have hp := Nat.pos_of_dvd_of_pos (short_mem.mp hd).1 hm
      unfold LogBound.tau
      exact_mod_cast (show 1≤d.divisors.card from card_pos.mpr
        ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hp.ne'⟩⟩)

theorem tally_bound (hy : 8*n+1≤U^4) (X : ℕ) :
    tally n X U ≤ 4*42^11*U*rootLight n X := by
  rw [tally_eq]
  let C := min X (2*U)
  have hp : 1<2*U := by
    have h : 0<U := Nat.pos_of_ne_zero (by intro he;subst U;simp at hy)
    omega
  have hc : ∀ x ∈ range U, ((shorts (gap n x) X).card:ℝ) ≤ 42^11*snap n C x := by
    intro x hx
    rw [snap_eq]
    rcases le_total X (2*U) with h|h
    · rw [show C=X from min_eq_left h]
      apply (short_count (gap_pos n x) X).trans
      exact le_mul_of_one_le_left (sum_nonneg fun _ _ => LogBound.tau_pos _) (by norm_num)
    rw [show C=2*U from min_eq_right h]
    apply le_trans _ (thin_control (gap_pos n x) hp (gap_fits hy (mem_range.mp hx)))
    exact Nat.cast_le.mpr (card_le_card (filter_subset ..))
  apply (sum_le_sum hc).trans
  rw [← mul_sum]
  have hh := (sum_le_sum_of_subset_of_nonneg (range_mono (show U≤2*U by omega))
    (fun i _ _ => snap_nn n C i)).trans (snap_sum (min_le_right X (2*U)) n)
  have ht := light_mono (min_le_left X (2*U)) n
  apply (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left ht (by positivity)))
    (by norm_num : (0:ℝ)≤42^11)).trans
  push_cast;exact le_of_eq (by ring)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
def center (P i a : ℕ) := ((i:ℤ)-a).bmod P
def dist (P i a : ℕ) := (center P i a).natAbs
def lift (P i a : ℕ) := (i:ℤ)-center P i a

theorem lift_mod (P i a : ℕ) : lift P i a ≡ a [ZMOD (P:ℤ)] := by
  have he : center P i a ≡ (i:ℤ)-a [ZMOD (P:ℤ)] := Int.bmod_emod
  simpa [lift] using (Int.ModEq.refl (n:=(P:ℤ)) (i:ℤ)).sub he

theorem lift_inj {P : ℕ} (ha : a<P) (hb : b<P) (h : lift P i a = lift P i b) : a=b := by
  have hm := lift_mod P i a
  rw [h] at hm
  exact (Int.natCast_modEq_iff.mp (hm.symm.trans (lift_mod P i b))).eq_of_lt_of_lt ha hb

theorem lift_root (ha : a ∈ sites c n d) :
    8*(lift (56*d) i a).natAbs^4 ≡ 8*n+1 [MOD d] := by
  have ht := (lift_mod (56*d) i a).of_dvd (show (d:ℤ) ∣ (↑(56*d:ℕ):ℤ) by
    exact_mod_cast dvd_mul_left d 56)
  apply Nat.ModEq.trans _ (mem_filter.mp ha).2.2
  apply Int.natCast_modEq_iff.mp
  push_cast
  rw [show 4=2*2 from rfl,pow_mul,sq_abs,← pow_mul]
  exact (ht.pow 4).mul_left _

def nearSet (c n d i L : ℕ) := {a ∈ sites c n d | dist (56*d) i a<L}

theorem near_card (hu : i+L≤U) (c n d : ℕ) :
    (nearSet c n d i L).card ≤ 2*(Local.rootsOn (range U) n d).card := by
  let f (a : ℕ) := (decide (0 ≤ lift (56*d) i a), (lift (56*d) i a).natAbs)
  have he : (nearSet c n d i L).card ≤
      ((univ : Finset Bool) ×ˢ (Local.rootsOn (range U) n d)).card := by
    apply card_le_card_of_injOn f
    · intro a ha
      obtain ⟨hh,hv⟩ := mem_filter.mp ha
      unfold dist at hv
      refine mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_range.mpr ?_,lift_root hh⟩⟩
      change (lift (56*d) i a).natAbs < U
      unfold lift;omega
    intro a ha b hb eq
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj eq
    apply lift_inj (i:=i) (mem_range.mp (mem_filter.mp (mem_filter.mp ha).1).1)
      (mem_range.mp (mem_filter.mp (mem_filter.mp hb).1).1)
    simp only [decide_eq_decide] at h₁
    omega
  simpa using he

def nearCount (c n X i L : ℕ) :=
  ∑ d ∈ roughSet 2 X, ((nearSet c n d i L).card:ℝ)

theorem near_bound (hy : 8*n+1≤Y^4) (hi : i≤Y) (X c L : ℕ) :
    nearCount c n X i L ≤ 8*42^11*(Y+L:ℝ)*rootLight n X := by
  have ht := tally_bound (hy.trans (Nat.pow_le_pow_left (Nat.le_add_right Y L) 4)) X
  calc
    _ ≤ 2*tally n X (Y+L) := by
      rw [tally,mul_sum]
      exact sum_le_sum fun d _ => by exact_mod_cast near_card (Nat.add_le_add_right hi L) c n d
    _ ≤ _ := (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by push_cast;ring)

def firstBand (P W : ℕ) := Ico 1 (min ((P+1)/2) ((2*P-1)/W+1))
def lastBand (P W : ℕ) := Ico (max ((P+1)/2) (P-(2*P-1)/W)) P

theorem band_union {P : ℕ} (hP : 0<P) (hw : 0<W) :
    band P W = firstBand P W ∪ lastBand P W := by
  have h (x : ℕ) : W*x < 2*P ↔ x ≤ (2*P-1)/W := by
    rw [Nat.le_div_iff_mul_le hw,mul_comm];omega
  ext x
  rw [band,mem_filter,mem_erase,mem_range,h,firstBand,lastBand,mem_union,mem_Ico,mem_Ico]
  by_cases hx : x<P
  · rw [Int.bmod_def,Int.emod_eq_of_lt (by omega) (by omega)];split <;> omega
  omega

theorem band_disjoint (P W : ℕ) : Disjoint (firstBand P W) (lastBand P W) := by
  apply disjoint_left.mpr
  intro x hx hv
  rw [firstBand,mem_Ico] at hx
  rw [lastBand,mem_Ico] at hv
  omega

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
variable {P : ℕ}

theorem dist_half (hP : 0<P) (i a : ℕ) : 2*dist P i a ≤ P := by
  have h₁ := Int.le_bmod (x:=(i:ℤ)-a) hP
  have h₂ := Int.bmod_le (x:=(i:ℤ)-a) hP
  unfold dist center;omega

theorem arc_bound (hP : 0<P) (i a x y : ℕ) :
    ‖∑ h ∈ Ico x y, e (((i:ℝ)-a)*(h/(P:ℝ)))‖ * dist P i a ≤ P := by
  let t := ((i:ℝ)-a)/P
  have he : ∑ h ∈ Ico x y, e (((i:ℝ)-a)*(h/(P:ℝ))) = e (x*t)*G (y-x) t := by
    rw [sum_Ico_eq_sum_range,G,mul_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [← e_add,Nat.cast_add]
    unfold t
    congr 1;ring
  rw [he,_root_.norm_mul,e_norm,one_mul]
  have ht : t = (↑((i:ℤ)-a):ℝ)/P := by simp [t]
  rw [ht,G_period hP]
  let z := center P i a
  have hd : (dist P i a:ℝ)=|(z:ℝ)| := by
    unfold dist z
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  have hu : 2*|(z:ℝ)/P| ≤ 1 := by
    rw [abs_div,Nat.abs_cast,← hd,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast dist_half hP i a
  have hv := G_bound (y-x) hu
  rw [abs_div,Nat.abs_cast,← hd,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul] at hv
  exact hv

def amount (W P i a : ℕ) :=
  ‖∑ h ∈ band P W, e (((i:ℝ)-a)*(h/(P:ℝ)))‖ / (P:ℝ)

theorem amount_nn (W P i a : ℕ) : 0≤amount W P i a := by unfold amount;positivity

theorem amount_all (hP : 0<P) (hw : 0<W) (i a : ℕ) : amount W P i a ≤ 4/(W:ℝ) := by
  rw [amount,div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_trans _ (show ((band P W).card:ℝ)*W ≤ 4*P by exact_mod_cast band_size hw P)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (norm_sum_le ..).trans (by simp)

theorem amount_dist (hP : 0<P) (hw : 0<W) (hi : L≤dist P i a) (hl : 0<L) :
    amount W P i a ≤ 2/(L:ℝ) := by
  rw [amount,div_le_div_iff₀ (by positivity) (by positivity),band_union hP hw,
    sum_union (band_disjoint P W)]
  apply (mul_le_mul (norm_add_le ..) (Nat.cast_le.mpr hi) (by positivity) (by positivity)).trans
  rw [add_mul,two_mul]
  exact add_le_add (arc_bound hP i a _ _) (arc_bound hP i a _ _)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}

open Wide (sites tone grid height)
def haul (c n X i W L : ℕ) := ∑ d ∈ roughSet 2 X,
  ∑ a ∈ nearSet c n d i L, amount W (56*d) i a

theorem haul_start (hw : 0<W) (c n X i : ℕ) :
    haul c n X i W W ≤ 4/(W:ℝ)*nearCount c n X i W := by
  rw [haul,nearCount,mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hp := (Wide.odd_mem.mp hd).1
  apply (sum_le_sum (s:=nearSet c n d i W) (fun a _ =>
    amount_all (show 0<56*d by positivity) hw i a)).trans
  rw [sum_const,nsmul_eq_mul,mul_comm]

theorem haul_next (hw : 0<W) (hl : 0<L) (c n X i : ℕ) :
    haul c n X i W (2*L) ≤ haul c n X i W L + 2/(L:ℝ)*nearCount c n X i (2*L) := by
  rw [haul,haul,nearCount,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  have hp := (Wide.odd_mem.mp hd).1
  have hs : nearSet c n d i L ⊆ nearSet c n d i (2*L) :=
    fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,lt_of_lt_of_le (mem_filter.mp ha).2 (by omega)⟩
  rw [← sum_sdiff hs,add_comm]
  refine add_le_add le_rfl ?_
  have he := sum_le_sum (s:=nearSet c n d i (2*L) \ nearSet c n d i L)
    (f:=fun a => amount W (56*d) i a) (g:=fun _ => 2/(L:ℝ)) (fun a ha => by
      obtain ⟨h,hn⟩ := mem_sdiff.mp ha
      exact amount_dist (by positivity) hw (le_of_not_gt fun hh =>
        hn (mem_filter.mpr ⟨(mem_filter.mp h).1,hh⟩)) hl)
  rw [sum_const,nsmul_eq_mul,mul_comm _ (2/(L:ℝ))] at he
  exact he.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sdiff_subset)) (by positivity))

def rate (n X : ℕ) := 8*42^11*rootLight n X
theorem rate_nn (n X : ℕ) : 0≤rate n X := by
  have := light_nn n X;unfold rate;positivity

theorem count_by (hy : 8*n+1≤Y^4) (hi : i≤Y) (X c L : ℕ) :
    nearCount c n X i L ≤ rate n X * (Y+L:ℝ) :=
  (near_bound hy hi X c L).trans_eq (by unfold rate;ring)

theorem haul_bound (hy : 8*n+1≤Y^4) (hi : i≤Y) (hw : 0<W) (X c k : ℕ) :
    haul c n X i W (2^k*W) ≤ rate n X *
      (8*Y/W + 4*((k:ℝ)+1) - 4*Y/(↑(2^k*W:ℕ):ℝ)) := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul]
    apply (haul_start hw ..).trans
    apply (mul_le_mul_of_nonneg_left (count_by hy hi X c W) (by positivity : (0:ℝ)≤4/W)).trans_eq
    push_cast;field_simp;ring
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    have hp : 0<2^k*W := by positivity
    apply (haul_next hw hp ..).trans
    apply (add_le_add ih (mul_le_mul_of_nonneg_left (count_by hy hi X c (2*(2^k*W)))
      (by positivity : (0:ℝ)≤2/↑(2^k*W:ℕ)))).trans_eq
    push_cast; field_simp; ring

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}

open Wide (sites tone grid height)
def amp (c n X i W : ℕ) :=
    ∑ d ∈ roughSet 2 X, ‖tone (fun p => band p W) c n d i‖

theorem amp_le (hx : 28*X<L) (c n i W : ℕ) :
    amp c n X i W ≤ haul c n X i W L := by
  apply sum_le_sum
  intro d hd
  obtain ⟨hp,hl,_⟩ := Wide.odd_mem.mp hd
  have he : nearSet c n d i L=sites c n d := by
    refine filter_true_of_mem (fun a _ => ?_)
    have := dist_half (by positivity : 0<56*d) i a
    omega
  have hh : ‖(chi c d:ℂ)‖=1 := by unfold chi;split <;> norm_num
  rw [he,Wide.tone,_root_.norm_mul,norm_div,Complex.norm_natCast,hh,one_div,inv_mul_eq_div]
  simp only [amount,← sum_div]
  exact div_le_div_of_nonneg_right (norm_sum_le ..) (by positivity)

theorem amp_bound (hy : 8*n+1≤Y^4) (hi : i≤Y) (hw : 0<W) (hx : 28*X<2^k*W) (c : ℕ) :
    amp c n X i W ≤ rate n X * (8*Y/W + 4*((k:ℝ)+1)) := by
  apply (amp_le hx ..).trans
  exact (haul_bound hy hi hw X c k).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (rate_nn ..))

theorem front_le (n X i : ℕ) :
    |Wide.front n i X| ≤ amp 1 n X i (grid n) + amp 2 n X i (grid n) := by
  rw [Wide.front,BoxSum.block,amp,amp,← sum_add_distrib]
  unfold Wide.rowTerm
  rw [← sum_filter,show Ioc 0 X = Icc 1 X by ext; simp;omega]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun d hd => ?_
  exact (Complex.abs_re_le_norm _).trans (norm_add_le ..)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}

open Majority (spanT span_upper precision)
open Wide (grid height)
open Spectrum (bits)

def ceiling (n : ℕ) := 6144*bits n*grid n

theorem reach (n : ℕ) : 8*n+1≤ceiling n^4 := by
  have ht := Wide.grid_large n
  rw [ceiling,show 6144*bits n*grid n = 2*(3072*bits n*grid n) by ring,mul_pow]
  omega

theorem ceiling_height (n : ℕ) : height n ≤ ceiling n := by
  have h := Wide.upper4 n
  exact le_of_not_gt fun he => by
    have hh := Nat.pow_le_pow_left he.le 4
    have ht := reach n
    omega

theorem span_bit (hn : 40000000<n) (hx : X≤2*spanT n) :
    X ≤ 2^(bits n+1) := by
  have := span_upper hn
  have h : 8*n+1≤2^bits n := precision n
  rw [pow_succ]
  omega

theorem span_dist (hn : 40000000<n) (hx : X≤2*spanT n) :
    28*X<2^(bits n+6)*grid n := by
  have h := span_bit hn hx
  rw [pow_succ] at h
  apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (Wide.grid_pos n))
  rw [pow_add]
  have : 0<2^bits n := by positivity
  omega

theorem amp_scale (n : ℕ) :
    8*(ceiling n:ℝ)/grid n + 4*((↑(bits n+6:ℕ):ℝ)+1) ≤ 49200*bits n := by
  have hg := Wide.grid_pos n
  have hb : 1≤bits n := Nat.succ_pos _
  have hl : (1:ℝ) ≤ bits n := by exact_mod_cast hb
  rw [ceiling,Nat.cast_mul,← mul_assoc,mul_div_cancel_right₀ _ (by positivity : (grid n:ℝ)≠0)]
  push_cast;linarith

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y : ℕ} {u v t z ε : ℝ}

open Majority (spanT)
open Wide (grid height)
open Spectrum (bits)
def cost (n : ℕ) := (4*(Nat.log 2 (bits n):ℝ)+54)^14 * ((bits n:ℝ)+2)^8
def limit (n : ℕ) := 8*42^11*cost n*(49200*bits n)

theorem cost_nonneg (n : ℕ) : 0≤cost n := by unfold cost;positivity
theorem limit_nonneg (n : ℕ) : 0≤limit n := by unfold limit cost;positivity

theorem light_cost (hn : 40000000<n) (hw : shallow n (2*spanT n)) (hx : X≤2*spanT n) :
    rootLight n X ≤ cost n := by
  have hs : shallow n X := fun p hp hl => hw p hp (hl.trans hx)
  have hh : har X ≤ (bits n:ℝ)+2 :=
    ((har_mono (span_bit hn hx)).trans (har_pow _)).trans_eq (by push_cast;ring)
  exact (light_bound hs).trans (mul_le_mul (pow_le_pow_left₀ (rev_nn _) (rev_bound n) 14)
    (pow_le_pow_left₀ (by unfold har;positivity) hh 8) (by positivity) (by positivity))

theorem amp_limit (hn : 40000000<n) (hw : shallow n (2*spanT n))
    (hx : X≤2*spanT n) (hi : i≤height n) (c : ℕ) :
    amp c n X i (grid n) ≤ limit n := by
  apply (amp_bound (reach n) (hi.trans (ceiling_height n)) (Wide.grid_pos n) (span_dist hn hx) c).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left (light_cost hn hw hx) (by positivity))
    (amp_scale n) (by positivity) (by have := cost_nonneg n; positivity)

theorem front_limit (hn : 40000000<n) (hw : shallow n (2*spanT n))
    (hx : X≤2*spanT n) (hi : i≤height n) : |Wide.front n i X| ≤ 2*limit n := by
  rw [two_mul]
  exact (front_le ..).trans (add_le_add (amp_limit hn hw hx hi _) (amp_limit hn hw hx hi _))

theorem packet_limit (hn : 40000000<n) (hw : shallow n (2*spanT n))
    (hx : X≤2*spanT n) (hb : b≤height n) :
    |(Wide.packet n X a b).re| ≤ (↑(b-a:ℕ):ℝ)*(2*limit n) := by
  rw [Wide.packet_eq hw hx]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i hi =>
    front_limit hn hw hx ((mem_Ico.mp hi).2.le.trans hb)).trans_eq (by
      rw [sum_const,Nat.card_Ico,nsmul_eq_mul]))

end
end A262954.Window

namespace A262954.Pack
open Finset
open scoped Classical
section
variable {s t i j n m d w k X Y Z r H L U K A R : ℕ} {f : ℕ → ℕ}

def coeff (A i : ℕ) := A / 2^(7*i) % 2^7

def stripe (K A j : ℕ) := (A >>> (7*j)) &&& ((2^7-1)*unitSum 28 K)

def checksum (K A : ℕ) :=
  stripe K A 0 % (2^28-1) + stripe K A 1 % (2^28-1) +
  stripe K A 2 % (2^28-1) + stripe K A 3 % (2^28-1)

def binary (Y Z H : ℕ) :=
  series 7 tri Y (Nat.log 2 Y+1) *
    (series 7 quad Z (Nat.log 2 Z+1) + series 7 plus H (Nat.log 2 H+1))

def join6 (A : ℕ) :=
  let V := (A >>> 1) ||| (A >>> 2)
  let B := V ||| (V >>> 2)
  B ||| (V >>> 4)

def present (U A : ℕ) := (A ||| join6 A) &&& unitSum 7 U

def validate (L U X A : ℕ) :=
  let V := series 7 fourth X (Nat.log 2 X+1) * present U A
  let mask := unitSum 7 U-unitSum 7 L
  (join6 V &&& mask) = mask

end
end A262954.Pack

namespace A262954.Pack
open Finset
open scoped Classical
section
variable {s t i j n m d w k X Y Z r H L U K A R : ℕ} {f : ℕ → ℕ}

theorem coeff_next (A i : ℕ) : coeff A (i+1) = coeff (A/128) i := by
  rw [coeff,coeff,Nat.mul_succ,add_comm (7*i),pow_add,Nat.div_div_eq_div_mul]
  rfl

theorem carry (K c : ℕ) (f : ℕ → ℕ) (he : A=c+encode 7 K f) :
    (∑ i ∈ range K, coeff A i) ≤ c+∑ i ∈ range K, f i ∧
    ((∑ i ∈ range K, coeff A i) = c+∑ i ∈ range K, f i →
      ∀ i<K, coeff A i = (if i=0 then c else 0)+f i) := by
  induction K generalizing A c f with
  | zero => simp
  | succ K ih =>
    let g := fun i => f (i+1)
    have ha : A = (c+f 0)+128*encode 7 K g := by rw [he,encode_step,← add_assoc];rfl
    have hd : A/128 = (c+f 0)/128 + encode 7 K g := by
      rw [ha,Nat.add_mul_div_left _ _ (by decide)]
    have h₀ : coeff A 0 = (c+f 0)%128 := by simp [coeff,ha]
    obtain ⟨hl,hh⟩ := ih _ g hd
    rw [sum_range_succ',sum_range_succ']
    simp_rw [coeff_next]
    unfold g at hl hh
    refine ⟨by omega, fun h => ?_⟩
    have hc : (c+f 0)/128=0 := by omega
    specialize hh (by omega)
    rintro (_|i) hi
    · simp;omega
    simp [coeff_next,hh i (by omega),hc]

theorem total_digits (he : A=encode 7 K f)
    (h : (∑ i ∈ range K, f i) ≤ ∑ i ∈ range K, coeff A i) :
    ∀ i<K, coeff A i = f i := by
  obtain ⟨hl,hh⟩ := carry K 0 f (show A=0+encode 7 K f by rwa [zero_add])
  simpa using hh (by omega)

end
end A262954.Pack

namespace A262954.Pack
open Finset
open scoped Classical
section
variable {s t i j n m d w k X Y Z r H L U K A R : ℕ} {f : ℕ → ℕ}

theorem pad (hl : K≤U) (w : ℕ) (f : ℕ → ℕ) :
    encode w K f = encode w U (fun i => if i<K then f i else 0) := by
  rw [encode,encode]
  apply sum_subset_zero_on_sdiff (range_mono hl)
  · intro i hi
    rw [if_neg (fun hi' => (mem_sdiff.mp hi).2 (mem_range.mpr hi')),mul_zero]
  intro i hi
  rw [if_pos (mem_range.mp hi)]

theorem extract (hj : j<w) (hf : ∀ i, f i < 2^w) (K i : ℕ) :
    (encode w K f).testBit (j+w*i) = if i<K then (f i).testBit j else false := by
  have hh : ∀ i, (if i<K then f i else 0) < 2^w := by intro i;split;apply hf;positivity
  rw [pad (show K ≤ K+i+1 by omega), Nat.testBit_add]
  have hd := digits (w:=w) (show i<K+i+1 by omega) hh
  have he := congrArg (fun a => a.testBit j) hd
  simp only [Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and] at he
  rw [he];split <;> simp

theorem coeff_bit (hj : j<7) (A i : ℕ) :
    (coeff A i).testBit j = A.testBit (j+7*i) := by
  rw [coeff,Nat.testBit_mod_two_pow,Nat.testBit_add A,decide_eq_true hj,Bool.true_and]

theorem region (hw : 0<w) (hj : j<w) (hv : t≤w) (K i : ℕ) :
    ((2^t-1)*unitSum w K).testBit (j+w*i) = (decide (i<K) && decide (j<t)) := by
  have h : ∀ i : ℕ, (if i<K then 2^t-1 else 0) < 2^w := by
    have := Nat.pow_le_pow_right (show 0<2 by decide) hv
    have : 0<(2:ℕ)^w := by positivity
    intro i;split <;> omega
  rw [initial hw (le_refl K),extract hj h]
  split <;> simp_all [Nat.testBit_two_pow_sub_one]

theorem stripe_eq (K A r : ℕ) :
    stripe K A r = encode 28 K (fun i => coeff A (4*i+r)) := by
  have hf (i : ℕ) : coeff A (4*i+r)<2^28 :=
    (Nat.mod_lt _ (by decide : 0<2^7)).trans (by decide)
  apply Nat.eq_of_testBit_eq
  intro j
  let a := j%28
  let b := j/28
  have ha : a<28 := Nat.mod_lt _ (by decide)
  rw [show j=a+28*b from (Nat.mod_add_div j 28).symm, stripe,Nat.testBit_and,
    Nat.testBit_shiftRight,region (by decide : 0<28) ha (by decide : 7≤28),
    extract ha hf]
  by_cases h : b<K
  · by_cases ht : a<7
    · rw [if_pos h,coeff_bit ht,decide_eq_true ht,decide_eq_true h,
        Bool.true_and,Bool.and_true,show 7*r+(a+28*b) = a+7*(4*b+r) by omega]
    have hn : coeff A (4*b+r)<2^a :=
      (Nat.mod_lt _ (by decide : 0<2^7)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp [h,ht,Nat.testBit_eq_false_of_lt hn]
  simp [h]

theorem stripe_bound (K A j : ℕ) :
    stripe K A j % (2^28-1) ≤ ∑ i ∈ range K, coeff A (4*i+j) := by
  have h : stripe K A j ≡ ∑ i ∈ range K, coeff A (4*i+j) [MOD 2^28-1] := by
    rw [stripe_eq,encode]
    apply Nat.ModEq.sum
    intro i _
    simpa using ((Nat.modEq_sub (by decide : 1≤2^28)).pow i).mul_right (coeff A (4*i+j))
  exact (le_of_eq h).trans (Nat.mod_le ..)

theorem quartets (A K : ℕ) :
    ∑ i ∈ range (4*K), coeff A i =
    (∑ i ∈ range K, coeff A (4*i+0)) + (∑ i ∈ range K, coeff A (4*i+1)) +
      (∑ i ∈ range K, coeff A (4*i+2)) + (∑ i ∈ range K, coeff A (4*i+3)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp only [sum_range_succ,sum_range_zero]
    omega

theorem checksum_bound (K A : ℕ) : checksum K A ≤ ∑ i ∈ range (4*K), coeff A i := by
  rw [checksum,quartets]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (stripe_bound ..) (stripe_bound ..))
    (stripe_bound ..)) (stripe_bound ..)

end
end A262954.Pack

namespace A262954.Pack
open Finset
open scoped Classical
section
variable {s t i j n m d w k X Y Z r H L U K A R : ℕ} {f : ℕ → ℕ}

theorem bin_total (Y Z H : ℕ) : binary Y Z H = total 7 1 Y Z H := by
  have hx : Monotone fourth := by intro a b hab; unfold fourth;gcongr
  rw [total,series_eq hx]
  simp [binary,fourth]

theorem bin_bound (Y Z H K : ℕ) :
    (∑ i ∈ range K, (hits 1 Y Z H i).card) ≤ Y*(Z+H) := by
  unfold hits
  rw [sum_card_fiberwise_eq_card_filter]
  exact (card_filter_le ..).trans_eq (by simp [Box,Choice])

theorem bin_correct (he : checksum K (binary Y Z H) = Y*(Z+H)) (n : ℕ) :
    coeff (binary Y Z H) n = (hits 1 Y Z H n).card := by
  obtain ⟨R,hR,hA⟩ := encoded 7 (4*K+n+1) 1 Y Z H
  rw [← bin_total] at hA
  apply total_digits hA _ n (by omega)
  have ht := (bin_bound Y Z H R).trans (he.ge.trans (checksum_bound K (binary Y Z H)))
  exact ht.trans (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => Nat.zero_le _))

theorem join6_low (h : coeff A n < 2) : (join6 A).testBit (7*n) = false := by
  have hz (j : ℕ) (hj : 0<j) (hh : j<7) : A.testBit (j+7*n) = false := by
    rw [← coeff_bit hh]
    exact Nat.testBit_eq_false_of_lt (h.trans_le (by simpa using Nat.pow_le_pow_right (by decide : 0<2) hj))
  simp only [join6,Nat.testBit_or,Nat.testBit_shiftRight,← add_assoc]
  norm_num [hz]

theorem empty_low (h : coeff A n = 0) :
    (A ||| join6 A).testBit (7*n) = false := by
  have hh := coeff_bit (by decide : 0<7) A n
  rw [zero_add,h] at hh
  rw [Nat.testBit_or,join6_low (by omega),← hh];simp

def flag (A i : ℕ) := if (A ||| join6 A).testBit (7*i) then 1 else (0:ℕ)

theorem flag_le (A i : ℕ) : flag A i ≤ 1 := by unfold flag;split <;> omega

theorem flag_hit (he : checksum K (binary Y Z H) = Y*(Z+H))
    (hf : flag (binary Y Z H) i = 1) : 0<(hits 1 Y Z H i).card := by
  by_contra! hl
  have hh := bin_correct he i
  simp [flag,empty_low (show coeff (binary Y Z H) i=0 by omega)] at hf

theorem single_bit (j i U : ℕ) (hj : j<7) :
    (unitSum 7 U).testBit (j+7*i) = (decide (i<U) && decide (j<1)) := by
  simpa only [pow_one,show 2-1=1 by rfl,one_mul] using
    region (by decide : 0<7) hj (by decide : 1≤7) U i

theorem pres_eq (U A : ℕ) : present U A = encode 7 U (flag A) := by
  have hf (i) : flag A i<2^7 := (flag_le A i).trans_lt (by decide)
  apply Nat.eq_of_testBit_eq
  intro n
  let j := n%7
  let i := n/7
  have hj : j<7 := Nat.mod_lt _ (by decide)
  rw [show n=j+7*i from (Nat.mod_add_div n 7).symm,present,Nat.testBit_and,single_bit _ _ _ hj,
    extract hj hf]
  by_cases hi : i<U
  · rw [if_pos hi,decide_eq_true hi,Bool.true_and]
    by_cases h : j=0
    · simp only [h,flag,zero_add];split <;> simp_all
    rw [decide_eq_false (by omega : ¬j<1),Bool.and_false]
    exact (Nat.testBit_eq_false_of_lt
      ((flag_le A i).trans_lt (Nat.one_lt_two_pow (by omega : j≠0)))).symm
  simp [hi]

end
end A262954.Pack

namespace A262954.Pack
open Finset
open scoped Classical
section
variable {s t i j n m d w k X Y Z r H L U K A R : ℕ} {f : ℕ → ℕ}

def active (A U : ℕ) := {i ∈ range U | flag A i = 1}
def cells (X U A : ℕ) := range X ×ˢ active A U
def addr (p : ℕ × ℕ) := fourth p.1 + p.2
def fiber (X U A n : ℕ) := {p ∈ cells X U A | addr p = n}

theorem sum_active (A U : ℕ) :
    present U A = ∑ i ∈ active A U, (2^7)^i := by
  rw [pres_eq,encode,active,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  have := flag_le A i
  rcases (by omega : flag A i=0 ∨ flag A i=1) with h|h <;> simp [h]

theorem compact_sum (X U A : ℕ) :
    series 7 fourth X (Nat.log 2 X+1)*present U A =
    ∑ p ∈ cells X U A, (2^7)^addr p := by
  have hx : Monotone fourth := by intro a b hab; unfold fourth;gcongr
  rw [series_eq hx,sum_active,cells,sum_product,sum_mul]
  exact sum_congr rfl fun i _ => by simp [addr,pow_add,mul_sum]

theorem compact_eq (X U A : ℕ) : ∃ K, U ≤ K ∧
    series 7 fourth X (Nat.log 2 X+1)*present U A =
      encode 7 K (fun i => (fiber X U A i).card) := by
  let S := cells X U A
  let K := S.sup addr + 1 + U
  have he : ∀ p ∈ S, addr p ∈ range K := by
    intro p hp
    have hh : addr p ≤ S.sup addr := le_sup (f:=addr) hp
    rw [mem_range]
    unfold K;omega
  refine ⟨K,by unfold K;omega,?_⟩
  rw [compact_sum,encode,← sum_fiberwise_of_maps_to he (fun p => (2^7)^addr p)]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm,← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

theorem fiber_inj (X U A n : ℕ) : Set.InjOn (fun p : ℕ × ℕ => p.1) ↑(fiber X U A n) := by
  intro p hp q hq he
  have hh : fourth p.1 + p.2 = fourth q.1 + q.2 :=
    (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
  change p.1=q.1 at he
  rw [he] at hh
  exact Prod.ext he (Nat.add_left_cancel hh)

theorem fiber_card (X U A n : ℕ) : (fiber X U A n).card ≤ X := by
  apply le_trans _ (card_range X).le
  exact card_le_card_of_injOn Prod.fst (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)
    (fiber_inj ..)

theorem addr_good (he : checksum K (binary Y Z H) = Y*(Z+H)) {p : ℕ × ℕ}
    (h : p ∈ fiber X U (binary Y Z H) n) :
    ∃ y, OMA.S_oeis_a262954.P n p.1 y := by
  obtain ⟨hp,hn⟩ := mem_filter.mp h
  have ht := (mem_filter.mp (mem_product.mp hp).2).2
  obtain ⟨q,hq⟩ := card_pos.mp (flag_hit he ht)
  have hv := good q (mem_filter.mp hq).2
  have hz : q.1.val=0 := by have := q.1.isLt;omega
  change p.1^4+p.2 = n at hn
  obtain ⟨hy,z,hz'⟩ := hv
  rw [hz] at hz'
  refine ⟨_,hy,z,?_⟩
  norm_num at hz'
  omega

theorem fiber_good (he : checksum K (binary Y Z H) = Y*(Z+H))
    (hh : 2 ≤ (fiber X U (binary Y Z H) n).card) : GoalAt n := by
  obtain ⟨p,hp,q,hq,hh⟩ := one_lt_card.mp hh
  obtain ⟨y,hy⟩ := addr_good he hp
  obtain ⟨v,hv⟩ := addr_good he hq
  exact ofTwo hy hv (.inl (fun h => hh (fiber_inj _ _ _ _ hp hq h)))

end
end A262954.Pack

namespace A262954.Pack
open Finset
open scoped Classical
section
variable {s t i j n m d w k X Y Z r H L U K A R : ℕ} {f : ℕ → ℕ}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
theorem checksum100 : checksum 38000000 (binary 12900 8240 2914) = 12900*(8240+2914) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 40000000 in
theorem valid100 : validate 1000001 100000001 85 (binary 12900 8240 2914) := by
  unfold validate
  decide +kernel

end
end A262954.Pack

namespace A262954.Pack
open Finset
open scoped Classical
section
variable {s t i j n m d w k X Y Z r H L U K A R : ℕ} {f : ℕ → ℕ}

theorem base_bit (hl : L≤n) (hu : n<U) : (unitSum 7 U-unitSum 7 L).testBit (7*n) = true := by
  have he : unitSum 7 U-unitSum 7 L =
      encode 7 U (fun i => if i<L then 0 else 1) := by
    have hp := initial (by decide : 0<7) (hl.trans hu.le) 1
    have hk := initial (by decide : 0<7) (le_refl U) 1
    rw [one_mul] at hp hk
    rw [hk,hp,encode,encode,encode]
    symm
    apply Nat.eq_sub_of_add_eq
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i hi => by rw [if_pos (mem_range.mp hi)];split <;> simp
  rw [he,← zero_add (7*n),extract (by decide : 0<7) (by intro i;split <;> decide)
    U n,if_pos hu,if_neg hl.not_gt]
  rfl

theorem validated (hc : validate L U X A) (hl : L≤n) (hu : n<U) (hx : X<128) :
    2 ≤ (fiber X U A n).card := by
  obtain ⟨K,hk,he⟩ := compact_eq X U A
  unfold validate at hc
  have ht := congrArg (fun x : ℕ => x.testBit (7*n)) hc
  simp only [Nat.testBit_and,base_bit hl hu,Bool.and_true] at ht
  by_contra! hh
  have hd : coeff (series 7 fourth X (Nat.log 2 X+1)*present U A) n < 2 := by
    rw [he,coeff,digits (hu.trans_le hk) (fun i => (fiber_card X U A i).trans_lt hx)]
    exact hh
  rw [join6_low hd] at ht
  contradiction

theorem million100 (hn : 0<n) (hl : n≤100000000) : GoalAt n := by
  rcases le_or_gt n 1000000 with h|h
  · exact small hn h
  exact fiber_good checksum100 (validated valid100 h (by omega) (by decide))



end
end A262954.Pack

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}

def box (P W h : ℕ) := G W ((h:ℝ)/P)/(W:ℂ)

theorem high_interval (hP : 0<P) (hw : 0<W) :
    highBand W P = Ico ((2*P-1)/W+1) (P-(2*P-1)/W) := by
  ext x
  rw [highBand,band_union hP hw,mem_sdiff,nonzero,mem_erase,mem_range,
    firstBand,lastBand,mem_union,mem_Ico,mem_Ico,mem_Ico]
  generalize (2*P-1)/W = l
  omega

theorem box_small (hP : 0<P) (hw : 0<W) (hh : h ∈ highBand W P) :
    ‖box P W h‖ ≤ 1/2 :=
  LowFreq.high_le hw hP (le_of_not_gt (fun he =>
    (mem_sdiff.mp hh).2 (mem_filter.mpr ⟨(mem_sdiff.mp hh).1,he⟩)))

theorem cut_geo (hP : 0<P) (hh : h ∈ nonzero P) (W : ℕ) :
    G W ((h:ℝ)/P) = G (W%P) ((h:ℝ)/P) := by
  have ht : ¬ h ≡ 0 [MOD P] := by
    obtain ⟨ha,hb⟩ := mem_erase.mp hh
    simpa [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp hb)] using ha
  have he : e ((h:ℝ)/P) ≠ 1 := by
    simpa using mt (Wave.e_mod (u:=h) (v:=0) hP).mp ht
  apply mul_right_cancel₀ (sub_ne_zero.mpr he)
  unfold G
  simp_rw [Wave.e_pow]
  rw [geom_sum_mul,geom_sum_mul,← Wave.e_pow,← Wave.e_pow,← mul_div_assoc,
    ← mul_div_assoc,← Nat.cast_mul,← Nat.cast_mul]
  exact congrArg (fun z => z - 1) (Local.psi_eq hP ((Nat.mod_modEq W P).symm.mul_right h))

theorem box_mass (hP : 0<P) (hw : 0<W) :
    ∑ h ∈ highBand W P, ‖box P W h‖^2 ≤ P/(W:ℝ) := by
  have hm : ∑ h ∈ range P, ‖G (W%P) ((h:ℝ)/P)‖^2 ≤ (W%P:ℕ)*(P:ℝ) := by
    have h := Wave.bessel hP (range (W%P)) id 0 (K:=1) (by
      intro i hi
      rw [card_le_one_iff]
      intro a b ha hb
      obtain ⟨ha,h₁⟩ := mem_filter.mp ha
      obtain ⟨hb,h₂⟩ := mem_filter.mp hb
      exact (h₁.symm.trans h₂).eq_of_lt_of_lt ((mem_range.mp ha).trans (Nat.mod_lt W hP))
        ((mem_range.mp hb).trans (Nat.mod_lt W hP)))
    simpa [Wave.wave,G,mul_comm] using h
  have he : highBand W P ⊆ nonzero P := sdiff_subset
  unfold box
  simp_rw [norm_div,Complex.norm_natCast,div_pow]
  rw [← sum_div,sum_congr rfl (fun h hh => by rw [cut_geo hP (he hh)]),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h := (sum_le_sum_of_subset_of_nonneg (he.trans (erase_subset ..))
    (f:=fun h : ℕ => ‖G (W%P) ((h:ℝ)/P)‖^2) (by intros;positivity)).trans hm
  exact (mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.mod_le W P)) (by positivity))) (by positivity : (0:ℝ)≤W)).trans_eq (by ring)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}

theorem box_step (hP : 0<P) (hw : 0<W) (h : ℕ) :
    ‖box P W (h+1) - box P W h‖ ≤ 8*W/(P:ℝ) := by
  rw [box,box,← sub_div,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity),mul_comm _ (W:ℝ)]
  unfold G
  rw [← sum_sub_distrib]
  apply LowFreq.range_norm
  intro i hi
  apply (Wave.e_lip ..).trans
  rw [show (i:ℝ)*(↑(h+1:ℕ)/P)-i*(h/(P:ℝ)) = i/(P:ℝ) by push_cast;ring,
    abs_of_nonneg (by positivity),← mul_div_assoc]
  have := hi.le
  gcongr

theorem pow_step {a b : ℂ} (ha : ‖a‖≤u) (hb : ‖b‖≤u) (j : ℕ) :
    ‖a^(j+1)-b^(j+1)‖ ≤ ‖a-b‖ * (j+1:ℝ) * u^j := by
  have hu := (norm_nonneg _).trans ha
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show a^(j+1+1)-b^(j+1+1)=(a^(j+1)-b^(j+1))*a + b^(j+1)*(a-b) by ring]
    apply (norm_add_le ..).trans
    rw [_root_.norm_mul,_root_.norm_mul,norm_pow]
    apply (add_le_add (mul_le_mul ih ha (norm_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb _) (norm_nonneg _))).trans_eq
    push_cast;ring

def loss (k : ℕ) := 64*(k:ℝ)*(1/2:ℝ)^k
theorem loss_nn (k : ℕ) : 0≤loss k := by unfold loss; positivity

theorem box_var (hP : 0<P) (hw : 0<W) (hk : 3≤k)
    (h₁ : h ∈ highBand W P) (h₂ : h+1 ∈ highBand W P) :
    ‖box P W (h+1)^k - box P W h^k‖ ≤
      loss k*(W/(P:ℝ))*(‖box P W (h+1)‖^2+‖box P W h‖^2) := by
  let a := box P W (h+1)
  let b := box P W h
  let m := max ‖a‖ ‖b‖
  have hm : m ≤ 1/2 := max_le (box_small hP hw h₂) (box_small hP hw h₁)
  have hm' : 0 ≤ m := (norm_nonneg a).trans (le_max_left ..)
  have he : m^2 ≤ ‖a‖^2+‖b‖^2 := by
    unfold m
    rcases le_total ‖a‖ ‖b‖ with h|h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
    rw [max_eq_left h];exact le_add_of_nonneg_right (by positivity)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 3+j=j+2+1 by omega]
  apply (pow_step (a:=a) (b:=b) (le_max_left ..) (le_max_right ..) (j+2)).trans
  rw [pow_add]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right (box_step hP hw h) (by positivity))
    (mul_le_mul (pow_le_pow_left₀ hm' hm j) he (by positivity) (by positivity))
    (by positivity) (by positivity)).trans_eq
  unfold loss a b
  push_cast;ring

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}

theorem parts (f g : ℕ → ℂ) (h : x≤y) :
    (∑ i ∈ Ico x (y+1), f i*g i) = f y*(∑ i ∈ Ico x (y+1), g i) -
       ∑ i ∈ Ico x y, (f (i+1)-f i)*(∑ j ∈ Ico x (i+1),g j) := by
  induction y, h using Nat.le_induction with
  | base => simp
  | succ y h ih =>
    rw [sum_Ico_succ_top (h.trans (Nat.le_succ y)),ih,
      sum_Ico_succ_top (f:=g) (h.trans (Nat.le_succ y)),
      sum_Ico_succ_top (f:=fun i => (f (i+1)-f i)*(∑ j ∈ Ico x (i+1),g j)) h]
    ring

theorem parts_le (f g : ℕ → ℂ) (h : x≤y) (ht : 0≤t)
    (hg : ∀ z, ‖∑ i ∈ Ico x z, g i‖ * t ≤ u) :
    ‖∑ i ∈ Ico x (y+1), f i*g i‖ * t ≤
       (‖f y‖ + ∑ i ∈ Ico x y, ‖f (i+1)-f i‖)*u := by
  rw [parts f g h]
  apply (mul_le_mul_of_nonneg_right ((norm_sub_le ..).trans
    (add_le_add le_rfl (norm_sum_le ..))) ht).trans
  rw [_root_.norm_mul,add_mul,add_mul, mul_assoc,sum_mul,sum_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (hg _) (norm_nonneg _)) (sum_le_sum ?_)
  intro i hi
  rw [_root_.norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg _) (norm_nonneg _)

theorem box_total (hP : 0<P) (hw : 0<W) (hk : 3≤k)
    (h : Ico x (y+1) ⊆ highBand W P) :
    ∑ i ∈ Ico x y, ‖box P W (i+1)^k - box P W i^k‖ ≤ 2*loss k := by
  have h₁ : Ico x y ⊆ highBand W P := (Ico_subset_Ico le_rfl (Nat.le_succ _)).trans h
  have h₂ (i) (hi : i ∈ Ico x y) : i+1 ∈ highBand W P := by
    obtain ⟨a,b⟩ := mem_Ico.mp hi
    exact h (mem_Ico.mpr ⟨by omega,by omega⟩)
  have he (f : ℕ → ℕ) (hf : ∀ i ∈ Ico x y, f i ∈ highBand W P) (hg : Function.Injective f) :
      ∑ i ∈ Ico x y, ‖box P W (f i)‖^2 ≤ P/(W:ℝ) := by
    rw [← sum_image (g:=f) (hg.injOn (s:=Ico x y)) (f:=fun i => ‖box P W i‖^2)]
    exact (sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hf) (by intros; positivity)).trans
      (box_mass hP hw)
  apply (sum_le_sum (s:=Ico x y) fun i hi => box_var hP hw hk (h₁ hi) (h₂ i hi)).trans
  rw [← mul_sum,sum_add_distrib]
  apply (mul_le_mul_of_nonneg_left (add_le_add (he _ h₂ Nat.succ_injective)
    (he id (fun i hi => h₁ hi) Function.injective_id))
    (mul_nonneg (loss_nn _) (by positivity))).trans_eq
  field_simp
  <;> ring

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}

def fee (k : ℕ) := 128*((k:ℝ)+1)*(1/2:ℝ)^k
theorem fee_nn (k : ℕ) : 0≤fee k := by unfold fee; positivity

def trail (P W k i a : ℕ) :=
   ∑ h ∈ highBand W P, box P W h^k * e (((i:ℝ)-a)*(h/(P:ℝ)))

theorem trail_arc (hP : 0<P) (hw : 0<W) (hk : 3≤k) (i a : ℕ) :
    ‖trail P W k i a‖ * dist P i a ≤ fee k*P := by
  rcases (highBand W P).eq_empty_or_nonempty with hh|hh
  · simpa [trail,hh] using mul_nonneg (fee_nn k) (Nat.cast_nonneg (α:=ℝ) P)
  have he := high_interval hP hw
  generalize (2*P-1)/W+1=x at he
  generalize P-(2*P-1)/W=z at he
  rw [he] at hh
  obtain ⟨w,hwz⟩ := hh
  obtain ⟨hw₁,hw₂⟩ := mem_Ico.mp hwz
  obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z≠0)
  have hl : x≤y := by omega
  have ht := box_total hP hw hk he.symm.subset
  have hb := box_small hP hw (h:=y) (he.symm.subset (mem_Ico.mpr ⟨hl,Nat.lt_succ_self _⟩))
  rw [trail,he]
  apply (parts_le (fun h => box P W h ^ k) (fun h => e (((i:ℝ)-a)*(h/(P:ℝ))))
    hl (Nat.cast_nonneg _) (arc_bound hP i a x)).trans
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [norm_pow]
  apply (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hb k) ht).trans
  unfold fee loss
  linarith only [show (0:ℝ)≤(1/2:ℝ)^k by positivity]

theorem trail_small (hP : 0<P) (hw : 0<W) (hk : 3≤k) (i a : ℕ) :
    ‖trail P W k i a‖ ≤ fee k*(P/(W:ℝ)) := by
  apply (norm_sum_le ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (box_mass hP hw) (fee_nn k))
  rw [mul_sum]
  apply sum_le_sum
  intro h hh
  rw [_root_.norm_mul,e_norm,mul_one,norm_pow]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2≤k)
  rw [pow_add,mul_comm]
  refine mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) (box_small hP hw hh) j).trans
    ?_) (by positivity)
  unfold fee
  rw [pow_add,← mul_assoc]
  apply le_mul_of_one_le_left (by positivity)
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) j]

def kernelCap (W P i a : ℕ) := if dist P i a = 0 then 4/(W:ℝ)
    else min (4/(W:ℝ)) (2/(dist P i a:ℝ))

theorem cap_nn (W P i a : ℕ) : 0≤kernelCap W P i a := by
  unfold kernelCap; split <;> positivity

theorem trail_bound (hP : 0<P) (hw : 0<W) (hk : 3≤k) (i a : ℕ) :
    ‖trail P W k i a‖ ≤ fee k*kernelCap W P i a*P := by
  have hh := fee_nn k
  have he : ‖trail P W k i a‖ ≤ fee k*(4/(W:ℝ))*P := by
    apply (trail_small hP hw hk i a).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hh
    field_simp; linarith
  unfold kernelCap
  split
  · exact he
  rename_i hd
  rw [mul_min_of_nonneg _ _ hh, min_mul_of_nonneg _ _ (by positivity)]
  refine le_min he ?_
  have hx : 0<(dist P i a:ℝ) := by positivity
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hx]
  apply (trail_arc hP hw hk i a).trans
  nlinarith [mul_nonneg hh (Nat.cast_nonneg (α:=ℝ) P)]

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}
open Majority (single_coord shifted_coord coord_shift)
variable {f : ℕ → ℝ}

theorem drop_pow (hH : 0<H) (hs : s≤W) (hj : 8*j*W≤H) (n : ℕ) :
    Poly n H (j-1) (2*j*(W/(H:ℝ))) (fun i => coord n H (s+i)^j - coord n H i^j) := by
  induction j with
  | zero =>
    simp only [pow_zero,sub_self,Nat.cast_zero,mul_zero,zero_mul]
    exact Majority.Poly.const (by simp)
  | succ j ih =>
    have hk : 8*j*W ≤ H := le_trans
      (Nat.mul_le_mul_right W (Nat.mul_le_mul_left 8 (Nat.le_succ _))) hj
    by_cases hj' : j=0
    · subst j
      simp only [Nat.zero_add,pow_one,coord_shift,add_sub_cancel_left]
      apply Majority.Poly.const
      rw [abs_of_nonneg (by positivity)]
      push_cast
      linarith [show s/(H:ℝ) ≤ W/(H:ℝ) by gcongr,show (0:ℝ)≤W/(H:ℝ) by positivity]
    have he (i) : coord n H (s+i)^(j+1) - coord n H i^(j+1) =
        (coord n H (s+i)^j - coord n H i^j)*coord n H (s+i) +
          s/(H:ℝ)*coord n H i^j := by rw [coord_shift];ring
    simp_rw [he]
    have ha := (ih hk).mul (shifted_coord n H s)
    have hb := (Majority.Poly.single (n:=n) (H:=H) j (s/(H:ℝ))).up (le_refl j)
      (abs_of_nonneg (by positivity)).le
    have ha' := ha.up (show j-1+1 ≤ j by omega) (le_refl _)
    apply (ha'.add hb).up (by omega)
    have hh : (8:ℝ)*j*(W/(H:ℝ)) ≤ 1 := by
      rw [← mul_div_assoc,div_le_one (by positivity)]
      exact_mod_cast hk
    have hw : s/(H:ℝ) ≤ W/(H:ℝ) := by gcongr
    push_cast
    nlinarith only [hw,mul_le_mul_of_nonneg_right hh (show 0≤ s/(H:ℝ) by positivity),
      show (0:ℝ)≤ s/(H:ℝ) by positivity]

theorem drop_poly (hf : Poly n H j u f) (hH : 0<H) (hs : s≤W) (hj : 8*j*W≤H) :
    Poly n H (j-1) (u/4) (fun i => f (s+i)-f i) := by
  induction hf with
  | single k a =>
    simp_rw [← mul_sub]
    have he := (Majority.Poly.const (n:=n) (H:=H) (j:=0) (le_refl |a|)).mul (drop_pow hH hs hj n)
    apply he.up (by omega)
    have hh : (2:ℝ)*k*(W/(H:ℝ)) ≤ 1/4 := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [show (8:ℝ)*k*W ≤ H by exact_mod_cast hj]
    exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans_eq (by ring)
  | @add f g k u v _ _ ih ig =>
    simp_rw [add_sub_add_comm (f _) (g _),add_div]
    exact (ih hj).add (ig hj)
  | up _ h₁ h₂ ih =>
    exact (ih ((Nat.mul_le_mul_right W (Nat.mul_le_mul_left 8 h₁)).trans hj)).up (by omega)
      (div_le_div_of_nonneg_right h₂ (by norm_num))

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}

theorem kernelCap_all (_ : 0<P) (_ : 0<W) (i a : ℕ) :
    kernelCap W P i a ≤ 4/(W:ℝ) := by
  unfold kernelCap
  split
  · exact le_rfl
  exact min_le_left .. 

theorem kernelCap_dist (_ : 0<P) (_ : 0<W) (hi : L≤dist P i a) (hl : 0<L) :
    kernelCap W P i a ≤ 2/(L:ℝ) := by
  rw [kernelCap,if_neg (by omega)]
  exact (min_le_right ..).trans (by gcongr)
def collect (c n X i W L : ℕ) := ∑ d ∈ roughSet 2 X,
  ∑ a ∈ nearSet c n d i L, kernelCap W (56*d) i a

theorem collect_start (hw : 0<W) (c n X i : ℕ) :
    collect c n X i W W ≤ 4/(W:ℝ)*nearCount c n X i W := by
  rw [collect,nearCount,mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hp := (Wide.odd_mem.mp hd).1
  apply (sum_le_sum (s:=nearSet c n d i W) (fun a _ =>
    kernelCap_all (show 0<56*d by positivity) hw i a)).trans
  rw [sum_const,nsmul_eq_mul,mul_comm]

theorem collect_next (hw : 0<W) (hl : 0<L) (c n X i : ℕ) :
    collect c n X i W (2*L) ≤ collect c n X i W L + 2/(L:ℝ)*nearCount c n X i (2*L) := by
  rw [collect,collect,nearCount,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  have hp := (Wide.odd_mem.mp hd).1
  have hs : nearSet c n d i L ⊆ nearSet c n d i (2*L) :=
    fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,lt_of_lt_of_le (mem_filter.mp ha).2 (by omega)⟩
  rw [← sum_sdiff hs,add_comm]
  refine add_le_add le_rfl ?_
  have he := sum_le_sum (s:=nearSet c n d i (2*L) \ nearSet c n d i L)
    (f:=fun a => kernelCap W (56*d) i a) (g:=fun _ => 2/(L:ℝ)) (fun a ha => by
      obtain ⟨h,hn⟩ := mem_sdiff.mp ha
      exact kernelCap_dist (by positivity) hw (le_of_not_gt fun hh =>
        hn (mem_filter.mpr ⟨(mem_filter.mp h).1,hh⟩)) hl)
  rw [sum_const,nsmul_eq_mul,mul_comm _ (2/(L:ℝ))] at he
  exact he.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sdiff_subset)) (by positivity))

theorem collect_bound (hy : 8*n+1≤Y^4) (hi : i≤Y) (hw : 0<W) (X c k : ℕ) :
    collect c n X i W (2^k*W) ≤ rate n X *
      (8*Y/W + 4*((k:ℝ)+1) - 4*Y/(↑(2^k*W:ℕ):ℝ)) := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul]
    apply (collect_start hw ..).trans
    apply (mul_le_mul_of_nonneg_left (count_by hy hi X c W) (by positivity : (0:ℝ)≤4/W)).trans_eq
    push_cast;field_simp;ring
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    have hp : 0<2^k*W := by positivity
    apply (collect_next hw hp ..).trans
    apply (add_le_add ih (mul_le_mul_of_nonneg_left (count_by hy hi X c (2*(2^k*W)))
      (by positivity : (0:ℝ)≤2/↑(2^k*W:ℕ)))).trans_eq
    push_cast; field_simp; ring

def poolCap (c n X i W : ℕ) := ∑ d ∈ roughSet 2 X,
  ∑ a ∈ sites c n d, kernelCap W (56*d) i a

theorem pool_eq (hx : 28*X<L) (c n i W : ℕ) :
    poolCap c n X i W = collect c n X i W L := by
  apply sum_congr rfl
  intro d hd
  obtain ⟨hp,hl,_⟩ := Wide.odd_mem.mp hd
  have he : nearSet c n d i L=sites c n d := by
    refine filter_true_of_mem (fun a _ => ?_)
    have := dist_half (by positivity : 0<56*d) i a
    omega
  rw [he]

theorem pool_bound (hn : 40000000<n) (hs : shallow n (2*Majority.spanT n))
    (hx : X≤2*Majority.spanT n) (hi : i ≤ height n) (hw : grid n ≤ W) (c : ℕ) :
    poolCap c n X i W ≤ limit n := by
  have hp := (Wide.grid_pos n).trans hw
  rw [pool_eq ((span_dist hn hx).trans_le (Nat.mul_le_mul_left _ hw))]
  apply ((collect_bound (reach n) (hi.trans (ceiling_height n)) hp X c (Spectrum.bits n+6)).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (rate_nn ..))).trans
  refine mul_le_mul (mul_le_mul_of_nonneg_left (light_cost hn hs hx) (by positivity : 0≤(8:ℝ)*42^11))
    ?_ (by positivity) (by have := cost_nonneg n; positivity)
  · apply le_trans _ (amp_scale n)
    exact add_le_add (by have := Wide.grid_pos n;gcongr) le_rfl

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}

def pay (W P a A : ℕ) : ℕ → ℕ → ℝ
  | 0, b => ∑ i ∈ range A, kernelCap W P (b+i) a
  | q+1,b => pay W P a A q b / 2 +
     (∑ s ∈ range W, pay W P a A q (b+s))/(4*W)

theorem pay_nn (W P a A q b : ℕ) : 0 ≤ pay W P a A q b := by
  induction q generalizing b with
  | zero => exact sum_nonneg fun _ _ => cap_nn ..
  | succ q ih =>
    rw [pay]
    exact add_nonneg (by have := ih b;positivity)
      (div_nonneg (sum_nonneg fun _ _ => ih _) (by positivity))

def paid (W c n X A q b : ℕ) := ∑ d ∈ roughSet 2 X,
    ∑ a ∈ sites c n d, pay W (56*d) a A q b

theorem paid_zero (W c n X A b : ℕ) :
    paid W c n X A 0 b = ∑ i ∈ range A, poolCap c n X (b+i) W := by
  simp only [paid,pay,poolCap]
  rw [sum_comm (s:=range A)]
  exact sum_congr rfl fun d _ => sum_comm

theorem paid_succ (W c n X A q b : ℕ) :
    paid W c n X A (q+1) b = paid W c n X A q b / 2 +
     (∑ s ∈ range W, paid W c n X A q (b+s))/(4*W) := by
  simp only [paid,pay,sum_add_distrib,← sum_div]
  rw [sum_comm (s:=range W)]
  congr 2
  exact sum_congr rfl fun d _ => sum_comm

theorem paid_bound (hn : 40000000<n) (hs : shallow n (2*Majority.spanT n))
    (hx : X≤2*Majority.spanT n) (hw : grid n ≤ W) (ha : b+A+q*W≤height n) (c : ℕ) :
    paid W c n X A q b ≤ A*limit n*(3/4:ℝ)^q := by
  have hp : 0<W := (Wide.grid_pos n).trans hw
  induction q generalizing b with
  | zero =>
    rw [paid_zero,pow_zero,mul_one]
    apply (sum_le_sum (s:=range A) fun i hi => pool_bound (i:=b+i) hn hs hx
      (by have := mem_range.mp hi;omega) hw c).trans_eq
    simp
  | succ q ih =>
    rw [Nat.succ_mul] at ha
    rw [paid_succ]
    have h := sum_le_sum (s:=range W) fun s hs => ih (b:=b+s) (by have := mem_range.mp hs;omega)
    rw [sum_const,card_range,nsmul_eq_mul] at h
    apply (add_le_add (div_le_div_of_nonneg_right (ih (by omega)) (by norm_num))
      (div_le_div_of_nonneg_right h (by positivity))).trans_eq
    rw [pow_succ]
    field_simp
    <;> ring

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}

variable {f : ℕ → ℝ}

def bundle (P W a A q k b h : ℕ) (f : ℕ → ℝ) :=
    box P W h^k * e (((b:ℝ)-a)*(h/(P:ℝ))) * smear W A q (Majority.wave f (h/(P:ℝ))) 0

def weave (P W a A q k b : ℕ) (f : ℕ → ℝ) :=
    ∑ h ∈ highBand W P, bundle P W a A q k b h f

theorem weave_zero (P W a A k b : ℕ) (f : ℕ → ℝ) :
    weave P W a A 0 k b f = ∑ i ∈ range A, (f i:ℂ)*trail P W k (b+i) a := by
  simp only [weave,bundle,smear,zero_add,Majority.wave,trail,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun h _ => ?_
  rw [Nat.cast_add,show ((b:ℝ)+i-a)*(h/(P:ℝ))=((b:ℝ)-a)*(h/(P:ℝ))+(i:ℝ)*(h/(P:ℝ)) by ring,
    e_add];ring

theorem sm_step (W A q : ℕ) (f : ℕ → ℝ) (t : ℝ) :
    smear W A (q+1) (Majority.wave f t) 0 =
        G W t / W * smear W A q (Majority.wave f t) 0 +
        (∑ s ∈ range W, e (s*t)*smear W A q (Majority.wave (fun i => f (s+i)-f i) t) 0)/W := by
  rw [smear]
  simp only [zero_add]
  rw [sum_congr rfl (fun s _ => Majority.split_shift W A q s f t),sum_add_distrib,← sum_mul,add_div]
  unfold G
  ring

theorem bundle_step (P W a A q k b h : ℕ) (f : ℕ → ℝ) :
    bundle P W a A (q+1) k b h f = bundle P W a A q (k+1) b h f +
     (∑ s ∈ range W, bundle P W a A q k (b+s) h (fun i => f (s+i)-f i))/W := by
  unfold bundle
  rw [sm_step,mul_add,← mul_div_assoc _ _ (W:ℂ),mul_sum]
  congr 1
  · rw [pow_succ,box];ring
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [Nat.cast_add,show ((b:ℝ)+s-a)*(h/(P:ℝ))=((b:ℝ)-a)*(h/(P:ℝ))+(s:ℝ)*(h/(P:ℝ)) by ring,
    e_add];ring

theorem weave_succ (P W a A q k b : ℕ) (f : ℕ → ℝ) :
    weave P W a A (q+1) k b f = weave P W a A q (k+1) b f +
     (∑ s ∈ range W, weave P W a A q k (b+s) (fun i => f (s+i)-f i))/W := by
  simp only [weave,bundle_step,sum_add_distrib,← sum_div]
  rw [sum_comm (s:=range W)]

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}

variable {f : ℕ → ℝ}
theorem constant_poly (hf : Poly n H j u f) (hj : j=0) (x y : ℕ) : f x=f y := by
  induction hf with
  | single => simp [hj]
  | add _ _ h₁ h₂ => exact congrArg₂ (·+·) (h₁ hj) (h₂ hj)
  | up _ _ _ ih => exact ih (by omega)

theorem weave_nil (P W a A q k b : ℕ) : weave P W a A q k b (fun _ => 0) = 0 := by
  induction q generalizing b k with
  | zero => simp [weave_zero]
  | succ q ih => simp [weave_succ,ih]

def priceTag (r k : ℕ) := 128*((r:ℝ)+1)*(1/2:ℝ)^k

theorem priceTag_nn (r k : ℕ) : 0 ≤ priceTag r k := by unfold priceTag;positivity

theorem weave_bound (hf : Poly n H j u f) (hP : 0<P) (hw : 0<W)
    (hH : 0<H) (hj : 8*j*W≤H) (ha : A≤H) (hr : k+q≤r) (hq : j+3≤k+q) (a b : ℕ) :
    ‖weave P W a A q k b f‖ ≤ priceTag r k * u * P * pay W P a A q b := by
  induction q generalizing b j k u f with
  | zero =>
    rw [weave_zero,pay,mul_sum]
    apply (norm_sum_le ..).trans
    refine sum_le_sum fun i hi => ?_
    rw [_root_.norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have hp : fee k ≤ priceTag r k := by
      unfold fee priceTag
      have : k≤r := by omega
      gcongr
    have hc := cap_nn W P (b+i) a
    apply (mul_le_mul (hf.le ((mem_range.mp hi).trans_le ha))
      (trail_bound hP hw (show 3≤k by omega) (b+i) a) (norm_nonneg _) hf.nn).trans
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
       (mul_le_mul_of_nonneg_right hp hc) (Nat.cast_nonneg _)) hf.nn).trans_eq (by ring)

  | succ q ih =>
    have h₁ := ih (k:=k+1) hf hj (by omega) (by omega) b
    have h₂ := sum_le_sum (s:=range W)
      (f:=fun s => ‖weave P W a A q k (b+s) (fun i => f (s+i)-f i)‖)
      (g:=fun s => priceTag r k*(u/4)*P*pay W P a A q (b+s)) (by
        intro s hs
        rcases eq_or_ne j 0 with h|h
        · have he : (fun i => f (s+i)-f i) = fun _ => 0 := by
            funext i
            rw [constant_poly hf h _ i,sub_self]
          have := hf.nn
          have := pay_nn W P a A q (b+s)
          have := priceTag_nn r k
          rw [he,weave_nil,norm_zero];positivity
        exact ih (k:=k) (drop_poly hf hH (mem_range.mp hs).le hj)
          ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le j 1))).trans hj)
          (by omega) (by omega) (b+s))
    rw [← mul_sum] at h₂
    rw [weave_succ,pay]
    apply (norm_add_le ..).trans
    rw [norm_div,Complex.norm_natCast]
    apply (add_le_add h₁ (div_le_div_of_nonneg_right ((norm_sum_le ..).trans h₂)
      (Nat.cast_nonneg _))).trans_eq
    unfold priceTag
    rw [pow_succ]
    ring

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}
open Majority (N mask spanT)
open Wide (Data chan layer panel square)
variable {f : ℕ → ℝ}

theorem weave_as (P W a A q : ℕ) (f : ℕ → ℝ) :
    weave P W a A q 0 0 f = smear W A q (fun i => (f i:ℂ)*
      ∑ h ∈ highBand W P, e (((i:ℝ)-a)*(h/(P:ℝ)))) 0 := by
  simp only [weave,bundle,pow_zero,one_mul,Nat.cast_zero,zero_sub,mul_sum,smear_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [← smear_mul]
  congr 2
  funext i
  rw [Majority.wave,sub_eq_neg_add,add_mul,e_add,mul_left_comm]

theorem wrap_eq (c n H T d m W A q : ℕ) (f : ℕ → ℝ) :
    smear W A q (mask f (chan (highBand W) c n H T m d)) 0 =
    (chi c d:ℂ)/(56*d:ℕ) * ∑ a ∈ sites c n d,
      weave (56*d) W a A q 0 0 (fun i => f i*panel n H T m d i) := by
  simp_rw [weave_as,← smear_sum]
  rw [← smear_mul]
  congr 2
  funext i
  rw [mask,chan,Wide.tone,← mul_sum,Complex.ofReal_mul]
  ring

theorem wrap_bound (g : Data n H T) (hf : Poly 1 H j u f) (hw : 0<W) (hd : 0<d)
    (hH : 0<H) (hj : 8*(j+4*N m)*W ≤ H) (ha : A≤H) (hq : j+4*N m+3≤q) (c : ℕ) :
    ‖smear W A q (mask f (chan (highBand W) c n H T m d)) 0‖ ≤
      priceTag q 0 * (u*Majority.price m) * ∑ a ∈ sites c n d, pay W (56*d) a A q 0 := by
  have hb : ‖(chi c d:ℂ)‖ = 1 := by unfold chi;split <;> norm_num
  rw [wrap_eq,_root_.norm_mul,norm_div,hb,Complex.norm_natCast,one_div,
    inv_mul_le_iff₀ (by positivity),mul_sum,mul_sum]
  apply (norm_sum_le ..).trans
  refine sum_le_sum fun a _ => ?_
  apply (weave_bound (k:=0) (q:=q) (r:=q) (hf.mul (Wide.poly_panel g d m))
    (by positivity : 0<56*d) hw hH hj ha (by omega) (by omega) a 0).trans_eq
  ring

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}
open Majority (N mask spanT)
open Wide (Data chan layer panel square)
variable {f : ℕ → ℝ}

def boxCharge (n m q A : ℕ) := priceTag q 0 * Majority.price m * (A * limit n * (3/4:ℝ)^q)

theorem discard (hn : 40000000<n) (hs : shallow n (2*spanT n)) (hf : Poly 1 (height n) j u f)
    (hw : grid n ≤ W) (hj : 8*(j+4*N m)*W ≤ height n)
    (ha : A+q*W ≤ height n) (hq : j+4*N m+3≤q) (c : ℕ) :
    ‖smear W A q (mask f (layer (highBand W) c n (height n) (spanT n) m)) 0‖ ≤
      u*boxCharge n m q A := by
  have hH : 0<height n := by have := Wide.height_pos hn;omega
  have hh : 0<W := (Wide.grid_pos n).trans hw
  have he : mask f (layer (highBand W) c n (height n) (spanT n) m) =
      (fun i => ∑ d ∈ roughSet 2 (2*spanT n),
        mask f (chan (highBand W) c n (height n) (spanT n) m d) i) := by
    funext i
    simp only [mask,Wide.layer,mul_sum]
  rw [he,smear_sum]
  apply (norm_sum_le ..).trans
  apply (sum_le_sum (s:=roughSet 2 (2*spanT n)) fun d hd =>
    wrap_bound (Wide.setup hn) hf hh (Wide.odd_mem.mp hd).1 hH hj
      (show A≤height n by omega) hq c).trans
  rw [← mul_sum]
  have := priceTag_nn q 0
  have := hf.nn
  have hh' : 0≤Majority.price m := by unfold Majority.price;positivity
  apply (mul_le_mul_of_nonneg_left (paid_bound hn hs le_rfl hw (by simpa using ha :
    0+A+q*W ≤ height n) c) (by positivity : 0≤priceTag q 0 * (u*Majority.price m))).trans_eq
  unfold boxCharge;ring

theorem four_height (hn : 40000000<n) :
    8*n+1≤(4*height n)^4 ∧ 4*height n≤2*spanT n := by
  have hl : n < (2*height n)^4 := by
    rw [show (4:ℕ)=2*2 by rfl,pow_mul,Nat.sqrt_lt'.symm,Nat.sqrt_lt'.symm]
    have := Wide.height_pos hn
    unfold height at *;omega
  have ht := (Wide.setup hn).upper
  have hh := Wide.upper4 n
  have hp : height n^2 ≤ height n^4 := Nat.pow_le_pow_right
    (by have := Wide.height_pos hn;omega) (by decide)
  rw [mul_pow] at hl ⊢
  refine ⟨by omega,?_⟩
  by_contra! he
  have hi := Nat.pow_le_pow_left he.le 2
  rw [mul_pow,mul_pow] at hi
  omega

theorem div_cost (hn : 40000000<n) (hs : shallow n (2*spanT n)) :
    ∑ i ∈ range (height n), LogBound.tau (res n i) ≤ height n * limit n := by
  obtain ⟨hl,hx⟩ := four_height hn
  have hp := Wide.height_pos hn
  have h₁ : range (height n) ⊆ Twist.indices n :=
    fun i hi => Twist.index_iff.mpr ((Wide.setup hn).lt (mem_range.mp hi))
  apply (sum_le_sum_of_subset_of_nonneg h₁ (fun _ _ _ => LogBound.tau_pos _)).trans
  apply (sum_le_sum (s:=Twist.indices n) fun i _ => thin_control (by unfold res;omega)
    (show 1<4*height n by omega) (show res n i ≤ (4*height n)^4 by unfold res;omega)).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (thin_sum hl) (by norm_num : (0:ℝ)≤42^11)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (light_cost hn hs hx)
    (by positivity : (0:ℝ)≤2*↑(4*height n:ℕ))) (by norm_num : (0:ℝ)≤42^11)).trans
  have hb : (1:ℝ) ≤ 49200*Spectrum.bits n := by
    have hb : (1:ℝ) ≤ Spectrum.bits n := by exact_mod_cast (Nat.succ_pos _ : 1 ≤ Spectrum.bits n)
    linarith
  unfold limit
  rw [← mul_assoc (height n:ℝ)]
  have := cost_nonneg n
  push_cast
  exact (le_of_eq (by ring)).trans (le_mul_of_one_le_right (by positivity) hb)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}
open Majority (N mask spanT)
open Wide (Data chan layer panel square)
variable {f : ℕ → ℝ}
open Wide (uniqueAt present signal kept)

open Majority (row weight pair)
theorem row_tau (ht : 0<T) (hl : 3*T^2 ≤ 4*R) (hu : R ≤ T^2) (hm : R%8=1)
    (c m : ℕ) :
    |row c T m R - sigma c R| ≤ LogBound.tau R * (3/4:ℝ)^m := by
  have hr : 0<R := by omega
  have he (d : ℕ) (hd : d ∈ R.divisors) : R/d ∈ R.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1,hr.ne'⟩
  have hv (d : ℕ) (hd : d ∈ R.divisors) : R/(R/d) = d :=
    Nat.div_div_self (Nat.mem_divisors.mp hd).1 hr.ne'
  have h : row c T m R = ∑ d ∈ R.divisors,weight T m R (R/d) * (chi c d:ℝ) := by
    symm
    refine sum_bij' (fun d _ => R/d) (fun d _ => R/d) he he hv hv ?_
    intro d hd
    rw [Joint.complement_chi c hm (Nat.mem_divisors.mp hd).1]
  have ha (d) (hd : d ∈ R.divisors) :
      |weight T m R d * (chi c d:ℝ) + weight T m R (R/d) * (chi c d:ℝ) - 2*(chi c d:ℝ)| ≤
        2*(3/4:ℝ)^m := by
    rw [← add_mul,← sub_mul,abs_mul,show |(chi c d:ℝ)|=1 by unfold chi;split <;> norm_num,mul_one]
    have hdv := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
    simpa only [hdv] using pair (d:=d) (r:=R/d) ht (by rwa [hdv]) (by rwa [hdv]) m
  have hb := (abs_sum_le_sum_abs ..).trans (sum_le_sum ha)
  rw [sum_sub_distrib,sum_add_distrib,← h,← mul_sum,sum_const,nsmul_eq_mul,
    show (∑ d ∈ R.divisors,weight T m R d*(chi c d:ℝ))=row c T m R by rfl,
    show (∑ d ∈ R.divisors,(chi c d:ℝ))=sigma c R by rw [sigma,Int.cast_sum]] at hb

  unfold LogBound.tau
  rw [abs_le] at hb ⊢
  constructor <;> linarith only [hb]

theorem mask_tau (g : Data n H T) (hr : uniqueAt n H r) (hf : f r=0)
    (hP : Poly 1 H j u f) (hc : c=1 ∨ c=2) (hi : i<H) (m : ℕ) :
    ‖mask f (signal c n T m) i‖ ≤ u*(LogBound.tau (res n i) * (3/4:ℝ)^m) := by
  have hu := hP.nn
  have hp : 0≤u*(LogBound.tau (res n i) * (3/4:ℝ)^m) := by unfold LogBound.tau;positivity
  by_cases he : i=r
  · rw [mask,he,hf,Complex.ofReal_zero,zero_mul,norm_zero]
    exact he ▸ hp
  rw [mask,Wide.signal]
  split
  · rename_i hh
    have hc' := hr i hi he c hc
    rw [present,if_pos hh] at hc'
    have hl : 3*T^2≤4*res n i := by
      have := Nat.pow_le_pow_left hi.le 4
      have := g.lower
      unfold res
      omega
    have hM : res n i ≤ 8*n+1 := by unfold res;omega
    have hv := row_tau g.pos hl (hM.trans g.upper) (by unfold res;omega) c m
    rw [hc',Int.cast_zero,sub_zero] at hv
    rw [_root_.norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul (hP.le hi) hv (abs_nonneg _) hu
  · rwa [mul_zero,norm_zero]

theorem smear_total {F : ℕ → ℂ} (hw : 0<W) (ha : b+A+q*W≤H) :
    ‖smear W A q F b‖ ≤ ∑ i ∈ range H, ‖F i‖ := by
  induction q generalizing b with
  | zero =>
    rw [smear]
    apply (norm_sum_le ..).trans
    have he : Ico b (b+A) ⊆ range H := fun i hi =>
      mem_range.mpr (by have := (mem_Ico.mp hi).2;omega)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg he (f:=fun i => ‖F i‖)
      (fun i _ _ => norm_nonneg _))
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  | succ q ih =>
    rw [Nat.succ_mul] at ha
    rw [smear,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity),mul_comm]
    apply LowFreq.range_norm
    intro s hs
    exact ih (by omega)

theorem masked_total (hn : 40000000<n) (hs : shallow n (2*spanT n))
    (hr : uniqueAt n (height n) r) (hf : f r=0) (hP : Poly 1 (height n) j u f)
    (hc : c=1 ∨ c=2) (hw : 0<W) (ha : A+q*W≤height n) (m : ℕ) :
    ‖smear W A q (mask f (signal c n (spanT n) m)) 0‖ ≤
      u*(height n*limit n*(3/4:ℝ)^m) := by
  apply (smear_total hw (by omega : 0+A+q*W≤height n)).trans
  apply (sum_le_sum fun i hi => mask_tau (Wide.setup hn) hr hf hP hc (mem_range.mp hi) m).trans
  rw [← mul_sum,← sum_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (div_cost hn hs)
    (by positivity)) hP.nn

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}
open Majority (N mask spanT)
open Wide (Data chan layer panel square)
variable {f : ℕ → ℝ}
open Wide (uniqueAt present signal kept)

def floorSum (f : ℕ → ℝ) (H : ℕ) (E : ℝ) :=
  ∀ a b, a≤b → b≤H → -E ≤ ∑ i ∈ Ico a b, f i

theorem floorSum.nn (hf : floorSum f H ε) : 0≤ε := by
  have h := hf 0 0 le_rfl (Nat.zero_le _)
  simpa using h

theorem floorSum.valley (hf : floorSum f H ε) (ha : a≤b) (hb : b≤H) :
    ∃ z : ℝ, -ε≤z ∧ z≤0 ∧ (∀ j, a≤j → j≤b → z≤∑ i ∈ Ico a j,f i) ∧
      ∃ j, a≤j ∧ j≤b ∧ z=∑ i ∈ Ico a j, f i := by
  obtain ⟨j,hj,hu⟩ := exists_min_image (Icc a b) (fun j => ∑ i ∈ Ico a j,f i)
    (nonempty_Icc.mpr ha)
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
  exact ⟨_,hf _ _ h₁ (h₂.trans hb), by simpa using hu _ (left_mem_Icc.mpr ha),
     fun k hl hr => hu k (mem_Icc.mpr ⟨hl,hr⟩), j,h₁,h₂,rfl⟩

theorem floorSum.jordan (hf : floorSum f H ε) {p v : ℕ → ℝ}
    (hg : ∀ i, i≤H → 0≤v i ∧ v i ≤ p i)
    (hm : ∀ i, i<H → v (i+1) ≤ v i ∧ p (i+1) ≤ p i)
    (ha : a≤b) (hb : b≤H) :
    ∃ z : ℝ, -ε≤z ∧ z≤0 ∧ (∃ j, a≤j ∧ j≤b ∧ z=∑ i ∈ Ico a j,f i) ∧
      (p a-v a)*z - ε*v a ≤ ∑ i ∈ Ico a b,(p i-v i)*f i := by
  induction ha using Nat.decreasingInduction with
  | self =>
    refine ⟨0,neg_nonpos.mpr hf.nn,le_rfl,⟨b,le_rfl,le_rfl,by simp⟩,?_⟩
    simpa using mul_nonneg hf.nn (hg b hb).1
  | of_succ a ha ih =>
    obtain ⟨w,hw,hw',⟨j,h₁,h₂,rfl⟩,hi⟩ := ih
    obtain ⟨z,hz,hz',he,h⟩ := hf.valley ha.le hb
    refine ⟨z,hz,hz',h,?_⟩
    have hh := he j (by omega) h₂
    rw [sum_eq_sum_Ico_succ_bot h₁] at hh
    rw [sum_eq_sum_Ico_succ_bot ha]
    obtain ⟨hx,hy⟩ := hm a (ha.trans_le hb)
    linarith only [hi,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr (hg a (by omega)).2),
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy) hw',
      mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hx)]

theorem floorSum.weigh (hf : floorSum f H ε) {p v : ℕ → ℝ}
    (hg : ∀ i, i≤H → 0≤v i ∧ v i ≤ p i)
    (hm : ∀ i, i<H → v (i+1) ≤ v i ∧ p (i+1) ≤ p i)
    (hu : ∀ i, i≤H → p i≤u) : floorSum (fun i => (p i-v i)*f i) H (u*ε) := by
  intro a b ha hb
  obtain ⟨z,hl,_,_,he⟩ := hf.jordan hg hm ha hb
  have hh := ha.trans hb
  linarith only [he,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr (hg a hh).2),
    mul_le_mul_of_nonneg_right (hu a hh) hf.nn]

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}
open Majority (N mask spanT)
open Wide (Data chan layer panel square)
variable {f : ℕ → ℝ}
open Wide (uniqueAt present signal kept)
open Wide (transition plusDrop minusDrop span_big coord_upper location_nn location_le peak)

theorem floorSum.square (hf : floorSum f (height n) ε) (hr : r < height n) :
    floorSum (fun i => Wide.square n r i*f i) (height n) ε := by
  let z := coord 1 (height n) r
  let t := coord 1 (height n)
  let p := fun i => max 0 (z-t i)^2 + (1-z)^2
  let v := fun i => (1-z)^2 - max 0 (t i-z)^2
  have hz : 0≤z := location_nn ..
  have hz' : z≤1 := coord_upper hr
  have hl (i) (hi : i≤height n) : t i ≤ 1 := by
    rw [show t i = i/(height n:ℝ) from Wide.location n i,div_le_one (by exact_mod_cast (show 0<height n by omega))]
    exact_mod_cast hi
  have he (i) : Wide.square n r i = p i-v i := by
    change (t i-z)^2 = _
    unfold p v
    rcases le_total (t i) z with h|h
    · rw [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h)];ring
    rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)];ring
  simp_rw [he]
  rw [← one_mul ε]
  refine hf.weigh (p:=p) (v:=v) ?_ ?_ ?_
  · intro i hi
    unfold p v
    exact ⟨sub_nonneg.mpr (pow_le_pow_left₀ (le_max_left ..)
      (max_le (by linarith only [hz']) (sub_le_sub (hl i hi) le_rfl)) _),
      (sub_le_self _ (sq_nonneg _)).trans (le_add_of_nonneg_left (sq_nonneg _))⟩
  · intro i hi
    have h : t i ≤ t (i+1) := location_le (Nat.le_succ _) n
    exact ⟨sub_le_sub le_rfl (pow_le_pow_left₀ (le_max_left ..)
      (max_le_max le_rfl (sub_le_sub h le_rfl)) _),
      add_le_add (pow_le_pow_left₀ (le_max_left ..) (max_le_max le_rfl (sub_le_sub le_rfl h)) _) le_rfl⟩
  intro i hi
  apply (add_le_add (pow_le_pow_left₀ (le_max_left ..)
    (max_le hz (sub_le_self z (location_nn n i))) 2) le_rfl).trans
  nlinarith only [hz,hz']

def fall (n m d i : ℕ) :=
  plusDrop (spanT n) m d (res n i) - minusDrop (spanT n) m d (res n i)

theorem floorSum.taper (hn : 40000000<n) (hf : floorSum f (height n) ε)
    (hd : d ∈ transition (spanT n)) (m : ℕ) :
    floorSum (fun i => fall n m d i*f i) (height n) (plusDrop (spanT n) m d (8*n+1)*ε) := by
  have ht := span_big hn
  have hh := (mem_Icc.mp hd).1
  have hr := (Wide.setup hn).upper
  have hl (i) : res n i ≤ 8*n+1 := by unfold res;omega
  refine hf.weigh (p:=fun i => plusDrop (spanT n) m d (res n i))
    (v:=fun i => minusDrop (spanT n) m d (res n i)) ?_ ?_ ?_
  · intro i hi
    refine ⟨(Wide.minus_mono ht hh (hl i) hr m).1,sub_nonneg.mp ?_⟩
    rw [← Wide.paired ht hh]
    exact sub_nonneg.mpr (Wide.weight_anti (by omega) ((hl i).trans hr) m (Nat.le_succ _))
  · intro i _
    have hu : res n (i+1) ≤ res n i := by
      have : i^4≤(i+1)^4 := Nat.pow_le_pow_left (Nat.le_succ i) 4
      unfold res;omega
    exact ⟨(Wide.minus_mono ht hh hu ((hl i).trans hr) m).2,
      (Wide.plus_mono ht hh hu ((hl i).trans hr) m).2⟩
  exact fun i _ => (Wide.plus_mono ht hh (hl i) hr m).2

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound Bilinear MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}
open Majority (N mask spanT)
open Wide (Data chan layer panel square)
variable {f : ℕ → ℝ}
open Wide (uniqueAt present signal kept)
open Wide (transition plusDrop minusDrop span_big coord_upper location_nn location_le peak)
open Wide (length smear_lower)
variable {α β : ℝ}

def phaseSum (c n W d i : ℕ) :=
   Wide.tone (fun p => band p W) c n d i + Wide.mean c n d

def headSum (c n W D i : ℕ) :=
  ∑ d ∈ roughSet 2 D, (phaseSum c n W d i).re

theorem headSum_eq (c n W D i : ℕ) :
    headSum c n W D i = BoxSum.block (fun d =>
      if Rough 2 d then (phaseSum c n W d i).re else 0) 0 D := by
  rw [BoxSum.block,← sum_filter,show Ioc 0 D=Icc 1 D by ext;simp;omega]
  rfl

def current (c n m W : ℕ) := Wide.kept c n (height n) (spanT n) m W

theorem as_headSum (hn : 40000000<n) (hi : i<height n) (c W m : ℕ) :
    (current c n m W i).re = ∑ d ∈ transition (spanT n), fall n m d i * headSum c n W d i := by
  simp_rw [headSum_eq,fall]
  rw [← Wide.drop_formula (span_big hn),BoxSum.block]
  simp_rw [mul_ite,mul_zero]
  rw [← sum_filter,show Ioc 0 (2*spanT n) = Icc 1 (2*spanT n) by ext;simp;omega,
    current,Wide.kept,Wide.layer,Wide.avg,← sum_add_distrib,Complex.re_sum]
  apply sum_congr rfl
  intro d hd
  rw [chan,← mul_add,Wide.panel_eq (Wide.setup hn) hi (mem_rough.mp hd).1,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rfl

theorem fall_sum (hn : 40000000<n) (i m : ℕ) :
    ∑ d ∈ transition (spanT n), fall n m d i = 2 := by
  have ht := span_big hn
  unfold fall transition
  rw [sum_congr rfl (fun d hd => (Wide.paired ht (mem_Icc.mp hd).1 m (res n i)).symm)]
  rw [Wide.mass_identity (Majority.weight (spanT n) m (res n i)) (Wide.start_cut ht).2.2.le,
      Wide.weight_stop m _ _ (2*spanT n+1) (by omega),Majority.weight,if_pos (Wide.start_cut ht).1,sub_zero]

def mix (n W d : ℕ) (α β : ℝ) (i : ℕ) :=
  α*headSum 1 n W d i + β*headSum 2 n W d i

def blend (n m W r : ℕ) (α β : ℝ) (i : ℕ) :=
    (α:ℂ) * mask (Wide.square n r) (current 1 n m W) i +
    (β:ℂ) * mask (Wide.square n r) (current 2 n m W) i

theorem blend_eq (hn : 40000000<n) (hi : i<height n) (α β u : ℝ) (W m r : ℕ) :
    (blend n m W r α β i).re - 2*u*Wide.square n r i =
      ∑ d ∈ transition (spanT n),fall n m d i*(Wide.square n r i*(mix n W d α β i-u)) := by
  simp only [blend,mask,Complex.add_re,Complex.re_ofReal_mul,as_headSum hn hi,mix]
  rw [show 2*u*Wide.square n r i=(∑ d ∈ transition (spanT n),fall n m d i)*u*Wide.square n r i
    by rw [fall_sum hn]]
  simp only [mul_sum,sum_mul,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}
open Majority (N mask spanT)
open Wide (Data chan layer panel square)
variable {f : ℕ → ℝ}
open Wide (uniqueAt present signal kept)
open Wide (transition plusDrop minusDrop span_big coord_upper location_nn location_le peak)
open Wide (length smear_lower)
variable {α β : ℝ}

def longEnough (n W : ℕ) (α β u ε : ℝ) :=
    ∀ d ∈ transition (spanT n), floorSum (fun i => mix n W d α β i - u) (height n) ε

theorem masked_lower (hn : 40000000<n) (hr : r<height n) (he : 0≤ε)
    (hf : longEnough n W α β u ε) (m : ℕ) :
    floorSum (fun i => (blend n m W r α β i).re - 2*u*Wide.square n r i)
        (height n) ((2+peak m)*ε) := by
  intro a b ha hb
  rw [sum_congr rfl (fun i hi => blend_eq hn ((mem_Ico.mp hi).2.trans_le hb) α β u W m r),sum_comm]
  apply le_trans (neg_le_neg (mul_le_mul_of_nonneg_right (Wide.mass_plus
     (span_big hn) (Wide.setup hn).upper m) he))
  rw [sum_mul,← sum_neg_distrib]
  exact sum_le_sum fun d hd => (((hf d hd).square hr).taper hn hd m) a b ha hb

def combine (n m W q r : ℕ) (α β : ℝ) :=
    smear W (length n) q (blend n m W r α β) 0

theorem combine_lower (hn : 40000000<n) (hr : r<height n) (hu : 0≤u) (he : 0≤ε)
    (hf : longEnough n W α β u ε) (hw : 0<W) (ha : length n + q*W≤height n) (m : ℕ) :
    length n*u/108 - (2+peak m)*ε ≤ (combine n m W q r α β).re := by
  apply Wide.smear_lower hw (by omega : 0+length n+q*W≤height n)
  intro b hb
  have h := masked_lower hn hr he hf m b (b+length n) (by omega) hb
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,sum_sub_distrib,← mul_sum] at h
  linarith only [h,mul_le_mul_of_nonneg_left (Wide.spread hn b r) hu]

def leak (n m q : ℕ) :=
    4*(height n*limit n*(3/4:ℝ)^m + boxCharge n m q (length n))

theorem sample_bound (hn : 40000000<n) (hs : shallow n (2*spanT n))
    (hr : uniqueAt n (height n) r) (ht : r<height n) (hc : c=1 ∨ c=2)
    (hw : grid n ≤ W) (hj : 8*(2+4*N m)*W ≤ height n)
    (ha : length n+q*W ≤ height n) (hq : 2+4*N m+3≤q) :
    ‖smear W (length n) q (mask (Wide.square n r) (current c n m W)) 0‖ ≤ leak n m q := by
  have hp := Wide.square_poly ht
  have h := masked_total hn hs hr (by simp [Wide.square]) hp hc ((Wide.grid_pos n).trans hw) ha m
  have he (i) (hi : i<height n) :
      mask (Wide.square n r) (Wide.signal c n (spanT n) m) i =
      mask (Wide.square n r) (current c n m W) i +
      mask (Wide.square n r) (Wide.layer (highBand W) c n (height n) (spanT n) m) i := by
    rw [mask,mask,mask,Wide.ribbon (Wide.setup hn) hi c m W,mul_add];rfl
  rw [smear_congr he (by omega : 0+length n+q*W≤height n),Spectrum.smear_add] at h
  have hh := (norm_sub_le ..).trans (add_le_add h (discard hn hs hp hw hj ha hq c))
  rw [add_sub_cancel_right,← mul_add] at hh
  exact hh

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}
open Majority (N mask spanT)
open Wide (Data chan layer panel square)
variable {f : ℕ → ℝ}
open Wide (uniqueAt present signal kept)
open Wide (transition plusDrop minusDrop span_big coord_upper location_nn location_le peak)
open Wide (length smear_lower)
variable {α β : ℝ}

theorem combine_bound (hn : 40000000<n) (hs : shallow n (2*spanT n))
    (hr : uniqueAt n (height n) r) (ht : r<height n)
    (hw : grid n ≤ W) (hj : 8*(2+4*N m)*W ≤ height n)
    (ha : length n+q*W ≤ height n) (hq : 2+4*N m+3≤q) (α β : ℝ) :
    ‖combine n m W q r α β‖ ≤ (|α|+|β|)*leak n m q := by
  unfold combine blend
  rw [Spectrum.smear_add,smear_mul,smear_mul]
  apply (norm_add_le ..).trans
  rw [_root_.norm_mul,_root_.norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (sample_bound hn hs hr ht (Or.inl rfl) hw hj ha hq) (abs_nonneg α))
    (mul_le_mul_of_nonneg_left
    (sample_bound hn hs hr ht (Or.inr rfl) hw hj ha hq) (abs_nonneg β))

def Deficit (n W : ℕ) (α β u ε : ℝ) :=
    ∃ d ∈ transition (spanT n), ∃ a b, a<b ∧ b≤height n ∧
      (∑ i ∈ Ico a b, mix n W d α β i) < (↑(b-a:ℕ):ℝ)*u - ε

theorem deficit (hn : 40000000<n) (hf : ¬ GoalAt n) (hs : shallow n (2*spanT n))
    (hw : grid n ≤ W) (hj : 8*(2+4*N m)*W ≤ height n)
    (ha : length n+q*W ≤ height n) (hq : 2+4*N m+3≤q) (hu : 0≤u) (he : 0≤ε)
    (hc : (|α|+|β|)*leak n m q + (2+peak m)*ε < length n*u/108) :
    Deficit n W α β u ε := by
  obtain ⟨r,ht,hr⟩ := Wide.one hf (Wide.setup hn) (by have := Wide.height_pos hn;omega)
  by_contra hd
  unfold Deficit at hd
  push Not at hd
  have hh : longEnough n W α β u ε := by
    intro d h a b h₁ h₂
    rcases h₁.eq_or_lt with rfl|h₁
    · simpa using he
    rw [sum_sub_distrib,sum_const,Nat.card_Ico,nsmul_eq_mul]
    linarith only [hd d h a b h₁ h₂]
  have hx := (combine_lower hn ht hu he hh ((Wide.grid_pos n).trans hw) ha m).trans
    ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
    (combine_bound hn hs hr ht hw hj ha hq α β)))
  linarith only [hx,hc]

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}
open Majority (N mask spanT)
open Wide (Data chan layer panel square)
variable {f : ℕ → ℝ}
open Wide (uniqueAt present signal kept)
open Wide (transition plusDrop minusDrop span_big coord_upper location_nn location_le peak)
open Wide (length smear_lower)
variable {α β : ℝ}
open Spectrum (bits)

def cycles (m : ℕ) := 32*(m+2)
def width (n m : ℕ) := height n / (8*cycles m)

theorem depth (m : ℕ) : 2+4*N m+3 ≤ cycles m := by unfold cycles N;omega

theorem tuned (hg : grid n ≠ 1) (hm : m+2≤4*bits n) :
    grid n ≤ width n m ∧ 8*(2+4*N m)*width n m≤height n ∧
    length n+cycles m*width n m≤height n ∧ height n<16*cycles m*width n m := by
  have hp := Wide.grid_pos n
  have hb : 0<bits n := Nat.succ_pos _
  have hc : 0<8*cycles m := by unfold cycles;positivity
  have hu : 8*cycles m≤1024*bits n := by unfold cycles;omega
  have h₁ : grid n≤width n m := by
    rw [width,Nat.le_div_iff_mul_le hc,mul_comm]
    exact (Nat.mul_le_mul_right _ hu).trans (Wide.grid_bound hg)
  have h₂ : 8*cycles m*width n m≤height n := by rw [mul_comm];exact Nat.div_mul_le_self .. 
  have h₃ : height n < 1024*bits n*(2*grid n) := by
    apply (Nat.lt_mul_div_succ (height n) (by positivity : 0<1024*bits n)).trans_le
    have h : height n/(1024*bits n) ≤ grid n := le_max_right _ _
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨h₁,(Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 (show 2+4*N m ≤ cycles m by
    have := depth m;omega))).trans h₂,?_,?_⟩
  · have he := Wide.total n
    rw [Wide.order,if_neg hg,mul_assoc 512] at he
    rw [mul_assoc 8] at h₂
    rw [mul_assoc, mul_left_comm (bits n)] at h₃
    omega
  have hv : height n < 8*cycles m*(2*width n m) := by
    apply (Nat.lt_mul_div_succ (height n) hc).trans_le
    exact Nat.mul_le_mul_left _ (show width n m+1≤2*width n m by omega)
  exact hv.trans_eq (by ring)

theorem price_decay (m : ℕ) :
    priceTag (cycles m) 0 * Majority.price m * (3/4:ℝ)^(cycles m) ≤ (3/4:ℝ)^m := by
  induction m with
  | zero => norm_num [priceTag,cycles,Majority.price,N]
  | succ m ih =>
    have h₂ : Majority.price (m+1) = 16*Majority.price m := by
      unfold Majority.price N
      rw [show 2*(m+1)+1=2*m+1+2 by omega,pow_add]
      ring
    have h₁ : priceTag (cycles m + 32) 0 ≤ 2 * priceTag (cycles m) 0 := by
      unfold priceTag cycles;push_cast;linarith [Nat.cast_nonneg (α:=ℝ) m]
    rw [h₂,show cycles (m+1) = cycles m+32 by unfold cycles;omega,pow_add,pow_succ _ m]
    have h₃ : 0 ≤ Majority.price m := by unfold Majority.price;positivity
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (by positivity))
      (by positivity)).trans
    calc
      _ = (priceTag (cycles m) 0 * Majority.price m * (3/4:ℝ)^(cycles m)) *
          (32*(3/4:ℝ)^32) := by ring
      _ ≤ _ := mul_le_mul ih
         (by norm_num) (by positivity) (by positivity)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}
open Majority (N mask spanT)
open Wide (Data chan layer panel square)
variable {f : ℕ → ℝ}
open Wide (uniqueAt present signal kept)
open Wide (transition plusDrop minusDrop span_big coord_upper location_nn location_le peak)
open Wide (length smear_lower)
variable {α β : ℝ}
open Spectrum (bits)

theorem leak_decay (n m : ℕ) :
    leak n m (cycles m) ≤ 8*height n*limit n*(3/4:ℝ)^m := by
  have hl : (length n:ℝ) ≤ height n := by
    exact_mod_cast (show length n ≤ height n by have := Wide.total n;omega)
  have hp := limit_nonneg n
  have he : boxCharge n m (cycles m) (length n) ≤ height n*limit n*(3/4:ℝ)^m := by
    unfold boxCharge
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (price_decay m)
      (show (0:ℝ)≤length n*limit n by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl hp) (by positivity))
  unfold leak
  linarith only [he]

def laps (j : ℕ) := 3*(j+14)

theorem laps_bound (j : ℕ) : (2:ℝ)^j*(3/4:ℝ)^(laps j) ≤ 1/16384 := by
  rw [laps,pow_mul]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤(3/4:ℝ)^3)
    (by norm_num : (3/4:ℝ)^3≤1/2) (j+14)
  apply (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ)≤2^j)).trans
  rw [pow_add,← mul_assoc,← mul_pow]
  norm_num

theorem total_leak (hu : 0≤u) (hj : (|α|+|β|)*limit n ≤ 2^j*u) :
    (|α|+|β|)*leak n (laps j) (cycles (laps j)) ≤ height n*u/2048 := by
  apply (mul_le_mul_of_nonneg_left (leak_decay n (laps j))
    (by positivity : 0≤|α|+|β|)).trans
  calc
    _ = 8*height n*((|α|+|β|)*limit n)*(3/4:ℝ)^(laps j) := by ring
    _ ≤ 8*height n*(2^j*u)*(3/4:ℝ)^(laps j) := by gcongr
    _ = (8*height n*u)*((2:ℝ)^j*(3/4:ℝ)^(laps j)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (laps_bound j)
      (by positivity : (0:ℝ)≤8*height n*u)).trans_eq (by ring)

def gapSize (n m : ℕ) (u : ℝ) := height n*u/(512*(2+peak m))

theorem narrow (hn : 40000000<n) (hf : ¬GoalAt n) (hs : shallow n (2*spanT n))
    (hg : grid n ≠ 1) (hm : laps j + 2 ≤ 4*bits n) (hu : 0<u)
    (hj : (|α|+|β|)*limit n ≤ 2^j*u) :
    Deficit n (width n (laps j)) α β u (gapSize n (laps j) u) := by
  obtain ⟨hw,hh,ha,_⟩ := tuned hg hm
  have hv := Wide.peak_nn (laps j)
  have hp : (0:ℝ)<height n := by exact_mod_cast (show 0<height n by have := Wide.height_pos hn;omega)
  refine deficit hn hf hs hw hh ha (depth _) hu.le (by unfold gapSize;positivity) ?_
  have h₀ : (2+peak (laps j))*gapSize n (laps j) u = height n*u/512 := by
    unfold gapSize
    field_simp
  rw [h₀]
  have h : (height n:ℝ) ≤ 2*length n := by exact_mod_cast Wide.length_large n
  linarith only [mul_le_mul_of_nonneg_right h hu.le,total_leak hu.le hj,mul_pos hp hu]

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}
open Majority (N mask spanT)
open Wide (Data chan layer panel square)
variable {f : ℕ → ℝ}
open Wide (uniqueAt present signal kept)
open Wide (transition plusDrop minusDrop span_big coord_upper location_nn location_le peak)
open Wide (length smear_lower)
variable {α β : ℝ}
open Spectrum (bits)
open OMA.S_oeis_a262954 (a)
open Majority (row)

def oriented (α β : ℝ) := |α|≤1 ∧ |β|≤1
def factor (α β : ℝ) (d : ℕ) := (α*chi 1 d + β*chi 2 d) * chi 2 d

theorem oriented.fee (hv : oriented α β) {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    |α*x+β*y| ≤ x+y := by
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hx,abs_of_nonneg hy]
  exact add_le_add (mul_le_of_le_one_left hx hv.1) (mul_le_of_le_one_left hy hv.2)

theorem amp_chi (c d : ℕ) : |(chi c d:ℝ)| = 1 := by
  unfold chi;split <;> norm_num

theorem oriented.factor_bound (hv : oriented α β) (d : ℕ) :
    |factor α β d| ≤ 2 := by
  rw [factor,abs_mul,amp_chi,mul_one]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,amp_chi,amp_chi,mul_one,mul_one]
  linarith only [hv.1,hv.2]

theorem factor_at (α β : ℝ) (d : ℕ) :
    factor α β d * chi 2 d = α * chi 1 d + β * chi 2 d := by
  unfold factor
  have he : (chi 2 d:ℝ) * chi 2 d = 1 := by unfold chi;split <;> norm_num
  rw [mul_assoc,he,mul_one]

def norms (n i : ℕ) (α β : ℝ) :=
  α * sigma 1 (res n i) + β * sigma 2 (res n i)

theorem oriented.norms_le (hv : oriented α β) (h : i^4<n) (hi : i ∈ range H) :
    |norms n i α β| ≤ 4*((atX n i).ncard:ℝ) +
        if i ∈ Full.skipped n (range H) then 4 else 0 := by
  have he : res n i % 2 = 1 := by unfold res;omega
  apply (hv.fee (by exact_mod_cast sigma_nonneg (Or.inl rfl) he :
    (0:ℝ) ≤ sigma 1 (res n i)) (by exact_mod_cast sigma_nonneg (Or.inr rfl) he :
    (0:ℝ) ≤ sigma 2 (res n i))).trans
  have hp := atX_lower h
  split at hp
  · rename_i hh
    rw [if_pos (show i∈Full.skipped n (range H) from mem_filter.mpr ⟨hi,h,_,hh⟩)]
    exact_mod_cast hp
  have hh : (sigma 1 (res n i):ℝ)+sigma 2 (res n i) ≤ 4*((atX n i).ncard:ℝ)+0 := by
    exact_mod_cast hp
  exact hh.trans (add_le_add le_rfl (by split <;> norm_num))

def budget (n : ℕ) := 4*((OMA.S_oeis_a262954.a n:ℝ)+LogBound.tau n)

theorem oriented.all_norms (hv : oriented α β) (hn : 40000000<n) :
    ∑ i ∈ range (height n), |norms n i α β| ≤ budget n := by
  apply (sum_le_sum fun i hi => hv.norms_le ((Wide.setup hn).lt (mem_range.mp hi)) hi).trans
  rw [sum_add_distrib,← mul_sum,← Nat.cast_sum,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr (show Full.skipped n (range (height n)) ⊆ range (height n)
      from filter_subset ..),sum_const,nsmul_eq_mul]
  unfold budget LogBound.tau
  rw [mul_add,mul_comm _ (4:ℝ)]
  exact_mod_cast (Nat.add_le_add (Nat.mul_le_mul_left 4 (sum_atX n (range (height n))))
    (Nat.mul_le_mul_left 4 (Full.skipped_bound (by omega : 0<n) (range (height n)))))

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}
open Majority (N mask spanT)
open Wide (Data chan layer panel square)
variable {f : ℕ → ℝ}
open Wide (uniqueAt present signal kept)
open Wide (transition plusDrop minusDrop span_big coord_upper location_nn location_le peak)
open Wide (length smear_lower)
variable {α β : ℝ}
open Spectrum (bits)
open Majority (row)

def actual (n m i : ℕ) (α β : ℝ) : ℂ :=
  (↑(α*row 1 (spanT n) m (res n i) + β*row 2 (spanT n) m (res n i)):ℂ)

theorem oriented.actual_le (hv : oriented α β) (hn : 40000000<n) (hi : i<height n) (m : ℕ) :
    ‖actual n m i α β‖ ≤ |norms n i α β| + 2*(LogBound.tau (res n i)*(3/4:ℝ)^m) := by
  have g := Wide.setup hn
  have hl : 3*(spanT n)^2≤4*res n i := by
    have := Nat.pow_le_pow_left hi.le 4
    have := g.lower
    unfold res;omega
  have hm : res n i ≤ (spanT n)^2 := by have := g.upper;unfold res;omega
  have he (c : ℕ) := row_tau g.pos hl hm (by unfold res;omega) c m
  unfold actual norms
  rw [Complex.norm_real,Real.norm_eq_abs]
  rw [← sub_le_iff_le_add']
  apply (abs_sub_abs_le_abs_sub ..).trans
  rw [add_sub_add_comm,← mul_sub,← mul_sub,two_mul]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hv.1).trans (he 1))
    ((mul_le_of_le_one_left (abs_nonneg _) hv.2).trans (he 2))

theorem oriented.actual_total (hv : oriented α β) (hn : 40000000<n)
    (hs : shallow n (2*spanT n)) (hw : 0<W) (ha : A+q*W≤height n) (m : ℕ) :
    ‖smear W A q (fun i => actual n m i α β) 0‖ ≤
      budget n + 2*(height n * limit n * (3/4:ℝ)^m) := by
  apply (smear_total hw (by omega : 0+A+q*W≤height n)).trans
  apply (sum_le_sum fun i hi => hv.actual_le hn (mem_range.mp hi) m).trans
  rw [sum_add_distrib,← mul_sum,← sum_mul]
  exact add_le_add (hv.all_norms hn) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (div_cost hn hs) (by positivity)) (by positivity))

def dark (n m W i : ℕ) (α β : ℝ) :=
    ∑ d ∈ roughSet 2 (2*spanT n),
      (factor α β d:ℂ)*chan (highBand W) 2 n (height n) (spanT n) m d i

def lit (n m W i : ℕ) (α β : ℝ) :=
    ∑ d ∈ roughSet 2 (2*spanT n),
      (factor α β d:ℂ)*((panel n (height n) (spanT n) m d i:ℂ)*phaseSum 2 n W d i)

theorem full_split (hn : 40000000<n) (hi : i<height n) (m W : ℕ) (α β : ℝ) :
    actual n m i α β = lit n m W i α β + dark n m W i α β := by
  have h := (Wide.setup hn).lt hi
  have ho : res n i%8=1 := by unfold res;omega
  unfold actual lit dark
  rw [Majority.weight_filter ho,Majority.weight_filter ho]
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  have hd' := (Wide.odd_mem.mp hd).1
  rw [chan,phaseSum,← mul_add,← mul_add,add_right_comm,Wide.panel_eq (Wide.setup hn) hi hd']
  have he : Wide.tone (fun p => band p W) 2 n d i + Wide.tone (highBand W) 2 n d i =
      Wide.tone nonzero 2 n d i := by
    rw [Wide.tone,Wide.tone,Wide.tone,← mul_add,← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun a _ => by
      rw [add_comm,highBand,sum_sdiff (show band (56*d) W ⊆ nonzero (56*d) from filter_subset ..)]
  rw [he,Wide.tone_eq hd' h]
  have hh := congrArg Complex.ofReal (factor_at α β d)
  push_cast at hh
  simp only [Wide.safe,true_or,true_and]
  split <;> simp only [Complex.ofReal_zero,Complex.ofReal_intCast] 
  · linear_combination -(↑(Majority.weight (spanT n) m (res n i) d):ℂ) * hh
  ring

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}
open Majority (N mask spanT)
open Wide (Data chan layer panel square)
variable {f : ℕ → ℝ}
open Wide (uniqueAt present signal kept)
open Wide (transition plusDrop minusDrop span_big coord_upper location_nn location_le peak)
open Wide (length smear_lower)
variable {α β : ℝ}
open Spectrum (bits)
open Majority (row)

theorem oriented.dark_bound (hv : oriented α β) (hn : 40000000<n)
    (hs : shallow n (2*spanT n)) (hw : grid n ≤ W) (hj : 8*(2+4*N m)*W ≤ height n)
    (ha : A+q*W ≤ height n) (hq : 2+4*N m+3≤q) :
    ‖smear W A q (fun i => dark n m W i α β) 0‖ ≤ 2*boxCharge n m q A := by
  have hH : 0<height n := by have := Wide.height_pos hn;omega
  have hh : 0<W := (Wide.grid_pos n).trans hw
  have hp : Poly 1 (height n) 2 1 (fun _ => 1) := Majority.Poly.const (by norm_num)
  have he (d) (hd : d ∈ roughSet 2 (2*spanT n)) :
      ‖smear W A q (fun i => (factor α β d:ℂ)*
        chan (highBand W) 2 n (height n) (spanT n) m d i) 0‖ ≤
      2 * (priceTag q 0 * Majority.price m * ∑ a ∈ sites 2 n d, pay W (56*d) a A q 0) := by
    have hb := wrap_bound (Wide.setup hn) hp hh (Wide.odd_mem.mp hd).1 hH hj
      (show A≤height n by omega) hq 2
    have hk (g : ℕ → ℂ) : mask (fun _ => 1) g = g := by funext i; simp [mask]
    rw [hk,one_mul] at hb
    rw [smear_mul,_root_.norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (hv.factor_bound d) hb (norm_nonneg _) (by norm_num)
  unfold dark
  rw [smear_sum]
  apply ((norm_sum_le ..).trans (sum_le_sum he)).trans
  rw [← mul_sum,← mul_sum]
  have := priceTag_nn q 0
  have hh' : 0≤Majority.price m := by unfold Majority.price;positivity
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (paid_bound hn hs le_rfl hw (by simpa using ha : 0+A+q*W ≤ height n) 2)
    (by positivity)) (by norm_num)

theorem oriented.lit_bound (hv : oriented α β) (hn : 40000000<n)
    (hs : shallow n (2*spanT n)) (hg : grid n ≠ 1) (hm : m+2≤4*bits n) :
    ‖smear (width n m) (length n) (cycles m) (fun i => lit n m (width n m) i α β) 0‖ ≤
      budget n + 4*height n*limit n*(3/4:ℝ)^m := by
  obtain ⟨hw,hh,ha,_⟩ := tuned hg hm
  have he (i) (hi : i<height n) := full_split hn hi m (width n m) α β
  have h := hv.actual_total hn hs ((Wide.grid_pos n).trans hw) ha m
  rw [smear_congr he (by omega : 0+length n+cycles m*width n m≤height n),Spectrum.smear_add] at h
  have hh' := (norm_sub_le ..).trans (add_le_add h (hv.dark_bound hn hs hw hh ha (depth _)))
  rw [add_sub_cancel_right] at hh'
  apply hh'.trans
  have hd := leak_decay n m
  unfold leak at hd
  linarith only [hd]

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}
open Majority (N mask spanT)
open Wide (Data chan layer panel square)
variable {f : ℕ → ℝ}
open Wide (uniqueAt present signal kept)
open Wide (transition plusDrop minusDrop span_big coord_upper location_nn location_le peak)
open Wide (length smear_lower)
variable {α β : ℝ}
open Spectrum (bits)
open Majority (row)

def coeffAt (n d : ℕ) (α β : ℝ) :=
  (α * chi 1 d + β * chi 2 d) * (blocked n d).card / d

def cyl (n D q : ℕ) (α β : ℝ) :=
  ∑ d ∈ roughSet 2 D, if q∣d then coeffAt n d α β else 0

def fieldSum (n D W i : ℕ) (α β : ℝ) :=
  ∑ q ∈ roughSet 2 D, (cyl n D q α β:ℂ) * Wide.simpleWaves n W q i

def totalAt (n D W i : ℕ) (α β : ℝ) :=
  cyl n D 1 α β + (fieldSum n D W i α β).re

theorem coeffAt_eq (n d : ℕ) (α β : ℝ) :
    coeffAt n d α β = factor α β d * Wide.coeff 2 n d := by
  rw [coeffAt,← factor_at,Wide.coeff]
  ring

theorem cyl_eq (n D q : ℕ) (α β : ℝ) :
    cyl n D q α β = α*Wide.multiples 1 n D q + β*Wide.multiples 2 n D q := by
  rw [cyl,Wide.multiples,Wide.multiples,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun d hd => by unfold coeffAt Wide.coeff; split <;> ring

theorem fieldSum_eq (hs : shallow n X) (hD : D≤X) (i W : ℕ) (α β : ℝ) :
    fieldSum n D W i α β = ∑ d ∈ roughSet 2 D,
    (factor α β d:ℂ)*Wide.tone (fun p => band p W) 2 n d i := by
  unfold fieldSum cyl
  simp only [Complex.ofReal_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨_,hl,ho⟩ := Wide.odd_mem.mp hd
  rw [Wide.tone_shape hs (hl.trans hD) ho,Wide.odd_divs hd,sum_filter,mul_sum,mul_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [Wide.simple_shape (Wide.clear_two n) (Wide.odd_mem.mp hq).1]
  split
  · rw [coeffAt_eq,Complex.ofReal_mul,mul_assoc]
  simp

theorem totalAt_eq (hs : shallow n X) (hD : D≤X) (i W : ℕ) (α β : ℝ) :
    totalAt n D W i α β = ∑ d ∈ roughSet 2 D,
      factor α β d * (phaseSum 2 n W d i).re := by
  rw [totalAt,fieldSum_eq hs hD,cyl,Complex.re_sum,← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  rw [if_pos (one_dvd _),coeffAt_eq,Complex.re_ofReal_mul,phaseSum,Complex.add_re,
    Wide.site_eq (Wide.odd_mem.mp hd).2.2,show Wide.share 2 n d=1 by simp [Wide.share]]
  unfold Wide.coeff;ring

theorem lit_fall (hn : 40000000<n) (hs : shallow n (2*spanT n)) (hi : i<height n)
    (m W : ℕ) (α β : ℝ) :
    (lit n m W i α β).re = ∑ d ∈ transition (spanT n),
      fall n m d i * totalAt n d W i α β := by
  let f := fun d => if Bilinear.Rough 2 d then factor α β d*(phaseSum 2 n W d i).re else 0
  have he (d) (hd : d ∈ transition (spanT n)) :
      totalAt n d W i α β = BoxSum.block f 0 d := by
    rw [totalAt_eq hs (mem_Icc.mp hd).2,BoxSum.block]
    unfold f
    rw [← sum_filter,show Ioc 0 d=Icc 1 d by ext;simp;omega]
    rfl
  rw [sum_congr rfl (fun d hd => congrArg (fun x => fall n m d i * x) (he d hd))]
  unfold fall
  rw [← Wide.drop_formula (span_big hn),BoxSum.block]
  unfold f
  simp_rw [mul_ite,mul_zero]
  rw [← sum_filter,show Ioc 0 (2*spanT n)=Icc 1 (2*spanT n) by ext;simp;omega,
    lit,Complex.re_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [Complex.re_ofReal_mul,Complex.re_ofReal_mul,
    Wide.panel_eq (Wide.setup hn) hi (mem_rough.mp hd).1]
  ring

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}
open Majority (N mask spanT)
open Wide (Data chan layer panel square)
variable {f : ℕ → ℝ}
open Wide (uniqueAt present signal kept)
open Wide (transition plusDrop minusDrop span_big coord_upper location_nn location_le peak)
open Wide (length smear_lower)
variable {α β : ℝ}
open Spectrum (bits)
open Majority (row)

def floors (n W : ℕ) (α β u ε : ℝ) :=
  ∀ d ∈ transition (spanT n), floorSum (fun i => totalAt n d W i α β-u) (height n) ε

theorem lit_floor (hn : 40000000<n) (hs : shallow n (2*spanT n)) (he : 0≤ε)
    (hf : floors n W α β u ε) (m : ℕ) :
    floorSum (fun i => (lit n m W i α β).re-2*u) (height n) ((2+peak m)*ε) := by
  intro a b ha hb
  have hh (i) (hi : i ∈ Ico a b) :
      (lit n m W i α β).re-2*u = ∑ d ∈ transition (spanT n),
      fall n m d i * (totalAt n d W i α β-u) := by
    simp_rw [mul_sub,sum_sub_distrib,← sum_mul,fall_sum hn]
    rw [lit_fall hn hs ((mem_Ico.mp hi).2.trans_le hb)]
  rw [sum_congr rfl hh,sum_comm]
  apply le_trans (neg_le_neg (mul_le_mul_of_nonneg_right (Wide.mass_plus
    (span_big hn) (Wide.setup hn).upper m) he))
  rw [sum_mul,← sum_neg_distrib]
  exact sum_le_sum fun d hd => ((hf d hd).taper hn hd m) a b ha hb

theorem lower_a (hn : 40000000<n) (hs : shallow n (2*spanT n))
    (hg : grid n ≠ 1) (hm : m+2≤4*bits n) (hv : oriented α β)
    (he : 0≤ε) (hf : floors n (width n m) α β u ε) :
    2*length n*u ≤ budget n + 4*height n*limit n*(3/4:ℝ)^m + (2+peak m)*ε := by
  obtain ⟨hw,_,ha,_⟩ := tuned hg hm
  have hh : 2*length n*u - (2+peak m)*ε ≤
      (smear (width n m) (length n) (cycles m)
        (fun i => lit n m (width n m) i α β) 0).re := by
    apply Wide.smear_lower ((Wide.grid_pos n).trans hw)
      (by omega : 0+length n+cycles m*width n m≤height n)
    intro b hb
    have h := lit_floor hn hs he hf m b (b+length n) (by omega) hb
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,sum_sub_distrib,sum_const,card_range,
      nsmul_eq_mul] at h
    linarith only [h]
  exact sub_le_iff_le_add.mp (hh.trans ((le_abs_self _).trans
    ((Complex.abs_re_le_norm _).trans (hv.lit_bound hn hs hg hm))))

theorem tuned_lower (hn : 40000000<n) (hs : shallow n (2*spanT n))
    (hg : grid n ≠ 1) (hm : laps j+2≤4*bits n) (hv : oriented α β)
    (hu : 0<u) (hj : limit n ≤ 2^j*u)
    (hf : floors n (width n (laps j)) α β u (height n*u/(4*(2+peak (laps j))))) :
    height n*u ≤ 8*((OMA.S_oeis_a262954.a n:ℝ)+LogBound.tau n) := by
  have hp := Wide.peak_nn (laps j)
  have hh := lower_a hn hs hg hm hv (by positivity) hf
  have h₁ : (2+peak (laps j))*(height n*u/(4*(2+peak (laps j)))) = height n*u/4 := by
    field_simp
  rw [h₁] at hh
  have hl : 4*height n*limit n*(3/4:ℝ)^(laps j) ≤ height n*u/4096 := by
    calc
      _ ≤ 4*height n*(2^j*u)*(3/4:ℝ)^(laps j) := by gcongr
      _ = (4*height n*u)*((2:ℝ)^j*(3/4:ℝ)^(laps j)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (laps_bound j)
        (by positivity : (0:ℝ)≤4*height n*u)).trans_eq (by ring)
  have h : (height n:ℝ) ≤ 2*length n := by exact_mod_cast Wide.length_large n
  unfold budget at hh
  linarith only [hh,hl,mul_le_mul_of_nonneg_right h hu.le,
    show (0:ℝ)≤height n*u by positivity]

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}
open Majority (N mask spanT)
open Wide (Data chan layer panel square)
variable {f : ℕ → ℝ}
open Wide (uniqueAt present signal kept)
open Wide (transition plusDrop minusDrop span_big coord_upper location_nn location_le peak)
open Wide (length smear_lower)
variable {α β : ℝ}
open Spectrum (bits)
open Majority (row)
open Spectrum (Index freq)

def tones (D W : ℕ) : Finset Index :=
  (roughSet 2 D).sigma fun q => (Local.red q).filter fun b => b ∈ band q W

def atom (n D : ℕ) (α β : ℝ) (z : Index) :=
  (cyl n D z.1 α β:ℂ)*Wide.rootAmp n z.1 z.2

def sweep (n D W : ℕ) (α β t : ℝ) :=
  ∑ z ∈ tones D W with freq z≤t, atom n D α β z

theorem fieldSum_atoms (n D W i : ℕ) (α β : ℝ) :
    fieldSum n D W i α β = ∑ z ∈ tones D W, atom n D α β z * e ((i:ℝ)*freq z) := by
  rw [fieldSum,tones,sum_sigma]
  refine sum_congr rfl fun q hq => ?_
  have hp := (Wide.odd_mem.mp hq).1
  rw [Wide.simpleWaves,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [atom,← Spectrum.phase_eq hp i b,mul_assoc]
  simp only [Local.psi,Nat.cast_mul]
  congr 3
  ring

theorem freq_narrow (hw : 0<W) (z : Index) (hz : z ∈ tones D W) :
    -(2/(W:ℝ)) ≤ freq z ∧ freq z ≤ 2/(W:ℝ) := by
  obtain ⟨hd,hh⟩ := mem_sigma.mp hz
  have h₀ := (Wide.odd_mem.mp hd).1
  have ht := (mem_filter.mp (mem_filter.mp hh).2).2
  apply abs_le.mp
  rw [freq,abs_div,abs_of_pos (by positivity : (0:ℝ)<z.1),div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact_mod_cast ht.le

def quiet (n D W : ℕ) (α β v : ℝ) :=
    ∀ z ∈ tones D W, ‖sweep n D W α β (freq z)‖ ≤ v

theorem quiet.to_field (hw : 0<W) (hv : 0≤v) (hh : quiet n D W α β v) (i : ℕ) :
    ‖fieldSum n D W i α β‖ ≤ v*(32*i/(W:ℝ)+1) := by
  rw [fieldSum_atoms]
  apply (Spectrum.abel_est (freq_narrow (D:=D) hw) hh
    (neg_le_self (by positivity))
    hv (Nat.cast_nonneg i)).trans_eq
  ring

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum Mesh LogBound MainWeight LowFreq
open Wide (shallow root_zero)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r Y Z g D x y : ℕ} {u v t z ε : ℝ}
open Wave (e e_add e_norm G G_bound G_period)
open Wide (sites tone grid height)
open Majority (Poly coord)
variable {P : ℕ}
open Majority (N mask spanT)
open Wide (Data chan layer panel square)
variable {f : ℕ → ℝ}
open Wide (uniqueAt present signal kept)
open Wide (transition plusDrop minusDrop span_big coord_upper location_nn location_le peak)
open Wide (length smear_lower)
variable {α β : ℝ}
open Spectrum (bits)
open Majority (row)
open Spectrum (Index freq)

def allowance (m : ℕ) (u : ℝ) := u/(512*cycles m+1)

theorem quiet.low (hg : grid n ≠ 1) (hm : m+2≤4*bits n)
    (hu : 0≤u) (hz : 2*u≤cyl n D 1 α β)
    (h : quiet n D (width n m) α β (allowance m u)) (hi : i<height n) :
    u ≤ totalAt n D (width n m) i α β := by
  obtain ⟨hw,_,_,hh⟩ := tuned hg hm
  have hw' : 0<width n m := (Wide.grid_pos n).trans hw
  have he : 32*i/(width n m:ℝ)+1 ≤ 512*(cycles m:ℝ)+1 := by
    rw [add_le_add_iff_right,div_le_iff₀ (by positivity)]
    have ht : (i:ℝ) < 16*(cycles m:ℝ)*width n m := by exact_mod_cast hi.trans hh
    linarith
  have hv : 0≤allowance m u := by unfold allowance;positivity
  have hk := (h.to_field hw' hv i).trans (mul_le_mul_of_nonneg_left he hv)
  rw [allowance,div_mul_cancel₀ _ (by positivity)] at hk
  unfold totalAt
  linarith only [hz,(abs_le.mp ((Complex.abs_re_le_norm _).trans hk)).1]

def positive (n m : ℕ) (α β u : ℝ) :=
  ∀ d ∈ transition (spanT n), 2*u ≤ cyl n d 1 α β ∧
    quiet n d (width n m) α β (allowance m u)

theorem positive.suffices (hn : 40000000<n) (hs : shallow n (2*spanT n))
    (hg : grid n ≠ 1) (hm : laps j+2≤4*bits n) (hv : oriented α β)
    (hu : 0<u) (hj : limit n ≤ 2^j*u) (h : positive n (laps j) α β u) :
    height n*u ≤ 8*((OMA.S_oeis_a262954.a n:ℝ)+LogBound.tau n) := by
  apply tuned_lower hn hs hg hm hv hu hj
  intro d hd a b _ hb
  have := Wide.peak_nn (laps j)
  exact (neg_nonpos.mpr (by positivity)).trans (sum_nonneg fun i hi =>
    sub_nonneg.mpr ((h d hd).2.low hg hm hu.le (h d hd).1 ((mem_Ico.mp hi).2.trans_le hb)))

theorem stationary (hn : 40000000<n) (hf : ¬GoalAt n) (ha : Remaining.admissible n)
    (hg : grid n ≠ 1) (hm : laps j+2≤4*bits n) (hv : oriented α β)
    (hu : 0<u) (hj : limit n ≤ 2^j*u) (hh : 8*(1+LogBound.tau n)<height n*u) :
    ∃ d ∈ transition (spanT n), cyl n d 1 α β < 2*u ∨
      ∃ z ∈ tones d (width n (laps j)),
        allowance (laps j) u < ‖sweep n d (width n (laps j)) α β (freq z)‖ := by
  by_contra! he
  have hp : positive n (laps j) α β u := fun d hd => he d hd
  have hj' := hp.suffices hn (Wide.shallow_of hn hf ha) hg hm hv hu hj
  have h : OMA.S_oeis_a262954.a n ≤ 1 := by
    by_contra! h
    exact hf ⟨fun _ => by omega, fun h' => by omega⟩
  exact hh.not_ge (hj'.trans (by gcongr;exact_mod_cast h))

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}

theorem primitive_total (hd : 0<d) (n : ℕ) :
    ∑ q ∈ d.divisors, primitive n q = ((blocked n d).card:ℤ) := by
  induction d using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    rw [Nat.sum_divisors_prime_pow hp]
    induction k with
    | zero => simp [primitive]
    | succ k ih =>
      rw [sum_range_succ,ih (pow_pos hp.pos _),primitive_pow hp]
      ring
  | coprime a b ha hb hc h₁ h₂ =>
    have hp : 0<a := by omega
    have hq : 0<b := by omega
    rw [divisor_product hc,blocked_mul hp hq hc, Nat.cast_mul,← h₁ hp,← h₂ hq,sum_mul_sum]
    exact sum_congr rfl fun i hi => sum_congr rfl fun j hj =>
      primitive_mul (Nat.Coprime.of_dvd (Nat.mem_divisors.mp hi).1 (Nat.mem_divisors.mp hj).1 hc) _

def stepB (n t : ℕ) := (Local.b n t:ℝ)

theorem step_mul (hc : x.Coprime y) (n : ℕ) :
    stepB n (x*y) = stepB n x * stepB n y := by rw [stepB,b_mul hc];simp [stepB]

theorem step_as (n q : ℕ) :
    stepB n q = kernelL q * (primitive n q:ℝ) := by
  unfold stepB Local.b kernelL char2
  split <;> push_cast <;> ring

theorem step_conv (hd : 0<d) (n : ℕ) :
    ∑ q ∈ d.divisors, stepB n q * kernelL (d/q) =
      kernelL d * (blocked n d).card := by
  have he (q) (hq : q∈d.divisors) : stepB n q * kernelL (d/q) =
      kernelL d * (primitive n q:ℝ) := by
    rw [step_as,mul_right_comm,← Arc.kernel_mul,Nat.mul_div_cancel' (Nat.mem_divisors.mp hq).1]
  rw [sum_congr rfl he,← mul_sum,← Int.cast_sum,primitive_total hd]
  simp

theorem cyl_conv (n D : ℕ) :
    cyl n D 1 0 1 = ∑ q ∈ Icc 1 D,stepB n q * series (D/q) := by
  have he := Arc.hyp_sum D (fun q k => stepB n q * kernelL k)
  simp_rw [← mul_sum] at he
  rw [cyl,show MainWeight.roughSet 2 D=(Icc 1 D).filter (fun d => d%2=1) by
    ext d; rw [Wide.odd_mem,mem_filter,mem_Icc];omega,sum_filter]
  unfold series
  rw [← he]
  refine sum_congr rfl fun d hd => ?_
  rw [step_conv (mem_Icc.mp hd).1,if_pos (one_dvd d)]
  unfold coeffAt kernelL char2
  split <;> ring

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}

def stock (Y : ℕ) := Local.pack (allP Y) (fun _ => 4)
theorem stock_pos (Y : ℕ) : 0<stock Y :=
  Local.pack_pos (fun _ h => (mem_allP.mp h).1) _
theorem stock_dvd (hl : X≤Y) : stock X ∣ stock Y :=
  prod_dvd_prod_of_subset _ _ (fun p => p^4) (fun p hp => mem_allP.mpr
    ⟨(mem_allP.mp hp).1,(mem_allP.mp hp).2.trans hl⟩)

theorem no_five (hs : shallow n D) (hp : p.Prime) (hk : 4≤k) (hd : p^(k+1)≤D) :
    stepB n (p^(k+1))=0 := by
  by_cases he : p=2
  · subst p
    have hh := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega : k+1≠0))
    simp [stepB,Local.b,hh]
  by_cases h : p∣8*n+1
  · have hv (x) (hx : 8*x^4 ≡ 8*n+1 [MOD p^k]) : False :=
      Wide.root_no_four hs (by rwa [← pow_succ]) hp he (dvd_pow_self p (by omega)) h hx
        (pow_dvd_pow p hk)
    have h₁ : blocked n (p^k)=∅ := eq_empty_of_forall_notMem fun x hx => hv x (mem_filter.mp hx).2
    have h₂ : blocked n (p^(k+1))=∅ := eq_empty_of_forall_notMem fun x hx =>
      hv x ((mem_filter.mp hx).2.of_dvd (pow_dvd_pow p (Nat.le_succ k)))
    simp [step_as,primitive_pow hp,h₁,h₂]
  simp [stepB,b_vanish hp he h (show 0<k by omega)]

theorem step_support (hs : shallow n D) (hp : 0<d) (hd : d≤D) (hw : stepB n d ≠ 0) :
    d∣stock D := by
  induction d using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k h =>
    cases k with
    | zero => simp
    | succ k =>
      have hl : p≤D := (Nat.le_self_pow (by omega : k+1≠0) p).trans hd
      have hh : k+1≤4 := by by_contra! he; exact hw (no_five hs h (by omega) hd)
      exact dvd_trans (pow_dvd_pow p hh)
        (dvd_prod_of_mem (fun i => i^4) (mem_allP.mpr ⟨h,hl⟩))
  | coprime x y hx hy hc ih ig =>
    rw [step_mul hc] at hw
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hw
    exact hc.mul_dvd_of_dvd_of_dvd
      (ih (by omega) ((Nat.le_mul_of_pos_right _ (by omega)).trans hd) h₁)
      (ig (by omega) ((Nat.le_mul_of_pos_left _ (by omega)).trans hd) h₂)

def stage (n D Y : ℕ) :=
   ∑ t ∈ (stock Y).divisors, stepB n t * series (D/t)

theorem final_stage (hs : shallow n D) : stage n D D = cyl n D 1 0 1 := by
  rw [stage,cyl_conv]
  let S := (stock D).divisors ∩ Icc 1 D
  apply (sum_subset (show S ⊆ (stock D).divisors from inter_subset_left) ?_).symm.trans
    (sum_subset (show S ⊆ Icc 1 D from inter_subset_right) ?_)
  · intro d hd h
    have hh : D<d := by
      have hl := Nat.pos_of_mem_divisors hd
      by_contra! hv
      exact h (mem_inter.mpr ⟨hd,mem_Icc.mpr ⟨hl,hv⟩⟩)
    simp [series,Nat.div_eq_of_lt hh]
  intro d hd h
  by_cases hw : stepB n d=0
  · rw [hw,zero_mul]
  exact False.elim (h (mem_inter.mpr ⟨Nat.mem_divisors.mpr
    ⟨step_support hs (mem_Icc.mp hd).1 (mem_Icc.mp hd).2 hw,(stock_pos D).ne'⟩,hd⟩))

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}

open ArithmeticFunction (cardFactors cardFactors_apply cardFactors_apply_prime_pow)

theorem prime_small (hp : p.Prime) (n k : ℕ) :
    |stepB n (p^(k+1))| ≤ 8/(p:ℝ) := by
  by_cases h₂ : p=2
  · subst p
    have hh := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega : k+1≠0))
    norm_num [stepB,Local.b,hh]
  have h : ((|Local.b n (p^(k+1))|:ℚ):ℝ) ≤ ((8/(p:ℚ)^(0+1):ℚ):ℝ) :=
    Rat.cast_le.mpr (b_bound hp h₂ n (by omega))
  simpa [stepB] using h

def liftMass (n d : ℕ) := (2:ℝ)^cardFactors d * |stepB n d|

theorem liftMass_le (n d : ℕ) : |stepB n d| ≤ liftMass n d :=
  le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num))

theorem liftMass_as (n d : ℕ) :
    (heavy (primitiveWeight n) d:ℝ) = liftMass n d := by
  simp [heavy,primitiveWeight,liftMass,stepB]

theorem liftMass_prime (hp : p.Prime) (n : ℕ) :
    ∑ i ∈ range (4+1), liftMass n (p^i) ≤ 1+240/(p:ℝ) := by
  have he : liftMass n (p^0)=1 := by simp [liftMass,stepB,cardFactors_apply]
  rw [sum_range_succ',he]
  apply le_trans (b:=(∑ k ∈ range 4, (2:ℝ)^(k+1)*(8/p:ℝ))+1)
  · apply add_le_add_left
    refine sum_le_sum fun k _ => ?_
    rw [liftMass,cardFactors_apply_prime_pow hp]
    exact mul_le_mul_of_nonneg_left (prime_small hp n k) (by positivity)
  norm_num [sum_range_succ];ring_nf
  <;> exact le_rfl

def reserve (Y : ℕ) := (rev (∏ p ∈ allP Y,p))^240
theorem reserve_nn (Y : ℕ) : 0≤reserve Y := by unfold reserve; positivity

theorem rev_prod {S : Finset ℕ} (hs : ∀ p ∈ S,p.Prime) :
    rev (∏ p ∈ S,p) = ∏ p ∈ S,rev p := by
  induction S using Finset.induction_on with
  | empty => simp [rev]
  | @insert p S h ih =>
    have hp := hs p (mem_insert_self ..)
    have ht : ∀ q ∈ S, q.Prime := fun q h => hs _ (mem_insert_of_mem h)
    have hc : p.Coprime (∏ q ∈ S,q) := by
      apply Nat.Coprime.prod_right
      exact fun q hq => (Nat.coprime_primes hp (ht q hq)).mpr (by rintro rfl;contradiction)
    rw [prod_insert h,prod_insert h,rev_mul hc,ih ht]

theorem liftMass_sum (n Y : ℕ) :
    ∑ t ∈ (stock Y).divisors, liftMass n t ≤ reserve Y := by
  have hp (p) (h : p ∈ allP Y) := (mem_allP.mp h).1
  have he := congrArg (fun x : ℚ => (x:ℝ)) (sum_heavy hp (fun _ => 4) (primitiveWeight n))
  push_cast at he
  simp_rw [liftMass_as] at he
  rw [stock,he,reserve,rev_prod hp,← prod_pow]
  refine prod_le_prod (fun p _ => sum_nonneg fun i _ => by unfold liftMass;positivity) ?_
  intro p h
  have hr : 1+1/(p:ℝ) ≤ rev p := by simpa using rev_low (hp p h) (show 0<1 by decide)
  apply (liftMass_prime (hp p h) n).trans
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hr 240)
  have hv := one_add_mul_le_pow (show (-2:ℝ)≤1/p by linarith [show (0:ℝ)≤1/p by positivity]) 240
  norm_num at hv
  simpa [div_eq_mul_inv] using hv

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}

open ArithmeticFunction (cardFactors)
theorem stock_weight (n Y : ℕ) :
    ∑ t ∈ (stock Y).divisors, |stepB n t| ≤ reserve Y :=
  (sum_le_sum fun _ _ => liftMass_le ..).trans (liftMass_sum ..)

theorem series_tail (hz : 0<Z) (hd : 2^s*Z^s≤D) (ht : d∈(stock Z).divisors) :
    |series (D/d)-series D| ≤ 4/(2:ℝ)^s * 2^cardFactors d := by
  have hp := Nat.pos_of_mem_divisors ht
  by_cases h : cardFactors d ≤ s
  · have hh : d≤Z^s := (Local.pack_bound (fun _ h => mem_allP.mp h) ht).trans
      (Nat.pow_le_pow_right hz h)
    have hu : (2:ℝ)^s ≤ ↑(D/d:ℕ)+1 := by
      apply le_add_of_le_of_nonneg _ (by norm_num)
      exact_mod_cast (Nat.le_div_iff_mul_le hp).mpr ((Nat.mul_le_mul_left _ hh).trans hd)
    rw [abs_sub_comm]
    apply (series_diff (Nat.div_le_self D d)).trans
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
    exact div_le_div₀ (by norm_num) (by norm_num) (by positivity) hu
  have hh : (2:ℝ)^s ≤ 2^cardFactors d := pow_le_pow_right₀ (by norm_num) (le_of_not_ge h)
  apply (abs_sub ..).trans
  apply (add_le_add (series_abs _) (series_abs _)).trans
  exact le_trans (by rw [div_mul_cancel₀ _ (by positivity)];norm_num)
    (mul_le_mul_of_nonneg_left hh (show (0:ℝ)≤4/2^s by positivity))

def anchor (n Z : ℕ) := (Local.mass (primitiveWeight n) (allP Z) (fun _ => 4):ℝ)

theorem anchor_eq (n Z : ℕ) : anchor n Z = ∑ d ∈ (stock Z).divisors,stepB n d := by
  have h := congrArg (fun x : ℚ => (x:ℝ)) (sum_b (fun p (h : p ∈ allP Z) =>
    (mem_allP.mp h).1) (fun _ => 4) (primitiveWeight n))
  rw [Rat.cast_sum] at h
  exact h.symm

theorem anchor_pos (n Z : ℕ) : 0 < anchor n Z :=
  Rat.cast_pos.mpr (Local.mass_pos (fun _ h => (mem_allP.mp h).1) _ _)

theorem stage_close (hz : 0<Z) (hd : 2^s*Z^s≤D) (n : ℕ) :
    |stage n D Z-anchor n Z*series D| ≤ 4/(2:ℝ)^s * reserve Z := by
  rw [stage,anchor_eq,sum_mul,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (liftMass_sum n Z) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun d ht => ?_
  rw [← mul_sub,abs_mul,liftMass]
  exact (mul_le_mul_of_nonneg_left (series_tail hz hd ht) (abs_nonneg _)).trans_eq (by ring)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}

theorem stock_update (hp : p.Prime) : stock p = stock (p-1)*p^4 := by
  have he : allP p = insert p (allP (p-1)) := by
    ext q
    simp only [mem_allP,mem_insert]
    by_cases h : q=p
    · subst q;simp [hp]
    have := hp.pos
    simp only [h,false_or]; constructor <;> rintro ⟨hh,hl⟩ <;> exact ⟨hh,by omega⟩
  have h : p∉allP (p-1) := by rw [mem_allP];have := hp.pos;omega
  unfold stock Local.pack
  rw [he,prod_insert h,mul_comm]

theorem stock_coprime (hp : p.Prime) : (stock (p-1)).Coprime (p^4) := by
  unfold stock Local.pack
  apply Nat.Coprime.prod_left
  intro q hq
  obtain ⟨hh,hl⟩ := mem_allP.mp hq
  exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hh hp).mpr (by have := hp.pos;omega))

theorem stock_same (hp : ¬p.Prime) : stock p = stock (p-1) := by
  have he : allP p = allP (p-1) := by
    ext q
    rw [mem_allP,mem_allP]
    have h : q.Prime → q≠p := by rintro h rfl;contradiction
    constructor <;> rintro ⟨hh,hl⟩ <;> exact ⟨hh,by have := h hh;omega⟩
  rw [stock,stock,he]

def partialAt (n D d p : ℕ) :=
  ∑ k ∈ range 4, stepB n (p^(k+1))*series (D/(d*p^(k+1)))

theorem stage_prime (hp : p.Prime) (n D : ℕ) :
    stage n D p - stage n D (p-1) =
      ∑ d ∈ (stock (p-1)).divisors, stepB n d * partialAt n D d p := by
  rw [stage,stage,stock_update hp,divisor_product (stock_coprime hp),← sum_sub_distrib]
  refine sum_congr rfl fun d hd => ?_
  rw [Nat.sum_divisors_prime_pow hp,sum_range_succ',pow_zero,mul_one,add_sub_cancel_right,
    partialAt,mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hc := Nat.Coprime.of_dvd (Nat.mem_divisors.mp hd).1
    (pow_dvd_pow p (show k+1≤4 from mem_range.mp hk)) (stock_coprime hp)
  rw [step_mul hc,mul_assoc]

def recent (Z Y d : ℕ) := {p ∈ Ioc Z Y | p.Prime ∧ d∣stock (p-1)}

theorem stage_one (hp : p≤D) (n : ℕ) :
    stage n D p - stage n D (p-1) =
      ∑ d ∈ (stock D).divisors, stepB n d *
        (if p.Prime ∧ d∣stock (p-1) then partialAt n D d p else 0) := by
  by_cases h : p.Prime
  · have he : (stock (p-1)).divisors =
      (stock D).divisors.filter (fun d => p.Prime ∧ d∣stock (p-1)) := by
      ext d
      simp [mem_filter,Nat.mem_divisors,(stock_pos D).ne',(stock_pos (p-1)).ne',
        h,and_true,true_and]
      exact fun hd => hd.trans (stock_dvd (by omega))
    simp_rw [mul_ite,mul_zero,← sum_filter,stage_prime h,he]
  simp [stage,stock_same h,h]

theorem stage_range (hy : Z≤Y) (hD : Y≤D) (n : ℕ) :
    stage n D Y - stage n D Z =
      ∑ d ∈ (stock D).divisors, stepB n d * ∑ p ∈ recent Z Y d,partialAt n D d p := by
  have h : stage n D Y-stage n D Z = ∑ p ∈ Ioc Z Y, (stage n D p - stage n D (p-1)) := by
    induction Y,hy using Nat.le_induction with
    | base => simp
    | succ y hy ih =>
      rw [sum_Ioc_succ_top hy, Nat.add_sub_cancel,← ih (by omega)]
      ring
  rw [h,sum_congr rfl (fun p hp => stage_one ((mem_Ioc.mp hp).2.trans hD) n),sum_comm]
  exact sum_congr rfl fun d _ => by rw [recent,sum_filter,← mul_sum]

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}

def calm (n Z X : ℕ) (δ : ℝ) := ∀ a b : ℕ, Z≤a → b≤X →
  |∑ p ∈ (Ioc a b).filter Nat.Prime,stepB n p| ≤ δ

theorem calm.nn (hc : calm n Z X δ) : 0≤δ := by
  exact (abs_nonneg _).trans (hc Z X le_rfl le_rfl)

theorem calm.interval (hc : calm n Z X δ) (hu : D≤X) (i d : ℕ) :
    |∑ p ∈ (recent Z D d).filter (fun p => i*(d*p)≤D),stepB n p| ≤ δ := by
  let S := (recent Z D d).filter (fun p => i*(d*p)≤D)
  have hm (p : ℕ) : p∈S ↔ ((Z<p ∧ p≤D) ∧ p.Prime ∧ d∣stock (p-1)) ∧ i*(d*p)≤D := by
    simp only [S,mem_filter,recent,mem_Ioc]
  rcases S.eq_empty_or_nonempty with he|hne
  · change |∑ p ∈ S,stepB n p| ≤ δ
    simpa [he] using hc.nn
  have ha := (hm _).mp (min'_mem S hne)
  have hb := (hm _).mp (max'_mem S hne)
  have hl := ha.1.1.1
  have hr := hb.1.1.2
  have he : S = (Ioc (S.min' hne - 1) (S.max' hne)).filter Nat.Prime := by
    ext p
    conv => rhs; rw [mem_filter,mem_Ioc]
    constructor
    · intro hh
      have := S.min'_le p hh
      exact ⟨⟨by omega,S.le_max' p hh⟩,((hm p).mp hh).1.2.1⟩
    rintro ⟨⟨h₁,h₂⟩,hp⟩
    exact (hm _).mpr ⟨⟨⟨by omega,h₂.trans hr⟩,hp,ha.1.2.2.trans (stock_dvd (by omega))⟩,
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₂)).trans hb.2⟩
  change |∑ p ∈ S,stepB n p| ≤ δ
  rw [he]
  exact hc _ _ (by omega) (hr.trans hu)

theorem series_expand (hd : 0<d) (hp : p.Prime) (D : ℕ) :
    series (D/(d*p)) =
      ∑ i ∈ Icc 1 D,if i*(d*p)≤D then kernelL i else 0 := by
  rw [series,← sum_filter]
  congr 1
  ext i
  have h := Nat.div_le_self D (d*p)
  simp only [mem_Icc,mem_filter,← Nat.le_div_iff_mul_le (Nat.mul_pos hd hp.pos)]
  omega

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}

open Mesh (har har_eq)
theorem calm.first (hc : calm n Z X δ) (hu : D≤X) (hd : 0<d) :
    |∑ p ∈ recent Z D d,stepB n p * series (D/(d*p))| ≤ δ * har D := by
  have he : (∑ p ∈ recent Z D d,stepB n p * series (D/(d*p))) =
      ∑ i ∈ Icc 1 D,(∑ p ∈ (recent Z D d).filter (fun p => i*(d*p)≤D),
        stepB n p) * kernelL i := by
    simp_rw [sum_filter,sum_mul]
    rw [sum_comm (s:=Icc 1 D)]
    refine sum_congr rfl fun p hp => ?_
    rw [series_expand hd (mem_filter.mp hp).2.1,mul_sum]
    exact sum_congr rfl fun i _ => by split <;> simp
  rw [he,har_eq,mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,kernelL,abs_div,abs_of_nonneg (show (0:ℝ) ≤ i by positivity)]
  exact mul_le_mul (hc.interval hu i d)
    (div_le_div_of_nonneg_right (Arc.char_abs i) (by positivity)) (by positivity) hc.nn

theorem repeated_zero (hp : p.Prime) (hq : ¬p∣8*n+1) (hk : 0<k) :
    stepB n (p^(k+1)) = 0 := by
  by_cases h₂ : p=2
  · subst p
    have hh := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega : k+1≠0))
    norm_num [stepB,Local.b,hh]
  rw [stepB,Local.b_vanish hp h₂ hq hk,Rat.cast_zero]

theorem repeated_le (hp : p.Prime) (hz : 0<Z) (hl : Z<p) (n D d : ℕ) :
    |partialAt n D d p - stepB n p * series (D/(d*p))| ≤ 48/Z := by
  rw [partialAt,sum_range_succ',Nat.zero_add,pow_one,add_sub_cancel_right]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ _k ∈ range 3, 8/(Z:ℝ)*2)
  · refine sum_le_sum fun i _ => ?_
    rw [abs_mul]
    exact mul_le_mul ((prime_small hp _ _).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hl.le)))
      (series_abs _) (abs_nonneg _) (by positivity)
  simp only [sum_const,card_range,nsmul_eq_mul]
  norm_num
  exact le_of_eq (by ring)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}

theorem no_repeats (hp : p.Prime) (hq : ¬p∣8*n+1) (D d : ℕ) :
    partialAt n D d p = stepB n p * series (D/(d*p)) := by
  rw [partialAt,sum_range_succ',Nat.zero_add,pow_one]
  have hh : (∑ i ∈ range 3, stepB n (p ^ (i + 1 + 1)) * series (D / (d * p ^ (i + 1 + 1)))) = 0 :=
    sum_eq_zero fun i _ => by rw [repeated_zero hp hq (Nat.succ_pos _),zero_mul]
  rw [hh,zero_add]

theorem repetitions (hz : 0<Z) (n D d : ℕ) :
    |(∑ p ∈ recent Z D d,partialAt n D d p) -
      ∑ p ∈ recent Z D d,stepB n p * series (D/(d*p))| ≤ (bits n+3:ℝ)*(48/Z) := by
  let f := fun p => partialAt n D d p - stepB n p * series (D/(d*p))
  let S := (recent Z D d).filter (fun p => p∣8*n+1)
  have hs : S ⊆ (8*n+1).primeFactors := by
    intro p hp
    obtain ⟨hp,hq⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2.1,hq,by omega⟩
  have hc : (S.card:ℝ)≤bits n+3 := by
    have hb := Majority.precision n
    exact_mod_cast (card_le_card hs).trans (Typical.size_factors (by omega : n<2^(bits n)))
  have he : ∑ p ∈ recent Z D d,f p = ∑ p ∈ S,f p := by
    symm
    apply sum_subset (filter_subset _ _)
    intro p hp hh
    have hq : ¬p∣8*n+1 := fun h => hh (mem_filter.mpr ⟨hp,h⟩)
    exact sub_eq_zero.mpr (no_repeats (mem_filter.mp hp).2.1 hq _ _)
  rw [← sum_sub_distrib]
  change |∑ p ∈ recent Z D d,f p| ≤ _
  rw [he]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b := ∑ _p ∈ S, (48:ℝ)/Z)
  · refine sum_le_sum fun p hp => ?_
    have hh := mem_filter.mp (mem_filter.mp hp).1
    exact repeated_le hh.2.1 hz (mem_Ioc.mp hh.1).1 _ _ _
  rw [sum_const,nsmul_eq_mul]
  gcongr

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}

open Mesh (har har_mono)
def changeCost (n Z X : ℕ) (δ : ℝ) := δ * har X + (bits n+3:ℝ)*(48/Z)

theorem calm.single (hc : calm n Z X δ) (hz : 0<Z) (hu : D≤X) (hd : 0<d) :
    |∑ p ∈ recent Z D d,partialAt n D d p| ≤ changeCost n Z X δ := by
  have h := repetitions hz n D d
  have h₁ := hc.first hu hd
  have h₂ := mul_le_mul_of_nonneg_left (har_mono hu) hc.nn
  unfold changeCost
  rw [abs_le] at h h₁ ⊢
  constructor <;> linarith only [h,h₁,h₂]

theorem calm.change (hc : calm n Z X δ) (hz : 0<Z) (hl : Z≤D) (hu : D≤X) :
    |stage n D D - stage n D Z| ≤ reserve D * changeCost n Z X δ := by
  have h : 0 ≤ changeCost n Z X δ := (abs_nonneg _).trans (hc.single hz hu (d:=1) (by decide))
  rw [stage_range hl le_rfl n]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (stock_weight n D) h)
  rw [sum_mul]
  refine sum_le_sum fun d hd => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hc.single hz hu (Nat.pos_of_mem_divisors hd)) (by positivity)

theorem calm.predict (hc : calm n Z X δ) (hs : shallow n X)
    (hz : 0<Z) (hl : Z≤D) (hu : D≤X) (hd : 2^s*Z^s≤D) :
    anchor n Z/2 - 4/(2:ℝ)^s * reserve Z - reserve D * changeCost n Z X δ ≤ cyl n D 1 0 1 := by
  have he := (abs_le.mp (hc.change hz hl hu)).1
  rw [final_stage (fun p hp h => hs p hp (h.trans hu))] at he
  have ha := mul_le_mul_of_nonneg_left (series_pos (show 1≤D from hz.trans_le hl))
    (anchor_pos n Z).le
  linarith only [he,ha,(abs_le.mp (stage_close hz hd n)).1]

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}

theorem primorial_log (Y : ℕ) : Real.log (∏ p ∈ allP Y,(p:ℝ)) ≤ ((Y^2:ℕ):ℝ) := by
  have hp (p : ℕ) (h : p ∈ allP Y) : (0:ℝ)<p := by exact_mod_cast (mem_allP.mp h).1.pos
  have hs : (allP Y).card ≤ Y := by
    apply (card_le_card (show allP Y ⊆ Icc 1 Y from filter_subset _ _)).trans
    rw [Nat.card_Icc];omega
  rw [Real.log_prod (fun p h => (hp p h).ne')]
  apply le_trans (b:=∑ _p ∈ allP Y,(Y:ℝ)) (sum_le_sum fun p h =>
    (Real.log_le_self (hp p h).le).trans (by exact_mod_cast (mem_allP.mp h).2))
  rw [sum_const,nsmul_eq_mul,Nat.cast_pow,sq]
  gcongr

def capRev (k : ℕ) := (8*(k:ℝ)+54)^240

theorem reserve_le (hy : 0<Y) (hk : Y≤2^k) : reserve Y ≤ capRev k := by
  have hm : 0<∏ p ∈ allP Y,p := prod_pos fun p h => (mem_allP.mp h).1.pos
  have hl : Real.log (↑(∏ p ∈ allP Y,p):ℝ) ≤ ((Y^2:ℕ):ℝ) := by
    rw [Nat.cast_prod]
    exact primorial_log Y
  have hh := Real.log_le_log (by positivity : (0:ℝ)<Y) (show (Y:ℝ)≤2^k by exact_mod_cast hk)
  have he : 2*(Real.log (↑(Y^2:ℕ):ℝ)+8) ≤ Real.log (2^(4*k+26)) := by
    rw [Real.log_pow] at hh
    rw [Nat.cast_pow,Real.log_pow,Real.log_pow]
    push_cast
    linarith only [hh,Real.log_two_gt_d9]
  apply pow_le_pow_left₀ (rev_nn _) ((rev_core hm (by positivity) hl he).trans _)
  push_cast
  linarith

def seed (Z : ℕ) := Real.exp (-558 - 1.5*Real.log (Real.log Z))
theorem seed_le (hz : 2≤Z) (n : ℕ) : seed Z ≤ anchor n Z := by
  have h := Real.exp_le_exp.mpr (Typical.small_prod hz (fun _ => 4) n)
  unfold anchor at *
  exact h.trans_eq (Real.exp_log (anchor_pos _ _))

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}

open Mesh (har har_mono har_pow)
def budgetOK (n Z k s : ℕ) (δ u : ℝ) :=
  2*u + capRev k * (4/(2:ℝ)^s + (δ*(k+1) + (bits n+3)*(48/Z))) ≤ seed Z/2

theorem calm.predictCap (hc : calm n Z X δ) (hs : shallow n D)
    (hz : 2≤Z) (hl : Z≤D) (hu : D≤X) (hk : X≤2^k) (hd : 2^s*Z^s≤D)
    (hb : budgetOK n Z k s δ u) : 2*u≤cyl n D 1 0 1 := by
  have hc' : calm n Z D δ := fun a b ha hb => hc a b ha (hb.trans hu)
  have hp := hc'.predict hs (by omega) hl le_rfl hd
  have hr := reserve_le (by omega : 0<Z) (hl.trans (hu.trans hk))
  have hr' := reserve_le (by omega : 0<D) (hu.trans hk)
  have hd' : 0≤changeCost n Z D δ :=
    (abs_nonneg _).trans (hc'.single (by omega) le_rfl (by decide : 0<1))
  have ha : changeCost n Z D δ ≤ δ*(k+1)+(bits n+3:ℝ)*(48/Z) := by
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      ((har_mono (hu.trans hk)).trans (har_pow k)) hc.nn) _
  have hv := mul_le_mul hr' ha hd' ((reserve_nn _).trans hr')
  have hw := mul_le_mul_of_nonneg_left hr (show (0:ℝ)≤4/2^s by positivity)
  unfold budgetOK at hb
  linarith only [hb,hp,hv,hw,seed_le hz n]

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}

open Wide (height grid transition start)
open Majority (spanT)
open Spectrum (freq)
def burst (n j : ℕ) (u : ℝ) :=
  ∃ d ∈ transition (spanT n), ∃ z ∈ tones d (width n (laps j)),
    allowance (laps j) u < ‖sweep n d (width n (laps j)) 0 1 (freq z)‖

def test (n Z X k s j : ℕ) (δ u : ℝ) :=
  2≤Z ∧ Z ≤ start (spanT n) 1 ∧ 2^s*Z^s ≤ start (spanT n) 1 ∧
  2*spanT n≤X ∧ X≤2^k ∧ budgetOK n Z k s δ u ∧
  grid n ≠ 1 ∧ laps j+2≤4*bits n ∧ 0<u ∧ limit n≤2^j*u ∧ 8*(1+LogBound.tau n)<height n*u

theorem drift_test (hn : 40000000<n) (hf : ¬GoalAt n) (ha : Remaining.admissible n)
    (ht : test n Z X k s j δ u) : ¬calm n Z X δ ∨ burst n j u := by
  obtain ⟨hz,hl,hd,hx,hk,hb,hg,hm,hu,hj,hh⟩ := ht
  by_cases hc : calm n Z X δ
  · right
    obtain ⟨d,hD,he⟩ := stationary hn hf ha hg hm (show oriented 0 1 by norm_num [oriented]) hu hj hh
    refine ⟨d,hD,he.resolve_left ?_⟩
    obtain ⟨lo,up⟩ := mem_Icc.mp hD
    have hs : shallow n d := fun p hp h => Wide.shallow_of hn hf ha p hp (h.trans up)
    exact (hc.predictCap hs hz (hl.trans lo) (up.trans hx) hk (hd.trans lo) hb).not_gt
  exact .inl hc

def stressed (n : ℕ) := ∀ Z X k s j δ u, test n Z X k s j δ u → ¬calm n Z X δ ∨ burst n j u

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}

structure LargeAt (n w : ℕ) : Prop where
  wide : 64 ≤ w
  low : 2^30*w^2 ≤ bits n
  high : bits n ≤ 2^w

def rankBits (n : ℕ) := Nat.log 2 (bits n)+1
theorem square_floor (hw : 64≤w) : 2^30*w^2 ≤ 2^(w-1) := by
  induction w,hw using Nat.le_induction with
  | base => decide
  | succ w hw ih =>
    rw [Nat.add_sub_cancel,show (2:ℕ)^w = 2^(w-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    exact le_trans (by nlinarith : 2^30*(w+1)^2 ≤ 2^30*w^2*2) (Nat.mul_le_mul_right _ ih)

theorem make_large (hw : 64≤rankBits n) : LargeAt n (rankBits n) :=
  ⟨hw,(square_floor hw).trans (Nat.pow_log_le_self _ (Nat.succ_pos _).ne'),
    (Nat.lt_pow_succ_log_self (by decide) _).le⟩

theorem LargeAt.linear (g : LargeAt n w) : 2^30*w ≤ bits n := by
  exact (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) w)).trans g.low

theorem bits_low (n : ℕ) : 2^(bits n - 1) ≤ 8*n+1 := Nat.pow_log_le_self _ (by omega)

theorem LargeAt.big (g : LargeAt n w) : 40000000<n := by
  have hl := g.linear
  have hw := g.wide
  have h := (Nat.pow_le_pow_right (by decide : 0<2) (show 30≤bits n-1 by omega)).trans
    (bits_low n)
  omega

theorem LargeAt.lower (g : LargeAt n w) : 2^(bits n) ≤ 32*n := by
  have h := bits_low n
  have := g.big
  unfold bits at *
  rw [Nat.add_sub_cancel] at h
  rw [pow_succ]
  omega

theorem LargeAt.grid (g : LargeAt n w) : Wide.grid n ≠ 1 := by
  intro he
  have hl := g.linear
  have hw := g.wide
  have h := Wide.grid_large n
  rw [he,mul_one] at h
  have hz : 3072*bits n ≤ 2^(12+w) := by
    rw [pow_add]
    exact Nat.mul_le_mul (by decide) g.high
  have hu := (Nat.mul_lt_mul_of_pos_left (h.trans_le (Nat.pow_le_pow_left hz 4))
    (show 0<32 by decide))
  rw [show (32:ℕ)=2^5 by decide,← pow_mul,← pow_add] at hu
  exact (g.lower.trans_lt hu).not_ge (Nat.pow_le_pow_right (by decide) (by omega))

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}

def zone (w : ℕ) := 2^(65536*w)
def scaleUp (w : ℕ) := seed (zone w)/8
def slack (w : ℕ) : ℝ := 1/2^(400*w)

theorem LargeAt.zone (g : LargeAt n w) : 2 ≤ Window.zone w := by
  have := g.wide
  exact Nat.le_self_pow (by omega : 65536*w≠0) _

theorem LargeAt.cut (g : LargeAt n w) :
    2^(400*w)*(Window.zone w)^(400*w) ≤ start (spanT n) 1 := by
  let v := 400*w+65536*w*(400*w)
  have hw := g.wide
  have h₁ : (v+2)*2 ≤ bits n-1 := by
    have h := g.low
    unfold v
    have h' : (400*w+65536*w*(400*w)+2)*2+1 ≤ bits n := by nlinarith
    omega
  have h₂ := (Nat.pow_le_pow_right (by decide : 0<2) h₁).trans (bits_low n)
  have h₃ : 2^(v+2) ≤ spanT n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [← pow_mul]
    exact h₂.trans (Nat.sqrt_lt'.mp (Nat.lt_succ_self (8*n+1).sqrt)).le
  rw [Window.zone,← pow_mul,← pow_add]
  change 2^v ≤ _
  rw [pow_add] at h₃
  have hp : 0 < 2^v := by positivity
  unfold start
  omega

theorem LargeAt.zone_start (g : LargeAt n w) : Window.zone w ≤ start (spanT n) 1 := by
  have := g.wide
  exact (Nat.le_self_pow (by omega : 400*w≠0) _).trans
    ((Nat.le_mul_of_pos_left _ (by positivity)).trans g.cut)

theorem LargeAt.top (g : LargeAt n w) : 2*spanT n ≤ 2^(bits n+1) := by
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ ((Majority.span_upper g.big).trans (Majority.precision _))

theorem seed_floor (hw : 64≤w) : 1/(2:ℝ)^(20*w) ≤ scaleUp w := by
  have hv : (1:ℝ)<zone w := by
    exact_mod_cast (Nat.le_self_pow (by omega : 65536*w≠0) 2 : 1<zone w)
  have hl : Real.log (zone w) ≤ 2^(16+w) := by
    rw [zone,Nat.cast_pow,Real.log_pow,pow_add]
    push_cast
    have ht : (w:ℝ)≤2^w := by exact_mod_cast (Nat.lt_two_pow_self (n:=w)).le
    have h := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (show (0:ℝ)≤65536*w by positivity)
    linarith
  have hh := Real.log_le_log (Real.log_pos hv) hl
  rw [Real.log_pow] at hh
  push_cast at hh
  rw [scaleUp,seed,le_div_iff₀ (by norm_num),← Real.log_le_iff_le_exp (by positivity),
    Real.log_mul (by positivity) (by norm_num),Real.log_div (by norm_num) (by positivity),
    Real.log_one,Real.log_pow,show (8:ℝ)=2^3 by norm_num,Real.log_pow]
  push_cast
  have h : (64:ℝ)≤w := by exact_mod_cast hw
  nlinarith only [hh,Real.log_two_gt_d9,Real.log_two_lt_d9,
    mul_le_mul_of_nonneg_right h (Real.log_pos (by norm_num : (1:ℝ)<2)).le]

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}

theorem LargeAt.cap (g : LargeAt n w) :
    capRev (bits n+1) ≤ (2:ℝ)^(260*w) := by
  have hw := g.wide
  have hh : 8*(bits n+1)+54 ≤ 2^(w+4) := by
    have := g.high
    have h : 8 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤w by omega)
    rw [pow_add];omega
  have he : 8*↑(bits n+1:ℕ)+54 ≤ (2:ℝ)^(w+4) := by exact_mod_cast hh
  exact (pow_le_pow_left₀ (by positivity) he 240).trans (by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega))

theorem LargeAt.bracket (g : LargeAt n w) :
    (4/(2:ℝ)^(400*w) + (slack w*(↑(bits n+1:ℕ)+1) + (bits n+3:ℝ)*(48/Window.zone w)))
      ≤ 2^(10*w)/2^(400*w) := by
  have hh : (2:ℝ)^(400*w) ≤ Window.zone w := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 400*w≤65536*w))
  have h : 4+((bits n+1+1)+(bits n+3)*48) ≤ 2^(10*w) := by
    have hw := g.wide
    have := g.high
    have hp : 4 ≤ 2^w := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤w by omega)
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0<2) (by omega : w+7≤10*w))
    rw [pow_add];omega
  apply le_trans (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) hh) (by positivity))))
  rw [slack,div_mul_eq_mul_div,← mul_div_assoc,← add_div,← add_div,one_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast h

theorem LargeAt.budget (g : LargeAt n w) :
    budgetOK n (Window.zone w) (bits n+1) (400*w) (slack w) (scaleUp w) := by
  have h := mul_le_mul g.cap g.bracket (by unfold slack;positivity) (by positivity)
  conv at h => rhs; rw [← mul_div_assoc,← pow_add]
  have he : (2:ℝ)^(260*w+10*w)/2^(400*w) ≤ scaleUp w := by
    apply le_trans _ (seed_floor g.wide)
    rw [div_le_div_iff₀ (by positivity) (by positivity),← pow_add,one_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  unfold budgetOK
  have hp : 0 ≤ scaleUp w := (by positivity : (0:ℝ)≤1/2^(20*w)).trans (seed_floor g.wide)
  have := h.trans he
  unfold scaleUp at *
  linarith

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}

theorem LargeAt.price (g : LargeAt n w) : limit n ≤ (2:ℝ)^(40*w) := by
  have hw := g.wide
  have hb := g.high
  have hx : (bits n:ℝ) ≤ 2^w := by exact_mod_cast hb
  have ht : 4*(Nat.log 2 (bits n):ℝ)+54 ≤ 2^(w+6) := by
    have h : 4*Nat.log 2 (bits n)+54 ≤ 2^(w+6) := by
      rw [pow_add]
      have h₁ := Nat.log_le_self 2 (bits n)
      have h₂ : 0<2^w := by positivity
      omega
    exact_mod_cast h
  have hy : (bits n:ℝ)+2 ≤ 2^(w+6) := by
    have h : bits n+2 ≤ 2^(w+6) := by
      rw [pow_add]
      have h₂ : 0<2^w := by positivity
      omega
    exact_mod_cast h
  rw [limit,cost]
  calc
    _ ≤ (2:ℝ)^70*((2^(w+6))^14*(2^(w+6))^8)*(2^16*2^w) := by gcongr <;> norm_num
    _ ≤ _ := by
      simp only [← pow_mul,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem LargeAt.threshold (g : LargeAt n w) : limit n ≤ (2:ℝ)^(64*w)*scaleUp w := by
  apply g.price.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (seed_floor g.wide) (by positivity))
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem LargeAt.hgt (g : LargeAt n w) : n < (3*height n)^4 := by
  apply (Wide.grid_large n).trans_le
  apply Nat.pow_le_pow_left
  rw [show 3072*bits n*Wide.grid n = 3*(1024*bits n*Wide.grid n) by ring]
  exact Nat.mul_le_mul_left _ (Wide.grid_bound g.grid)

theorem LargeAt.spare (g : LargeAt n w) : 2^(6200+160*w)<n := by
  have hl := g.linear
  have hw := g.wide
  apply Nat.lt_of_mul_lt_mul_left (a:=32)
  apply lt_of_lt_of_le _ g.lower
  rw [show (32:ℕ)=2^5 by decide,← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}

theorem LargeAt.tauSmall (g : LargeAt n w) :
    8*(1+n.divisors.card)*2^(20*w) < height n := by
  have hn : 0<n := (show 0<40000000 by decide).trans g.big
  have ht : 0<n.divisors.card :=
    Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=3)
  have h : 3*(8*(1+n.divisors.card)*2^(20*w)) ≤ 2^(6+20*w)*n.divisors.card := by
    rw [pow_add,← mul_assoc 3,mul_right_comm (2^6)]
    exact Nat.mul_le_mul_right _ (by omega)
  apply h.trans_lt
  apply (Nat.pow_lt_pow_iff_left (by decide : 8≠0)).mp
  rw [mul_pow,← pow_mul]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Mesh.tau_bound (by decide : 0<8) n))
  rw [show Mesh.tax 8 = 2^6144 by
        change ((2^3:ℕ)^8)^256 = _
        rw [← pow_mul,← pow_mul],← mul_assoc,← pow_add]
  have hq := (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : (6+20*w)*8+6144≤6200+160*w)).trans_lt g.spare
  have hh := Nat.mul_lt_mul_of_pos_right hq hn
  apply hh.trans
  rw [← sq,show (8:ℕ)=4*2 by decide,pow_mul]
  exact Nat.pow_lt_pow_left g.hgt (by decide)

theorem LargeAt.ready (g : LargeAt n w) :
    test n (Window.zone w) (2^(bits n+1)) (bits n+1) (400*w) (64*w) (slack w) (scaleUp w) := by
  have hw := g.wide
  have hl := g.linear
  have hu := seed_floor hw
  refine ⟨g.zone,g.zone_start,g.cut,g.top,le_rfl,g.budget,g.grid,by unfold laps;omega,
    lt_of_lt_of_le (by positivity) hu,g.threshold,?_⟩
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [← mul_div_assoc,mul_one,lt_div_iff₀ (by positivity),LogBound.tau]
  exact_mod_cast g.tauSmall

theorem LargeAt.force (g : LargeAt n w) (hf : ¬GoalAt n) (ha : Remaining.admissible n) :
    ¬calm n (Window.zone w) (2^(bits n+1)) (slack w) ∨ burst n (64*w) (scaleUp w) :=
  drift_test g.big hf ha g.ready

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}

def endB (b : ℕ) := b/2+3
theorem top_half (n : ℕ) : 2*spanT n ≤ 2^endB (bits n) := by
  have h : (8*n+1).sqrt ≤ 2^(bits n/2+1) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [← pow_mul]
    exact (Nat.le_sqrt'.mp le_rfl).trans ((Majority.precision n).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have hp : 0<2^(bits n/2+1) := by positivity
  rw [endB,show bits n/2+3 = (bits n/2+1)+2 by omega,pow_add,spanT]
  omega

theorem test.smaller (ht : test n Z X k s j δ u) (hx : Y≤X) (hy : 2*spanT n≤Y) :
    test n Z Y k s j δ u := by
  obtain ⟨a,b,c,_,d,e⟩ := ht
  exact ⟨a,b,c,hy,hx.trans d,e⟩

theorem LargeAt.readyHalf (g : LargeAt n w) :
    test n (Window.zone w) (2^endB (bits n)) (bits n+1) (400*w) (64*w) (slack w) (scaleUp w) := by
  apply g.ready.smaller _ (top_half n)
  have := g.linear
  have := g.wide
  exact Nat.pow_le_pow_right (by decide) (by unfold endB;omega)

def part (a b : ℕ) := (Ioc a b).filter Nat.Prime

theorem part_mem : p∈part a b ↔ (a<p ∧ p≤b) ∧ p.Prime := by
  simp only [part,mem_filter,mem_Ioc]

theorem part_primes (ha : 2≤a) (hb : b≤Q) : part a b ⊆ primesTo Q := by
  intro p hp
  obtain ⟨⟨hl,hr⟩,hh⟩ := part_mem.mp hp
  exact mem_primesTo.mpr ⟨hr.trans hb,hh,by omega⟩

theorem part_drift (ha : 2≤a) (b n : ℕ) : ∑ p ∈ part a b,stepB n p = drift (part a b) n :=
  sum_congr rfl fun _ hp => tilt_eq (part_primes ha le_rfl hp) _

theorem part_add (ha : a≤d) (hb : d≤b) (n : ℕ) :
    drift (part a b) n = drift (part a d) n + drift (part d b) n := by
  have he : part a b = part a d ∪ part d b := by
    ext p
    simp only [part_mem,mem_union]
    by_cases h : p.Prime <;> simp [h] <;> omega
  have hd : Disjoint (part a d) (part d b) := by
    rw [disjoint_left]
    intro p hp hq
    exact (part_mem.mp hq).1.1.not_ge (part_mem.mp hp).1.2
  rw [he,drift,sum_union hd,drift,drift]

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}

def markAt (B P l : ℕ) := P+l*(P/B)
def regular (B P n : ℕ) := ∀ l≤B, |drift (part P (markAt B P l)) n| < 1/(B:ℝ)

theorem drift_short (hp : 2≤P) (ha : P≤a) (hb : b-a≤P/B) (hB : 0<B) (n : ℕ) :
    |drift (part a b) n| ≤ 4/(B:ℝ) := by
  have hv : 0<P := by omega
  have hc : (part a b).card*B ≤ P := by
    apply le_trans _ (Nat.div_mul_le_self P B)
    exact Nat.mul_le_mul_right _ ((card_le_card (show part a b ⊆ Ioc a b from
      filter_subset _ _)).trans (by rwa [Nat.card_Ioc]))
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ _p ∈ part a b,(4:ℝ)/P)
  · refine sum_le_sum fun p h => ?_
    have hh := (part_mem.mp h).1.1
    exact (tilt_le (part_primes (hp.trans ha) le_rfl h) n).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast ha.trans hh.le))
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh : ((part a b).card:ℝ)*B≤P := by exact_mod_cast hc
  linarith

theorem mark_close (hB : 0<B) (hp : 0<P) (hd : B∣P) (ha : P≤a) (hb : a≤2*P) :
    ∃ l≤B, markAt B P l ≤ a ∧ a-markAt B P l ≤ P/B := by
  have hh : 0 < P/B := Nat.div_pos (Nat.le_of_dvd hp hd) hB
  let l := (a-P)/(P/B)
  have ht := Nat.div_mul_le_self (a-P) (P/B)
  have hu := Nat.lt_mul_div_succ (a-P) hh
  refine ⟨l,?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hh
    rw [Nat.mul_div_cancel' hd]
    exact ht.trans (by omega)
  · unfold markAt l;omega
  · rw [mul_add,mul_one,mul_comm (P/B)] at hu
    unfold markAt l;omega

theorem regular.prefix (h : regular B P n) (hB : 0<B) (hp : 2≤P) (hd : B∣P)
    (ha : P≤a) (hb : a≤2*P) : |drift (part P a) n| ≤ 5/(B:ℝ) := by
  obtain ⟨l,hl,h₁,h₂⟩ := mark_close hB (by omega) hd ha hb
  have hm : P ≤ markAt B P l := Nat.le_add_right .. 
  rw [part_add hm h₁]
  apply (abs_add_le ..).trans
  exact (add_le_add (h l hl).le (drift_short hp hm h₂ hB n)).trans_eq (by ring)

theorem regular.interval (h : regular B P n) (hB : 0<B) (hp : 2≤P) (hd : B∣P)
    (ha : P≤a) (hab : a≤b) (hb : b≤2*P) : |drift (part a b) n| ≤ 10/(B:ℝ) := by
  rw [eq_sub_of_add_eq' (part_add ha hab n).symm]
  exact (abs_sub ..).trans ((add_le_add (h.prefix hB hp hd (ha.trans hab) hb)
    (h.prefix hB hp hd ha (hab.trans hb))).trans_eq (by ring))

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}

theorem across (hi : i≤K) (hB : 0<B) (hp : 2≤2^i) (hd : B∣2^i)
    (hr : ∀ j ∈ Ico i K, regular B (2^j) n) (ha : 2^i≤a) (hb : b≤2^K) (hab : a≤b) :
    |drift (part a b) n| ≤ (K:ℝ)*(10/B) := by
  induction K,hi using Nat.le_induction generalizing b with
  | base =>
    have he : b=a := by omega
    simp [he,drift,part]
    positivity
  | succ K hk ih =>
    have ht := hr K (mem_Ico.mpr ⟨hk,K.lt_succ_self⟩)
    have h₁ := hp.trans (Nat.pow_le_pow_right (by decide) hk)
    have h₂ := hd.trans (pow_dvd_pow 2 hk)
    have hsub : ∀ j ∈ Ico i K, regular B (2^j) n := (fun j hj => hr j (mem_Ico.mpr
      ⟨(mem_Ico.mp hj).1,(mem_Ico.mp hj).2.trans K.lt_succ_self⟩))
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [pow_succ'] at hb
    rcases le_total b (2^K) with h|h
    · exact (ih hsub h hab).trans (le_add_of_nonneg_right (by positivity))
    rcases le_total (2^K) a with he|he
    · exact (ht.interval hB h₁ h₂ he hab hb).trans (le_add_of_nonneg_left (by positivity))
    rw [part_add he h]
    exact (abs_add_le ..).trans (add_le_add (ih hsub le_rfl he) (ht.interval hB h₁ h₂ le_rfl h hb))

theorem from_regular (hi : i≤K) (hB : 0<B) (hp : 2≤2^i) (hd : B∣2^i)
    (hr : ∀ j ∈ Ico i K, regular B (2^j) n) (ht : (K:ℝ)*(10/B) ≤ δ) :
    calm n (2^i) (2^K) δ := by
  intro a b ha hb
  rcases le_or_gt a b with hab|hab
  · rw [show (Ioc a b).filter Nat.Prime = part a b from rfl, part_drift (hp.trans ha)]
    exact (across hi hB hp hd hr ha hb hab).trans ht
  simp only [Ioc_eq_empty_of_le hab.le,filter_empty,sum_empty,abs_zero]
  exact le_trans (by positivity) ht

def meshSize (w : ℕ) := 2^(404*w)

theorem mesh_slack (hw : 64≤w) (hb : b≤2^w) (hk : K≤b) : (K:ℝ)*(10/meshSize w) ≤ slack w := by
  have hh : K*10 ≤ 2^(4*w) := by
    apply le_trans (Nat.mul_le_mul (hk.trans hb) (by decide : 10≤2^4))
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [slack,meshSize,Nat.cast_pow,Nat.cast_ofNat,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (Nat.mul_le_mul_right (2^(400*w)) hh).trans (by rw [← pow_add];ring_nf;exact le_rfl)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}

def momentOrder (b j : ℕ) := b/(3*(j+1))+1
def momentSize (b j : ℕ) := max b (2*(j+1)*momentOrder b j)
def driftExp (b : ℕ) := 17*b/25

theorem order_bounds (hb : 18≤b) (hj : j<endB b) :
    b ≤ 3*((j+1)*momentOrder b j) ∧ 3*((j+1)*momentOrder b j) ≤ 2*b := by
  have hh := Nat.lt_mul_div_succ b (show 0<3*(j+1) by omega)
  have he := Nat.mul_div_le b (3*(j+1))
  rw [momentOrder,← mul_assoc]
  refine ⟨hh.le,?_⟩
  by_cases h : 3*(j+1)≤b
  · rw [mul_add,mul_one];omega
  rw [Nat.div_eq_of_lt (by omega : b<3*(j+1)),zero_add,mul_one]
  unfold endB at hj
  omega

theorem size_exponent (hb : 18≤b) (hw : 64≤w) (hl : 65536*w≤j) (hj : j<endB b) :
    momentSize b j + (6+404*w*3)*momentOrder b j ≤ j*momentOrder b j + driftExp b := by
  obtain ⟨h₀,h₁⟩ := order_bounds hb hj
  have hs := Nat.mul_le_mul_right (momentOrder b j)
    (by omega : 50*(7+404*w*3) ≤ j+1)
  rw [← mul_assoc 3, mul_assoc 3] at h₀ h₁
  rw [mul_assoc,show 7+404*w*3=1+(6+404*w*3) by omega,add_mul,one_mul,add_mul j 1,one_mul] at hs
  rw [add_mul,one_mul] at h₀ h₁
  rw [momentSize,mul_assoc,add_mul,one_mul,driftExp]
  omega

theorem order_mesh (hb : b≤2^w) (hw : 64≤w) (j : ℕ) : momentOrder b j ≤ meshSize w := by
  apply le_trans (b:=2^(w+1))
  · unfold momentOrder
    rw [pow_succ]
    have := Nat.div_le_self b (3*(j+1))
    have h : 0<2^w := by positivity
    omega
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem extend_grid (b j : ℕ) :
    RootMoment.Grid (2^(j+1)) (2^momentSize b j) (2*momentOrder b j) := by
  refine ⟨by positivity,?_⟩
  rw [← pow_mul,← mul_assoc,mul_comm (j+1) 2]
  exact Nat.pow_le_pow_right (by decide) (le_max_right ..)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}

def flagged (b w j l : ℕ) :=
  (range (2^b)).filter fun n =>
    1/(meshSize w:ℝ) ≤ |drift (part (2^j) (markAt (meshSize w) (2^j) l)) n|

theorem flag_bound (hb : 18≤b) (hw : 64≤w) (hu : b≤2^w)
    (hl : 65536*w≤j) (hj : j<endB b) (hm : l ≤ meshSize w) :
    (flagged b w j l).card ≤ 64*2^driftExp b := by
  let M := markAt (meshSize w) (2^j) l
  let S := part (2^j) M
  have hp : 2≤2^j := Nat.le_self_pow (by omega) _
  have hM : M ≤ 2^(j+1) := by
    have h := (Nat.mul_le_mul_right (2^j/meshSize w) hm).trans (Nat.mul_div_le _ _)
    rw [pow_succ']
    unfold M markAt
    omega
  have hs : S ⊆ Ioc (2^j) (2^(j+1)) := by
    intro p hh
    obtain ⟨⟨h₁,h₂⟩,_⟩ := part_mem.mp hh
    exact mem_Ioc.mpr ⟨h₁,h₂.trans hM⟩
  have hf : flagged b w j l ⊆ range (2^momentSize b j) :=
    (filter_subset _ _).trans (range_mono (Nat.pow_le_pow_right (by decide) (le_max_left ..)))
  have he := Typical.count_bad (extend_grid b j) (part_primes hp hM) (order_mesh hu hw j)
    hs (by positivity) (by positivity) (by unfold meshSize;positivity) hf
    (fun n h => (mem_filter.mp h).2)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<(2^j)^momentOrder b j)
  apply he.trans
  rw [meshSize,show (64:ℕ)=2^6 by decide,← pow_mul,← pow_mul,← pow_add 2 6 (404*w*3),
    ← pow_mul,← pow_add,← pow_add,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := size_exponent hb hw hl hj
  omega

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}

def flaggedBlock (b w j : ℕ) :=
  (range (meshSize w+1)).biUnion (flagged b w j)
def flaggedAll (b w : ℕ) :=
  (Ico (65536*w) (endB b)).biUnion (flaggedBlock b w)

theorem bflag_bound (hb : 18≤b) (hw : 64≤w) (hu : b≤2^w)
    (hl : 65536*w≤j) (hj : j<endB b) :
    (flaggedBlock b w j).card ≤ (meshSize w+1)*(64*2^driftExp b) := by
  apply card_biUnion_le.trans
  apply le_trans (b:=∑ _l ∈ range (meshSize w+1),64*2^driftExp b)
  · exact sum_le_sum fun l h => flag_bound hb hw hu hl hj (Nat.le_of_lt_succ (mem_range.mp h))
  rw [sum_const,card_range,smul_eq_mul]

theorem all_cost (hb : 18≤b) (hw : 64≤w) (hu : b≤2^w) :
    (flaggedAll b w).card ≤ b*((meshSize w+1)*(64*2^driftExp b)) := by
  apply card_biUnion_le.trans
  apply le_trans (b:=∑ _j ∈ Ico (65536*w) (endB b),(meshSize w+1)*(64*2^driftExp b))
  · exact sum_le_sum fun j h => bflag_bound hb hw hu (mem_Ico.mp h).1 (mem_Ico.mp h).2
  rw [sum_const,Nat.card_Ico,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (by unfold endB;omega)

theorem all_bound (hw : 64≤w) (hl : 2^30*w≤b) (hu : b≤2^w) :
    (flaggedAll b w).card ≤ 2^(681*b/1000) := by
  have hm : meshSize w+1 ≤ 2^(404*w+1) := by
    rw [meshSize,pow_succ]
    have : 0<2^(404*w) := by positivity
    omega
  apply (all_cost (by omega) hw hu).trans
  apply (Nat.mul_le_mul hu (Nat.mul_le_mul_right _ hm)).trans
  rw [show (64:ℕ)=2^6 by decide,← pow_add 2 6,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold driftExp;omega)

theorem calm_outside (hw : 64≤w) (hl : 2^30*w≤b) (hu : b≤2^w) (hn : n<2^b)
    (hf : n∉flaggedAll b w) : calm n (zone w) (2^endB b) (slack w) := by
  have h : 65536*w ≤ endB b := by unfold endB;omega
  refine from_regular h (by positivity) (Nat.le_self_pow (by omega) 2)
    (pow_dvd_pow 2 (by omega : 404*w≤65536*w)) ?_ (mesh_slack hw hu (by unfold endB;omega))
  intro j hj l hm
  by_contra! hd
  exact hf (mem_biUnion.mpr ⟨j,hj,mem_biUnion.mpr ⟨l,mem_range.mpr (Nat.lt_succ_of_le hm),
    mem_filter.mpr ⟨mem_range.mpr hn,hd⟩⟩⟩)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}

def sharpSum (n D Y : ℕ) :=
   ∑ t ∈ (stock Y).divisors, stepB n t * (if t≤D then 1 else 0)

theorem sharp_eq (hs : shallow n D) :
    sharpSum n D D = ∑ q ∈ Icc 1 D,stepB n q := by
  have he : (stock D).divisors.filter (fun d => d≤D) ⊆ Icc 1 D := by
    intro d hd
    obtain ⟨h,h₁⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h,h₁⟩
  simp only [sharpSum,mul_ite,mul_one,mul_zero,← sum_filter]
  refine sum_subset he fun d hd h => ?_
  by_contra hw
  exact h (mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨step_support hs (mem_Icc.mp hd).1 (mem_Icc.mp hd).2 hw,(stock_pos D).ne'⟩,(mem_Icc.mp hd).2⟩)

def sharpAt (n D d p : ℕ) :=
  ∑ k ∈ range 4, stepB n (p^(k+1))*(if d*p^(k+1)≤D then 1 else 0)

theorem sharpSum_prime (hp : p.Prime) (n D : ℕ) :
    sharpSum n D p - sharpSum n D (p-1) =
      ∑ d ∈ (stock (p-1)).divisors, stepB n d * sharpAt n D d p := by
  rw [sharpSum,sharpSum,stock_update hp,divisor_product (stock_coprime hp),← sum_sub_distrib]
  refine sum_congr rfl fun d hd => ?_
  rw [Nat.sum_divisors_prime_pow hp,sum_range_succ',pow_zero,mul_one,add_sub_cancel_right,
    sharpAt,mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hc := Nat.Coprime.of_dvd (Nat.mem_divisors.mp hd).1
    (pow_dvd_pow p (show k+1≤4 from mem_range.mp hk)) (stock_coprime hp)
  rw [step_mul hc,mul_assoc]


theorem sharpSum_one (hp : p≤D) (n : ℕ) :
    sharpSum n D p - sharpSum n D (p-1) =
      ∑ d ∈ (stock D).divisors, stepB n d *
        (if p.Prime ∧ d∣stock (p-1) then sharpAt n D d p else 0) := by
  by_cases h : p.Prime
  · have he : (stock (p-1)).divisors =
      (stock D).divisors.filter (fun d => p.Prime ∧ d∣stock (p-1)) := by
      ext d
      simp [mem_filter,Nat.mem_divisors,(stock_pos D).ne',(stock_pos (p-1)).ne',
        h,and_true,true_and]
      exact fun hd => hd.trans (stock_dvd (by omega))
    simp_rw [mul_ite,mul_zero,← sum_filter,sharpSum_prime h,he]
  simp [sharpSum,stock_same h,h]

theorem sharpSum_range (hy : Z≤Y) (hD : Y≤D) (n : ℕ) :
    sharpSum n D Y - sharpSum n D Z =
      ∑ d ∈ (stock D).divisors, stepB n d * ∑ p ∈ recent Z Y d,sharpAt n D d p := by
  have h : sharpSum n D Y-sharpSum n D Z = ∑ p ∈ Ioc Z Y, (sharpSum n D p - sharpSum n D (p-1)) := by
    induction Y,hy using Nat.le_induction with
    | base => simp
    | succ y hy ih =>
      rw [sum_Ioc_succ_top hy, Nat.add_sub_cancel,← ih (by omega)]
      ring
  rw [h,sum_congr rfl (fun p hp => sharpSum_one ((mem_Ioc.mp hp).2.trans hD) n),sum_comm]
  exact sum_congr rfl fun d _ => by rw [recent,sum_filter,← mul_sum]

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
theorem sharp_power_le (hp : p.Prime) (hz : 0<Z) (hl : Z<p) (n D d : ℕ) :
    |sharpAt n D d p - stepB n p * (if d*p≤D then 1 else 0)| ≤ 48/Z := by
  rw [sharpAt,sum_range_succ',Nat.zero_add,pow_one,add_sub_cancel_right]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ _k ∈ range 3, 8/(Z:ℝ)*2)
  · refine sum_le_sum fun i _ => ?_
    rw [abs_mul]
    exact mul_le_mul ((prime_small hp _ _).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hl.le)))
      (by split <;> norm_num) (abs_nonneg _) (by positivity)
  simp only [sum_const,card_range,nsmul_eq_mul]
  norm_num
  exact le_of_eq (by ring)

theorem sharp_none (hp : p.Prime) (hq : ¬p∣8*n+1) (D d : ℕ) :
    sharpAt n D d p = stepB n p * (if d*p≤D then 1 else 0) := by
  rw [sharpAt,sum_range_succ',Nat.zero_add,pow_one]
  have hh : (∑ i ∈ range 3, stepB n (p ^ (i + 1 + 1)) * (if d*p^(i+1+1)≤D then 1 else 0)) = 0 :=
    sum_eq_zero fun i _ => by rw [repeated_zero hp hq (Nat.succ_pos _),zero_mul]
  rw [hh,zero_add]

theorem sharp_error (hz : 0<Z) (n D d : ℕ) :
    |(∑ p ∈ recent Z D d,sharpAt n D d p) -
      ∑ p ∈ recent Z D d,stepB n p * (if d*p≤D then 1 else 0)| ≤ (bits n+3:ℝ)*(48/Z) := by
  let f := fun p => sharpAt n D d p - stepB n p * (if d*p≤D then 1 else 0)
  let S := (recent Z D d).filter (fun p => p∣8*n+1)
  have hs : S ⊆ (8*n+1).primeFactors := by
    intro p hp
    obtain ⟨hp,hq⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2.1,hq,by omega⟩
  have hc : (S.card:ℝ)≤bits n+3 := by
    have hb := Majority.precision n
    exact_mod_cast (card_le_card hs).trans (Typical.size_factors (by omega : n<2^(bits n)))
  have he : ∑ p ∈ recent Z D d,f p = ∑ p ∈ S,f p := by
    symm
    apply sum_subset (filter_subset _ _)
    intro p hp hh
    have hq : ¬p∣8*n+1 := fun h => hh (mem_filter.mpr ⟨hp,h⟩)
    exact sub_eq_zero.mpr (sharp_none (mem_filter.mp hp).2.1 hq _ _)
  rw [← sum_sub_distrib]
  change |∑ p ∈ recent Z D d,f p| ≤ _
  rw [he]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b := ∑ _p ∈ S, (48:ℝ)/Z)
  · refine sum_le_sum fun p hp => ?_
    have hh := mem_filter.mp (mem_filter.mp hp).1
    exact sharp_power_le hh.2.1 hz (mem_Ioc.mp hh.1).1 _ _ _
  rw [sum_const,nsmul_eq_mul]
  gcongr

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}

open ArithmeticFunction (cardFactors)

theorem sharp_diff (hz : 0<Z) (hh : Z^s≤D) (n : ℕ) :
    |sharpSum n D Z-anchor n Z| ≤ 1/(2:ℝ)^s * reserve Z := by
  rw [sharpSum,anchor_eq,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (liftMass_sum n Z) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  by_cases ht : d≤D
  · simp only [if_pos ht,mul_one,sub_self,abs_zero,liftMass]
    positivity
  have he : s≤cardFactors d := by
    by_contra! he
    exact ht ((Local.pack_bound (fun _ h => mem_allP.mp h) hd).trans
      ((Nat.pow_le_pow_right hz he.le).trans hh))
  rw [if_neg ht,mul_zero,zero_sub,abs_neg,liftMass,← mul_assoc]
  exact le_mul_of_one_le_left (abs_nonneg _) (by
    rw [div_mul_eq_mul_div,one_mul,one_le_div (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) he)

theorem calm.sharp (hc : calm n Z X δ) (hz : 0<Z) (hl : Z≤D) (hu : D≤X) :
    |sharpSum n D D - sharpSum n D Z| ≤ reserve D * (δ + (bits n+3:ℝ)*(48/Z)) := by
  have h : 0≤δ := hc.nn
  rw [sharpSum_range hl le_rfl n]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (stock_weight n D) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun d hd => ?_
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hh := sharp_error hz n D d
  simp only [mul_ite,mul_one,mul_zero,← sum_filter] at hh
  have ht := hc.interval hu 1 d
  simp only [one_mul] at ht
  rw [abs_le] at hh ht ⊢
  constructor <;> linarith only [hh,ht]

theorem calm.sharp_floor (hc : calm n Z X δ) (hs : shallow n D)
    (hz : 2≤Z) (hl : Z≤D) (hu : D≤X) (hk : D≤2^k) (hd : Z^s≤D)
    (hb : budgetOK n Z k s δ u) :
    4*u ≤ ∑ q ∈ Icc 1 D,stepB n q := by
  have he := (abs_le.mp (hc.sharp (by omega) hl hu)).1
  rw [sharp_eq hs] at he
  have hh := (abs_le.mp (sharp_diff (by omega) hd n)).1
  have hr := reserve_le (by omega : 0<Z) (hl.trans hk)
  have hr' := reserve_le (by omega : 0<D) hk
  have h := hc.nn
  have ha : δ ≤ δ*(k+1) := le_mul_of_one_le_right h (by simp)
  have hv := mul_le_mul hr' (add_le_add_left ha ((bits n+3:ℝ)*(48/Z))) (by positivity)
    ((reserve_nn _).trans hr')
  have hw := mul_le_mul (div_le_div_of_nonneg_right (by norm_num : (1:ℝ)≤4)
    (by positivity : (0:ℝ)≤2^s)) hr (reserve_nn _) (by positivity)
  have h₀ := (reserve_nn _).trans hr
  have h₁ : 0 ≤ (4/(2:ℝ)^s)*capRev k := mul_nonneg (by positivity) h₀
  have h₂ : 0 ≤ capRev k*(δ*((k:ℝ)+1)+(bits n+3:ℝ)*(48/Z)) := mul_nonneg h₀ (by positivity)
  unfold budgetOK at hb
  linarith only [he,hh,hv,hw,hb,seed_le hz n,h₁,h₂]

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)

def rootCharge (n q : ℕ) : ℝ := ∑ e ∈ q.divisors, ((blocked n e).card:ℝ)
theorem rootCharge_nn (n q : ℕ) : 0≤rootCharge n q := sum_nonneg fun _ _ => by positivity

theorem trace_piece (hq : 0<q) (ht : r≤q) (n : ℕ) :
    |∑ x ∈ range r, trace n q x| ≤ rootCharge n q := by
  have hr : ‖traceR (range r) n q‖ ≤ q*rootCharge n q := by
    rw [trace_eq _ n hq,rootCharge,mul_sum]
    apply (norm_sum_le ..).trans
    refine sum_le_sum fun e he => ?_
    have hd := (Nat.mem_divisors.mp he).1
    have hm : ‖(ArithmeticFunction.moebius (q/e):ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=q/e))
    rw [_root_.norm_mul,_root_.norm_mul,Complex.norm_natCast,Complex.norm_natCast]
    apply le_trans (mul_le_of_le_one_left (by positivity) hm)
    have hh : rootsOn (range r) n e ⊆ rootsOn (range q) n e :=
      filter_subset_filter _ (range_mono ht)
    have hc : (rootsOn (range q) n e).card = q/e*(blocked n e).card := by
      exact_mod_cast roots_period hq hd n
    have hn := Nat.mul_le_mul_left e (card_le_card hh)
    rw [hc,← mul_assoc,Nat.mul_div_cancel' hd] at hn
    exact_mod_cast hn
  rw [show (∑ x ∈ range r, trace n q x) = Moment.mass r q n from rfl,Moment.mass_eq,abs_mul]
  apply (mul_le_mul (Mesh.kernel_abs hq) ((Complex.abs_re_le_norm _).trans hr) (abs_nonneg _)
    (by positivity)).trans
  exact le_of_eq (by rw [one_div,inv_mul_cancel_left₀ (by positivity)])

theorem trace_tight (hq : 0<q) (H n : ℕ) :
    |(∑ x ∈ range H, trace n q x) - H * stepB n q| ≤ 2 * rootCharge n q := by
  induction H using Nat.strong_induction_on with
  | h H ih =>
    by_cases hh : H≤q
    · have hb := trace_piece hq le_rfl n
      rw [Arc.trace_mean hq n,abs_mul,Nat.abs_cast] at hb
      apply (abs_sub ..).trans
      rw [abs_mul,Nat.abs_cast,two_mul]
      exact add_le_add (trace_piece hq hh n) ((mul_le_mul_of_nonneg_right
        (show (H:ℝ)≤q by exact_mod_cast hh) (abs_nonneg _)).trans hb)
    have he : (∑ x ∈ range H, trace n q x)-H*stepB n q =
        (∑ x ∈ range (H-q), trace n q x)-↑(H-q:ℕ)*stepB n q := by
      have h₁ := sum_range_add (trace n q) (H-q) q
      rw [Nat.sub_add_cancel (by omega),Arc.trace_period hq n] at h₁
      rw [h₁,Nat.cast_sub (by omega),stepB]
      ring
    rw [he]
    exact ih _ (by omega)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)

theorem tau_prod_avg (D k : ℕ) :
    ∑ n ∈ Icc 1 D, LogBound.tau n^(k+1) ≤
      ∑ d ∈ Icc 1 D, LogBound.tau d^k*(∑ e ∈ Icc 1 (D/d),LogBound.tau e^k) := by
  simp_rw [mul_sum]
  rw [← Arc.hyp_sum D (fun d e => LogBound.tau d^k*LogBound.tau e^k)]
  refine sum_le_sum fun n hn => ?_
  rw [pow_succ',show LogBound.tau n=(n.divisors.card:ℝ) from rfl,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun d hd => ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (tau_pos _)
  have he := tau_prod d (n/d)
  rwa [Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1] at he

theorem tau_log_moment (k : ℕ) (D : ℕ) :
    ∑ n ∈ Icc 1 D, LogBound.tau n^k ≤ D * har D ^ (2^k-1:ℕ) := by
  induction k generalizing D with
  | zero => simp
  | succ k ih =>
    apply (tau_prod_avg D k).trans
    have h₁ : 0≤har D := by unfold har;positivity
    have he : 2^(k+1)-1=2^k+(2^k-1:ℕ) := by
      have : 0<2^k := by positivity
      rw [pow_succ];omega
    rw [he,pow_add,← mul_assoc,mul_right_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_left (av_le D k) (by positivity))
    rw [av,mul_sum]
    refine sum_le_sum fun d hd => ?_
    have hh : (↑(D/d:ℕ):ℝ) ≤ D/(d:ℝ) := (le_div_iff₀ (by exact_mod_cast
      (show 0<d from (mem_Icc.mp hd).1) : (0:ℝ)<d)).mpr (by exact_mod_cast Nat.div_mul_le_self D d)
    have hv := (ih (D/d)).trans (mul_le_mul hh
      (pow_le_pow_left₀ (by unfold har; positivity) (har_mono (Nat.div_le_self D d)) _)
      (by unfold har;positivity) (by positivity))
    exact (mul_le_mul_of_nonneg_left hv (pow_nonneg (tau_pos d) _)).trans_eq (by ring)

theorem tau_zero_moment (hk : 0<k) (D : ℕ) :
    ∑ n ∈ Icc 0 D, LogBound.tau n^k ≤ D * har D ^ (2^k-1:ℕ) := by
  have he : Icc 0 D = insert 0 (Icc 1 D) := by ext; simp; omega
  rw [he,sum_insert (by simp),tau_zero,zero_pow hk.ne',zero_add]
  exact tau_log_moment k D

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
theorem quad_second (H : ℕ) :
    ∑ x ∈ range H, ∑ y ∈ range H, LogBound.tau (x^2+y^2)^2 ≤
      4*(2*(H:ℝ)^2*har (2*H^2)^7) := by
  have ha : ∀ z ∈ LogBound.box H, normSq z ∈ Icc 0 (2*H^2) := by
    intro z hz
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    exact mem_Icc.mpr ⟨Nat.zero_le _,by
      unfold normSq; rw [two_mul]
      exact Nat.add_le_add (Nat.pow_le_pow_left (mem_range.mp hx).le _)
        (Nat.pow_le_pow_left (mem_range.mp hy).le _)⟩
  have hh := tau_zero_moment (k:=3) (by decide) (2*H^2)
  push_cast at hh
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum]
  have eq := sum_fiberwise_of_maps_to ha (fun z => LogBound.tau (normSq z)^2)
  rw [LogBound.box,sum_product] at eq
  change ∑ x ∈ range H, ∑ y ∈ range H, LogBound.tau (normSq (x,y))^2 ≤ _
  rw [← eq]
  apply sum_le_sum
  intro i _
  have h : ∑ z ∈ LogBound.box H with normSq z=i, LogBound.tau (normSq z)^2 =
      ∑ _z ∈ LogBound.box H with normSq _z=i, LogBound.tau i^2 := by
    exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]
  rw [← show LogBound.box H=range H ×ˢ range H from rfl,h,sum_const,nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos i with rfl|hi
  · simp
  · exact (mul_le_mul_of_nonneg_right (gauss_card H hi)
      (pow_nonneg (tau_pos _) 2)).trans_eq (by ring)

theorem linear_pair (H : ℕ) :
    ∑ x ∈ range H, ∑ y ∈ range H, LogBound.tau (Nat.dist x y)^2*LogBound.tau (x+y)^2 ≤
      2*(2*(H:ℝ)*har (2*H)^3)^2 := by
  let T := Icc 0 (2*H)
  let f (z : ℕ × ℕ) := (decide (z.1 ≤ z.2),Nat.dist z.1 z.2,z.1+z.2)
  let g (z : Bool × ℕ × ℕ) := LogBound.tau z.2.1^2*LogBound.tau z.2.2^2
  let W := (univ : Finset Bool) ×ˢ T ×ˢ T
  have hi : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨r,s⟩ h
    simp [f,Nat.dist,Prod.ext_iff] at h
    simp only [Prod.mk.injEq]
    omega
  have hs : (LogBound.box H).image f ⊆ W := by
    intro z hz
    obtain ⟨⟨x,y⟩,hh,rfl⟩ := mem_image.mp hz
    simp [LogBound.box] at hh
    simp [W,T,f,Nat.dist];omega
  rw [← sum_product']
  change ∑ z ∈ LogBound.box H, g (f z) ≤ _
  rw [← sum_image hi.injOn]
  apply (sum_le_sum_of_subset_of_nonneg hs (fun z _ _ => by unfold g LogBound.tau; positivity)).trans
  have he : ∑ z ∈ W,g z = 2*(∑ i ∈ T,LogBound.tau i^2)^2 := by
    rw [sum_product]
    simp only [g,sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
    rw [sum_product,sq (∑ i ∈ T,_),sum_mul]
    simp only [mul_sum]
  rw [he]
  have h := tau_zero_moment (k:=2) (by decide) (2*H)
  push_cast at h
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sum_nonneg fun _ _ => sq_nonneg _) h 2) (by norm_num)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)

theorem optimize_triple (i j k : ℕ) :
    LogBound.tau (8*i*j*k) ≤ 2*(LogBound.tau i^2*LogBound.tau j^2+LogBound.tau k^2) := by
  have h8 : LogBound.tau 8 = 4 := by
    unfold LogBound.tau
    exact_mod_cast (show (Nat.divisors 8).card=4 by decide)
  have ht : LogBound.tau (8*i*j*k) ≤ 4*LogBound.tau i*LogBound.tau j*LogBound.tau k := by
    apply (tau_prod _ _).trans
    apply mul_le_mul_of_nonneg_right _ (tau_pos k)
    apply (tau_prod _ _).trans
    apply mul_le_mul_of_nonneg_right _ (tau_pos j)
    rw [← h8]
    exact tau_prod ..
  linarith only [ht,sq_nonneg (LogBound.tau i*LogBound.tau j-LogBound.tau k)]

theorem quartic_low {L : ℝ} (hl : 1 ≤ L) (hH : 0<H) (hb : har (2*H^2) ≤ L) :
    ∑ x ∈ range H, ∑ y ∈ range H, LogBound.tau ((8:ℤ)*y^4-8*x^4).natAbs ≤
      32*(H:ℝ)^2*L^7 := by
  have hp (n) : 0≤har n := by unfold har;positivity
  have ha : har (2*H)^6 ≤ L^7 :=
    (pow_le_pow_left₀ (hp _) ((har_mono (by nlinarith : 2*H ≤ 2*H^2)).trans hb) 6).trans
      (pow_le_pow_right₀ hl (by decide))
  have hq : har (2*H^2)^7 ≤ L^7 := pow_le_pow_left₀ (hp _) hb _
  have h₁ := linear_pair H
  have h₂ := quad_second H
  have hh := sum_le_sum (s:=range H) fun x _ => sum_le_sum (s:=range H) fun y _ =>
    optimize_triple (Nat.dist x y) (x+y) (x^2+y^2)
  simp_rw [← factor_diff,← mul_sum,sum_add_distrib] at hh
  linarith only [hh,h₁,h₂,mul_le_mul_of_nonneg_left ha (sq_nonneg (H:ℝ)),
    mul_le_mul_of_nonneg_left hq (sq_nonneg (H:ℝ))]
open Mesh (dupl dupl_self dupl_off)
theorem meet_low {T : Finset ℕ} {L : ℝ} (ht : T ⊆ Icc 1 D) (hz : 0 < Z)
    (hT : ∀ q ∈ T, Z ≤ q) (hl : 1 ≤ L) (hH : 0<H) (hb : har (2*H^2) ≤ L) :
    (∑ q ∈ T, meet H q / q) ≤ H*har D + 32*(H:ℝ)^2*L^7/Z := by
  have he : (∑ q ∈ T, meet H q / q) = ∑ x ∈ range H, ∑ y ∈ range H, dupl T x y := by
    simp_rw [meet,sum_div]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    rfl
  rw [he]
  apply le_trans (b := ∑ x ∈ range H, ∑ y ∈ range H,
    ((if x=y then har D else 0) + LogBound.tau ((8:ℤ)*y^4-8*x^4).natAbs/Z))
  · refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    split
    · rename_i hxy
      subst y
      exact (dupl_self ht x).trans (le_add_of_nonneg_right
        (div_nonneg (tau_pos _) (by positivity)))
    · rename_i hxy
      rw [zero_add]
      exact dupl_off hz hT hxy
  · simp_rw [sum_add_distrib,sum_ite_eq,← sum_div]
    apply add_le_add _ (div_le_div_of_nonneg_right (quartic_low hl hH hb) (by positivity))
    rw [sum_congr rfl (fun _ hx => if_pos hx),sum_const,card_range,nsmul_eq_mul]

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)

open MainWeight (roughSet)
def bareLight (n X : ℕ) := ∑ d ∈ roughSet 2 X, ((blocked n d).card:ℝ)/d
theorem bare_split (hw : shallow n X) :
    bareLight n X ≤ badLight n X (8*n+1) * av X 2 := by
  let P := (8*n+1).divisors ×ˢ Icc 1 X
  let F (v : ℕ × ℕ) := (if v.1≤X then toll n v.1 else 0) * (LogBound.tau v.2^2/v.2)
  let G (v : ℕ × ℕ) := v.1*v.2
  have hn (v) : 0≤F v := by
    unfold F LogBound.tau
    exact mul_nonneg (by split;exact toll_nn ..;exact le_rfl) (by positivity)
  have he : badLight n X (8*n+1) * av X 2 = ∑ v ∈ P,F v := by
    rw [badLight,av,sum_mul,sum_product]
    exact sum_congr rfl fun g _ => by rw [mul_sum]
  rw [he]
  have hh : ∑ d ∈ roughSet 2 X, ∑ v ∈ P with G v=d,F v ≤ ∑ v ∈ P,F v := by
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => hn _)
  apply le_trans _ hh
  apply sum_le_sum
  intro d hd
  obtain ⟨hp,hl,ho⟩ := Wide.odd_mem.mp hd
  rcases (blocked n d).eq_empty_or_nonempty with hz|⟨x,hx⟩
  · rw [hz,card_empty,Nat.cast_zero,zero_div]
    exact sum_nonneg fun _ _ => hn _
  let g := d.gcd (8*n+1)
  obtain ⟨e,he⟩ := (show g∣d from Nat.gcd_dvd_left ..)
  have hc := gcd_rest hw hl ho (mem_filter.mp hx).2 he (show g=d.gcd _ from rfl)
  have hg : g∣8*n+1 := Nat.gcd_dvd_right ..
  have h₀ : g∣d := Nat.gcd_dvd_left ..
  have h₁ : e∣d := by rw [he];exact dvd_mul_left ..
  have hv : (g,e) ∈ P.filter (fun v => G v=d) :=
    mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hg,by omega⟩,mem_Icc.mpr
      ⟨Nat.pos_of_dvd_of_pos h₁ hp,(Nat.le_of_dvd hp h₁).trans hl⟩⟩,he.symm⟩
  apply le_trans _ (single_le_sum (f:=F) (fun _ _ => hn _) hv)
  have hgp := Nat.pos_of_dvd_of_pos h₀ hp
  have hep := Nat.pos_of_dvd_of_pos h₁ hp
  rw [he,Local.blocked_mul hgp hep (hc.of_dvd_right hg).symm]
  dsimp only [F]
  rw [if_pos ((Nat.le_of_dvd hp h₀).trans hl),toll,div_mul_div_comm]
  have hh : 1 ≤ g.divisors.card := Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hgp.ne'⟩⟩
  unfold LogBound.tau
  rw [Nat.cast_mul,Nat.cast_mul]
  have he₁ : ((blocked n g).card:ℝ) ≤ g.divisors.card*((blocked n g).card:ℝ) :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hh)
  have he₂ : ((blocked n e).card:ℝ) ≤ (e.divisors.card:ℝ)^2 := by
    exact_mod_cast clean_roots (odd_dvd ho h₁) hc
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul he₁ he₂ (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

def reducedCost (n : ℕ) := (4*(Nat.log 2 (bits n):ℝ)+54)^14*((bits n:ℝ)+2)^4

theorem bare_cost (hn : 40000000<n) (hw : shallow n (2*spanT n)) (hx : X≤2*spanT n) :
    bareLight n X ≤ reducedCost n := by
  have hs : shallow n X := fun p hp hl => hw p hp (hl.trans hx)
  have hh : har X ≤ (bits n:ℝ)+2 :=
    ((har_mono (span_bit hn hx)).trans (har_pow _)).trans_eq (by push_cast;ring)
  apply (bare_split hs).trans
  exact mul_le_mul ((bad_bound hs (dvd_refl _)).trans
    (pow_le_pow_left₀ (rev_nn _) (rev_bound n) 14))
    ((av_le X 2).trans (pow_le_pow_left₀ (by unfold har;positivity) hh 4))
    (sum_nonneg fun i _ => by unfold LogBound.tau;positivity) (by positivity)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)

theorem blocked_even (he : e%2≠1) (n : ℕ) : blocked n e = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  have ht := ((mem_filter.mp hx).2).of_dvd (by omega : 2∣e)
  unfold Nat.ModEq at ht
  omega

theorem rootCharge_sum (R n : ℕ) : ∑ q ∈ Icc 1 R, rootCharge n q ≤ R*bareLight n R := by
  have he := Arc.hyp_sum R (fun e _ => ((blocked n e).card:ℝ))
  rw [bareLight,show MainWeight.roughSet 2 R=(Icc 1 R).filter (fun d => d%2=1) by
    ext d; rw [Wide.odd_mem,mem_filter,mem_Icc];omega,sum_filter,mul_sum]
  unfold rootCharge
  rw [he]
  refine sum_le_sum fun e hh => ?_
  have hp := (mem_Icc.mp hh).1
  by_cases ho : e%2=1
  · rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,if_pos ho,
      ← mul_div_assoc,le_div_iff₀ (by positivity)]
    rw [mul_right_comm]
    exact_mod_cast Nat.mul_le_mul_right (blocked n e).card (Nat.div_mul_le_self R e)
  simp [ho,blocked_even ho]

theorem segment_tight (hn : 2*H^4≤n) (hH : 0<H) (hq : 0<q) (hd : (8*n).sqrt ≤ D) :
    |(∑ x ∈ range H, Arc.segment n q x) - (∑ x ∈ range H,trace n q x)*series D| ≤ 2*q/H := by
  rw [sum_mul,← sum_sub_distrib]
  apply le_trans (b:=(H:ℝ)*(2*(q:ℝ)/H^2))
  · apply Local.abs_range
    intro i hi
    rw [Arc.segment,← mul_sub,abs_mul,abs_sub_comm]
    have hd' : cut n i / q ≤ D := (Nat.div_le_self ..).trans
      ((Nat.sqrt_le_sqrt (by omega : 8*(n-i^4) ≤ 8*n)).trans hd)
    apply le_trans (mul_le_mul (Arc.trace_abs _ _ _) (series_diff hd') (abs_nonneg _) zero_le_one)
    rw [one_mul,div_le_div_iff₀ (by positivity) (by positivity)]
    have hc : H^2 ≤ cut n i := by
      rw [Arc.cut,Nat.le_sqrt',← pow_mul]
      have := Nat.pow_le_pow_left hi.le 4
      change H^4 ≤ _
      omega
    have h : (H:ℝ)^2 < q*(↑(cut n i / q:ℕ) + (1:ℝ)) :=
      by exact_mod_cast hc.trans_lt (Nat.lt_mul_div_succ _ hq)
    linarith
  exact le_of_eq (by field_simp)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)

theorem segment_price (hn : 2*H^4≤n) (hH : 0<H) (hq : 0<q) (hr : q≤H)
    (hd : (8*n).sqrt ≤ D) :
    H*stepB n q*series D-(2+4*rootCharge n q) ≤ ∑ x ∈ range H, Arc.segment n q x := by
  have ht := mul_le_mul (trace_tight hq H n) (series_abs D) (abs_nonneg _)
    (mul_nonneg (by norm_num) (rootCharge_nn n q))
  rw [← abs_mul,sub_mul] at ht
  have he : 2*(q:ℝ)/H ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    gcongr
  linarith only [(abs_le.mp ht).1,(abs_le.mp (segment_tight hn hH hq hd)).1,he]

theorem part_price (hn : 2*H^4≤n) (hH : 0<H) (hr : R≤H)
    (hd : (8*n).sqrt ≤ D) :
    H*(∑ q ∈ Icc 1 R,stepB n q)*series D - R*(2+4*bareLight n R) ≤
      Arc.part H n (Icc 1 R) := by
  have hh := sum_le_sum (s:=Icc 1 R) fun q h =>
    segment_price hn hH (mem_Icc.mp h).1 ((mem_Icc.mp h).2.trans hr) hd
  rw [sum_sub_distrib,← sum_mul,← mul_sum,sum_add_distrib,sum_const,Nat.card_Icc,
    Nat.add_sub_cancel,nsmul_eq_mul,← mul_sum] at hh
  apply le_trans _ hh
  linarith only [rootCharge_sum R n]

theorem need_tail (hn : 40000000<n) (hf : ¬GoalAt n) (hs : shallow n (2*spanT n))
    (hh : 2*H^4≤n) (hr : R≤H) (hx : R≤2*spanT n) (hy : R≤D) (hd : (8*n).sqrt ≤ D)
    (hu : 0≤u) (hl : 4*u ≤ ∑ q ∈ Icc 1 R,stepB n q)
    (hc : R*(2+4*reducedCost n)+5/2 ≤ H*u) (hH : 0<H) :
    Arc.part H n (Ioc R D) ≤ -(H*u) := by
  have hp : 1≤D := (Nat.le_sqrt'.mpr (by omega : 1^2≤8*n)).trans hd
  have hs' := Arc.part_bound hf (by omega : H^4≤n) hd
  have he : Icc 1 D = Icc 1 R ∪ Ioc R D := by
    ext q
    simp only [mem_Icc,mem_union,mem_Ioc];omega
  have h₀ : Disjoint (Icc 1 R) (Ioc R D) := by
    exact disjoint_left.mpr fun x h h' => (mem_Ioc.mp h').1.not_ge (mem_Icc.mp h).2
  have hv := mul_le_mul_of_nonneg_left (mul_le_mul hl (series_pos hp) (by norm_num)
    ((by positivity : 0≤4*u).trans hl)) (Nat.cast_nonneg (α:=ℝ) H)
  have hw := mul_le_mul_of_nonneg_left (bare_cost hn hs hx) (Nat.cast_nonneg (α:=ℝ) R)
  have ht := part_price hh hH hr hd
  rw [he,Arc.part,sum_union h₀] at hs'
  unfold Arc.part at ht ⊢
  linarith only [hv,hw,hs',ht,hc]

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)

def invU (w : ℕ) := 2^1024*w^2
def costU (w : ℕ) := 2^60*w^14*(2^w)^4
def spend (w : ℕ) := 16*costU w*invU w
def horiz (b : ℕ) := 2^(b/4-2)
def startQ (b w : ℕ) := horiz b / spend w
def endQ (b : ℕ) := 2^endB b

theorem invU_pos (hw : 64≤w) : 0 < invU w := by
  have : 0<w := by omega
  unfold invU;positivity
theorem costU_pos (hw : 64≤w) : 0<costU w := by
  have : 0<w := by omega
  unfold costU;positivity
theorem spend_pos (hw : 64≤w) : 0<spend w :=
  Nat.mul_pos (Nat.mul_pos (by decide) (costU_pos hw)) (invU_pos hw)

theorem invU_le (hw : 64≤w) : 1/(invU w:ℝ) ≤ scaleUp w := by
  have h₀ : 0<w := by omega
  have hv : (1:ℝ)<zone w := by
    exact_mod_cast (Nat.le_self_pow (by omega : 65536*w≠0) 2 : 1<zone w)
  have hl : Real.log (zone w) ≤ 2^16*w := by
    rw [zone,Nat.cast_pow,Real.log_pow]
    push_cast
    have h := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (show (0:ℝ)≤65536*w by positivity)
    linarith
  have hh := Real.log_le_log (Real.log_pos hv) hl
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at hh
  have hz := invU_pos hw
  rw [scaleUp,seed,le_div_iff₀ (by norm_num),← Real.log_le_iff_le_exp (by positivity),
    Real.log_mul (by positivity) (by norm_num),Real.log_div (by norm_num) (by positivity),
    Real.log_one,invU,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    show (8:ℝ)=2^3 by norm_num,Real.log_pow]
  push_cast at hh ⊢
  linarith only [hh,Real.log_two_gt_d9,Real.log_two_lt_d9,
    Real.log_nonneg (show (1:ℝ)≤w by exact_mod_cast h₀)]

theorem costU_le (g : LargeAt n w) (hw : rankBits n = w) : reducedCost n ≤ costU w := by
  have ht := g.wide
  have hv : 4*Nat.log 2 (bits n)+54 ≤ 5*w := by unfold rankBits at hw;omega
  have hs : bits n+2 ≤ 2*2^w := by have := g.high;have := g.linear;omega
  have hh := Nat.mul_le_mul (Nat.pow_le_pow_left hv 14) (Nat.pow_le_pow_left hs 4)
  rw [reducedCost,costU]
  suffices h : (4*Nat.log 2 (bits n)+54)^14*(bits n+2)^4 ≤ 2^60*w^14*(2^w)^4 by
    exact_mod_cast h
  rw [mul_pow 5,mul_pow 2  _ 4] at hh
  exact hh.trans (by
    rw [← mul_assoc,mul_right_comm (5^14)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)

theorem spend_le (w : ℕ) : spend w ≤ 2^(1088+20*w) := by
  have ht := (Nat.lt_two_pow_self (n:=w)).le
  unfold spend costU invU
  apply le_trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left ht 14)))) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2)))
  rw [show (16:ℕ)=2^4 by decide]
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem LargeAt.qfloor (g : LargeAt n w) : (Window.zone w)^(400*w) ≤ startQ (bits n) w := by
  rw [startQ,Nat.le_div_iff_mul_le (spend_pos g.wide)]
  apply (Nat.mul_le_mul_left _ (spend_le w)).trans
  rw [Window.zone,← pow_mul,← pow_add,horiz]
  apply Nat.pow_le_pow_right (by decide)
  have hw := g.wide
  have hh : 4*(65536*w*(400*w)+(1088+20*w)+2) ≤ bits n := by
    have h := g.low
    nlinarith
  omega

theorem LargeAt.qzone (g : LargeAt n w) : Window.zone w ≤ startQ (bits n) w :=
  (Nat.le_self_pow (by have := g.wide;omega : 400*w≠0) _).trans g.qfloor

theorem LargeAt.horiz_size (g : LargeAt n w) : 2*(horiz (bits n))^4 ≤ n := by
  have hl := g.linear
  have hw := g.wide
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<32)
  apply le_trans _ g.lower
  rw [horiz,← pow_mul,← pow_succ',show (32:ℕ)=2^5 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem LargeAt.horiz_top (g : LargeAt n w) : horiz (bits n) ≤ endQ (bits n) :=
  Nat.pow_le_pow_right (by decide) (by unfold endB;omega)

theorem LargeAt.horiz_span (g : LargeAt n w) : horiz (bits n) ≤ 2*spanT n := by
  let H := horiz (bits n)
  have h : H^2≤H^4 := Nat.pow_le_pow_right (by unfold H horiz;positivity) (by decide)
  have h' : H ≤ (8*n+1).sqrt := by
    rw [Nat.le_sqrt']
    have : 2*H^4≤n := g.horiz_size
    omega
  unfold spanT
  change H ≤ _
  omega

theorem LargeAt.full (g : LargeAt n w) :
    5*invU w ≤ horiz (bits n) ∧
    horiz (bits n) ≤ 2 * startQ (bits n) w * spend w := by
  have hp := spend_pos g.wide
  have ht : 1 ≤ startQ (bits n) w := (le_trans (by decide : 1≤2) g.zone).trans g.qzone
  have hd : 1*spend w≤horiz (bits n) := (Nat.le_div_iff_mul_le hp).mp ht
  have hc := costU_pos g.wide
  rw [one_mul] at hd
  refine ⟨(Nat.mul_le_mul_right _ (by omega : 5≤16*costU w)).trans hd,?_⟩
  have hh := Nat.lt_mul_div_succ (horiz (bits n)) hp
  rw [mul_comm _ (spend w)]
  exact hh.le.trans (Nat.mul_le_mul_left _ (by unfold startQ at *;omega))

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)

theorem cheap (hE : 0<E) (hc : 0<C) (he : 5*E≤H) (hr : R*(16*C*E)≤H) (hx : u≤C) :
    R*(2+4*u)+5/2 ≤ (H:ℝ)*(1/E) := by
  have h₀ : 5*(E:ℝ) ≤ H := by exact_mod_cast he
  have h₁ : (R:ℝ)*(16*C*E) ≤ H := by exact_mod_cast hr
  have h₂ : 2+4*u≤8*(C:ℝ) := by linarith only [hx,show (1:ℝ)≤C by exact_mod_cast hc]
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  linarith only [h₀,h₁,mul_le_mul_of_nonneg_left h₂ (show 0≤(R:ℝ)*E by positivity)]

def longSum (b w n : ℕ) := Arc.part (horiz b) n (Ioc (startQ b w) (endQ b))

theorem force_long (g : LargeAt n w) (hw : rankBits n = w)
    (hf : ¬GoalAt n) (hs : shallow n (2*spanT n))
    (hc : calm n (zone w) (endQ (bits n)) (slack w)) :
    longSum (bits n) w n ≤ -(horiz (bits n)*(1/(invU w:ℝ))) := by
  have hr : startQ (bits n) w ≤ horiz (bits n) := Nat.div_le_self _ _
  have hh := hr.trans g.horiz_span
  have hy := hr.trans g.horiz_top
  have hd : (8*n).sqrt ≤ endQ (bits n) :=
    (Nat.sqrt_le_sqrt (by omega : 8*n≤8*n+1)).trans (by
      have he := top_half n
      unfold spanT at he
      exact le_trans (by omega) he)
  have hk : startQ (bits n) w ≤ 2^(bits n+1) := hh.trans g.top
  have hz : shallow n (startQ (bits n) w) := fun p hp h => hs p hp (h.trans hh)
  have hl := hc.sharp_floor hz g.zone g.qzone hy hk g.qfloor g.budget
  exact need_tail g.big hf hs g.horiz_size hr hh hy hd (div_nonneg zero_le_one (Nat.cast_nonneg _))
    ((mul_le_mul_of_nonneg_left (invU_le g.wide) (by norm_num)).trans hl)
    (cheap (invU_pos g.wide) (costU_pos g.wide) g.full.1
      (Nat.div_mul_le_self (horiz (bits n)) (spend w)) (costU_le g hw))
    (by unfold horiz; positivity)

theorem force_or_flag (g : LargeAt n w) (hw : rankBits n = w)
    (hf : ¬GoalAt n) (hs : shallow n (2*spanT n)) :
    n ∈ flaggedAll (bits n) w ∨
      longSum (bits n) w n ≤ -(horiz (bits n)*(1/(invU w:ℝ))) := by
  have hn : n<2^bits n := by have := Majority.precision n;omega
  exact or_iff_not_imp_left.mpr fun h => force_long g hw hf hs
    (calm_outside g.wide g.linear g.high hn h)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)

theorem meet_reduce {L : ℝ} (hL : 1≤L) (hH : 0<H) (hr : 0<R) (hp : 0<P)
    (hh : H≤2*R*P) (hx : har D ≤ L) (hy : har (2*H^2)≤L) :
    (∑ q ∈ Ioc R D, meet H q/q) ≤ 65*H*L^7*P := by
  have ht : Ioc R D ⊆ Icc 1 D := fun q h =>
    mem_Icc.mpr ⟨by have := (mem_Ioc.mp h).1;omega,(mem_Ioc.mp h).2⟩
  apply (meet_low ht hr (fun q h => (mem_Ioc.mp h).1.le) hL hH hy).trans
  have hl : har D ≤ L^7*P := hx.trans ((le_self_pow₀ hL (by decide : 7≠0)).trans
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hp)))
  have hm : (H:ℝ)≤2*R*P := by exact_mod_cast hh
  have he : 32*(H:ℝ)^2*L^7/R ≤ 64*H*L^7*P := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hm (show 0≤(H:ℝ)*L^7 by positivity)]
  linarith only [he,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) H)]

theorem energy_scaled (hb : 2≤b) (hr : 0<R) (hp : 0<P)
    (hh : horiz b ≤ 2*R*P) :
    (∑ n ∈ range (2^b), (Arc.part (horiz b) n (Ioc R (endQ b)))^2) ≤
      2^22*(2:ℝ)^b*horiz b*(b+3)^10*P := by
  have hd : endQ b^2 ≤ 2^(b+6) := by
    rw [endQ,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold endB;omega)
  have hx : har (endQ b) ≤ (b:ℝ)+3 := (har_pow (endB b)).trans (by
    exact_mod_cast (by unfold endB;omega : endB b + 1 ≤ b+3))
  have hy : har (2*(horiz b)^2) ≤ (b:ℝ)+3 := by
    apply le_trans _ hx
    apply har_mono
    rw [horiz,← pow_mul,← pow_succ',endQ]
    exact Nat.pow_le_pow_right (by decide) (by unfold endB;omega)
  have hs : 8*2^b ≤ 2^(b+6) := by rw [pow_add];omega
  have hm := meet_reduce (by linarith [Nat.cast_nonneg (α:=ℝ) b] : (1:ℝ)≤b+3)
    (by unfold horiz;positivity) hr hp hh hx hy
  have ht : Ioc R (endQ b) ⊆ Icc 1 (endQ b) := fun q h =>
    mem_Icc.mpr ⟨by have := (mem_Ioc.mp h).1;omega,(mem_Ioc.mp h).2⟩
  apply (Mesh.tail_square le_rfl ht (by positivity) hd hs (horiz b)).trans
  rw [Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ ≤ ((b:ℝ)+3)^2 * (64*2^(b+6)*(4*((b:ℝ)+3)*(65*horiz b*((b:ℝ)+3)^7*P))) := by
      have hx' : (0:ℝ)≤(∑ q ∈ Ioc R (endQ b),meet (horiz b) q/q) :=
        sum_nonneg fun q _ => div_nonneg (Mesh.meet_pos ..) (Nat.cast_nonneg _)
      gcongr <;> linarith
    _ = (1064960:ℝ)*2^b*horiz b*(b+3)^10*P := by rw [pow_add];ring
    _ ≤ _ := by gcongr <;> norm_num

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)

theorem energy_to_count {f : ℕ → ℝ} (hs : S ⊆ range N) (hh : 0<H) (he : 0<E)
    (hf : ∀ n ∈ S, f n ≤ -((H:ℝ)*(1/E)))
    (hv : ∑ n ∈ range N, (f n)^2 ≤ 2^22*(N:ℝ)*H*(b+3)^10*P) :
    H*S.card ≤ N*(2^22*(b+3)^10*P*E^2) := by
  have ht : (S.card:ℝ)*(H*(1/(E:ℝ)))^2 ≤ ∑ n ∈ range N,(f n)^2 := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => sq_nonneg _))
    refine sum_le_sum fun n hn => ?_
    rw [← sq_abs (f n)]
    exact pow_le_pow_left₀ (by positivity) ((le_neg.mpr (hf n hn)).trans (neg_le_abs _)) _
  have ht' := mul_le_mul_of_nonneg_right (ht.trans hv) (show (0:ℝ)≤(E:ℝ)^2 by positivity)
  rw [mul_assoc,← mul_pow,mul_assoc,one_div,inv_mul_cancel₀ (by positivity),mul_one] at ht'
  have hr : (H:ℝ)*S.card ≤ N*(2^22*((b:ℝ)+3)^10*P*E^2) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<H by positivity)
    convert ht' using 1 <;> ring
  exact_mod_cast hr

def tailRate (b w : ℕ) := 2^22*(b+3)^10*spend w*invU w^2
def strong (b w : ℕ) := {n ∈ range (2^b) |
  longSum b w n ≤ -((horiz b:ℝ)*(1/invU w))}

theorem strong_bound (g : LargeAt n w) :
    horiz (bits n)*(strong (bits n) w).card ≤ 2^bits n*tailRate (bits n) w := by
  have hw := g.wide
  have hl := g.linear
  have hr : 0 < startQ (bits n) w := (by decide : 0<2).trans_le (g.zone.trans g.qzone)
  have he := energy_scaled (by omega : 2≤bits n) hr (spend_pos hw) g.full.2
  unfold tailRate
  apply energy_to_count (f:=longSum (bits n) w) (filter_subset ..)
    (by unfold horiz;positivity) (invU_pos hw) (fun i h => (mem_filter.mp h).2)
  rw [Nat.cast_pow]
  exact he

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)

def smallShell (b : ℕ) := {n ∈ range (2^b) |
  bits n = b ∧ FourthFree (8*n+1) ∧ OMA.S_oeis_a262954.a n≤1}

def outerRate (b : ℕ) := 1+tailRate b (Nat.log 2 b+1)

theorem outer_mono (h : b≤B) : outerRate b ≤ outerRate B := by
  have h₁ := Nat.log_mono_right (b:=2) h
  unfold outerRate tailRate spend costU invU
  gcongr <;> omega

theorem smallShell_mem : n ∈ smallShell b ↔
    bits n=b ∧ FourthFree (8*n+1) ∧ OMA.S_oeis_a262954.a n≤1 := by
  rw [smallShell,mem_filter,mem_range,and_iff_right_of_imp]
  rintro ⟨rfl,_⟩
  have := Majority.precision n
  omega

theorem in_union (g : LargeAt n w) (hw : rankBits n = w) (hb : b=bits n) :
    smallShell b ⊆ flaggedAll b w ∪ strong b w := by
  intro m hm
  obtain ⟨h₁,h₂,h₃⟩ := smallShell_mem.mp hm
  have he := h₁.trans hb
  have gh : LargeAt m w := ⟨g.wide,he.symm ▸ g.low,he.symm ▸ g.high⟩
  have wh : rankBits m=w := by rw [rankBits,he,← rankBits,hw]
  have hs : shallow m (2*spanT m) := fun p hp _ => h₂ p hp.one_lt
  have hf : ¬GoalAt m := by
    intro h
    have := gh.big
    have ht := h.2 (by have := h.1 (by omega);omega)
    simp [exceptions] at ht
    omega
  rw [← h₁,mem_union]
  apply (force_or_flag gh wh hf hs).imp_right
  intro ht
  exact mem_filter.mpr ⟨mem_range.mpr (by have := Majority.precision m;omega),ht⟩

theorem shell_bound (hb : 2^63≤b) : horiz b*(smallShell b).card ≤ 2^b*outerRate b := by
  rcases (smallShell b).eq_empty_or_nonempty with he|⟨n,hn⟩
  · rw [he,card_empty,mul_zero];exact Nat.zero_le _
  obtain ⟨rfl,_,_⟩ := smallShell_mem.mp hn
  have hr : 64≤rankBits n := Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) hb)
  have g := make_large hr
  apply (Nat.mul_le_mul_left _ ((card_le_card (in_union g rfl rfl)).trans (card_union_le ..))).trans
  rw [mul_add,outerRate,mul_add (2^bits n),mul_one]
  apply Nat.add_le_add _ (strong_bound g)
  apply (Nat.mul_le_mul_left _ (all_bound hr g.linear g.high)).trans
  rw [horiz,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)

open OMA.S_oeis_a262954
theorem free_of_small (hn : OMA.S_oeis_a262954.a n ≤ 1) :
    ∃ m k : ℕ, 8*n+1=k^4*(8*m+1) ∧ FourthFree (8*m+1) ∧ OMA.S_oeis_a262954.a m ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : FourthFree (8*n+1)
    · exact ⟨n,1,by simp,h,hn⟩
    unfold FourthFree at h
    push Not at h
    obtain ⟨k,hk,h⟩ := h
    obtain ⟨ho,d,hd,he⟩ := split_fourth hk h
    have hh : OMA.S_oeis_a262954.a d ≤ 1 := le_of_not_gt (fun hh => hn.not_gt (lift_two ho he hh))
    obtain ⟨m,r,hr,hm,ha⟩ := ih d hd hh
    exact ⟨m,k*r,by rw [he,hr,mul_pow,mul_assoc],hm,ha⟩

def baseBlock (B J : ℕ) := (Ioc (max (2*B) (4*(J-1))) (4*J)).biUnion smallShell

theorem base_scale (h : 2^63≤2*B) (hj : J≤B) (hb : b∈Ioc (max (2*B) (4*(J-1))) (4*J)) :
    (smallShell b).card ≤ 2^(3*J+3)*outerRate (2^2*B) := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hb
  have hh := shell_bound (by omega : 2^63≤b)
  apply Nat.le_of_mul_le_mul_left _ (by unfold horiz;positivity : 0<horiz b)
  apply hh.trans
  rw [← mul_assoc,horiz,← pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (outer_mono (by omega))

theorem base_count (h : 2^63≤2*B) (hj : J≤B) :
    (baseBlock B J).card ≤ 4*(2^(3*J+3)*outerRate (2^2*B)) := by
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun b hb => base_scale h hj hb)).trans
  rw [sum_const,smul_eq_mul,Nat.card_Ioc]
  exact Nat.mul_le_mul_right _ (by omega)

def outValue (z : ℕ × ℕ) := (z.2^4*(8*z.1+1))/8
def fullBlock (B J : ℕ) :=
  ((baseBlock B J) ×ˢ range (2^(B-J+1))).image outValue
def shortBlock (B : ℕ) :=
  (range (2^(2*B)) ×ˢ range (2^B)).image outValue

theorem short_block_count (B : ℕ) : (shortBlock B).card ≤ 2^(3*B) := by
  apply card_image_le.trans
  rw [card_product,card_range,card_range,← pow_add,show 2*B+B=3*B by omega]

theorem full_count (h : 2^63≤2*B) (hj : J≤B) :
    (fullBlock B J).card ≤ 64*outerRate (2^2*B)*2^B*4^J := by
  apply card_image_le.trans
  rw [card_product,card_range]
  apply (Nat.mul_le_mul_right _ (base_count h hj)).trans
  rw [show (4:ℕ)=2^2 by decide,show (64:ℕ)=2^6 by decide,← pow_mul]
  have he : 2^(3*J+3)*2^(B-J+1) = 2^4*2^B*2^(2*J) := by
    simp only [← pow_add]
    congr 1
    omega
  rw [show 2^2*(2^(3*J+3)*outerRate (2^2*B))*2^(B-J+1) =
    2^2*outerRate (2^2*B)*(2^(3*J+3)*2^(B-J+1)) by ring,he]
  exact le_of_eq (by ring)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)

def atMostOne (B : ℕ) := {n ∈ range (2^(4*B)) |
    8*n+1 < 2^(4*B) ∧ OMA.S_oeis_a262954.a n ≤ 1}

theorem atMostOne_mem :
    n∈atMostOne B ↔ 8*n+1 < 2^(4*B) ∧ OMA.S_oeis_a262954.a n ≤ 1 := by
  rw [atMostOne,mem_filter,mem_range,and_iff_right_of_imp];omega

theorem exponent_of_base (hl : 4*j < bits m) (he : k^4*(8*m+1)<2^(4*B)) (hj : j≤B) :
    k<2^(B-j) := by
  have hm := (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 4*j≤bits m-1)).trans
    (bits_low m)
  by_contra! h
  have hn := Nat.mul_le_mul (Nat.pow_le_pow_left h 4) hm
  rw [← pow_mul,← pow_add,show (B-j)*4+4*j=4*B by omega] at hn
  exact he.not_ge hn

theorem by_base (B : ℕ) : atMostOne B ⊆ shortBlock B ∪
    (range (B+1)).biUnion (fullBlock B) := by
  intro n hn
  obtain ⟨hl,ha⟩ := atMostOne_mem.mp hn
  obtain ⟨m,k,he,hf,hm⟩ := free_of_small ha
  have hs : outValue (m,k)=n := by simp only [outValue,← he];omega
  rw [he] at hl
  have hk := exponent_of_base (j:=0) (by simp [bits]) hl (Nat.zero_le _)
  rw [mem_union]
  rcases le_or_gt (bits m) (2*B) with hb|hb
  · left
    have hq := (Majority.precision m).trans (Nat.pow_le_pow_right (by decide) hb)
    exact mem_image.mpr ⟨(m,k),mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),mem_range.mpr hk⟩,hs⟩
  right
  have ht : 8*m+1 < 2^(4*B) := (Nat.le_mul_of_pos_left _ (by
    by_contra! h
    have : k^4=0 := by omega
    rw [this,zero_mul] at he;omega : 0<k^4)).trans_lt hl
  have hq : bits m ≤ 4*B := by
    by_contra! h
    exact ht.not_ge ((Nat.pow_le_pow_right (by decide) (by omega : 4*B≤bits m-1)).trans (bits_low _))
  let j := (bits m+3)/4
  have hj : j≤B := by unfold j;omega
  have hj' : 4*(j-1)<bits m := by unfold j;omega
  have hh := exponent_of_base hj' hl (by omega)
  rw [show B-(j-1)=B-j+1 by omega] at hh
  have hv : m∈baseBlock B j := mem_biUnion.mpr ⟨bits m,mem_Ioc.mpr
    ⟨by omega,by unfold j;omega⟩,smallShell_mem.mpr ⟨rfl,hf,hm⟩⟩
  exact mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),mem_image.mpr
    ⟨(m,k),mem_product.mpr ⟨hv,mem_range.mpr hh⟩,hs⟩⟩

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)

theorem four_geom (B : ℕ) : ∑ j ∈ range (B+1), 4^j ≤ 2*4^B := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [sum_range_succ,pow_succ]
    omega

theorem all_small (h : 2^63≤2*B) :
    (atMostOne B).card ≤ 2^(3*B)*(1+128*outerRate (4*B)) := by
  apply ((card_le_card (by_base B)).trans (card_union_le ..)).trans
  rw [mul_add,mul_one]
  apply Nat.add_le_add (short_block_count _) (card_biUnion_le.trans _)
  apply (sum_le_sum fun j hj => full_count h (Nat.le_of_lt_succ (mem_range.mp hj))).trans
  rw [← mul_sum]
  apply (Nat.mul_le_mul_left _ (four_geom B)).trans
  have he : 2^B*4^B = 2^(3*B) := by rw [← mul_pow,pow_mul];rfl
  change 64*outerRate (4*B)*2^B*(2*4^B) ≤ _
  rw [← he]
  exact le_of_eq (by ring)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)

set_option exponentiation.threshold 4096 in
theorem calculate (B w : ℕ) :
    2^22*((2^3)*B)^10*(16*(2^60*w^14*((2^3)*B)^4)*(2^1024*w^2))*(2^1024*w^2)^2 =
    2^3200*B^14*w^20 := by
  ring

set_option exponentiation.threshold 4096 in
theorem explicit_coeff (hb : 1≤B) :
    1+128*outerRate (4*B) ≤ 2^3208*B^14*(Nat.log 2 (4*B)+1)^20 := by
  let w := Nat.log 2 (4*B)+1
  have ht : 2^w ≤ 2^3*B := by
    rw [show w=Nat.log 2 (4*B)+1 from rfl,pow_succ]
    have := Nat.pow_log_le_self 2 (by omega : 4*B≠0)
    omega
  have hc : tailRate (4*B) w ≤ 2^3200*B^14*w^20 := by
    rw [← calculate,tailRate,spend,costU,invU]
    have h : 4*B+3≤2^3*B := by omega
    gcongr
  have hw : 0<w := Nat.succ_pos _
  have hp : 129≤2^3200*B^14*w^20 := by
    exact Nat.le_trans (by decide : 129 ≤ 2^8) (Nat.le_trans
      (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 8≤3200))
      ((Nat.le_mul_of_pos_right _ (show 0<B^14 from Nat.pow_pos hb)).trans
        (Nat.le_mul_of_pos_right _ (show 0<w^20 from Nat.pow_pos hw))))
  change 1+128*(1+tailRate (4*B) w) ≤ 2^3208*B^14*w^20
  rw [show (3208:ℕ)=8+3200 by decide,pow_add,mul_assoc (2^8),mul_assoc (2^8)]
  omega

def fewThrough (X : ℕ) := {n ∈ range (X+1) | OMA.S_oeis_a262954.a n≤1}

theorem few_subset (hx : X<2^b) (hl : b+3≤4*B) : fewThrough X ⊆ atMostOne B := by
  intro n hn
  obtain ⟨hn,ha⟩ := mem_filter.mp hn
  have := mem_range.mp hn
  rw [atMostOne_mem]
  refine ⟨lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) hl),ha⟩
  rw [pow_add];omega

theorem few_explicit (hb : 2^64≤b) (hx : X<2^b) :
    (fewThrough X).card ≤ 2^(3213+3*b/4)*b^14*(Nat.log 2 b+2)^20 := by
  let B := (b+6)/4
  have hl : b+3≤4*B := by unfold B;omega
  have hh : 4*B≤b+6 := by unfold B;omega
  have hw : Nat.log 2 (4*B)+1 ≤ Nat.log 2 b+2 := by
    have ht := Nat.lt_pow_succ_log_self (by decide : 1<2) b
    have ht' : 4*B < 2^(Nat.log 2 b+1+1) := by rw [pow_succ];omega
    have hs := (Nat.log_lt_iff_lt_pow (by decide : 1<2) (by omega : 4*B≠0)).mpr ht'
    omega
  apply ((card_le_card (few_subset hx hl)).trans (all_small (by omega))).trans
  apply (Nat.mul_le_mul_left _ (explicit_coeff (by omega : 1≤B))).trans
  rw [← mul_assoc,← mul_assoc,← pow_add]
  have hs : 3*B+3208 ≤ 3213+3*b/4 := by omega
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hs)
    (Nat.pow_le_pow_left (by omega) 14)) (Nat.pow_le_pow_left hw 20)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)

theorem fewer (hb : 2^64≤b) (hx : X<2^b) :
    (fewThrough X).card ≤ 2^(751*(b-1)/1000) := by
  let w := Nat.log 2 b+1
  have hw : 64≤w := le_trans (by decide : 64≤65)
    (Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) hb))
  have hl : 2^30*w^2≤b := (square_floor hw).trans (Nat.pow_log_le_self _ (by omega))
  have hu : b≤2^w := (Nat.lt_pow_succ_log_self (by decide) _).le
  have ht : Nat.log 2 b+2 ≤ 2^w := Nat.lt_two_pow_self
  have hh := (Nat.mul_le_mul (Nat.mul_le_mul_left (2^(3213+3*b/4))
    (Nat.pow_le_pow_left hu 14)) (Nat.pow_le_pow_left ht 20))
  apply ((few_explicit hb hx).trans hh).trans
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
  have hs := (Nat.mul_le_mul_left (2^30) (Nat.le_self_pow (by decide : 2≠0) w)).trans hl
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem few_power (hb : 2^64≤Nat.log 2 X+1) : (fewThrough X).card ^ 1000 ≤ X^751 := by
  have hp : 0<X := by by_contra! he;rw [show X=0 by omega,Nat.log_zero_right] at hb;omega
  have ht := fewer hb (Nat.lt_pow_succ_log_self (by decide : 1<2) X)
  apply (Nat.pow_le_pow_left ht 1000).trans
  rw [Nat.add_sub_cancel,← pow_mul]
  apply (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ 1000)).trans
  rw [mul_comm 751,pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ hp.ne') _

end
end A262954.Window

namespace A262954

theorem reduce100 :
    (∀ n : ℕ, 3000<n → GoalAt n) ↔ ∀ n : ℕ, 100000000<n → GoalAt n := by
  refine ⟨fun h n hn => h n (by omega),fun h n hn => ?_⟩
  rcases le_or_gt n 100000000 with hl|hl
  · exact Pack.million100 (by omega) hl
  exact h n hl

end A262954

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)

def joint (n w : ℕ) :=
  n ∈ flaggedAll (bits n) w ∨
    (burst n (64*w) (scaleUp w) ∧ n ∈ strong (bits n) w)

theorem joint_of (g : LargeAt n w) (hw : rankBits n=w) (ha : Remaining.admissible n)
    (hf : ¬GoalAt n) : joint n w := by
  have hn : n<2^bits n := by have := Majority.precision n;omega
  by_cases h : n ∈ flaggedAll (bits n) w
  · exact .inl h
  have hc := calm_outside g.wide g.linear g.high hn h
  exact .inr ⟨(drift_test g.big hf ha g.readyHalf).resolve_left (not_not.mpr hc),
    mem_filter.mpr ⟨mem_range.mpr hn,force_long g hw hf (Wide.shallow_of g.big hf ha) hc⟩⟩

def candidate (n : ℕ) :=
  Remaining.admissible n ∧ Wide.critical n ∧ shallow n (2*spanT n) ∧ stressed n ∧
    (64≤rankBits n → joint n (rankBits n))

theorem candidate_of (hn : 40000000<n) (hf : ¬GoalAt n) (ha : Remaining.admissible n) :
    candidate n :=
  ⟨ha,Wide.critical_of hn hf,Wide.shallow_of hn hf ha,fun _ _ _ _ _ _ _ => drift_test hn hf ha,
    fun hw => joint_of (make_large hw) rfl ha hf⟩

theorem reduced :
    (∀ n : ℕ, 3000<n → GoalAt n) ↔ ∀ n : ℕ, 100000000<n → candidate n →
      ¬(Twist.emptyCase n ∨ Twist.loneCase n) := by
  rw [Twist.equivalent]
  refine ⟨fun h n hn hc => h n (by omega) hc.1,fun h n hn ha ht => ?_⟩
  have hf := (Twist.failure_iff (by omega)).mpr ht
  rcases le_or_gt n 100000000 with he|he
  · exact hf (Pack.million100 (by omega) he)
  exact h n he (candidate_of hn hf ha) ht

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)

theorem phase_ortho (hd : 0<d) (hp : p.Prime) (hb : ¬p∣b) (x : ℕ) :
    ∑ j ∈ range p, conj (psi (d*p) (b*(x+d*j))) = 0 := by
  rw [← map_sum]
  have he (j) : psi (d*p) (b*(x+d*j)) = psi (d*p) (b*x)*psi p (j*b) := by
    rw [mul_add,show b*(d*j)=d*(j*b) by ring,psi_add,psi_cancel hd]
  simp_rw [he,← mul_sum,psi_ortho hp.pos,if_neg hb,mul_zero,map_zero]

theorem phase_silent (hw : shallow n X) (hq : 0<d*p) (hl : d*p≤X)
    (hp : p.Prime) (hd : p∣d) (hm : p∣8*n+1) (hb : ¬p∣b) : rootAmp n (d*p) b=0 := by
  have h₂ : p≠2 := by rintro rfl;omega
  rw [rootAmp,rootAvg,blocked,sum_filter,Wide.periods]
  suffices h : ∀ x : ℕ, (∑ j ∈ range p,
      if 8*(x+d*j)^4 ≡ 8*n+1 [MOD d*p] then conj (psi (d*p) (b*(x+d*j))) else 0) = 0 by
    rw [sum_eq_zero (fun x _ => h x),zero_div]
  intro x
  by_cases hx : 8*x^4 ≡ 8*n+1 [MOD d]
  · have he (j) : 8*(x+d*j)^4 ≡ 8*n+1 [MOD d*p] ↔ 8*x^4 ≡ 8*n+1 [MOD d*p] := by
      have ht := Wide.root_congr hw hl hp h₂ hd hm
        ((((Wave.digit_mod x d j).pow 4).mul_left 8).trans hx) hx
      exact ⟨ht.symm.trans,ht.trans⟩
    simp_rw [he]
    split_ifs
    · exact phase_ortho (Nat.pos_of_mul_pos_right hq) hp hb x
    simp
  exact sum_eq_zero fun j _ => if_neg fun hj =>
    hx (((((Wave.digit_mod x d j).pow 4).mul_left 8).symm).trans (hj.of_dvd (dvd_mul_right ..)))

theorem active_squarefree (hw : shallow n X) (hq : 0<q) (hl : q≤X)
    (hb : q.Coprime b) (ha : rootAmp n q b≠0) : Squarefree (q.gcd (8*n+1)) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp h
  have hr := h.trans (Nat.gcd_dvd_left ..)
  have hm := (dvd_mul_right p p).trans (h.trans (Nat.gcd_dvd_right ..))
  have hd := (dvd_mul_left p p).trans hr
  obtain ⟨d,he⟩ := hd
  rw [mul_comm] at he
  have he' : p∣d := Nat.dvd_of_mul_dvd_mul_left hp.pos (by rwa [mul_comm p d,← he])
  have hn : ¬p∣b := fun h => hp.not_dvd_one (hb.gcd_eq_one ▸ Nat.dvd_gcd ((dvd_mul_left p p).trans hr) h)
  rw [he] at hq hl ha
  exact ha (phase_silent hw hq hl hp he' hm hn)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)

theorem sparse_singular (hg : 0<g) (hd : g∣8*n+1) (hl : l∣g) (hs : Squarefree l) :
    l*(blocked n g).card ≤ g := by
  have hp := Nat.pos_of_dvd_of_pos hl hg
  have h₈ : l.Coprime 8 := (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by
    have h := hl.trans hd
    by_contra! ha
    have := (show 2∣l by omega).trans h
    omega))).pow_right 3
  have he (x) (hx : x∈blocked n g) : l∣x := by
    have hv := ((mem_filter.mp hx).2.dvd_iff hl).mpr (hl.trans hd)
    exact (hs.dvd_pow_iff_dvd (by decide : 4≠0)).mp (h₈.dvd_of_dvd_mul_left hv)
  have hf : (blocked n g).card ≤ (range (g/l)).card := by
    apply card_le_card_of_injOn (fun x => x/l)
    · intro x hx
      rw [mem_coe,mem_range,Nat.div_lt_iff_lt_mul hp,Nat.div_mul_cancel hl]
      exact mem_range.mp (mem_filter.mp hx).1
    intro x hx y hy hh
    have ht := congrArg (·*l) (show x/l=y/l from hh)
    rwa [Nat.div_mul_cancel (he _ hx),Nat.div_mul_cancel (he _ hy)] at ht
  rw [card_range] at hf
  exact (Nat.mul_le_mul_left l hf).trans_eq (Nat.mul_div_cancel' hl)

theorem reduced_div (hq : 0<q) (hd : q∣g*e) : q/q.gcd g ∣ e := by
  have hp := Nat.gcd_pos_of_pos_left g hq
  apply (Nat.coprime_div_gcd_div_gcd hp).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hp
  rw [← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
  exact hd

theorem decompose_cost (hq : 0<q) (hg : 0<g) (ht : 0<T)
    (hd : g∣8*n+1) (ho : e%2=1) (hc : e.Coprime (8*n+1))
    (he : e=q/(q.gcd g)*T) (hs : Squarefree (q.gcd (8*n+1))) :
    q*(blocked n (g*e)).card*T ≤ q.divisors.card^2*T.divisors.card^2*(g*e) := by
  let l := q.gcd g
  let v := q/l
  have hl : l∣g := Nat.gcd_dvd_right ..
  have h₁ := sparse_singular hg hd hl (hs.squarefree_of_dvd (Nat.dvd_gcd (Nat.gcd_dvd_left ..)
    (hl.trans hd)))
  have hv : v∣q := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)
  have hp : 0<e := by rw [he]; exact Nat.mul_pos (Nat.pos_of_dvd_of_pos hv hq) ht
  have h₂ : (blocked n e).card ≤ q.divisors.card^2*T.divisors.card^2 := by
    apply (clean_roots ho hc).trans
    have hu : e.divisors.card ≤ q.divisors.card*T.divisors.card := by
      have hh := tau_prod v T
      unfold LogBound.tau at hh
      have h : (v*T).divisors.card ≤ v.divisors.card*T.divisors.card := by exact_mod_cast hh
      rw [he]
      exact h.trans (Nat.mul_le_mul_right _ (card_le_card (Nat.divisors_subset_of_dvd hq.ne' hv)))
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hu _
  have hh : l*e=q*T := by rw [he,← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]
  rw [blocked_mul hg hp (hc.of_dvd_right hd).symm]
  calc
    _ = l*(blocked n g).card*(blocked n e).card*e := by
      rw [show q*((blocked n g).card*(blocked n e).card)*T = q*T*((blocked n g).card*(blocked n e).card) by ring,← hh];ring
    _ ≤ g*(q.divisors.card^2*T.divisors.card^2)*e := Nat.mul_le_mul_right _ (Nat.mul_le_mul h₁ h₂)
    _ = _ := by ring

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)

theorem coeff_abs (n d : ℕ) : |coeffAt n d 0 1| = ((blocked n d).card:ℝ)/d := by
  simp [coeffAt,abs_div,abs_mul,amp_chi]

theorem cyl_cost (hw : shallow n D) (hq : 0<q) (hs : Squarefree (q.gcd (8*n+1))) :
    q*|cyl n D q 0 1| ≤ LogBound.tau (8*n+1)*(LogBound.tau q)^2*av D 2 := by
  let S := (roughSet 2 D).filter (q∣·)
  let P := (8*n+1).divisors ×ˢ Icc 1 D
  let f (z : ℕ × ℕ) := LogBound.tau q^2* (LogBound.tau z.2^2/z.2)
  let F (z : ℕ × ℕ) := z.1*(q/q.gcd z.1*z.2)
  have hn (z) : 0≤f z := mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  have hf : ∑ z ∈ P, f z = LogBound.tau (8*n+1)*LogBound.tau q^2*av D 2 := by
    rw [sum_product]
    simp only [f,← mul_sum,sum_const,nsmul_eq_mul,av,LogBound.tau,mul_assoc]
    ring
  have hh : ∑ d ∈ S, ∑ z ∈ P with F z=d, f z ≤ ∑ z ∈ P, f z := by
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => hn _)
  rw [cyl,← sum_filter,← hf]
  apply le_trans _ hh
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (Nat.cast_nonneg q)).trans
  rw [mul_sum]
  refine sum_le_sum fun d h => ?_
  obtain ⟨hd,hqd⟩ := mem_filter.mp h
  obtain ⟨hp,hl,ho⟩ := odd_mem.mp hd
  rw [coeff_abs]
  rcases (blocked n d).eq_empty_or_nonempty with hz|⟨x,hx⟩
  · rw [hz,card_empty,Nat.cast_zero,zero_div,mul_zero]
    exact sum_nonneg fun _ _ => hn _
  let g := d.gcd (8*n+1)
  have hg : g∣8*n+1 := Nat.gcd_dvd_right ..
  have h₀ : g∣d := Nat.gcd_dvd_left ..
  obtain ⟨e,he⟩ := (show g∣d from Nat.gcd_dvd_left ..)
  have hc := gcd_rest hw hl ho (mem_filter.mp hx).2 he (show g=d.gcd _ from rfl)
  have h₁ : e∣d := by rw [he];exact dvd_mul_left ..
  obtain ⟨t,ht⟩ := reduced_div hq (show q∣g*e by rwa [← he])
  have h₂ : t∣d := dvd_trans (show t∣e by rw [ht];exact dvd_mul_left ..) h₁
  have ht' := Nat.pos_of_dvd_of_pos h₂ hp
  have hv : (g,t)∈P.filter (fun z => F z=d) := by
    exact mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hg,by omega⟩,
      mem_Icc.mpr ⟨ht',(Nat.le_of_dvd hp h₂).trans hl⟩⟩,by dsimp [F];rw [← ht,← he]⟩
  apply le_trans _ (single_le_sum (f:=f) (fun _ _ => hn _) hv)
  dsimp only [f]
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh' := decompose_cost hq (Nat.pos_of_dvd_of_pos h₀ hp) ht' hg (odd_dvd ho h₁) hc ht hs
  rw [← he] at hh'
  unfold LogBound.tau
  exact_mod_cast hh'

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)

theorem rootAmp_le (n q b : ℕ) : ‖rootAmp n q b‖ ≤ 1 := by
  rw [rootAmp,rootAvg,norm_div,Complex.norm_natCast]
  have he : ‖∑ x ∈ blocked n q, conj (psi q (b*x))‖ ≤ ((blocked n q).card:ℝ) := by
    apply (norm_sum_le ..).trans
    simp [psi,Wave.e_norm]
  exact div_le_one_of_le₀ he (Nat.cast_nonneg _)

def ampPrice (n D : ℕ) := LogBound.tau (8*n+1)*har D ^4

theorem ampPrice_nn (n D : ℕ) : 0≤ampPrice n D :=
  mul_nonneg (tau_pos _) (by positivity)

theorem atom_bound (hw : shallow n D) (hq : q ∈ roughSet 2 D) (hb : b∈red q) :
    q*‖atom n D 0 1 ⟨q,b⟩‖ ≤ ampPrice n D * LogBound.tau q^2 := by
  obtain ⟨hp,hl,_⟩ := odd_mem.mp hq
  simp only [atom,_root_.norm_mul,Complex.norm_real,Real.norm_eq_abs]
  by_cases ha : rootAmp n q b=0
  · rw [ha,norm_zero,mul_zero,mul_zero]
    exact mul_nonneg (ampPrice_nn _ _) (sq_nonneg _)
  have hs := active_squarefree hw hp hl (mem_red.mp hb).2 ha
  apply (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _)
    (rootAmp_le ..)) (Nat.cast_nonneg _)).trans
  apply (cyl_cost hw hp hs).trans
  rw [ampPrice,mul_right_comm (LogBound.tau (8*n+1))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (av_le D 2) (tau_pos _)) (sq_nonneg _)

def layerSet (q W : ℕ) := (red q).filter fun b => b∈band q W
theorem layer_energy (hs : shallow n D) (hw : 0<W) (hq : q∈roughSet 2 D) :
    W*(∑ b ∈ layerSet q W, ‖atom n D 0 1 ⟨q,b⟩‖^2) ≤
      4*(ampPrice n D)^2*(LogBound.tau q^4/q) := by
  have h₀ := (odd_mem.mp hq).1
  have h₁ : 0<(q:ℝ) := by exact_mod_cast h₀
  have h₂ : (W:ℝ)*(layerSet q W).card ≤ 4*q := by
    have ht := (Nat.mul_le_mul_right W (card_le_card (show layerSet q W ⊆ band q W
      from fun b h => (mem_filter.mp h).2))).trans (band_size hw q)
    rw [mul_comm]
    exact_mod_cast ht
  apply le_trans (b:=(W:ℝ)*∑ _b ∈ layerSet q W,(ampPrice n D*LogBound.tau q^2/q)^2)
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine sum_le_sum fun b hb => pow_le_pow_left₀ (norm_nonneg _) ?_ _
    rw [le_div_iff₀ h₁,mul_comm]
    exact atom_bound hs hq (mem_filter.mp hb).1
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)).trans
  exact le_of_eq (by field_simp)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)

def energyPrice (n D : ℕ) := 4*LogBound.tau (8*n+1)^2 * har D^24

theorem fixed_energy (hs : shallow n D) (hw : 0<W) :
    W*(∑ z ∈ tones D W, ‖atom n D 0 1 z‖^2) ≤ energyPrice n D := by
  rw [tones,sum_sigma,mul_sum]
  apply (sum_le_sum fun q hq => layer_energy hs hw hq).trans
  rw [← mul_sum]
  have he : (∑ q ∈ roughSet 2 D, LogBound.tau q^4/q) ≤ har D^16 := by
    apply le_trans _ (av_le D 4)
    apply sum_le_sum_of_subset_of_nonneg _ (fun q _ _ => div_nonneg (by positivity) (Nat.cast_nonneg _))
    exact fun q h => mem_Icc.mpr ⟨(odd_mem.mp h).1,(odd_mem.mp h).2.1⟩
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by rw [ampPrice,energyPrice];ring)

theorem subset_energy {A : Finset Index} (hs : shallow n D) (hw : 0<W) (ha : A ⊆ tones D W) :
    W*‖∑ z ∈ A, atom n D 0 1 z‖^2 ≤ (A.card:ℝ)*energyPrice n D := by
  have h := sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) (fun z => ‖atom n D 0 1 z‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  apply (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _)
    (norm_sum_le A (atom n D 0 1)) 2).trans h) (Nat.cast_nonneg _)).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => sq_nonneg _))
    (Nat.cast_nonneg _)).trans (fixed_energy hs hw)

theorem survives {A : Finset Index} (hs : shallow n D) (hw : 0<W) (hu : 0≤u)
    (ha : (A.card:ℝ)*energyPrice n D ≤ W*u^2)
    (ht : 2*u < ‖sweep n D W 0 1 t‖) :
    u < ‖∑ z ∈ ({z ∈ tones D W | freq z ≤ t} \ A),atom n D 0 1 z‖ := by
  let S := {z ∈ tones D W | freq z ≤ t}
  have he := subset_energy hs hw (show S ∩ A ⊆ tones D W from
    inter_subset_left.trans (filter_subset ..))
  have hl : 0≤energyPrice n D := by unfold energyPrice;positivity
  have hv := he.trans ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card inter_subset_right)) hl).trans ha)
  have hh : ‖∑ z ∈ S ∩ A, atom n D 0 1 z‖ ≤ u :=
    (sq_le_sq₀ (norm_nonneg _) hu).mp
      (le_of_mul_le_mul_left hv (show (0:ℝ)<W by positivity))
  change 2*u < ‖∑ z ∈ S, atom n D 0 1 z‖ at ht
  have heq : S \ (S ∩ A) = S \ A := by ext z;simp
  rw [← sum_sdiff (show S ∩ A ⊆ S from inter_subset_left),heq] at ht
  change u < ‖∑ z ∈ S \ A,atom n D 0 1 z‖
  linarith only [hh,ht.trans_le (norm_add_le ..)]

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)

def taxed (n D q g : ℕ) : ℝ :=
  if g≤D then (q.gcd g:ℝ)*(blocked n g).card/g else 0

def taxedSum (n D q M : ℕ) := ∑ g ∈ M.divisors, taxed n D q g
theorem taxed_nn (n D q g : ℕ) : 0 ≤ taxed n D q g := by unfold taxed;split <;> positivity
theorem taxedSum_nn (n D q M : ℕ) : 0 ≤ taxedSum n D q M :=
  sum_nonneg fun _ _ => taxed_nn ..

theorem taxed_mul (hc : a.Coprime b) (ha : 0<a) (hb : 0<b) (n D q : ℕ) :
    taxed n D q (a*b) ≤ taxed n D q a * taxed n D q b := by
  by_cases he : a*b≤D
  · rw [taxed,taxed,taxed,if_pos he,if_pos ((Nat.le_mul_of_pos_right a hb).trans he),
      if_pos ((Nat.le_mul_of_pos_left b ha).trans he),blocked_mul ha hb hc,hc.gcd_mul q]
    push_cast
    exact le_of_eq (by ring)
  rw [taxed,if_neg he]
  exact mul_nonneg (taxed_nn ..) (taxed_nn ..)

theorem taxed_coprime (hc : q.Coprime M) (n D : ℕ) : taxedSum n D q M ≤ badLight n D M := by
  refine sum_le_sum fun g hg => ?_
  have hd := (Nat.mem_divisors.mp hg).1
  have hp := Nat.pos_of_mem_divisors hg
  rw [taxed,(hc.of_dvd_right hd).gcd_eq_one,Nat.cast_one,one_mul,toll]
  split
  · have hh : 1≤g.divisors.card := Finset.card_pos.mpr
      ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hp.ne'⟩⟩
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (by unfold LogBound.tau;exact_mod_cast hh)) (Nat.cast_nonneg _)
  exact le_rfl

theorem taxed_prime (hw : shallow n D) (hp : p.Prime) (hd : p^k∣8*n+1)
    (hs : Squarefree (q.gcd (8*n+1))) :
    taxedSum n D q (p^k) ≤ 5 := by
  rw [taxedSum,Nat.sum_divisors_prime_pow hp]
  have h (i : ℕ) (hi : i∈range (k+1)) : taxed n D q (p^i) ≤ if i<5 then 1 else 0 := by
    have hm := (pow_dvd_pow p (show i≤k from Nat.le_of_lt_succ (mem_range.mp hi))).trans hd
    unfold taxed
    split
    · rename_i hl
      have he : i<5 := by
        by_contra! he
        exact hw p hp ((Nat.pow_le_pow_right hp.pos he).trans hl)
          ((pow_dvd_pow p (show 4 ≤ i by omega)).trans hm)
      rw [if_pos he,div_le_one (by exact_mod_cast pow_pos hp.pos i : (0:ℝ) < ↑(p^i:ℕ))]
      exact_mod_cast sparse_singular (pow_pos hp.pos i) hm (Nat.gcd_dvd_right q _)
        (hs.squarefree_of_dvd (Nat.dvd_gcd (Nat.gcd_dvd_left ..) ((Nat.gcd_dvd_right ..).trans hm)))
    split <;> norm_num
  apply (sum_le_sum h).trans
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hsub : (range (k+1)).filter (fun i => i<5) ⊆ range 5 := fun _ h =>
    mem_range.mpr (mem_filter.mp h).2
  exact_mod_cast (card_le_card hsub).trans_eq (card_range 5)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)

theorem tau_up (hb : 0<b) (ha : a∣b) : LogBound.tau a ≤ LogBound.tau b :=
  Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hb.ne' ha))

theorem tau_min (hp : 0<p) : 1≤LogBound.tau p := by
  have := tau_up hp (one_dvd p)
  simpa [LogBound.tau] using this

theorem taxed_bound (hw : shallow n D) (hd : M∣8*n+1) (hs : Squarefree (q.gcd (8*n+1))) :
    taxedSum n D q M ≤ LogBound.tau (q.gcd M)^3 * rev M^14 := by
  induction M using Nat.recOnPrimeCoprime with
  | zero => simp at hd
  | prime_pow p k hp =>
    by_cases hc : q.Coprime (p^k)
    · rw [hc.gcd_eq_one,show LogBound.tau 1=1 by simp [LogBound.tau],one_pow,one_mul]
      exact (taxed_coprime hc _ _).trans (bad_bound hw hd)
    have hk : 0<k := Nat.pos_of_ne_zero (by rintro rfl;simp at hc)
    have hv : 1≤rev (p^k) := le_trans (le_add_of_nonneg_right (by positivity)) (rev_low hp hk)
    have hq : p∣q := by
      by_contra! hn
      exact hc ((hp.coprime_iff_not_dvd.mpr hn).symm.pow_right k)
    have ht := tau_up (Nat.gcd_pos_of_pos_right q (pow_pos hp.pos k))
      (Nat.dvd_gcd hq (dvd_pow_self p hk.ne'))
    rw [tau_prime hp] at ht
    apply (taxed_prime hw hp hd hs).trans
    exact le_trans (b:=(2:ℝ)^3*1^14) (by norm_num)
      (mul_le_mul (pow_le_pow_left₀ (by norm_num) ht _) (pow_le_pow_left₀ zero_le_one hv _)
        (by positivity) (by positivity))
  | coprime a b ha hb hc ih ij =>
    have hg := Nat.Coprime.of_dvd (Nat.gcd_dvd_right q a) (Nat.gcd_dvd_right q b) hc
    rw [hc.gcd_mul q,tau_coprime hg,rev_mul hc,mul_pow,mul_pow,mul_mul_mul_comm]
    apply le_trans _ (mul_le_mul (ih (dvd_trans (dvd_mul_right ..) hd))
      (ij (dvd_trans (dvd_mul_left ..) hd)) (taxedSum_nn ..)
      (mul_nonneg (pow_nonneg (tau_pos _) _) (pow_nonneg (rev_nn _) _)))
    unfold taxedSum
    rw [Local.divisor_product hc,sum_mul_sum]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    have h := (Nat.mem_divisors.mp hi).1
    have h' := (Nat.mem_divisors.mp hj).1
    exact taxed_mul (Nat.Coprime.of_dvd h h' hc)
      (Nat.pos_of_mem_divisors hi) (Nat.pos_of_mem_divisors hj) _ _ _

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)

theorem local_ratio (hq : 0<q) (hg : 0<g) (ht : 0<T) (hl : g≤D)
    (hd : g∣8*n+1) (ho : e%2=1) (hc : e.Coprime (8*n+1))
    (he : e=q/(q.gcd g)*T) :
    q*(((blocked n (g*e)).card:ℝ)/↑(g*e:ℕ))*LogBound.tau (q.gcd g)^3 ≤
      taxed n D q g * (LogBound.tau q^3*(LogBound.tau T^2/T)) := by
  let l := q.gcd g
  let v := q/l
  have hv : v∣q := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)
  have h₀ := Nat.pos_of_dvd_of_pos hv hq
  have h₁ : l*v=q := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have he' : e=v*T := he
  have hv' : v∣e := ⟨T,he'⟩
  have hl' : l∣8*n+1 := dvd_trans (Nat.gcd_dvd_right ..) hd
  have hp : 0<e := he'.symm ▸ Nat.mul_pos h₀ ht
  have h₂ : ((blocked n e).card:ℝ) ≤ LogBound.tau v^3*LogBound.tau T^2 := by
    have hh : ((blocked n e).card:ℝ) ≤ LogBound.tau e^2 := by
      unfold LogBound.tau;exact_mod_cast clean_roots ho hc
    apply hh.trans
    rw [he']
    apply (pow_le_pow_left₀ (tau_pos _) (tau_prod v T) 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (tau_min h₀) (by decide)) (sq_nonneg _)
  have he₃ : LogBound.tau q=LogBound.tau l*LogBound.tau v := by
    conv => lhs; rw [← h₁]
    exact tau_coprime (Nat.Coprime.of_dvd hv' hl' hc).symm
  rw [taxed,if_pos hl,he₃,blocked_mul hg hp (hc.of_dvd_right hd).symm,Nat.cast_mul,Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
      (by positivity)) (Nat.cast_nonneg _)) (pow_nonneg (tau_pos _) _)).trans
  have hh : (q:ℝ)*T=l*(e:ℝ) := by
    exact_mod_cast (show q*T=l*e by rw [he',← mul_assoc,h₁])
  change _ ≤ ((l:ℝ)*_/_)*_
  apply le_of_eq
  field_simp
  unfold l at *
  linear_combination ((blocked n g).card:ℝ) * LogBound.tau v^3 * LogBound.tau T^2 *
    LogBound.tau (q.gcd g)^3 * hh

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
theorem weighted_cyl (hw : shallow n D) (hq : 0<q) :
    q*|cyl n D q 0 1| * LogBound.tau (q.gcd (8*n+1))^3 ≤ taxedSum n D q (8*n+1)*(LogBound.tau q^3*av D 2) := by
  let S := (roughSet 2 D).filter (q∣·)
  let P := (8*n+1).divisors ×ˢ Icc 1 D
  let f (z : ℕ × ℕ) := taxed n D q z.1 * (LogBound.tau q^3* (LogBound.tau z.2^2/z.2))
  let F (z : ℕ × ℕ) := z.1*(q/q.gcd z.1*z.2)
  have hn (z) : 0≤f z := mul_nonneg (taxed_nn ..) (mul_nonneg
    (pow_nonneg (tau_pos _) _) (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))
  have hf : ∑ z ∈ P, f z = taxedSum n D q (8*n+1)*(LogBound.tau q^3*av D 2) := by
    rw [sum_product,taxedSum,sum_mul,av]
    exact sum_congr rfl fun g _ => by simp only [f,mul_sum]
  have hh : ∑ d ∈ S, ∑ z ∈ P with F z=d, f z ≤ ∑ z ∈ P, f z := by
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => hn _)
  rw [cyl,← sum_filter,← hf]
  apply le_trans _ hh
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..)
    (Nat.cast_nonneg q)) (pow_nonneg (tau_pos _) _)).trans
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun d h => ?_
  obtain ⟨hd,hqd⟩ := mem_filter.mp h
  obtain ⟨hp,hl,ho⟩ := odd_mem.mp hd
  rw [coeff_abs]
  rcases (blocked n d).eq_empty_or_nonempty with hz|⟨x,hx⟩
  · rw [hz,card_empty,Nat.cast_zero,zero_div,mul_zero,zero_mul]
    exact sum_nonneg fun _ _ => hn _
  let g := d.gcd (8*n+1)
  have hg : g∣8*n+1 := Nat.gcd_dvd_right ..
  have h₀ : g∣d := Nat.gcd_dvd_left ..
  obtain ⟨e,he⟩ := (show g∣d from Nat.gcd_dvd_left ..)
  have hc := gcd_rest hw hl ho (mem_filter.mp hx).2 he (show g=d.gcd _ from rfl)
  have h₁ : e∣d := by rw [he];exact dvd_mul_left ..
  obtain ⟨t,ht⟩ := reduced_div hq (show q∣g*e by rwa [← he])
  have h₂ : t∣d := dvd_trans (show t∣e by rw [ht];exact dvd_mul_left ..) h₁
  have ht' := Nat.pos_of_dvd_of_pos h₂ hp
  have hv : (g,t)∈P.filter (fun z => F z=d) := by
    exact mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hg,by omega⟩,
      mem_Icc.mpr ⟨ht',(Nat.le_of_dvd hp h₂).trans hl⟩⟩,by dsimp [F];rw [← ht,← he]⟩
  apply le_trans _ (single_le_sum (f:=f) (fun _ _ => hn _) hv)

  have heq : q.gcd (8*n+1) = q.gcd g := by
    unfold g
    rw [← Nat.gcd_assoc,Nat.gcd_eq_left hqd]
  rw [heq]
  have h' := local_ratio hq (Nat.pos_of_dvd_of_pos h₀ hp) ht'
    ((Nat.le_of_dvd hp h₀).trans hl) hg (odd_dvd ho h₁) hc ht
  rw [← he] at h'
  exact h'

def logPrice (n D : ℕ) := rev (8*n+1)^14*har D^4

theorem logPrice_nn (n D : ℕ) : 0≤logPrice n D := by unfold logPrice;positivity

theorem cyl_log (hw : shallow n D) (hq : 0<q) (hs : Squarefree (q.gcd (8*n+1))) :
    q*|cyl n D q 0 1| ≤ logPrice n D * LogBound.tau q^3 := by
  have ht := weighted_cyl hw hq
  have ha := taxed_bound hw (dvd_refl _) hs
  have hx := av_le D 2
  have hv : 0≤av D 2 := sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hp : 0<LogBound.tau (q.gcd (8*n+1)) :=
    zero_lt_one.trans_le (tau_min (Nat.gcd_pos_of_pos_left _ hq))
  have hh := mul_le_mul ha (mul_le_mul_of_nonneg_left hx (pow_nonneg (tau_pos q) 3))
    (mul_nonneg (pow_nonneg (tau_pos _) _) hv)
    (mul_nonneg (pow_nonneg hp.le _) (pow_nonneg (rev_nn _) _))
  apply le_of_mul_le_mul_right _ (pow_pos hp 3)
  apply (ht.trans hh).trans_eq
  rw [logPrice]
  ring

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
theorem atom_log (hw : shallow n D) (hq : q ∈ roughSet 2 D) (hb : b∈red q) :
    q*‖atom n D 0 1 ⟨q,b⟩‖ ≤ logPrice n D * LogBound.tau q^3 := by
  obtain ⟨hp,hl,_⟩ := odd_mem.mp hq
  simp only [atom,_root_.norm_mul,Complex.norm_real,Real.norm_eq_abs]
  by_cases ha : rootAmp n q b=0
  · rw [ha,norm_zero,mul_zero,mul_zero]
    exact mul_nonneg (logPrice_nn _ _) (pow_nonneg (tau_pos _) _)
  have hs := active_squarefree hw hp hl (mem_red.mp hb).2 ha
  apply (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _)
    (rootAmp_le ..)) (Nat.cast_nonneg _)).trans
  exact cyl_log hw hp hs

theorem layer_log (hs : shallow n D) (hw : 0<W) (hq : q∈roughSet 2 D) :
    W*(∑ b ∈ layerSet q W, ‖atom n D 0 1 ⟨q,b⟩‖^2) ≤
      4*(logPrice n D)^2*(LogBound.tau q^6/q) := by
  have h₀ := (odd_mem.mp hq).1
  have h₁ : 0<(q:ℝ) := by exact_mod_cast h₀
  have h₂ : (W:ℝ)*(layerSet q W).card ≤ 4*q := by
    have ht := (Nat.mul_le_mul_right W (card_le_card (show layerSet q W ⊆ band q W
      from fun b h => (mem_filter.mp h).2))).trans (band_size hw q)
    rw [mul_comm]
    exact_mod_cast ht
  apply le_trans (b:=(W:ℝ)*∑ _b ∈ layerSet q W,(logPrice n D*LogBound.tau q^3/q)^2)
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine sum_le_sum fun b hb => pow_le_pow_left₀ (norm_nonneg _) ?_ _
    rw [le_div_iff₀ h₁,mul_comm]
    exact atom_log hs hq (mem_filter.mp hb).1
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)).trans
  exact le_of_eq (by field_simp)

def logEnergy (n D : ℕ) := 4*rev (8*n+1)^28 * har D^72

theorem fixed_log (hs : shallow n D) (hw : 0<W) :
    W*(∑ z ∈ tones D W, ‖atom n D 0 1 z‖^2) ≤ logEnergy n D := by
  rw [tones,sum_sigma,mul_sum]
  apply (sum_le_sum fun q hq => layer_log hs hw hq).trans
  rw [← mul_sum]
  have he : (∑ q ∈ roughSet 2 D, LogBound.tau q^6/q) ≤ har D^64 := by
    apply le_trans _ (av_le D 6)
    apply sum_le_sum_of_subset_of_nonneg _ (fun q _ _ => div_nonneg (by positivity) (Nat.cast_nonneg _))
    exact fun q h => mem_Icc.mpr ⟨(odd_mem.mp h).1,(odd_mem.mp h).2.1⟩
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by rw [logPrice,logEnergy];ring)

theorem subset_log {A : Finset Index} (hs : shallow n D) (hw : 0<W) (ha : A ⊆ tones D W) :
    W*‖∑ z ∈ A, atom n D 0 1 z‖^2 ≤ (A.card:ℝ)*logEnergy n D := by
  have h := sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) (fun z => ‖atom n D 0 1 z‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  apply (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _)
    (norm_sum_le A (atom n D 0 1)) 2).trans h) (Nat.cast_nonneg _)).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => sq_nonneg _))
    (Nat.cast_nonneg _)).trans (fixed_log hs hw)

theorem survives_log {A : Finset Index} (hs : shallow n D) (hw : 0<W) (hu : 0≤u)
    (ha : (A.card:ℝ)*logEnergy n D ≤ W*u^2)
    (ht : 2*u < ‖sweep n D W 0 1 t‖) :
    u < ‖∑ z ∈ ({z ∈ tones D W | freq z ≤ t} \ A),atom n D 0 1 z‖ := by
  let S := {z ∈ tones D W | freq z ≤ t}
  have he := subset_log hs hw (show S ∩ A ⊆ tones D W from
    inter_subset_left.trans (filter_subset ..))
  have hl : 0≤logEnergy n D := by unfold logEnergy;positivity
  have hv := he.trans ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card inter_subset_right)) hl).trans ha)
  have hh : ‖∑ z ∈ S ∩ A, atom n D 0 1 z‖ ≤ u :=
    (sq_le_sq₀ (norm_nonneg _) hu).mp
      (le_of_mul_le_mul_left hv (show (0:ℝ)<W by positivity))
  change 2*u < ‖∑ z ∈ S, atom n D 0 1 z‖ at ht
  have heq : S \ (S ∩ A) = S \ A := by ext z;simp
  rw [← sum_sdiff (show S ∩ A ⊆ S from inter_subset_left),heq] at ht
  change u < ‖∑ z ∈ S \ A,atom n D 0 1 z‖
  linarith only [hh,ht.trans_le (norm_add_le ..)]

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)

def windowAt (n w : ℕ) := width n (laps (64*w))
def marginAt (w : ℕ) := allowance (laps (64*w)) (scaleUp w) / 2
def deleteCap (b w : ℕ) := 2^(b/4-200*w)

theorem cycles_small (hw : 64≤w) : cycles (laps (64*w)) ≤ 2^w := by
  have hs := square_floor hw
  have hl := Nat.le_self_pow (by decide : 2≠0) w
  have ht := Nat.pow_le_pow_right (by decide : 0<2) (show w-1≤w by omega)
  unfold cycles laps
  omega

theorem margin_min (hw : 64≤w) : 1/(2:ℝ)^(22*w) ≤ marginAt w := by
  have hh : 2*(512*cycles (laps (64*w))+1) ≤ 2^(2*w) := by
    have := cycles_small hw
    have h : 0<2^w := by positivity
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0<2) (by omega : w+11≤2*w))
    rw [pow_add];omega
  rw [marginAt,allowance,div_div]
  apply le_trans _ (div_le_div_of_nonneg_right (seed_floor hw) (by positivity))
  rw [div_div]
  have ht : (512*(cycles (laps (64*w)):ℝ)+1)*2 ≤ 2^(2*w) := by
    rw [mul_comm]
    exact_mod_cast hh
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  apply (mul_le_mul_of_nonneg_left ht (by positivity)).trans
  rw [← pow_add,show 20*w+2*w=22*w by omega]

theorem LargeAt.width_min (g : LargeAt n w) :
    2^(bits n/4-4*w) ≤ windowAt n w := by
  have hw := g.wide
  have hb := g.linear
  have hv : 0 < 8*cycles (laps (64*w)) := by unfold cycles;omega
  rw [windowAt,width,Nat.le_div_iff_mul_le hv]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<3)
  apply (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp
  apply le_trans _ g.hgt.le
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<32)
  apply le_trans _ g.lower
  have he : 3*(2^(bits n/4-4*w)*(8*cycles (laps (64*w)))) ≤ 2^(bits n/4-4*w+5+w) := by
    rw [pow_add,pow_add]
    have := Nat.mul_le_mul_left (2^(bits n/4-4*w)) (cycles_small hw)
    linarith only [this,show 0≤2^(bits n/4-4*w)*2^w by positivity]
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 4)).trans
  rw [show (32:ℕ)=2^5 by decide,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)

theorem LargeAt.energy_cap (g : LargeAt n w) (hd : D≤2*spanT n) : logEnergy n D ≤ 2^(128*w) := by
  have hw := g.wide
  have hb := g.high
  have hp : 0<2^w := by positivity
  have hr : rev (8*n+1) ≤ (2:ℝ)^(w+6) := by
    apply (rev_bound n).trans
    have he : 4*Nat.log 2 (bits n)+54 ≤ 2^(w+6) := by
      rw [pow_add]; have := Nat.log_le_self 2 (bits n);omega
    exact_mod_cast he
  have hh : har D ≤ (2:ℝ)^(w+2) := by
    apply ((har_mono (hd.trans g.top)).trans (har_pow _)).trans
    have he : bits n+1+1≤2^(w+2) := by rw [pow_add];omega
    exact_mod_cast he
  have ht : 0≤har D := by unfold har;positivity
  unfold logEnergy
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rev_nn _) hr 28)
    (show (0:ℝ)≤4 by norm_num)) (pow_le_pow_left₀ ht hh 72) (by positivity) (by positivity)).trans
  rw [show (4:ℝ)=2^2 by norm_num,← pow_mul,← pow_mul,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem deletion_cost (g : LargeAt n w) (hd : D≤2*spanT n)
    (ha : k≤deleteCap (bits n) w) :
    k*logEnergy n D ≤ (windowAt n w:ℝ)*marginAt w^2 := by
  have hw := g.wide
  have hl := g.linear
  have hk : (k:ℝ)≤2^(bits n/4-200*w) := by exact_mod_cast ha
  have hf : (2:ℝ)^(bits n/4-4*w) ≤ windowAt n w := by exact_mod_cast g.width_min
  apply (mul_le_mul hk (g.energy_cap hd) (by unfold logEnergy;positivity) (by positivity)).trans
  apply le_trans _ (mul_le_mul hf (pow_le_pow_left₀ (by positivity)
    (margin_min hw) 2) (by positivity) (by positivity))
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),
    ← pow_mul,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)

def persistentPrefix (n w : ℕ) :=
  ∃ d ∈ transition (spanT n), ∃ z ∈ tones d (windowAt n w),
    ∀ A : Finset Index, A.card ≤ deleteCap (bits n) w →
      marginAt w < ‖∑ v ∈ ({v ∈ tones d (windowAt n w) | freq v ≤ freq z} \ A),
        atom n d 0 1 v‖

theorem persistent (g : LargeAt n w) (hs : shallow n (2*spanT n))
    (hb : burst n (64*w) (scaleUp w)) : persistentPrefix n w := by
  obtain ⟨d,hd,z,hz,ht⟩ := hb
  have hh := (mem_Icc.mp hd).2
  have hw : 0<windowAt n w := (by positivity : 0<2^(bits n/4-4*w)).trans_le g.width_min
  have hu : 0 < marginAt w := (by positivity : (0:ℝ)<1/2^(22*w)).trans_le (margin_min g.wide)
  refine ⟨d,hd,z,hz,fun A ha => ?_⟩
  apply survives_log (fun p hp h => hs p hp (h.trans hh) : shallow n d) hw hu.le
    (deletion_cost g hh ha)
  rw [marginAt,mul_div_cancel₀ _ (by norm_num)]
  exact ht

theorem prefix_large (g : LargeAt n w) (hp : persistentPrefix n w) :
    ∃ d ∈ transition (spanT n), ∃ z ∈ tones d (windowAt n w),
      deleteCap (bits n) w < ({v ∈ tones d (windowAt n w) |
        freq v ≤ freq z ∧ atom n d 0 1 v ≠ 0} : Finset Index).card := by
  obtain ⟨d,hd,z,hz,h⟩ := hp
  have hu : 0 < marginAt w := (by positivity : (0:ℝ)<1/2^(22*w)).trans_le (margin_min g.wide)
  refine ⟨d,hd,z,hz,?_⟩
  by_contra! hl
  specialize h _ hl
  rw [sum_eq_zero,norm_zero] at h
  · exact hu.not_gt h
  intro v hv
  obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
  obtain ⟨hv,hv₁⟩ := mem_filter.mp hv
  by_contra hn
  exact hv' (mem_filter.mpr ⟨hv,hv₁,hn⟩)

def concentrated (n w : ℕ) :=
  n ∈ flaggedAll (bits n) w ∨ (n ∈ strong (bits n) w ∧ persistentPrefix n w)

theorem concentrated_of (hc : candidate n) (hw : 64≤rankBits n) :
    concentrated n (rankBits n) := by
  unfold concentrated
  have hj := hc.2.2.2.2 hw
  unfold joint at hj
  exact Or.imp_right (fun h => And.intro h.2 (persistent (make_large hw) hc.2.2.1 h.1)) hj

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)

theorem psi_product (hq : 0<q) (hp : 0<p) (a b x : ℕ) :
    psi (q*p) ((b*p+a*q)*x) = psi q (b*(x%q))*psi p (a*(x%p)) := by
  rw [psi_eq hq (show b*(x%q) ≡ b*x [MOD q] from
    (show x%q≡x [MOD q] from Nat.mod_mod ..).mul_left b),
    psi_eq hp (show a*(x%p) ≡ a*x [MOD p] from
    (show x%p≡x [MOD p] from Nat.mod_mod ..).mul_left a),
    add_mul,psi_add,show b*p*x=p*(b*x) by ring,show a*q*x=q*(a*x) by ring,
    psi_cancel hq]
  conv => lhs; lhs; rw [mul_comm q p,psi_cancel hp]

theorem rootAmp_mul (hq : 0<q) (hp : 0<p) (hc : q.Coprime p) (n a b : ℕ) :
    rootAmp n q b * rootAmp n p a = rootAmp n (q*p) (b*p+a*q) := by
  rw [rootAmp,rootAmp,rootAmp,rootAvg,rootAvg,rootAvg,div_mul_div_comm,
    blocked_mul hq hp hc,Nat.cast_mul,sum_mul_sum]
  apply congrArg (· / (((blocked n q).card:ℂ) * (blocked n p).card))
  rw [← RedLog.block_crt hq hp hc n (fun x y => conj (psi q (b*x)) * conj (psi p (a*y)))]
  exact sum_congr rfl fun x _ => by rw [psi_product hq hp,map_mul]

theorem rootAmp_conj (hp : 0<p) (ha : a≤p) (n : ℕ) :
    conj (rootAmp n p a) = rootAmp n p (p-a) := by
  rw [rootAmp,rootAmp,rootAvg,rootAvg,map_div₀,map_natCast,map_sum]
  apply congrArg (· / ((blocked n p).card:ℂ))
  refine sum_congr rfl fun x _ => ?_
  have he : psi p ((p-a)*x)*psi p (a*x)=1 := by
    rw [← psi_add,← add_mul,Nat.sub_add_cancel ha,psi_eq hp
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right p x)),psi_zero]
  apply congrArg conj
  rw [← mul_one (conj _),← he,mul_left_comm]
  have h₁ : conj (psi p (a*x))*psi p (a*x)=1 := by
    rw [mul_comm,psi,← Wave.e_neg,← Wave.e_add,add_neg_cancel,Wave.e_zero]
  rw [h₁,mul_one]

theorem rootAmp_pair (hq : 0<q) (hp : 0<p) (hc : q.Coprime p) (ha : a≤p) (n b : ℕ) :
    rootAmp n q b * conj (rootAmp n p a) = rootAmp n (q*p) (b*p+(p-a)*q) := by
  rw [rootAmp_conj hp ha,rootAmp_mul hq hp hc]

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)

def offDiag (S : Finset Index) (f : Index → ℂ) :=
  ∑ i ∈ S, ∑ j ∈ S.erase i, (f i * conj (f j)).re

theorem sq_off (S : Finset Index) (f : Index → ℂ) :
    ‖∑ i ∈ S,f i‖^2 = offDiag S f + ∑ i ∈ S,‖f i‖^2 := by
  have he (x : ℂ) : ‖x‖^2 = (x * conj x).re := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rw [he,map_sum,sum_mul_sum,Complex.re_sum,offDiag,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [Complex.re_sum,he]
  exact (sum_erase_add _ _ hi).symm

theorem off_required (g : LargeAt n w) (hs : shallow n (2*spanT n))
    (hb : burst n (64*w) (scaleUp w)) :
    ∃ d ∈ transition (spanT n), ∃ z ∈ tones d (windowAt n w),
      3*marginAt w^2 < offDiag {v ∈ tones d (windowAt n w) | freq v ≤ freq z}
        (atom n d 0 1) := by
  obtain ⟨d,hd,z,hz,ht⟩ := hb
  refine ⟨d,hd,z,hz,?_⟩
  let S := {v ∈ tones d (windowAt n w) | freq v ≤ freq z}
  have hu : 0 < marginAt w := (by positivity : (0:ℝ)<1/2^(22*w)).trans_le (margin_min g.wide)
  have hh := (mem_Icc.mp hd).2
  have hw : 0<windowAt n w := (by positivity : 0<2^(bits n/4-4*w)).trans_le g.width_min
  have hc := deletion_cost g hh (show 1≤deleteCap (bits n) w by unfold deleteCap;exact Nat.one_le_pow _ _ (by decide))
  rw [Nat.cast_one,one_mul] at hc
  have hl := fixed_log (fun p hp h => hs p hp (h.trans hh) : shallow n d) hw
  have he := le_of_mul_le_mul_left (hl.trans hc) (show (0:ℝ)<windowAt n w by positivity)
  have hn : (∑ v ∈ S, ‖atom n d 0 1 v‖^2) ≤ marginAt w^2 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)).trans he
  have ha : 2*marginAt w < ‖∑ v ∈ S,atom n d 0 1 v‖ := by
    rw [marginAt,mul_div_cancel₀ _ (by norm_num)]
    exact ht
  have hx := pow_lt_pow_left₀ ha (by positivity) (by decide : 2≠0)
  rw [sq_off] at hx
  change 3*marginAt w^2 < offDiag S _
  linarith only [hn,hx]

end
end A262954.Window
