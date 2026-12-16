import Bridge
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
