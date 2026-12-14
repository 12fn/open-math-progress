import TestMom
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

def safe (c n i : ℕ) := c=2 ∨ ∀ t : ℕ, ¬n ≡ i^4+8*t^2 [MOD 56]
def sites (c n d : ℕ) := {i ∈ range (56*d) | safe c n i ∧ 8*i^4 ≡ 8*n+1 [MOD d]}

theorem occurs (hd : 0<d) (hi : i^4<n) (c : ℕ) :
    i%(56*d) ∈ sites c n d ↔ safe c n i ∧ d ∣ res n i := by
  have h : i%(56*d) ≡ i [MOD 56*d] := Nat.mod_mod _ _
  have hs := (h.of_dvd (dvd_mul_right 56 d)).pow 4
  have he := ((h.of_dvd (dvd_mul_left d 56)).pow 4).mul_left 8
  have h₁ : safe c n (i%(56*d)) ↔ safe c n i := by
    unfold safe
    exact or_congr_right <| forall_congr' fun t => not_congr
      ⟨fun g => g.trans (hs.add_right _),fun g => g.trans (hs.symm.add_right _)⟩
  rw [sites,mem_filter,mem_range,and_iff_right (Nat.mod_lt _ (by positivity)),h₁,
      show res n i = 8*n+1-8*i^4 by unfold res;omega,← Nat.modEq_iff_dvd' (by omega)]
  exact and_congr_right fun _ => ⟨he.symm.trans, he.trans⟩

def present (c n i : ℕ) := if safe c n i then sigma c (res n i) else 0
def uniqueAt (n H r : ℕ) := ∀ i<H, i≠r → ∀ c, c=1 ∨ c=2 → present c n i=0

structure Data (n H T : ℕ) : Prop where
  pos : 0<T
  upper : 8*n+1≤T^2
  lower : 3*T^2+32*H^4 ≤ 4*(8*n+1)
  size : H^4≤n

theorem Data.lt (g : Data n H T) (hi : i<H) : i^4<n :=
  (Nat.pow_lt_pow_left hi (by decide : 4≠0)).trans_le g.size

theorem one (hf : ¬GoalAt n) (g : Data n H T) (hp : 0<H) :
    ∃ r<H, uniqueAt n H r := by
  have he (i) (hi : i<H) (h : ¬∃ y, OMA.S_oeis_a262954.P n i y)
      (c) (hc : c=1 ∨ c=2) : present c n i=0 := by
    unfold present
    split
    · rename_i hh
      rcases hc with rfl|rfl
      · have h₀ (t : ℕ) : n-i^4 ≠ 8*t^2 := by
          intro ht
          have hx := g.lt hi
          exact (hh.resolve_left (by decide)) t (by rw [show i^4+8*t^2=n by omega])
        exact by_contra fun ht => h (second_present hf (g.lt hi) h₀ ht).1
      · exact by_contra fun ht => h (of_sigma (g.lt hi) ht)
    · rfl
  by_cases hh : ∃ i<H, ∃ y, OMA.S_oeis_a262954.P n i y
  · obtain ⟨r,hr,y,hy⟩ := hh
    refine ⟨r,hr,fun i hi hne => he i hi ?_⟩
    rintro ⟨z,hz⟩
    exact hf (ofTwo hy hz (.inl hne.symm))
  exact ⟨0,hp,fun i hi _ => he i hi fun h => hh ⟨i,hi,h⟩⟩

def tone (F : ℕ → Finset ℕ) (c n d i : ℕ) :=
  ((chi c d:ℂ)/(56*d:ℕ)) * ∑ a ∈ sites c n d,
    ∑ h ∈ F (56*d), e (((i:ℝ)-a)*(h/(↑(56*d:ℕ):ℝ)))
def mean (c n d : ℕ) := (chi c d:ℂ)/(56*d:ℕ) * (sites c n d).card

theorem tone_eq (hd : 0<d) (hi : i^4<n) (c : ℕ) :
    tone nonzero c n d i + mean c n d =
      (if safe c n i ∧ d ∣ res n i then (chi c d:ℂ) else 0) := by
  let D := 56*d
  have hv (a : ℕ) (ha : a ∈ sites c n d) :
      (1/(D:ℂ)) * ∑ h ∈ nonzero D, e (((i:ℝ)-a)*(h/(D:ℝ))) =
        (if i%D=a then (1:ℂ) else 0) - 1/(D:ℂ) := by
    rw [← indicator (show 0<D by unfold D;positivity)]
    simp only [Nat.ModEq,Nat.mod_eq_of_lt (show a<D from mem_range.mp (mem_filter.mp ha).1)]
  have hl : (∑ a ∈ sites c n d, if i%D=a then (1:ℂ) else 0) =
      if i%D ∈ sites c n d then 1 else 0 := by simp
  simp only [← occurs hd hi]
  rw [tone,mean,show (chi c d:ℂ)/(56*d:ℕ) = (chi c d:ℂ)*(1/D) by unfold D;ring,
    mul_assoc,mul_sum (sites c n d) _ (1/(D:ℂ)),sum_congr rfl hv,sum_sub_distrib,hl,
    sum_const,nsmul_eq_mul]
  unfold D
  split <;> ring

def slope (T d H : ℕ) := (8:ℝ)*((H:ℝ))^4/(4*d*T)
def chart (n H T d i : ℕ) := pos T (8*n+1) d + (-slope T d H)*(coord 1 H i)^4
def panel (n H T m d i : ℕ) :=
  if 2*d<T then (2:ℝ) else if d≤2*T then vote m (chart n H T d i) else 0

theorem chart_eq (e : Data n H T) (hi : i<H) (hd : 0<d) :
    chart n H T d i = pos T (res n i) d := by
  have hh : 0<H := by omega
  have ht := e.pos
  have ha := (e.lt hi).le
  simp only [chart,pos,coord,slope,res,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
    Nat.cast_ofNat,Nat.cast_sub ha,Nat.cast_pow,show point 1 i=2*i by simp [point,phase]]
  field_simp
  ring

theorem panel_eq (e : Data n H T) (hi : i<H) (hd : 0<d) :
    panel n H T m d i = Majority.weight T m (res n i) d := by
  simp only [Majority.weight,panel,chart_eq e hi hd]

theorem poly_chart (e : Data n H T) (hd : T≤2*d) (hd' : d≤2*T) :
    Poly 1 H 4 2 (chart n H T d) ∧ Poly 1 H 4 2 (fun i => 1-chart n H T d i) := by
  have ht := e.pos
  have hp : 0<d := by omega
  have hb : ((8*n+1:ℕ):ℝ)/d ≤ 2*T := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (show 8*n+1 ≤ 2*T*d by nlinarith [e.upper])
  have hc : |((↑(8*n+1:ℕ):ℝ)/d-d)/(2*T)| ≤ 1 := by
    rw [abs_div,abs_of_nonneg (by positivity : (0:ℝ)≤2*T),div_le_one (by positivity),abs_le]
    exact ⟨by linarith [show (d:ℝ)≤2*T by exact_mod_cast hd',
      show (0:ℝ) ≤ (↑(8*n+1:ℕ):ℝ)/d by positivity],by linarith [Nat.cast_nonneg (α:=ℝ) d]⟩
  have h₁ : |pos T (8*n+1) d| ≤ 1 := by
    unfold pos;rw [abs_le];constructor <;> linarith only [(abs_le.mp hc).1,(abs_le.mp hc).2]
  have h₂ : |1-pos T (8*n+1) d| ≤ 1 := by
    unfold pos;rw [abs_le];constructor <;> linarith only [(abs_le.mp hc).1,(abs_le.mp hc).2]
  have hs : |slope T d H| ≤ 1 := by
    unfold slope
    rw [abs_of_nonneg (by positivity),div_le_one (by positivity)]
    exact_mod_cast (show 8*H^4 ≤ 4*d*T by nlinarith [e.upper,e.size])
  constructor
  · exact ((Majority.Poly.const (j:=4) h₁).add (Majority.Poly.single 4 (-slope T d H))).up le_rfl
      (by rw [abs_neg];linarith only [hs])
  · have he (i) : 1-chart n H T d i =
        (1-pos T (8*n+1) d)+slope T d H*(coord 1 H i)^4 := by unfold chart;ring
    simp_rw [he]
    exact ((Majority.Poly.const (j:=4) h₂).add (Majority.Poly.single 4 (slope T d H))).up le_rfl
      (by linarith only [hs])

theorem poly_panel (e : Data n H T) (d m : ℕ) :
    Poly 1 H (4*N m) (price m) (panel n H T m d) := by
  have he : 2 ≤ price m := by
    unfold price
    exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))
  unfold panel
  by_cases hd : 2*d<T
  · simp only [if_pos hd]
    exact Majority.Poly.const (by rw [abs_of_pos (by norm_num)]; exact he)
  simp only [if_neg hd]
  by_cases h : d≤2*T
  · simp only [if_pos h]
    exact poly_vote (poly_chart e (by omega) h).1 (poly_chart e (by omega) h).2 m
  simp only [if_neg h]
  exact Majority.Poly.const (by rw [abs_zero];linarith)

def chan (F : ℕ → Finset ℕ) (c n H T m d i : ℕ) :=
  (panel n H T m d i:ℂ)*tone F c n d i

def layer (F : ℕ → Finset ℕ) (c n H T m i : ℕ) :=
  ∑ d ∈ roughSet 2 (2*T),chan F c n H T m d i


variable {P : ℕ → ℝ}

theorem damped_mul (g : Data n H T) (hP : Poly 1 H j u P) (hw : 0<W) (hd : 0<r)
    (hh : h ∈ highBand W r) (hW : 8*(j+4*N m)*W ≤ H) (ha : A+q*W≤H) (a : ℕ) :
    ‖smear W A q (fun i => (↑(P i*panel n H T m d i):ℂ)*e (((i:ℝ)-a)*(h/(r:ℝ)))) 0‖ ≤
      A*(u*price m)*(3/4:ℝ)^q := by
  have ht : 2*r ≤ W*((h:ℤ).bmod r).natAbs :=
    le_of_not_gt (fun he => (mem_sdiff.mp hh).2 (mem_filter.mpr ⟨(mem_sdiff.mp hh).1,he⟩))
  have he (i : ℕ) : (↑(P i*panel n H T m d i):ℂ)*e (((i:ℝ)-a)*(h/(r:ℝ))) =
      e (-(a:ℝ)*(h/(r:ℝ)))*wave (fun i => P i*panel n H T m d i) (h/(r:ℝ)) i := by
    rw [wave,sub_eq_neg_add,add_mul,e_add,mul_left_comm]
  simp_rw [he]
  rw [smear_mul,_root_.norm_mul,e_norm,one_mul]
  exact Majority.shrink hw (LowFreq.high_le hw hd ht) hW ha (hP.mul (poly_panel g d m))

theorem channel_mul (g : Data n H T) (hP : Poly 1 H j u P) (hw : 0<W) (hd : 0<d)
    (hW : 8*(j+4*N m)*W ≤ H) (ha : A+q*W≤H) (c : ℕ) :
    ‖smear W A q (mask P (chan (highBand W) c n H T m d)) 0‖ ≤
      (sites c n d).card*(A*(u*price m)*(3/4:ℝ)^q) := by
  have hu := hP.nn
  have hp : 0 ≤ price m := by unfold price;positivity
  have hc : (highBand W (56*d)).card ≤ 56*d :=
    (card_le_card (show highBand W (56*d) ⊆ range (56*d) from sdiff_subset.trans
      (erase_subset ..))).trans (card_range _).le
  let f (a h i : ℕ) := (↑(P i*panel n H T m d i):ℂ)*e (((i:ℝ)-a)*(h/(↑(56*d:ℕ):ℝ)))
  have he : mask P (chan (highBand W) c n H T m d) = fun i =>
      ((chi c d:ℂ)/(56*d:ℕ))*∑ a ∈ sites c n d,∑ h ∈ highBand W (56*d),f a h i := by
    funext i
    rw [mask,chan,tone,← mul_assoc,mul_left_comm]
    simp only [mul_sum,f,Complex.ofReal_mul]
  have hb : ‖(chi c d:ℂ)‖ = 1 := by unfold chi;split <;> norm_num
  rw [he,smear_mul,smear_sum,_root_.norm_mul,norm_div,hb,Complex.norm_natCast,one_div,
    inv_mul_le_iff₀ (by positivity),mul_left_comm,← nsmul_eq_mul,← sum_const]
  refine (norm_sum_le ..).trans (sum_le_sum fun a _ => ?_)
  rw [smear_sum]
  apply (norm_sum_le ..).trans
  have hh := sum_le_sum (s:=highBand W (56*d)) fun h hh =>
    damped_mul (d:=d) g hP hw (by positivity : 0<56*d) hh hW ha a
  rw [sum_const,nsmul_eq_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))

theorem discard_mul (g : Data n H T) (hP : Poly 1 H j u P) (hw : 0<W)
    (hW : 8*(j+4*N m)*W ≤ H) (ha : A+q*W≤H) (c : ℕ) :
    ‖smear W A q (mask P (layer (highBand W) c n H T m)) 0‖ ≤ u*(56*A*toll T m q) := by
  have hu := hP.nn
  have hp : 0 ≤ price m := by unfold price;positivity
  have hc : (roughSet 2 (2*T)).card ≤ 2*T := by
    have hh : roughSet 2 (2*T) ⊆ Icc 1 (2*T) := filter_subset ..
    simpa using card_le_card hh
  rw [show mask P (layer (highBand W) c n H T m) = (fun i => ∑ d ∈ roughSet 2 (2*T),
      mask P (chan (highBand W) c n H T m d) i) by funext i; simp only [mask,layer,mul_sum]]
  rw [smear_sum]
  apply (norm_sum_le ..).trans
  apply le_trans (b:=∑ _d ∈ roughSet 2 (2*T), 56*(2*(T:ℝ))*(A*(u*price m)*(3/4:ℝ)^q))
  · apply sum_le_sum
    intro d hd
    obtain ⟨hd,hl,_⟩ := mem_rough.mp hd
    have hh : (sites c n d).card ≤ 56*(2*T) := (card_filter_le ..).trans ((card_range _).le.trans (Nat.mul_le_mul_left _ hl))
    exact (channel_mul g hP hw hd hW ha c).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by positivity))
  rw [sum_const,nsmul_eq_mul,toll]
  exact (mul_le_mul_of_nonneg_right (show ((roughSet 2 (2*T)).card:ℝ) ≤ 2*T by exact_mod_cast hc)
    (by positivity)).trans_eq (by ring)

end
end A262954.Wide
