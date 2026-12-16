import Finish2

namespace A239428.Triangle
open Finset Lag Edge Scale

def T (h n : ℕ) := conv (moving h) (moving h) n
def U (h n : ℕ) := ∑ j ∈ range (n+1), moving h j ^ 2
def S (h n : ℕ) := ∑ j ∈ range (n+1), moving h j

theorem delayed {f : ℕ → ℤ} (hf : f 0 = 0) (g : ℕ → ℤ) (d n : ℕ) :
    conv (delay d f) g n = conv f g (n-d) := by
  rcases le_total d n with h|h
  · simpa only [Nat.sub_add_cancel h] using conv_delay hf g d (n-d)
  rw [Nat.sub_eq_zero_of_le h]
  have hz : conv f g 0 = 0 := by simp [conv,hf]
  rw [hz]
  apply sum_eq_zero
  intro i hi
  have := mem_range.mp hi
  simp [delay,show i-d=0 by omega,hf]

theorem table (h n : ℕ) : T h n =
    ∑ i ∈ range h, ∑ j ∈ range h, ((ordered (n-i-j)).card:ℤ) := by
  rw [T,moving_left]
  apply sum_congr rfl
  intro i hi
  have hq : Q 0 = 0 := by decide
  rw [delayed hq,conv_comm,moving_left]
  apply sum_congr rfl
  intro j hj
  rw [delayed hq, count_conv]

theorem nonneg (h n : ℕ) : 0 ≤ T h n := by
  rw [table]
  positivity

theorem one (n : ℕ) : T 1 n = (ordered n).card := by simp [table]

theorem double (h n : ℕ) :
    T (2*h) n = T h n + 2*T h (n-h) + T h (n-2*h) := by
  simp only [two_mul,table,sum_range_add,sum_add_distrib]
  have h₁ (i j : ℕ) : n-(h+i)-j = n-h-i-j := by omega
  have h₂ (i j : ℕ) : n-i-(h+j) = n-h-i-j := by omega
  have h₃ (i j : ℕ) : n-h-i-(h+j) = n-(h+h)-i-j := by omega
  simp only [h₁,h₂,h₃]
  ring

end A239428.Triangle

namespace A239428.Triangle
open Finset Lag Edge Scale

theorem U_mono (h : ℕ) {m n : ℕ} (hm : m ≤ n) : U h m ≤ U h n :=
  sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => sq_nonneg _)

theorem upper (h n : ℕ) : T h n ≤ U h n := by
  have hr : (∑ j ∈ range (n+1), (moving h (n-j))^2) = U h n := by
    simpa [U] using sum_range_reflect (fun j => (moving h j)^2) (n+1)
  have hs : ∀ j ∈ range (n+1), 2*(moving h j*moving h (n-j)) ≤
      (moving h j)^2+(moving h (n-j))^2 := by
    intro j hj
    linarith only [sq_nonneg (moving h j-moving h (n-j))]
  have ht := sum_le_sum hs
  rw [← mul_sum,sum_add_distrib,hr] at ht
  change 2*T h n ≤ U h n + U h n at ht
  omega

theorem bound (h n : ℕ) : T (2*h) n ≤ T h n + 3*U h n := by
  rw [double]
  have hh := (upper h (n-h)).trans (U_mono h (Nat.sub_le ..))
  have hh' := (upper h (n-2*h)).trans (U_mono h (Nat.sub_le ..))
  omega

theorem lower (h n : ℕ) : 2*(S h n)^2 ≤ ((n:ℤ)+1)*(U h n+T h n) :=
  reflection_bound _ _

theorem variance {a b : ℤ} (hb : 0 < b) (ha : b ≤ a)
    {h n : ℕ} (hj : a*T h n < b*T (2*h) n) :
    2*(a-b)*(S h n)^2 < (a+2*b)*((n:ℤ)+1)*U h n := by
  have hs : (a-b)*T h n < 3*b*U h n := by
    linarith only [hj,mul_le_mul_of_nonneg_left (bound h n) hb.le]
  linarith only [mul_le_mul_of_nonneg_left (lower h n) (sub_nonneg.mpr ha),
    mul_lt_mul_of_pos_left hs (by positivity : 0 < (n:ℤ)+1)]

theorem tame {h n : ℕ} (hv : 10*((n:ℤ)+1)*U h n ≤ 11*(S h n)^2) :
    3*T (2*h) n ≤ 14*T h n := by
  by_contra! hf
  linarith only [hv,variance (by decide : (0:ℤ)<3) (by decide : (3:ℤ)≤14) hf]

end A239428.Triangle

namespace A239428.Triangle
open Finset Lag Edge Scale

theorem row {n h i : ℕ} (hn : n < h) (hi : i ≤ n/2) :
    (∑ k ∈ range (n/2+1), ((ordered k).card:ℤ)) ≤
      ∑ j ∈ range h, ((ordered (n-i-j)).card:ℤ) := by
  let I := range (n/2+1)
  let f := fun k => n-i-k
  have hf : I.image f ⊆ range h := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    rw [mem_range]
    unfold f
    omega
  have hinj : Set.InjOn f ↑I := by
    intro x hx y hy he
    have h₁ : x < n/2+1 := mem_range.mp hx
    have h₂ : y < n/2+1 := mem_range.mp hy
    unfold f at he
    omega
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hf (fun _ _ _ => by positivity))
  rw [sum_image hinj]
  apply le_of_eq
  apply sum_congr rfl
  intro k hk
  have := mem_range.mp hk
  rw [show n-i-f k=k by unfold f;omega]

theorem top {n h : ℕ} (hn : n < h) :
    (n/2+1:ℕ)*((good 0 (n/4)).card:ℤ)^2 ≤ T h n := by
  let j := Nat.log 2 (n/2)+1
  have hj : n/2 < 2^j := Nat.lt_pow_succ_log_self (by decide) _
  have hl := top_sum hj
  rw [Nat.div_div_eq_div_mul,show 2*2 = 4 by rfl,F,Nat.sub_eq_zero_of_le hj,
    show Icc 0 (n/2)=range (n/2+1) by ext; simp only [mem_Icc,mem_range];omega] at hl
  have he : ((good 0 (n/4)).card:ℤ)^2 ≤
      ∑ k ∈ range (n/2+1), ((ordered k).card:ℤ) := by exact_mod_cast hl
  rw [table]
  have hs : range (n/2+1) ⊆ range h := range_mono (by omega)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  have ht := sum_le_sum (s := range (n/2+1)) (fun i hi =>
    he.trans (row hn (show i ≤ n/2 by have := mem_range.mp hi;omega)))
  simpa only [sum_const,card_range,nsmul_eq_mul] using ht

end A239428.Triangle

namespace A239428.Triangle
open Finset Lag Edge Scale

theorem mass {m n : ℕ} (hm : 33 ≤ m) (hn : 2^m ≤ n) (hn' : n < 2^(m+1)) :
    (8:ℤ)^(m+1) < 65536*((m:ℤ)+1)^4*T (2^(m+1)) n := by
  have hn₂ : 2^(m-1) ≤ n/2 := by
    rw [Nat.le_div_iff_mul_le (by decide),← pow_succ, Nat.sub_add_cancel (by omega)]
    exact hn
  have hh := half_mass (by omega : 32 ≤ m-1) hn₂
  rw [Nat.sub_add_cancel (by omega),Nat.div_div_eq_div_mul] at hh
  let R := (good 0 (n/4)).card
  have hs : (2:ℤ)^m < 64*((m:ℤ)+1)^2*R := by
    exact_mod_cast lt_of_lt_of_le hh (show 64*m^2*R ≤ 64*(m+1)^2*R by gcongr;omega)
  have hu : (2:ℤ)^m ≤ 2*((n/2+1:ℕ):ℤ) := by exact_mod_cast (show 2^m ≤ 2*(n/2+1) by omega)
  calc
    _ = 8*(2:ℤ)^m*((2:ℤ)^m)^2 := by
      rw [pow_succ,show (8:ℤ) = 2^3 by rfl,← pow_mul,mul_comm 3,pow_mul]
      ring
    _ < 8*(2:ℤ)^m*(64*((m:ℤ)+1)^2*R)^2 := by gcongr
    _ ≤ 8*(2*((n/2+1:ℕ):ℤ))*(64*((m:ℤ)+1)^2*R)^2 := by gcongr
    _ = 65536*((m:ℤ)+1)^4*(((n/2+1:ℕ):ℤ)*(R:ℤ)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (top hn') (by positivity)

end A239428.Triangle

namespace A239428.Triangle
open Finset Lag Edge Scale OMA.S_oeis_a239428
open Triple (order)

theorem six (J : ℕ) (hJ : 128 ≤ J) : (262144:ℤ)*(J:ℤ)^4*6^J ≤ 8^J := by
  suffices 262144*J^4*6^J ≤ 8^J by exact_mod_cast this
  induction J, hJ using Nat.le_induction with
  | base => decide +kernel
  | succ J hJ ih =>
    have hs : 6*(J+1)^4 ≤ 8*J^4 := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hJ
      ring_nf
      gcongr <;> norm_num
    calc
      _ = 262144*(6*(J+1)^4)*6^J := by rw [pow_succ 6];ring
      _ ≤ 262144*(8*J^4)*6^J := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
      _ = (262144*J^4*6^J)*8 := by ring
      _ ≤ _ := by rw [pow_succ 8]; exact Nat.mul_le_mul_right _ ih

def surge (n h : ℕ) := 6*T h n + 4*(h:ℤ)^2 < T (2*h) n

theorem iterate {n : ℕ} (ha : a n ≤ 1) {J : ℕ} (h : ∀ i < J, ¬surge n (2^i)) :
    T (2^J) n + 2*((2:ℤ)^J)^2 ≤ 4*6^J := by
  induction J with
  | zero =>
    have hs : ((ordered n).card:ℤ) ≤ 2 := by exact_mod_cast ordered_small ha
    rw [pow_zero,one,pow_zero,pow_zero]
    linarith
  | succ J ih =>
    have ht := ih (fun i hi => h i (by omega))
    have hu := h J (by omega)
    unfold surge at hu
    push_cast at hu
    rw [pow_succ' (2:ℕ) J,pow_succ (2:ℤ) J,pow_succ (6:ℤ) J]
    linarith

theorem jump {n : ℕ} (hn : 127 ≤ order n) (ha : a n ≤ 1) :
    ∃ i ≤ order n, surge n (2^i) := by
  have hp : 2^order n ≤ n := Nat.pow_log_le_self 2 (by
    rintro rfl
    simp [order] at hn)
  have hq := mass (by omega : 33 ≤ order n) hp
    (Nat.lt_pow_succ_log_self (by decide) n)
  have hs := six (order n+1) (by omega)
  push_cast at hs
  by_contra! h
  have ht := iterate ha (J := order n+1) (fun i hi => h i (by omega))
  have hu : T (2^(order n+1)) n ≤ 4*6^(order n+1) :=
    (le_add_of_nonneg_right (by positivity)).trans ht
  linarith only [hq,hs,mul_le_mul_of_nonneg_left hu
    (by positivity : (0:ℤ) ≤ 65536*((order n:ℤ)+1)^4)]

end A239428.Triangle

namespace A239428.Triangle
open Finset Lag Edge Scale OMA.S_oeis_a239428
open Triple (order)

theorem surge_variance {h n : ℕ} (hj : surge n h) :
    5*(S h n)^2 + 2*((n:ℤ)+1)*h^2 < 4*((n:ℤ)+1)*U h n := by
  unfold surge at hj
  have hs : 5*T h n + 4*(h:ℤ)^2 < 3*U h n := by linarith only [hj,bound h n]
  linarith only [lower h n,mul_lt_mul_of_pos_left hs (by positivity : 0 < (n:ℤ)+1)]

theorem surge_offset {h n : ℕ} (hj : surge n h) :
    ∃ d ∈ ({h,2*h} : Finset ℕ), 5*T h n + 4*(h:ℤ)^2 < 3*T h (n-d) := by
  unfold surge at hj
  rw [double] at hj
  by_cases ht : 5*T h n + 4*(h:ℤ)^2 < 3*T h (n-h)
  · exact ⟨_,mem_insert_self ..,ht⟩
  exact ⟨2*h,by simp,by linarith⟩

theorem wide_jump {n : ℕ} (hn : 127 ≤ order n) (ha : a n ≤ 1) :
    ∃ h ≤ n, 0 < h ∧ surge n h ∧
      5*(S h n)^2 + 2*((n:ℤ)+1)*h^2 < 4*((n:ℤ)+1)*U h n ∧
      (∃ d ∈ ({h,2*h} : Finset ℕ), 5*T h n + 4*(h:ℤ)^2 < 3*T h (n-d)) := by
  obtain ⟨i,hi,hj⟩ := jump hn ha
  have hp : 2^order n ≤ n := Nat.pow_log_le_self 2 (by rintro rfl; simp [order] at hn)
  exact ⟨2^i,(Nat.pow_le_pow_right (by decide) hi).trans hp,by positivity,hj,
    surge_variance hj,surge_offset hj⟩

end A239428.Triangle

namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

noncomputable def sites (n i : ℕ) :=
  if i = 0 then ordered n else ends (n-i)

noncomputable def choices (m t x : ℕ) :=
  (range (t+1)).filter fun a =>
    deep a x ∧ deep (t-a) (m-x) ∧ (a=t ∨ endsAt x)

abbrev Entry := Σ _ : ℕ, Σ _ : ℕ, ℕ

noncomputable def records (n d : ℕ) : Finset Entry :=
  (range (d+1)).sigma fun i =>
    (sites n i).sigma fun x => choices (n-i) (d-i) x

def start (e : Entry) := e.2.1-e.2.2

theorem mem_sites {n i x : ℕ} :
    x ∈ sites n i ↔ x ∈ ordered (n-i) ∧
      (i=0 ∨ endsAt x ∧ endsAt (n-i-x)) := by
  by_cases hi : i=0 <;> simp [sites,hi,ends]

theorem mem_choices {m t x a : ℕ} :
    a ∈ choices m t x ↔
      a ≤ t ∧ deep a x ∧ deep (t-a) (m-x) ∧ (a=t ∨ endsAt x) := by
  simp [choices]

theorem mem_records {n d i x a : ℕ} :
    (⟨i,x,a⟩ : Entry) ∈ records n d ↔
      i ≤ d ∧ x ∈ sites n i ∧ a ∈ choices (n-i) (d-i) x := by
  simp [records]

theorem deep_of_forward {x a : ℕ} (h : ∀ j ≤ a, (intervalCount (x+j)).Prime) :
    deep a (x+a) := by
  intro i hi
  rw [show x+a-i=x+(a-i) by omega]
  exact h _ (by omega)

theorem unique_advance {x y a b t : ℕ}
    (hx : deep a x) (hy : deep b y) (he : x-a=y-b)
    (ha : a ≤ t) (hb : b ≤ t) (hx' : a=t ∨ endsAt x) (hy' : b=t ∨ endsAt y) :
    x=y ∧ a=b := by
  have := deep_gt hx
  have := deep_gt hy
  rcases lt_trichotomy x y with h | h | h
  · have := spacing (hx'.resolve_left (by omega)) hy h
    omega
  · omega
  · have := spacing (hy'.resolve_left (by omega)) hx h
    omega

end A239428.Runs

namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

theorem record_info {n d i x a : ℕ} (h : (⟨i,x,a⟩ : Entry) ∈ records n d) :
    i ≤ d ∧ a ≤ d-i ∧ deep a x ∧ deep (d-i-a) (n-i-x) ∧
      (a=d ∨ endsAt x) ∧ (d-i-a=d-a ∨ endsAt (n-i-x)) := by
  obtain ⟨hi,hx,ha⟩ := mem_records.mp h
  obtain ⟨hl,h₁,h₂,h₃⟩ := mem_choices.mp ha
  refine ⟨hi,hl,h₁,h₂,?_⟩
  rcases (mem_sites.mp hx).2 with rfl|⟨ht,hu⟩
  · exact ⟨h₃,Or.inl rfl⟩
  · exact ⟨Or.inr ht,Or.inr hu⟩

theorem valid {n d : ℕ} (e : Entry) (h : e ∈ records n d) :
    start e ∈ ordered (n-d) := by
  obtain ⟨i,x,a⟩ := e
  obtain ⟨hi,ha,hx,hy,_⟩ := record_info h
  have := deep_gt hx
  have := deep_gt hy
  apply mem_ordered.mpr
  refine ⟨hx a le_rfl,?_⟩
  change (intervalCount (n-d-(x-a))).Prime
  rw [show n-d-(x-a) = n-i-x-(d-i-a) by omega]
  exact hy _ le_rfl

theorem injective (n d : ℕ) : Set.InjOn start ↑(records n d) := by
  rintro ⟨i,x,a⟩ he ⟨j,y,b⟩ hf heq
  change x-a=y-b at heq
  obtain ⟨hi,ha,hx,hx',hx₁,hx₂⟩ := record_info he
  obtain ⟨hj,hb,hy,hy',hy₁,hy₂⟩ := record_info hf
  obtain ⟨rfl,rfl⟩ := unique_advance hx hy heq (by omega : a ≤ d) (by omega) hx₁ hy₁
  have := deep_gt hx'
  have := deep_gt hy'
  have hh := unique_advance hx' hy' (by omega) (by omega : d-i-a ≤ d-a) (by omega) hx₂ hy₂
  rw [show i=j by omega]

end A239428.Runs

namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

theorem onto (n d : ℕ) : (records n d).image start = ordered (n-d) := by
  apply Subset.antisymm
  · intro z hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    exact valid _ he
  intro z hz
  obtain ⟨hx,hy⟩ := mem_ordered.mp hz
  have := pos_of_good hy
  obtain ⟨a,ha,h₁,h₂⟩ := Valley.advance hx d
  obtain ⟨b,hb,h₃,h₄⟩ := Valley.advance hy (d-a)
  let i := d-a-b
  have hi : i ≤ d := by unfold i; omega
  have he : n-i-(z+a) = n-d-z+b := by unfold i; omega
  have ht : d-i-a=b := by unfold i; omega
  refine mem_image.mpr ⟨⟨i,z+a,a⟩,mem_records.mpr ⟨hi,?_,?_⟩,Nat.add_sub_cancel _ _⟩
  · rw [mem_sites,mem_ordered,he]
    refine ⟨⟨h₁ a le_rfl,h₃ b le_rfl⟩,?_⟩
    by_cases h : i=0
    · exact Or.inl h
    · unfold i at h
      exact Or.inr ⟨h₂.resolve_left (by omega),h₄.resolve_left (by omega)⟩
  · rw [mem_choices,ht,he]
    refine ⟨by unfold i;omega,deep_of_forward h₁,deep_of_forward h₃,?_⟩
    exact h₂.imp_left (fun h => by unfold i;omega)

noncomputable def term (n d i : ℕ) : ℕ :=
  ∑ x ∈ sites n i, (choices (n-i) (d-i) x).card
noncomputable def past (n d : ℕ) := ∑ i ∈ Icc 1 d, term n d i
noncomputable def alive (n d : ℕ) := ∑ x ∈ ordered n, (choices n d x).card

theorem partition (n d : ℕ) :
    (ordered (n-d)).card = alive n d + past n d := by
  rw [← onto n d,card_image_of_injOn (injective n d)]
  simp only [records,card_sigma]
  change (∑ i ∈ range (d+1), term n d i) = _
  have he : range (d+1) = insert 0 (Icc 1 d) := by
    ext i
    simp only [mem_insert,mem_range,mem_Icc]
    omega
  rw [he,sum_insert (by simp),past]
  simp [term,sites,alive]

end A239428.Runs

namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

theorem previous_gap (x : ℕ) : ∃ i : ℕ, ¬(intervalCount (x-i)).Prime :=
  ⟨x,fun h => (by have := pos_of_good h;omega)⟩

noncomputable def back (x : ℕ) := Nat.find (previous_gap x)

theorem depth {x a : ℕ} : deep a x ↔ a < back x := by
  constructor
  · intro h
    by_contra! hl
    exact Nat.find_spec (previous_gap x) (h _ hl)
  intro h i hi
  exact not_not.mp (Nat.find_min (previous_gap x) (hi.trans_lt h))

theorem back_pos {x : ℕ} (h : (intervalCount x).Prime) : 0 < back x := by
  apply depth.mp
  intro i hi
  simpa [show i=0 by omega]

theorem back_le (x : ℕ) : back x ≤ x := by
  by_contra! h
  exact lt_irrefl _ (deep_gt (depth.mpr h))

def tent (l r t : ℕ) := min l (t+1) - (t+1-r)

theorem choices_end {m t x : ℕ} (hx : endsAt x) :
    (choices m t x).card = tent (back x) (back (m-x)) t := by
  have he : choices m t x = Ico (t+1-back (m-x)) (min (back x) (t+1)) := by
    ext a
    simp only [mem_choices,depth,mem_Ico,hx,or_true,and_true]
    omega
  rw [he,Nat.card_Ico,tent]

theorem choices_inner {m t x : ℕ} (hx : ¬endsAt x) (hy : (intervalCount (m-x)).Prime) :
    (choices m t x).card = if t < back x then 1 else 0 := by
  have he : choices m t x = if t < back x then {t} else ∅ := by
    ext a
    rw [mem_choices,depth,depth]
    have := back_pos hy
    simp only [hx,or_false]
    split
    · rw [mem_singleton];omega
    · exact iff_of_false (fun h => by omega) (notMem_empty _)
  rw [he]
  split <;> simp

end A239428.Runs

namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

theorem past_formula (n d : ℕ) : past n d =
    ∑ i ∈ Icc 1 d, ∑ x ∈ ends (n-i),
      tent (back x) (back (n-i-x)) (d-i) := by
  apply sum_congr rfl
  intro i hi
  have h : i ≠ 0 := by have := mem_Icc.mp hi;omega
  rw [term,sites,if_neg h]
  apply sum_congr rfl
  intro x hx
  exact choices_end (mem_filter.mp hx).2.1

theorem past_le (n d : ℕ) : past n d ≤ Fan.profile n d := by
  rw [past_formula]
  apply sum_le_sum
  intro i hi
  calc
    _ ≤ ∑ _ ∈ ends (n-i), (d+1-i) := by
      apply sum_le_sum
      intro x hx
      have := mem_Icc.mp hi
      unfold tent
      omega
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

theorem choices_step {m x : ℕ} (hx : x ∈ ordered m) (t : ℕ) :
    (choices m (t+1) x).card ≤ (choices m t x).card+1 ∧
    (choices m t x).card ≤ (choices m (t+1) x).card+1 := by
  by_cases he : endsAt x
  · rw [choices_end he,choices_end he]
    unfold tent
    omega
  · have hy := (mem_ordered.mp hx).2
    rw [choices_inner he hy,choices_inner he hy]
    split_ifs <;> omega

theorem alive_step (n d : ℕ) :
    alive n (d+1) ≤ alive n d + (ordered n).card ∧
    alive n d ≤ alive n (d+1) + (ordered n).card := by
  have h := sum_le_sum (s := ordered n) fun _ hx => (choices_step hx d).1
  have h' := sum_le_sum (s := ordered n) fun _ hx => (choices_step hx d).2
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at h h'
  exact ⟨h,h'⟩

theorem slopes (n d : ℕ) :
    (ordered (n-(d+1))).card + past n d ≤
      (ordered (n-d)).card + past n (d+1) + (ordered n).card ∧
    (ordered (n-d)).card + past n (d+1) ≤
      (ordered (n-(d+1))).card + past n d + (ordered n).card := by
  have := alive_step n d
  have := partition n d
  have := partition n (d+1)
  omega

end A239428.Runs

namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

def bend (f : ℕ → ℤ) (t : ℕ) := f (t+2) + f t - 2*f (t+1)

def spike (c j t : ℕ) : ℤ := if t+j=c then 1 else 0

def hinge (c t : ℕ) : ℤ := (↑(t+1-c:ℕ))

theorem tent_eq (l r t : ℕ) :
    (tent l r t : ℤ) = (t:ℤ)+1-hinge l t-hinge r t+hinge (l+r) t := by
  unfold tent hinge
  omega

theorem hinge_bend (c t : ℕ) : bend (hinge c) t = spike c 2 t := by
  unfold bend hinge spike
  split <;> omega

theorem tent_bend (l r t : ℕ) :
    bend (fun i => (tent l r i:ℤ)) t = spike (l+r) 2 t - spike l 2 t - spike r 2 t := by
  have h₁ := hinge_bend l t
  have h₂ := hinge_bend r t
  have h₃ := hinge_bend (l+r) t
  simp only [bend,tent_eq,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at *
  linarith

theorem step_bend (l t : ℕ) :
    bend (fun i => if i<l then 1 else 0) t = spike l 1 t - spike l 2 t := by
  simp only [bend,spike]
  split_ifs <;> omega

theorem spike_nonneg (c j t : ℕ) : 0 ≤ spike c j t := by unfold spike;split <;> decide

theorem spike_sum (c j : ℕ) (D : Finset ℕ) : ∑ t ∈ D, spike c j t ≤ 1 := by
  calc
    _ ≤ ∑ t ∈ D, (if t=c-j then (1:ℤ) else 0) := by
      apply sum_le_sum
      intro t ht
      unfold spike
      split_ifs <;> omega
    _ ≤ _ := by rw [sum_ite_eq'];split <;> decide

end A239428.Runs

namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

noncomputable def profile (n x t : ℕ) : ℤ := (choices n t x).card
noncomputable def residual (n d : ℕ) : ℤ := ↑(ordered (n-d)).card - (past n d:ℤ)

theorem residual_sum (n d : ℕ) : residual n d = ∑ x ∈ ordered n, profile n x d := by
  rw [residual,partition n d,Nat.cast_add,add_sub_cancel_right,alive,Nat.cast_sum]
  rfl

theorem bend_sum (n t : ℕ) : bend (residual n) t =
    ∑ x ∈ ordered n, bend (profile n x) t := by
  simp only [bend,residual_sum,sum_sub_distrib,sum_add_distrib,mul_sum]

theorem end_bend {n x : ℕ} (he : endsAt x) (t : ℕ) :
    bend (profile n x) t =
      spike (back x + back (n-x)) 2 t - spike (back x) 2 t - spike (back (n-x)) 2 t := by
  have hf : profile n x = fun d => (tent (back x) (back (n-x)) d:ℤ) := by
    ext d
    rw [profile,choices_end he]
  rw [hf,tent_bend]

theorem inner_bend {n x : ℕ} (hx : x ∈ ordered n) (he : ¬endsAt x) (t : ℕ) :
    bend (profile n x) t = spike (back x) 1 t - spike (back x) 2 t := by
  have hf : profile n x = fun d => if d < back x then 1 else 0 := by
    ext d
    rw [profile,choices_inner he (mem_ordered.mp hx).2]
    split <;> simp
  rw [hf,step_bend]

theorem profile_total {n x : ℕ} (hx : x ∈ ordered n) (D : Finset ℕ) :
    -2 ≤ ∑ t ∈ D, bend (profile n x) t ∧ ∑ t ∈ D, bend (profile n x) t ≤ 1 := by
  have h (c j : ℕ) : 0 ≤ ∑ t ∈ D, spike c j t := sum_nonneg (fun _ _ => spike_nonneg ..)
  have hu := spike_sum (back x) 2 D
  have hl := h (back x) 2
  by_cases he : endsAt x
  · simp only [end_bend he,sum_sub_distrib]
    have := spike_sum (back x+back (n-x)) 2 D
    have := spike_sum (back (n-x)) 2 D
    have := h (back x+back (n-x)) 2
    have := h (back (n-x)) 2
    omega
  · simp only [inner_bend hx he,sum_sub_distrib]
    have := spike_sum (back x) 1 D
    have := h (back x) 1
    omega

end A239428.Runs

namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

theorem total (n : ℕ) (D : Finset ℕ) :
    -2*((ordered n).card:ℤ) ≤ ∑ t ∈ D, bend (residual n) t ∧
    ∑ t ∈ D, bend (residual n) t ≤ ((ordered n).card:ℤ) := by
  simp only [bend_sum]
  rw [sum_comm]
  have hl := sum_le_sum (s := ordered n) (fun _ hx => (profile_total hx D).1)
  have hu := sum_le_sum (s := ordered n) (fun _ hx => (profile_total hx D).2)
  rw [sum_const,nsmul_eq_mul,mul_comm] at hl
  rw [sum_const,nsmul_eq_mul,mul_one] at hu
  exact ⟨hl,hu⟩

theorem curvature (n : ℕ) (D : Finset ℕ) :
    ∑ t ∈ D, |bend (residual n) t| ≤ 3*((ordered n).card:ℤ) := by
  let f := bend (residual n)
  let A := D.filter (fun t => 0 ≤ f t)
  let B := D.filter (fun t => ¬0 ≤ f t)
  have ha : ∑ t ∈ A, |f t| = ∑ t ∈ A, f t := by
    apply sum_congr rfl
    exact fun t ht => abs_of_nonneg (mem_filter.mp ht).2
  have hb : ∑ t ∈ B, |f t| = -∑ t ∈ B, f t := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    exact fun t ht => abs_of_neg (lt_of_not_ge (mem_filter.mp ht).2)
  have ht : (∑ t ∈ A, |f t|) + ∑ t ∈ B, |f t| = ∑ t ∈ D, |f t| :=
    sum_filter_add_sum_filter_not D (fun t => 0 ≤ f t) _
  rw [ha,hb] at ht
  unfold f at ht
  linarith only [ht,(total n A).2,(total n B).1]

theorem rare_bends {n : ℕ} (hn : a n ≤ 1) (D : Finset ℕ) :
    ∑ t ∈ D, |bend (residual n) t| ≤ 6 := by
  have ht : ((ordered n).card:ℤ) ≤ 2 := by exact_mod_cast ordered_small hn
  linarith only [ht,curvature n D]

end A239428.Runs

namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

theorem back_succ {x : ℕ} (hx : (intervalCount (x+1)).Prime) :
    back (x+1)=back x+1 := by
  have hl : back x < back (x+1) := by
    apply depth.mp
    intro i hi
    cases i with
    | zero => simpa
    | succ i =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact (depth.mpr (show i < back x by omega)) i le_rfl
  have hu := Nat.find_spec (previous_gap x)
  by_contra! he
  have hh := depth.mpr (show back x+1 < back (x+1) by omega) (back x+1) le_rfl
  rw [Nat.succ_sub_succ_eq_sub] at hh
  exact hu hh

theorem before_iff {x : ℕ} (hx : (intervalCount x).Prime) :
    (intervalCount (x-1)).Prime ↔ 1 < back x := by
  rw [← depth]
  constructor
  · intro h i hi
    interval_cases i <;> assumption
  · exact fun h => h 1 le_rfl

theorem next_iff {n x : ℕ} (hx : x ∈ ordered n) :
    x+1 ∈ ordered n ↔ ¬endsAt x ∧ 1 < back (n-x) := by
  obtain ⟨h₁,h₂⟩ := mem_ordered.mp hx
  rw [mem_ordered,← Nat.sub_sub,← before_iff h₂]
  simp [endsAt,h₁]

theorem prior_iff {n x : ℕ} (hx : x ∈ ordered n) :
    x-1 ∈ ordered n ↔ ¬endsAt (n-x) ∧ 1 < back x := by
  obtain ⟨h₁,h₂⟩ := mem_ordered.mp hx
  have := pos_of_good h₁
  have := pos_of_good h₂
  rw [mem_ordered,show n-(x-1) = n-x+1 by omega,← before_iff h₁]
  simp [endsAt,h₂,and_comm]

def predSet (n : ℕ) := (ordered n).filter fun x => x-1 ∈ ordered n
def succSet (n : ℕ) := (ordered n).filter fun x => x+1 ∈ ordered n
def tails (n : ℕ) := (ordered n).filter fun x => x+1 ∉ ordered n

theorem pred_eq (n : ℕ) : predSet n = (succSet n).image (·+1) := by
  ext x
  simp only [predSet,succSet,mem_image,mem_filter]
  constructor
  · rintro ⟨h₁,h₂⟩
    have := pos_of_good (mem_ordered.mp h₁).1
    exact ⟨x-1,⟨h₂,by rwa [Nat.sub_add_cancel (by omega)]⟩,by omega⟩
  · rintro ⟨x,⟨h₁,h₂⟩,rfl⟩
    exact ⟨h₂,by simpa⟩

end A239428.Runs

namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

theorem cancel (n t : ℕ) :
    ∑ x ∈ predSet n, spike (back x) 2 t = ∑ x ∈ succSet n, spike (back x) 1 t := by
  rw [pred_eq,sum_image (by intro i hi j hj he;exact Nat.add_right_cancel he)]
  apply sum_congr rfl
  intro x hx
  rw [back_succ (mem_ordered.mp (mem_filter.mp hx).2).1]
  simp [spike]

noncomputable def edgeHit (n t x : ℕ) :=
  if endsAt x then spike (back (n-x)) 2 t else 0

theorem reflect (n t : ℕ) : ∑ x ∈ ordered n, edgeHit n t (n-x) =
    ∑ x ∈ ordered n, edgeHit n t x := by
  apply sum_bij' (fun x _ => n-x) (fun x _ => n-x)
  · exact fun _ hx => swap hx
  · exact fun _ hx => swap hx
  · intro x hx
    have := pos_of_good (mem_ordered.mp hx).2
    omega
  · intro x hx
    have := pos_of_good (mem_ordered.mp hx).2
    omega
  · exact fun _ _ => rfl

theorem pieces {n x : ℕ} (hx : x ∈ ordered n) (t : ℕ) :
    bend (profile n x) t =
      (if x+1 ∉ ordered n then spike (back x + back (n-x)) 2 t else 0) +
      (if x+1 ∈ ordered n then spike (back x) 1 t else 0) -
      (if x-1 ∈ ordered n then spike (back x) 2 t else 0) -
      edgeHit n t x - edgeHit n t (n-x) := by
  obtain ⟨h₁,h₂⟩ := mem_ordered.mp hx
  have := pos_of_good h₂
  have hp := back_pos h₁
  have hq := back_pos h₂
  have he : (if x-1 ∈ ordered n then spike (back x) 2 t else 0) + edgeHit n t (n-x) =
      spike (back x) 2 t := by
    simp only [edgeHit,show n-(n-x)=x by omega,prior_iff hx]
    by_cases h : endsAt (n-x)
    · simp [h]
    · simp [h,spike]
      omega
  by_cases h : endsAt x
  · rw [end_bend h]
    have hn : x+1 ∉ ordered n := fun hu => (next_iff hx |>.mp hu).1 h
    rw [if_pos hn,if_neg hn,edgeHit,if_pos h]
    omega
  rw [inner_bend hx h,edgeHit,if_neg h]
  by_cases hn : x+1 ∈ ordered n
  · rw [if_neg (not_not.mpr hn),if_pos hn]
    omega
  rw [if_pos hn,if_neg hn]
  have hr : back (n-x) = 1 := by
    have : ¬ 1 < back (n-x) := fun hl => hn ((next_iff hx).mpr ⟨h,hl⟩)
    omega
  rw [hr,show spike (back x+1) 2 t = spike (back x) 1 t by simp [spike]]
  omega

end A239428.Runs

namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

noncomputable def corners (n t : ℕ) := ∑ x ∈ tails n, spike (back x + back (n-x)) 2 t
noncomputable def turns (n t : ℕ) := ∑ x ∈ ordered n, edgeHit n t x

theorem decomposition (n t : ℕ) :
    bend (residual n) t = corners n t - 2*turns n t := by
  rw [bend_sum]
  rw [sum_congr rfl (fun x hx => pieces hx t)]
  simp only [sum_sub_distrib,sum_add_distrib,reflect]
  have he := cancel n t
  rw [predSet,succSet,sum_filter,sum_filter] at he
  rw [he,corners,tails,sum_filter,turns]
  ring

theorem turns_nonneg (n t : ℕ) : 0 ≤ turns n t := by
  apply sum_nonneg
  intro x hx
  unfold edgeHit
  split
  · exact spike_nonneg ..
  · exact le_rfl

theorem positive {n t : ℕ} (h : 0 < bend (residual n) t) :
    ∃ x ∈ tails n, back x + back (n-x) = t+2 := by
  rw [decomposition] at h
  by_contra! he
  have hz : corners n t = 0 := sum_eq_zero fun x hx => if_neg (Ne.symm (he x hx))
  have := turns_nonneg n t
  omega

theorem unique_positive {n r s : ℕ} (ha : a n ≤ 1)
    (hr : 0 < bend (residual n) r) (hs : 0 < bend (residual n) s) : r = s := by
  obtain ⟨x,hx,h₁⟩ := positive hr
  obtain ⟨y,hy,h₂⟩ := positive hs
  rcases collapse ha (mem_filter.mp hx).1 (mem_filter.mp hy).1 with h|h
  · subst y
    omega
  · rw [show n-x=y by omega] at h₁
    rw [show n-y=x by omega] at h₂
    omega

end A239428.Runs

namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

theorem residual_nonneg (n d : ℕ) : 0 ≤ residual n d := by
  rw [residual_sum]
  exact sum_nonneg fun x _ => by unfold profile;positivity

theorem reached {n d : ℕ} (h : 0 < residual n d) :
    ∃ x ∈ ordered n, d+2 ≤ back x + back (n-x) := by
  rw [residual_sum] at h
  by_contra! hn
  apply h.not_ge
  apply sum_nonpos
  intro x hx
  have he : choices n d x = ∅ := by
    apply eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨hl,hu,hv,_⟩ := mem_choices.mp ha
    have := depth.mp hu
    have := depth.mp hv
    have := hn x hx
    omega
  simp [profile,he]

theorem terminal_bend {n d t : ℕ} (ha : a n ≤ 1) (hd : t < d)
    (hp : 0 < residual n d) : bend (residual n) t ≤ 0 := by
  by_contra! h
  obtain ⟨x,hx,h₁⟩ := positive h
  obtain ⟨y,hy,h₂⟩ := reached hp
  rcases collapse ha (mem_filter.mp hx).1 hy with he|he
  · subst y
    omega
  rw [show n-x=y by omega] at h₁
  rw [show n-y=x by omega] at h₂
  omega

theorem concave {n d i j : ℕ} (ha : a n ≤ 1) (hi : i ≤ j) (hj : j ≤ d)
    (hp : 0 < residual n d) :
    residual n (j+1)-residual n j ≤ residual n (i+1)-residual n i := by
  induction j,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have ht := terminal_bend ha (show j < d by omega) hp
    unfold bend at ht
    specialize ih (by omega)
    rw [show j+1+1=j+2 by rfl]
    omega

theorem criterion
    (h : ∀ n > 1000001, (∃ d t : ℕ, t < d ∧ 0 < residual n d ∧ 0 < bend (residual n) t)
      ∨ ∃ D : Finset ℕ, 6 < ∑ t ∈ D, |bend (residual n) t|) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
  apply reduction.mpr
  intro n hn
  rcases le_or_gt n 1000001 with hi|hi
  · exact Seg.through_million hn hi
  by_contra! ha
  rcases h n hi with ⟨d,t,ht,hp,hb⟩|⟨D,hD⟩
  · exact hb.not_ge (terminal_bend ha ht hp)
  · exact hD.not_ge (rare_bends ha D)

end A239428.Runs

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


noncomputable def tax (q : ℕ) := ∑ p ∈ q.primeFactors, 2/(p:ℝ)

theorem buckets_total (A : Finset ℕ) {p : ℕ} (hp : 0 < p) :
    ∑ r ∈ range p, (bucket A p r).card = A.card :=
  (card_eq_sum_card_fiberwise (f := fun x => x%p) (s := A) (t := range p)
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ hp))).symm

theorem cheapest {f : ℕ → ℕ} {p : ℕ} (hp : 2 ≤ p) :
    ∃ a < p, ∃ b < p, a ≠ b ∧ p*(f a+f b) ≤ 2*∑ i ∈ range p, f i := by
  obtain ⟨a,ha,hle⟩ := exists_min_image (range p) f (by simp;omega)
  have he : ((range p).erase a).card = p-1 := by rw [card_erase_of_mem ha,card_range]
  obtain ⟨b,hb,hmin⟩ := exists_min_image ((range p).erase a) f
    (card_pos.mp (by rw [he];omega))
  obtain ⟨hne,hb⟩ := mem_erase.mp hb
  refine ⟨a,mem_range.mp ha,b,mem_range.mp hb,hne.symm,?_⟩
  have hl := sum_le_sum hmin
  rw [sum_const,smul_eq_mul,he] at hl
  rw [← add_sum_erase _ _ ha]
  have hv := Nat.mul_le_mul_left (p-2) (hle b hb)
  have h₀ := Nat.sub_add_cancel (by omega : 2 ≤ p)
  have h₁ : p-1=p-2+1 := by omega
  rw [h₁] at hl
  conv_lhs => lhs; rw [← h₀]
  linarith only [hl,hv]

theorem remove_two (A : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    ∃ B ⊆ A, (support B p).card+2 ≤ p ∧
      (A.card:ℝ) ≤ B.card+2/(p:ℝ)*A.card := by
  obtain ⟨a,ha,b,hb,hab,ht⟩ := cheapest (f := fun r => (bucket A p r).card) hp.two_le
  rw [buckets_total A hp.pos] at ht
  let B := A \ (bucket A p a ∪ bucket A p b)
  have hl : A ⊆ B ∪ (bucket A p a ∪ bucket A p b) := by
    intro x hx
    by_cases h : x ∈ bucket A p a ∪ bucket A p b
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
  refine ⟨B,sdiff_subset, support_two ha hb hab ?_,?_⟩
  · intro x hx
    obtain ⟨hx,h⟩ := mem_sdiff.mp hx
    exact ⟨fun he => h (mem_union_left _ (mem_filter.mpr ⟨hx,he⟩)),
      fun he => h (mem_union_right _ (mem_filter.mpr ⟨hx,he⟩))⟩
  have hs := (card_le_card hl).trans
    ((card_union_le ..).trans (Nat.add_le_add_left (card_union_le ..) _))
  rw [div_mul_eq_mul_div]
  refine le_trans (by exact_mod_cast hs : (A.card:ℝ) ≤ B.card +
    (((bucket A p a).card:ℝ)+(bucket A p b).card)) (add_le_add le_rfl ?_)
  rw [le_div_iff₀ (by exact_mod_cast hp.pos : 0 < (p:ℝ)),mul_comm]
  exact_mod_cast ht

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


theorem thin_primes (A P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    ∃ B ⊆ A, (∀ p ∈ P, (support B p).card+2 ≤ p) ∧
      (A.card:ℝ) ≤ B.card + (∑ p ∈ P, 2/(p:ℝ))*A.card := by
  induction P using Finset.induction_on with
  | empty => exact ⟨A,by simp⟩
  | @insert p P h ih =>
    obtain ⟨B,hb,hs,ht⟩ := ih fun q hq => hp q (mem_insert_of_mem hq)
    obtain ⟨C,hc,hu,hv⟩ := remove_two B (hp _ (mem_insert_self ..))
    refine ⟨C,hc.trans hb,?_,?_⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl|hq
      · exact hu
      exact (Nat.add_le_add_right (card_le_card (support_sub hc q)) _).trans (hs q hq)
    · rw [sum_insert h]
      have hw : (B.card:ℝ) ≤ A.card := by exact_mod_cast card_le_card hb
      linarith only [ht,hv,mul_le_mul_of_nonneg_left hw (by positivity : (0:ℝ) ≤ 2/p)]

theorem thin_single (A : Finset ℕ) (q : ℕ) :
    ∃ B ⊆ A, (∀ p ∈ q.primeFactors, (support B p).card+2 ≤ p) ∧
      (1-tax q)*(A.card:ℝ) ≤ B.card := by
  obtain ⟨B,hb,hs,ht⟩ := thin_primes A q.primeFactors fun _ h => (Nat.mem_primeFactors.mp h).1
  exact ⟨B,hb,hs,by unfold tax; linarith⟩

theorem thin_family (A : Finset ℕ) (T : Finset ℕ)
    (he : ∀ q ∈ T, tax q ≤ 1/8) :
    ∃ B ⊆ A, (∀ q ∈ T, ∀ p ∈ q.primeFactors, (support B p).card+2 ≤ p) ∧
      (7/8:ℝ)^T.card*A.card ≤ B.card := by
  induction T using Finset.induction_on with
  | empty => exact ⟨A,by simp⟩
  | @insert q T h ih =>
    obtain ⟨B,hb,hs,ht⟩ := ih fun p hp => he _ (mem_insert_of_mem hp)
    obtain ⟨C,hc,hu,hv⟩ := thin_single B q
    refine ⟨C,hc.trans hb,?_,?_⟩
    · intro m hm p hp
      rcases mem_insert.mp hm with rfl|hm
      · exact hu p hp
      exact (Nat.add_le_add_right (card_le_card (support_sub hc p)) _).trans (hs m hm p hp)
    · rw [card_insert_of_notMem h,pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 7/8)).trans
        ((mul_le_mul_of_nonneg_right (by linarith [he q (mem_insert_self ..)] :
          (7:ℝ)/8 ≤ 1-tax q) (Nat.cast_nonneg _)).trans hv)

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


def quotient (A : Finset ℕ) (m r : ℕ) := (bucket A m r).image (· / m)

theorem quotient_info {A : Finset ℕ} {m N : ℕ} (ha : A ⊆ range (3*N)) (r : ℕ) :
    quotient A m r ⊆ range (3*N/m+1) ∧
    (quotient A m r).card = (bucket A m r).card ∧
    ∀ x ∈ quotient A m r, r+m*x ∈ A := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_range.mp (ha (mem_filter.mp hz).1)).le))
  · apply Finset.card_image_of_injOn
    intro x hx y hy hh
    have h₁ : x%m = r := (mem_filter.mp hx).2
    have h₂ : y%m = r := (mem_filter.mp hy).2
    change x/m=y/m at hh
    exact (Nat.mod_add_div x m).symm.trans (by rw [hh,h₁,← h₂,Nat.mod_add_div])
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨hz,h'⟩ := mem_filter.mp hz
    rw [← h',Nat.mod_add_div]
    exact hz

structure Setup (A : Finset ℕ) (N K Y : ℕ) : Prop where
  hk : 8 ≤ K
  hy : K ≤ Y
  hn : Y^80 ≤ N
  ha : A ⊆ range (3*N)
  hs : ∀ p ∈ primes K Y, (support A p).card+2 ≤ p

variable {A : Finset ℕ} {N K Y m r : ℕ}

theorem quotient_bound (s : Setup A N K Y) (hm : 0 < m) (hv : Y^40*m ≤ N)
    {D : Finset ℕ} (hd : D ⊆ quotient A m r)
    (he : ∀ p ∈ m.primeFactors, (support D p).card+2 ≤ p) :
    (D.card:ℝ)*m*(factor K*log Y^2) ≤ 16*N := by
  obtain ⟨h₁,_,h₂⟩ := quotient_info (m := m) s.ha r
  have hh : Y^40 ≤ 3*N/m+1 := by
    apply le_trans _ (Nat.le_succ _)
    rw [Nat.le_div_iff_mul_le hm]
    omega
  have hs := sieve2 s.hk s.hy hh (hd.trans h₁) (by
    intro p hp
    have hp' := (prime_info.mp hp).1
    by_cases hb : p ∣ m
    · exact he _ (Nat.mem_primeFactors.mpr ⟨hp',hb,hm.ne'⟩)
    have hc := hp'.coprime_iff_not_dvd.mpr hb
    exact (Nat.add_le_add_right (divide_support hc (fun x hx => h₂ x (hd hx))) 2).trans
      (s.hs p hp))
  have hY : 0 < Y := by have := s.hk;have := s.hy;omega
  have hm' : m ≤ N := (Nat.le_mul_of_pos_left m (by positivity : 0 < Y^40)).trans hv
  rw [mul_right_comm]
  apply (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg m)).trans
  exact_mod_cast (show 4*(3*N/m+1)*m ≤ 16*N by linarith [Nat.div_mul_le_self (3*N) m])

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N K Y m r : ℕ}

theorem family_bound (s : Setup A N K Y) (T : Finset ℕ)
    (ht : ∀ q ∈ T, 0 < q ∧ tax q ≤ 1/8)
    (hM : m = ∏ q ∈ T, q) (hv : Y^40*m ≤ N) (r : ℕ) :
    (7/8:ℝ)^T.card*(bucket A m r).card*m*(factor K*log Y^2) ≤ 16*N := by
  have hm : 0 < m := hM.symm ▸ prod_pos (fun q hq => (ht q hq).1)
  obtain ⟨D,hd,he,hc⟩ := thin_family (quotient A m r) T (fun q hq => (ht q hq).2)
  have hb := quotient_bound s hm hv hd (by
    intro p hp
    obtain ⟨hp',hp'',_⟩ := Nat.mem_primeFactors.mp hp
    rw [hM] at hp''
    obtain ⟨q,hq,h⟩ := hp'.prime.exists_mem_finset_dvd hp''
    exact he q hq p (Nat.mem_primeFactors.mpr ⟨hp',h,(ht q hq).1.ne'⟩))
  rw [(quotient_info s.ha r (m := m)).2.1] at hc
  have := factor_pos K
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg m))
    (by positivity)).trans hb

theorem spread_one (s : Setup A N K Y) (hm : 0 < m) (hv : Y^40*m ≤ N)
    (he : tax m ≤ 1/2) (r : ℕ) :
    ((bucket A m r).card:ℝ)*m*(factor K*log Y^2) ≤ 32*N := by
  obtain ⟨D,hd,hg,hc⟩ := thin_single (quotient A m r) m
  have hb := quotient_bound s hm hv hd hg
  rw [(quotient_info s.ha r (m := m)).2.1] at hc
  have := factor_pos K
  have hs : ((bucket A m r).card:ℝ) ≤ 2*D.card := by
    linarith only [hc,mul_le_mul_of_nonneg_right he
      (Nat.cast_nonneg (α := ℝ) (bucket A m r).card)]
  linarith only [hb,mul_le_mul_of_nonneg_right hs
    (show (0:ℝ) ≤ m*(factor K*log Y^2) by positivity)]

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


def fat (A : Finset ℕ) (k q : ℕ) :=
  (range q).filter fun r => A.card ≤ 2*k*q*(bucket A q r).card

def waste (A : Finset ℕ) (k q : ℕ) := A.filter (fun x => x%q ∉ fat A k q)

theorem waste_bound (A : Finset ℕ) (k : ℕ) {q : ℕ} (hq : 0 < q) :
    2*k*(waste A k q).card ≤ A.card := by
  have step (r : ℕ) (hr : r ∈ range q) :
      2*k*q*(bucket (waste A k q) q r).card ≤ A.card := by
    by_cases h : r ∈ fat A k q
    · have hz : bucket (waste A k q) q r = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨ha,he⟩ := mem_filter.mp hx
        exact (mem_filter.mp ha).2 (by rwa [he])
      simp [hz]
    have hh : ¬ A.card ≤ 2*k*q*(bucket A q r).card := fun hu => h (mem_filter.mpr ⟨hr,hu⟩)
    exact (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _
      (show waste A k q ⊆ A from filter_subset ..)))).trans (le_of_not_ge hh)
  have ht := sum_le_sum step
  rw [← mul_sum,buckets_total _ hq,sum_const,smul_eq_mul,card_range] at ht
  apply le_of_mul_le_mul_left _ hq
  linarith only [ht]

def core (A : Finset ℕ) (T : Finset ℕ) := A \ T.biUnion (waste A T.card)

theorem core_mass {A T : Finset ℕ} (hk : 0 < T.card) (ht : ∀ q ∈ T, 0 < q) :
    A.card ≤ 2*(core A T).card := by
  have hs := sum_le_sum fun q hq => waste_bound A T.card (ht q hq)
  rw [← mul_sum,sum_const,smul_eq_mul] at hs
  have hh : 2*(∑ q ∈ T, (waste A T.card q).card) ≤ A.card := by
    apply le_of_mul_le_mul_left _ hk
    linarith only [hs]
  have hu := card_biUnion_le (s := T) (t := waste A T.card)
  have hv := card_sdiff_add_card_eq_card (show T.biUnion (waste A T.card) ⊆ A by
    intro x hx
    obtain ⟨q,hq,he⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp he).1)
  unfold core
  omega

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


theorem components (A : Finset ℕ) {m n : ℕ} (hm : m.Coprime n) :
    (support A (m*n)).card ≤ (support A m).card*(support A n).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun x => (x%m,x%n))
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact mem_product.mpr ⟨mem_image.mpr ⟨x,hx,(Nat.mod_mod_of_dvd _ (dvd_mul_right m n)).symm⟩,
      mem_image.mpr ⟨x,hx,(Nat.mod_mod_of_dvd _ (dvd_mul_left n m)).symm⟩⟩
  · intro x hx y hy he
    have hh := (Nat.modEq_and_modEq_iff_modEq_mul hm (a := x) (b := y)).mp
      ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    unfold Nat.ModEq at hh
    rwa [Nat.mod_mod,Nat.mod_mod] at hh

theorem product_support (A : Finset ℕ) {T : Finset ℕ} (ht : (T:Set ℕ).Pairwise Nat.Coprime) :
    (support A (∏ q ∈ T, q)).card ≤ ∏ q ∈ T, (support A q).card := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    exact (Nat.mod_one a).trans (Nat.mod_one b).symm
  | @insert q T h ih =>
    have hs : q.Coprime (∏ i ∈ T, i) := Nat.coprime_prod_right_iff.mpr fun i hi =>
      ht (mem_insert_self ..) (mem_insert_of_mem hi) (by rintro rfl;contradiction)
    rw [prod_insert h,prod_insert h]
    exact (components A hs).trans (Nat.mul_le_mul_left _
      (ih fun _ hx _ hy => ht (mem_insert_of_mem hx) (mem_insert_of_mem hy)))

theorem core_support (A : Finset ℕ) {T : Finset ℕ} (ht : (T:Set ℕ).Pairwise Nat.Coprime)
    (hb : ∀ q ∈ T, 4*(fat A T.card q).card ≤ 3*q) :
    4^T.card * (support (core A T) (∏ q ∈ T,q)).card ≤ 3^T.card*(∏ q ∈ T,q) := by
  have hs (q) (hq : q ∈ T) : 4*(support (core A T) q).card ≤ 3*q := by
    apply le_trans _ (hb q hq)
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,he⟩ := mem_sdiff.mp hz
    by_contra hn
    exact he (mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨ha,hn⟩⟩)
  have h := Finset.prod_le_prod' hs
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const] at h
  exact (Nat.mul_le_mul_left _ (product_support _ ht)).trans h

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


variable {A T : Finset ℕ} {N K Y m : ℕ}

theorem core_upper (s : Setup A N K Y)
    (ht : ∀ q ∈ T, 0 < q ∧ tax q ≤ 1/8)
    (hM : m = ∏ q ∈ T, q) (hv : Y^40*m ≤ N) :
    (7/8:ℝ)^T.card*(core A T).card*m*(factor K*log Y^2) ≤
      (support (core A T) m).card*(16*(N:ℝ)) := by
  have hw : Set.MapsTo (fun x => x%m) (core A T) (support (core A T) m) :=
    fun _ hx => mem_image_of_mem _ hx
  have hu : (core A T).card = ∑ r ∈ support (core A T) m, (bucket (core A T) m r).card :=
    card_eq_sum_card_fiberwise hw
  have hk := factor_pos K
  have hb (r) (_hr : r ∈ support (core A T) m) :
      (7/8:ℝ)^T.card*(bucket (core A T) m r).card*m*(factor K*log Y^2) ≤ 16*N := by
    refine le_trans ?_ (family_bound s T ht hM hv r)
    have hh : (bucket (core A T) m r).card ≤ (bucket A m r).card :=
      card_le_card (filter_subset_filter _ sdiff_subset)
    gcongr
  have hc := sum_le_sum hb
  rw [← sum_mul,← sum_mul,← mul_sum,← Nat.cast_sum,← hu,sum_const,nsmul_eq_mul] at hc
  exact hc

theorem core_fraction (ht : (T:Set ℕ).Pairwise Nat.Coprime)
    (hb : ∀ q ∈ T, 4*(fat A T.card q).card ≤ 3*q) :
    ((support (core A T) (∏ q ∈ T,q)).card:ℝ) ≤ (3/4:ℝ)^T.card*(∏ q ∈ T,q:ℕ) := by
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact_mod_cast core_support A ht hb

theorem cap (s : Setup A N K Y) {c : ℝ} (hc : c*N ≤ A.card*log Y^2)
    (ht : ∀ q ∈ T, 0 < q ∧ tax q ≤ 1/8)
    (hk : 0 < T.card) (hv : Y^40*(∏ q ∈ T,q) ≤ N)
    (hp : (T:Set ℕ).Pairwise Nat.Coprime)
    (hb : ∀ q ∈ T, 4*(fat A T.card q).card ≤ 3*q) :
    c*factor K ≤ 32*(6/7:ℝ)^T.card := by
  let m := ∏ q ∈ T,q
  have hm : 0 < m := prod_pos fun q hq => (ht q hq).1
  have hY : 0 < Y := by have := s.hk;have := s.hy;omega
  have hn : 0 < N := (Nat.pow_pos hY).trans_le s.hn
  have hf := factor_pos K
  have hs : (A.card:ℝ) ≤ 2*(core A T).card := by
    exact_mod_cast core_mass hk (fun q hq => (ht q hq).1)
  have hi : c*N ≤ 2*(core A T).card*log Y^2 :=
    hc.trans (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
  have h₁ := (core_upper s ht rfl hv).trans
    (mul_le_mul_of_nonneg_right (core_fraction hp hb) (by positivity))
  apply le_of_mul_le_mul_right _ (show 0 < (7/8:ℝ)^T.card*m*N by positivity)
  have he : (6/7:ℝ)^T.card * (7/8:ℝ)^T.card = (3/4:ℝ)^T.card := by
    rw [← mul_pow];norm_num
  unfold m
  rw [← he] at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_left hi
    (show 0 ≤ (7/8:ℝ)^T.card*(∏ q ∈ T,q:ℕ)*factor K by positivity)]

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


def admissible (B q : ℕ) : Prop :=
  1 < q ∧ tax q ≤ 1/8 ∧ ∀ p ∈ q.primeFactors, B < p

theorem admissible_prime {B q : ℕ} (hq : q.Prime) (hb : B < q) (hl : 16 ≤ q) :
    admissible B q := by
  refine ⟨hq.one_lt,?_,?_⟩
  · rw [tax,hq.primeFactors,sum_singleton,div_le_iff₀ (by positivity : (0:ℝ) < q)]
    linarith only [show (16:ℝ) ≤ q by exact_mod_cast hl]
  · simpa [hq.primeFactors]

theorem separate {P : ℕ → Prop} (h : ∀ B : ℕ, ∃ q, admissible B q ∧ P q) (k : ℕ) :
    ∃ T : Finset ℕ, T.card = k ∧ (T:Set ℕ).Pairwise Nat.Coprime ∧
      ∀ q ∈ T, 1 < q ∧ tax q ≤ 1/8 ∧ P q := by
  induction k with
  | zero => exact ⟨∅,by simp⟩
  | succ k ih =>
    obtain ⟨T,hk,ht,hT⟩ := ih
    obtain ⟨q,⟨hq,he,hp⟩,hf⟩ := h (T.sup id)
    have hc (r : ℕ) (hr : r ∈ T) : q.Coprime r := by
      apply Nat.coprime_of_dvd
      intro p hpr hd hdr
      have hu : r ≤ T.sup id := le_sup (f := id) hr
      exact (hp p (Nat.mem_primeFactors.mpr ⟨hpr,hd,by omega⟩)).not_ge
        ((Nat.le_of_dvd (by have := (hT r hr).1;omega) hdr).trans hu)
    have hn : q ∉ T := fun hh => (by have := (Nat.coprime_self q).mp (hc q hh);omega)
    refine ⟨insert q T,by rw [card_insert_of_notMem hn,hk],?_,?_⟩
    · intro x hx y hy hne
      rcases mem_insert.mp hx with rfl|hx₁ <;> rcases mem_insert.mp hy with rfl|hy₁
      · exact (hne rfl).elim
      · exact hc y hy₁
      · exact (hc x hx₁).symm
      · exact ht hx₁ hy₁ hne
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact ⟨hq,he,hf⟩
      · exact hT x hx

theorem choose_count {c : ℝ} (hc : 0 < c) (K : ℕ) :
    ∃ k : ℕ, 0 < k ∧ 32*(6/7:ℝ)^k < c*factor K := by
  have := factor_pos K
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 6/7) (by norm_num : (6:ℝ)/7 < 1)
  obtain ⟨k,hk,h⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually (gt_mem_nhds (by positivity : (0:ℝ) < c*factor K/32)))).exists
  exact ⟨k,hk,by linarith⟩

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


noncomputable def scales := (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)

instance scales_ne : scales.NeBot := by unfold scales;infer_instance

theorem scales_le : scales ≤ atTop := Ultrafilter.of_le _

theorem scales_neg {P : ℕ → Prop} (h : ¬∀ᶠ Y in scales, P Y) :
    ∀ᶠ Y in scales, ¬P Y := Ultrafilter.eventually_not.mpr h

theorem rich_scales {A : ℕ → Finset ℕ} {K : ℕ} {c : ℝ} (hc : 0 < c)
    (hs : ∀ᶠ Y in scales, Setup (A Y) (Y^100) K Y ∧ c*↑(Y^100:ℕ) ≤ (A Y).card*log Y^2) :
    ∃ k B : ℕ, 0 < k ∧ ∀ q, admissible B q →
      ∀ᶠ Y in scales, 3*q < 4*(fat (A Y) k q).card := by
  obtain ⟨k,hk,hlt⟩ := choose_count hc K
  refine ⟨k,?_⟩
  by_contra he
  have hn : ∀ B, ∃ q, admissible B q ∧
      ∀ᶠ Y in scales, 4*(fat (A Y) k q).card ≤ 3*q := by
    intro B
    by_contra! hh
    apply he
    refine ⟨B,hk,?_⟩
    intro q hq
    by_contra hb
    have h := scales_neg hb
    exact hh q hq h
  obtain ⟨T,hT,hp,ht⟩ := separate hn k
  have h₁ : ∀ᶠ Y in scales, ∀ q ∈ T, 4*(fat (A Y) k q).card ≤ 3*q :=
    (eventually_all_finset T).mpr fun q hq => (ht q hq).2.2
  have h₂ := (eventually_ge_atTop (∏ q ∈ T,q)).filter_mono scales_le
  obtain ⟨Y,⟨s,hc'⟩,hb,hu⟩ := (hs.and (h₁.and h₂)).exists
  have hY : 0 < Y := by have := s.hk;have := s.hy; omega
  have hv : Y^40*(∏ q ∈ T,q) ≤ Y^100 :=
    (Nat.mul_le_mul_left _ hu).trans (by rw [← pow_succ]; exact Nat.pow_le_pow_right hY (by decide))
  have h₃ := cap s hc' (T := T)
    (fun q hq => ⟨lt_trans Nat.zero_lt_one (ht q hq).1,(ht q hq).2.1⟩)
    (hT.symm ▸ hk) hv hp (by rw [hT];exact hb)
  rw [hT] at h₃
  exact hlt.not_ge h₃

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N K L Y q k p : ℕ} {R : ℕ → Finset ℕ} {c : ℝ}

theorem tax_more (hq : 0 < q) (he : tax q ≤ 1/8) (hp : p.Prime) (hl : 8 ≤ p) :
    tax (q*p) ≤ 1/2 := by
  unfold tax at *
  rw [Nat.primeFactors_mul hq.ne' hp.ne_zero,hp.primeFactors]
  have ht := sum_union_inter (s₁ := q.primeFactors) (s₂ := {p}) (f := fun i => 2/(i:ℝ))
  rw [sum_singleton] at ht
  have hh : 0 ≤ ∑ i ∈ q.primeFactors ∩ {p}, 2/(i:ℝ) := sum_nonneg fun _ _ => by positivity
  have hu : 2/(p:ℝ) ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < p)]
    linarith only [show (8:ℝ) ≤ p by exact_mod_cast hl]
  linarith

theorem two_classes (A : Finset ℕ) (a b : ℕ) (hc : q.Coprime p) :
    bucket (bucket A q a) p b ⊆
      bucket A (q*p) ((Nat.chineseRemainder hc a b).val%(q*p)) := by
  intro x hx
  obtain ⟨hx,hb⟩ := mem_filter.mp hx
  obtain ⟨hx,ha⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,Nat.chineseRemainder_modEq_unique hc
    (show x ≡ a [MOD q] from ha.trans (by rw [← ha,Nat.mod_mod]))
    (show x ≡ b [MOD p] from hb.trans (by rw [← hb,Nat.mod_mod]))⟩

theorem double_bucket (s : Setup A N K Y) (hq : 0 < q) (he : tax q ≤ 1/8) (hv : q ≤ Y)
    (hp : p ∈ primes K Y) (hu : ¬ p ∣ q) (a b : ℕ) :
    ((bucket (bucket A q a) p b).card:ℝ) * (q*(factor K*log Y^2)) ≤ 32*(N:ℝ)/p := by
  obtain ⟨hpr,hpl,hpy⟩ := prime_info.mp hp
  have hc := (hpr.coprime_iff_not_dvd.mpr hu).symm
  have hY : 0 < Y := by omega
  have hh : Y^40*(q*p) ≤ N := calc
    _ ≤ Y^40*Y^2 := by rw [sq]; gcongr
    _ ≤ Y^80 := by rw [← pow_add];exact Nat.pow_le_pow_right hY (by decide)
    _ ≤ _ := s.hn
  have hf := factor_pos K
  rw [le_div_iff₀ (by exact_mod_cast hpr.pos : (0:ℝ) < p)]
  have h := spread_one s (Nat.mul_pos hq hpr.pos) hh
    (tax_more hq he hpr (s.hk.trans hpl.le)) ((Nat.chineseRemainder hc a b).val%(q*p))
  rw [Nat.cast_mul] at h
  have hs := Nat.cast_le (α := ℝ) |>.mpr (card_le_card (two_classes A a b hc))
  linarith only [h,mul_le_mul_of_nonneg_right hs
    (show (0:ℝ) ≤ q*(p:ℝ)*(factor K*log Y^2) by positivity)]

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N K L Y q k p : ℕ} {R : ℕ → Finset ℕ} {c : ℝ}

theorem class_collisions (s : Setup A N K Y) (hq : 0 < q) (he : tax q ≤ 1/8) (hv : q ≤ Y)
    (hp : p ∈ primes K Y) (hu : ¬ p ∣ q) (hr : Avoid A R p) (a x : ℕ) :
    (((bucket A q a).filter (fun y => (x+y)%p ∈ collide R p)).card:ℝ) *
      (q*(factor K*log Y^2)) ≤ 128*(N:ℝ)/p := by
  let B := fun r => bucket (bucket A q a) p (back p r (x%p))
  have ht := (prime_info.mp hp).1.pos
  have hh : (bucket A q a).filter (fun y => (x+y)%p ∈ collide R p) ⊆
      (collide R p).biUnion B := by
    intro y h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    exact mem_biUnion.mpr ⟨_,h',collide_fiber ht x _ (Nat.mod_lt _ ht) (mem_filter.mpr ⟨h,rfl⟩)⟩
  have hf := factor_pos K
  have hd : (collide R p).card ≤ 4 := card_image_le.trans (by rw [card_product,hr.1])
  have hc := (card_le_card hh).trans card_biUnion_le
  calc
    _ ≤ (∑ r ∈ collide R p, ((B r).card:ℝ))*(q*(factor K*log Y^2)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ ≤ ∑ _r ∈ collide R p, 32*(N:ℝ)/p := by
      rw [sum_mul]
      exact sum_le_sum fun r _ => double_bucket s hq he hv hp hu _ _
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hd' : ((collide R p).card:ℝ) ≤ 4 := by exact_mod_cast hd
      rw [show 128*(N:ℝ)/p = 4*(32*(N:ℝ)/p) by ring]
      exact mul_le_mul_of_nonneg_right hd' (by positivity)

noncomputable def cost (R : ℕ → Finset ℕ) (q L Y n : ℕ) :=
  ∑ p ∈ primes L Y \ q.primeFactors, if n%p ∈ collide R p then 4/(p:ℝ) else 0

theorem cost_nonneg (R : ℕ → Finset ℕ) (q L Y n : ℕ) : 0 ≤ cost R q L Y n := by
  apply sum_nonneg
  intro p hp
  split <;> positivity

theorem cost_cover (R : ℕ → Finset ℕ) (q L Y n : ℕ) :
    loss R L Y n ≤ cost R q L Y n + 2*tax q := by
  let f := fun p : ℕ => if n%p ∈ collide R p then 4/(p:ℝ) else 0
  have hs : primes L Y ⊆ (primes L Y \ q.primeFactors) ∪ q.primeFactors := by
    intro p hp
    by_cases h : p ∈ q.primeFactors
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩)
  apply le_trans (sum_le_sum_of_subset_of_nonneg (f := f) hs (by
    intro p _ _;unfold f;split <;> positivity))
  rw [sum_union (by exact sdiff_disjoint),tax,mul_sum]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro p hp
  unfold f
  split
  · exact le_of_eq (by ring)
  · positivity

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N K L Y q k p : ℕ} {R : ℕ → Finset ℕ} {c : ℝ}

structure Block (A : Finset ℕ) (N K L Y k q : ℕ) (c : ℝ) (R : ℕ → Finset ℕ)
    : Prop extends Setup A N K Y where
  hl : K ≤ L
  hly : L ≤ Y
  hq : 0 < q
  he : tax q ≤ 1/8
  hv : q ≤ Y
  hr : ∀ p ∈ primes K Y, Avoid A R p
  hc : c*N ≤ A.card*log Y^2
  hL : 8192*(k:ℝ) ≤ L*(c*factor K)
  hk' : 0 < k

theorem average (s : Block A N K L Y k q c R) (a x : ℕ) :
    (∑ y ∈ bucket A q a, cost R q L Y (x+y)) * (q*(factor K*log Y^2)) ≤ 512*(N:ℝ)/L := by
  unfold cost
  rw [sum_comm,sum_mul]
  have hL := s.hk.trans s.hl
  calc
    _ ≤ ∑ p ∈ primes L Y \ q.primeFactors, 512*(N:ℝ)*(1/(p:ℝ)^2) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp,hd⟩ := mem_sdiff.mp hp
      obtain ⟨hp',hl,hy⟩ := prime_info.mp hp
      have ht : p ∈ primes K Y := prime_info.mpr ⟨hp',s.hl.trans_lt hl,hy⟩
      have hu : ¬ p ∣ q := fun h => hd (Nat.mem_primeFactors.mpr ⟨hp',h,s.hq.ne'⟩)
      have h := class_collisions s.toSetup s.hq s.he s.hv ht hu (s.hr p ht) a x
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      refine le_trans (b := (128*(N:ℝ)/p)*(4/(p:ℝ))) ?_ ?_
      · rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right h (by positivity)
      · exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum,div_eq_mul_one_div (512*(N:ℝ))]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity)).trans
        (inverse_square (by omega) s.hly)

theorem few_excess (s : Block A N K L Y k q c R) {a : ℕ} (ha : a ∈ fat A k q) (x : ℕ) :
    ∑ y ∈ bucket A q a, cost R q L Y (x+y) ≤ ((bucket A q a).card:ℝ)/8 := by
  have hf := factor_pos K
  have hq := s.hq
  have hl := s.hk.trans s.hl
  have h₀ : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have h₁ : 0 < log Y := Real.log_pos (by exact_mod_cast (show 1 < Y by have := s.hly;omega))
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < q*(factor K*log Y^2) by positivity)
  apply (average s a x).trans
  rw [div_le_iff₀ h₀]
  have he : (A.card:ℝ) ≤ 2*k*q*(bucket A q a).card := by
    exact_mod_cast (mem_filter.mp ha).2
  have h := s.hc.trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))
  have hk := s.hk'
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ))
  linarith only [mul_le_mul_of_nonneg_right s.hL (Nat.cast_nonneg (α := ℝ) N),
    mul_le_mul_of_nonneg_right h (mul_nonneg h₀.le hf.le)]

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N K L Y q k p : ℕ} {R : ℕ → Finset ℕ} {c : ℝ}

theorem half_clean (s : Block A N K L Y k q c R) {a : ℕ} (ha : a ∈ fat A k q) (x : ℕ) :
    (bucket A q a).card ≤ 2 * ((bucket A q a).filter (fun y => loss R L Y (x+y) ≤ 1/2)).card := by
  let B := bucket A q a
  have ht : ((B.card:ℝ)-(B.filter (fun y => loss R L Y (x+y) ≤ 1/2)).card) ≤
      4*∑ y ∈ B, cost R q L Y (x+y) := by
    rw [← sum_boole,← show (∑ _x ∈ B, (1:ℝ)) = B.card by simp,← sum_sub_distrib,mul_sum]
    apply sum_le_sum
    intro y _
    have := cost_nonneg R q L Y (x+y)
    have := cost_cover R q L Y (x+y)
    split <;> linarith [s.he]
  have hh := few_excess s ha x
  unfold B at ht
  exact_mod_cast (show ((bucket A q a).card:ℝ) ≤
    2*((bucket A q a).filter (fun y => loss R L Y (x+y) ≤ 1/2)).card by linarith)

def compatible (A : Finset ℕ) (k q r : ℕ) :=
  (fat A k q).filter fun a => back q r a ∈ fat A k q

theorem matched {r : ℕ} (hr : r < q) (hm : 3*q < 4*(fat A k q).card) :
    q ≤ 2*(compatible A k q r).card := by
  let F := fat A k q
  let D := F.filter (fun a => back q r a ∉ F)
  have hs : F ⊆ range q := filter_subset ..
  have he : D.card ≤ (range q \ F).card := by
    apply card_le_card_of_injOn (back q r)
    · intro a ha
      exact mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),(mem_filter.mp ha).2⟩
    · intro x hx y hy he
      have hx' := mem_range.mp (hs (mem_filter.mp hx).1)
      have hy' := mem_range.mp (hs (mem_filter.mp hy).1)
      have h : x+back q r x ≡ y+back q r x [MOD q] := by
        unfold Nat.ModEq
        rw [back_add hr hx',he,back_add hr hy']
      have ht := Nat.ModEq.add_right_cancel' _ h
      unfold Nat.ModEq at ht
      rwa [Nat.mod_eq_of_lt hx',Nat.mod_eq_of_lt hy'] at ht
  have ht : (compatible A k q r).card + D.card = F.card :=
    card_filter_add_card_filter_not ..
  have hu := card_sdiff_add_card_eq_card hs
  rw [card_range] at hu
  change 3*q < 4*F.card at hm
  omega

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N K L Y q k p : ℕ} {R : ℕ → Finset ℕ} {c : ℝ}

def active (A : Finset ℕ) (k q r : ℕ) :=
  A.filter fun x => x%q ∈ compatible A k q r

theorem active_large {r : ℕ} (hr : r < q) (hm : 3*q < 4*(fat A k q).card) :
    A.card ≤ 4*k*(active A k q r).card := by
  let D := active A k q r
  let I := compatible A k q r
  have ht : Set.MapsTo (fun x => x%q) D I := fun _ h => (mem_filter.mp h).2
  have he (a) (ha : a ∈ I) : A.card ≤ 2*k*q*(bucket D q a).card := by
    have hh : bucket A q a ⊆ bucket D q a := by
      intro x hx
      obtain ⟨hx,h⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx,by rwa [h]⟩,h⟩
    exact ((mem_filter.mp (mem_filter.mp ha).1).2).trans (Nat.mul_le_mul_left _ (card_le_card hh))
  have hu := sum_le_sum he
  rw [sum_const,smul_eq_mul,← mul_sum,show ∑ a ∈ I, (bucket D q a).card = D.card
    from (card_eq_sum_card_fiberwise ht).symm] at hu
  apply le_of_mul_le_mul_left _ (by omega : 0 < q)
  change _ ≤ q*(4*k*D.card)
  have hh : q ≤ 2*I.card := matched hr hm
  linarith only [hu,Nat.mul_le_mul_right A.card hh]

theorem pair_many (s : Block A N K L Y k q c R) {r : ℕ} (hr : r < q)
    (hm : 3*q < 4*(fat A k q).card) :
    A.card^2 ≤ 16*k^2*q*((A ×ˢ A).filter fun z =>
      (z.1+z.2)%q=r ∧ loss R L Y (z.1+z.2) ≤ 1/2).card := by
  let P := fun t => t%q=r ∧ loss R L Y t ≤ 1/2
  let D := active A k q r
  let f := fun x => (A.filter fun y => P (x+y)).card
  have h₁ (x) (hx : x ∈ D) : A.card ≤ 4*k*q*f x := by
    let b := back q r (x%q)
    have hb : b ∈ fat A k q := (mem_filter.mp (mem_filter.mp hx).2).2
    have hs : (bucket A q b).filter (fun y => loss R L Y (x+y) ≤ 1/2) ⊆
        A.filter fun y => P (x+y) := by
      intro y hy
      obtain ⟨hy,hL⟩ := mem_filter.mp hy
      obtain ⟨ha,h⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨ha,?_,hL⟩
      rw [Nat.add_mod,h]
      exact back_add hr (Nat.mod_lt _ s.hq)
    have ht : (bucket A q b).card ≤ 2*f x :=
      (half_clean s hb x).trans (Nat.mul_le_mul_left _ (card_le_card hs))
    exact (mem_filter.mp hb).2.trans ((Nat.mul_le_mul_left _ ht).trans_eq (by ring))
  have h₂ := sum_le_sum h₁
  rw [sum_const,smul_eq_mul,← mul_sum] at h₂
  have h₃ : ∑ x ∈ D, f x ≤ ∑ x ∈ A, f x :=
    sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => Nat.zero_le _
  have he : ((A ×ˢ A).filter fun z => P (z.1+z.2)).card = ∑ x ∈ A, f x := by
    rw [card_eq_sum_ones,sum_filter,sum_product]
    apply sum_congr rfl
    intro x hx
    unfold f
    rw [card_eq_sum_ones,sum_filter]
  rw [he]
  have h₀ : A.card ≤ 4*k*D.card := active_large hr hm
  linarith only [Nat.mul_le_mul_right A.card h₀, Nat.mul_le_mul_left (4*k) h₂,
    Nat.mul_le_mul_left (16*k^2*q) h₃]

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical

def segment (N q r : ℕ) := bucket (Ioc (2*N) (4*N)) q r

theorem segment_card {N q : ℕ} (h : q ≤ N) (r : ℕ) :
    (segment N q r).card * q ≤ 5*N := by
  have hh : (segment N q r).card ≤ (range (4*N/q+1)).card := by
    apply card_le_card_of_injOn (fun n => n/q)
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (mem_Ioc.mp (mem_filter.mp hn).1).2))
    · intro x hx y hy he
      have hx' : x%q=r := (mem_filter.mp hx).2
      have hy' : y%q=r := (mem_filter.mp hy).2
      change x/q=y/q at he
      exact (Nat.mod_add_div x q).symm.trans (by rw [he,hx',← hy',Nat.mod_add_div])
  rw [card_range] at hh
  exact (Nat.mul_le_mul_right _ hh).trans (by linarith only [h,Nat.div_mul_le_self (4*N) q])

theorem segment_high (N M q r : ℕ) :
    (segment N q r).filter (fun n => M < a n) = bucket (high N M) q r := by
  ext x
  simp only [segment,high,bucket,mem_filter]
  tauto

theorem upper_pairs {q r : ℕ} {A : Finset ℕ} {N M : ℕ} {W : ℝ} (hw : 0 ≤ W)
    (ha : A ⊆ good N (2*N)) {P : ℕ → Prop} [DecidablePred P]
    (hp : ∀ n, P n → n%q=r)
    (h : ∀ n, P n → (lefts A n).card * W ≤ 24*(N:ℝ)) :
    (((A ×ˢ A).filter fun z => P (z.1+z.2)).card:ℝ) * W ≤
      (bucket (high N M) q r).card * (24*(N:ℝ)) + (segment N q r).card*(2*M*W) := by
  let T := (A ×ˢ A).filter fun z => P (z.1+z.2)
  let I := segment N q r
  let f := fun z : ℕ × ℕ => z.1+z.2
  let F := fun n => T.filter (fun z => f z=n)
  have ht : Set.MapsTo f T I := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hxy).1
    have hh := mem_Ioc.mp (mem_filter.mp (ha hx)).1
    have hh' := mem_Ioc.mp (mem_filter.mp (ha hy)).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by unfold f;dsimp;omega,by unfold f;dsimp;omega⟩,hp _ (mem_filter.mp hxy).2⟩
  have h₁ (n) : (F n).card ≤ 2*a n := by
    apply le_trans _ (fiber_le N (2*N) n)
    apply card_le_card
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hz).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha hx,ha hy⟩,he⟩
  have h₂ (n) : ((F n).card:ℝ)*W ≤ 24*N := by
    rcases (F n).eq_empty_or_nonempty with he|⟨z,hz⟩
    · simp [he]
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    have hp : P n := he ▸ (mem_filter.mp hz).2
    refine le_trans ?_ (h n hp)
    apply mul_le_mul_of_nonneg_right _ hw
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨x,y⟩ hxy
      obtain ⟨hh,he'⟩ := mem_filter.mp hxy
      obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hh).1
      change x+y=n at he'
      exact mem_filter.mpr ⟨hx,by dsimp;omega,by dsimp;rwa [show n-x = y by omega]⟩
    · rintro ⟨x,y⟩ h₁ ⟨x',y'⟩ h₂ he'
      have ha : x+y=n := (mem_filter.mp h₁).2
      have hb : x'+y'=n := (mem_filter.mp h₂).2
      change x=x' at he'
      exact Prod.ext he' (show y=y' by omega)
  change (T.card:ℝ) * W ≤ _
  rw [card_eq_sum_card_fiberwise ht,Nat.cast_sum,sum_mul]
  calc
    _ ≤ ∑ n ∈ I, ((if M < a n then 24*(N:ℝ) else 0) + 2*(M:ℝ)*W) := by
      apply sum_le_sum
      intro n _
      split
      · exact (h₂ n).trans (le_add_of_nonneg_right (by positivity))
      · rename_i hn
        rw [zero_add]
        have ht := (h₁ n).trans (Nat.mul_le_mul_left 2 (le_of_not_gt hn))
        apply mul_le_mul_of_nonneg_right _ hw
        exact_mod_cast ht
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      rw [segment_high]

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N K L Y q k p : ℕ} {R : ℕ → Finset ℕ} {c : ℝ}

theorem class_mass {r M : ℕ} (s : Block A N K L Y k q c R) (hc : 0 < c)
    (ha : A ⊆ good N (2*N)) (hr : r < q) (hm : 3*q < 4*(fat A k q).card)
    (hs : 320*(k:ℝ)^2*M*log Y^4 ≤ c^2*N) :
    c^2 * factor L^2 * N ≤ 768*(k:ℝ)^2*q*(bucket (high N M) q r).card := by
  let W := factor L^2*log Y^4
  let P := fun t => t%q=r ∧ loss R L Y t ≤ 1/2
  have hw : 0 ≤ W := by unfold W;positivity
  have h₁ := upper_pairs (M := M) (P := P) (r := r) (q := q) hw ha
    (fun n hn => hn.1) (fun n hn => fiber_bound s.hk s.hl s.hly s.hn s.ha s.hr hn.2)
  have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (pair_many s hr hm)) hw
  push_cast at h₂
  have hu : (q:ℝ) ≤ N := by
    exact_mod_cast s.hv.trans ((Nat.le_self_pow (by decide : 80 ≠ 0) Y).trans s.hn)
  have hq := s.hq
  have hn : (0:ℝ) < N := (show (0:ℝ) < q by positivity).trans_le hu
  have h₃ : ((segment N q r).card:ℝ)*q ≤ 5*N := by
    exact_mod_cast segment_card (show q ≤ N by exact_mod_cast hu) r
  have h₄ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) s.hc 2)
    (sq_nonneg (factor L))
  have h₅ := mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ 16*(k:ℝ)^2*q)
  have h₆ := mul_le_mul_of_nonneg_right h₃
    (by positivity : (0:ℝ) ≤ (k:ℝ)^2*M*W)
  have h₇ := mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ) ≤ N*factor L^2)
  unfold W P at *
  apply le_of_mul_le_mul_right _ hn
  linarith only [h₂,h₄,h₅,h₆,h₇]

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


theorem gates (h : ¬ Sift.Runs) :
    ∃ (K : ℕ) (c : ℝ) (A : ℕ → Finset ℕ), 0 < c ∧ ∀ᶠ Y in scales,
      Setup (A Y) (Y^100) K Y ∧ c*↑(Y^100:ℕ) ≤ (A Y).card*log Y^2 ∧
      A Y ⊆ good (Y^100) (2*Y^100) := by
  unfold Sift.Runs at h
  push Not at h
  obtain ⟨H,hh⟩ := h
  have hp : 0 < H := by
    obtain ⟨i,hi,hn⟩ := hh 4
    by_contra! h
    rw [show i=0 by omega] at hn
    exact hn (by decide)
  let K := 2*H+8
  let c : ℝ := 1/(40000*(H:ℝ))
  let P (Y : ℕ) (A : Finset ℕ) := Setup A (Y^100) K Y ∧
    c*↑(Y^100:ℕ) ≤ A.card*log Y^2 ∧ A ⊆ good (Y^100) (2*Y^100)
  refine ⟨K,c,fun Y => Classical.epsilon (P Y),by unfold c;positivity,?_⟩
  have he := (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually enter_many
  apply Filter.Eventually.filter_mono scales_le
  filter_upwards [he,eventually_ge_atTop K] with Y hY hK
  apply Classical.epsilon_spec (p := P Y)
  obtain ⟨A,ha,hs,hc⟩ := gate_set hh hp hK rfl hY
  have hy : 0 < Y := by unfold K at hK; omega
  refine ⟨A,⟨by unfold K;omega,hK,Nat.pow_le_pow_right hy (by decide),?_,hs⟩,hc,ha⟩
  intro x hx
  have := mem_Ioc.mp (mem_filter.mp (ha hx)).1
  exact mem_range.mpr (by omega)

theorem threshold {K k : ℕ} {c : ℝ} (hc : 0 < c) :
    ∃ L : ℕ, K ≤ L ∧ 8192*(k:ℝ) ≤ L*(c*factor K) := by
  have := factor_pos K
  obtain ⟨b,hb⟩ := exists_nat_gt (8192*(k:ℝ)/(c*factor K))
  exact ⟨max K b,le_max_left ..,(div_le_iff₀ (by positivity)).mp
    (hb.le.trans (by exact_mod_cast le_max_right K b))⟩

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


theorem class_density (h : ¬ Sift.Runs) :
    ∃ (B : ℕ) (δ η : ℝ), 0 < δ ∧ 0 < η ∧ ∀ q, admissible B q → ∀ᶠ Y : ℕ in scales,
      ∀ M : ℕ, M * log Y^4 ≤ η*↑(Y^100:ℕ) → ∀ r < q,
        δ*↑(Y^100:ℕ) ≤ q * ((bucket (high (Y^100) M) q r).card:ℝ) := by
  obtain ⟨K,c,A,hc,hs⟩ := gates h
  obtain ⟨k,B,hk,hb⟩ := rich_scales (A := A) (K := K) hc (hs.mono fun _ hy => ⟨hy.1,hy.2.1⟩)
  obtain ⟨L,hl,hL⟩ := threshold (K := K) (k := k) hc
  have hf := factor_pos L
  refine ⟨B,c^2*factor L^2/(768*k^2),c^2/(320*k^2),by positivity,by positivity,?_⟩
  intro q hq
  filter_upwards [hs,hb q hq,(eventually_ge_atTop L).filter_mono scales_le,
    (eventually_ge_atTop q).filter_mono scales_le] with Y hy hm hy' hv
  obtain ⟨s,he,ha⟩ := hy
  obtain ⟨R,hr⟩ := choose_avoid s.hs
  have hi : Block (A Y) (Y^100) K L Y k q c R :=
    ⟨s,hl,hy',lt_trans Nat.zero_lt_one hq.1,hq.2.1,hv,hr,he,hL,hk⟩
  intro M hM r h'
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hM
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [class_mass (M := M) hi hc ha h' hm (by linarith only [hM])]

theorem fixed_level {η : ℝ} (he : 0 < η) (M : ℕ) :
    ∀ᶠ Y : ℕ in scales, M * log Y^4 ≤ η*↑(Y^100:ℕ) := by
  obtain ⟨B,hB⟩ := exists_nat_gt (M/η)
  apply Filter.Eventually.filter_mono scales_le
  filter_upwards [eventually_ge_atTop B,eventually_gt_atTop 0] with Y hb hy
  have h : (M:ℝ) ≤ (Y:ℝ)*η := (div_le_iff₀ he).mp (hB.le.trans (by exact_mod_cast hb))
  have hl : log Y^4 ≤ (Y:ℝ)^4 := pow_le_pow_left₀ (Real.log_natCast_nonneg Y)
    (Real.log_le_self (by positivity)) _
  calc
    _ ≤ ((Y:ℝ)*η)*Y^4 := mul_le_mul h hl (by positivity) (by positivity)
    _ = η*Y^5 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.pow_le_pow_right hy (by decide : 5 ≤ 100)) he.le

end A239428.Classes

namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


theorem full_interval {q r b D M : ℕ} (h : ∀ n ∈ Ioc b (b+D), M < a n)
    (hr : r < q) (hd : q ∣ D) :
    D ≤ q * (bucket (hits b D M) q r).card := by
  have hq : 0 < q := by omega
  let z := back q r ((b+1)%q)
  have hz : z < q := Nat.mod_lt _ hq
  have he : (b+1+z)%q = r := by
    rw [← Nat.mod_add_mod]
    exact back_add hr (Nat.mod_lt _ hq)
  obtain ⟨d,hd⟩ := hd
  rw [hd]
  apply Nat.mul_le_mul_left
  conv_lhs => rw [← card_range d]
  apply card_le_card_of_injOn (fun i => b+1+z+i*q)
  · intro i hi
    have hl := Nat.mul_le_mul_left q (mem_range.mp hi)
    rw [Nat.mul_succ,mul_comm q i] at hl
    have hu : b+1+z+i*q ∈ Ioc b (b+D) := mem_Ioc.mpr ⟨by omega,by omega⟩
    have ht := h _ hu
    rw [hd] at hu
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hu,ht⟩,by rw [Nat.add_mul_mod_self_right,he]⟩
  · intro i hi j hj hh
    exact Nat.eq_of_mul_eq_mul_right hq (Nat.add_left_cancel hh)

theorem simultaneous :
    ∃ (B : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ T : Finset ℕ, (∀ q ∈ T, admissible B q) →
      ∀ M D : ℕ, ∃ b > D, ∃ L > D, ∀ q ∈ T, ∀ r < q,
        δ*L ≤ q*((bucket (hits b L M) q r).card:ℝ) := by
  by_cases h : Sift.Runs
  · refine ⟨0,1,one_pos,?_⟩
    intro T ht M D
    let L := (D+1)*(∏ q ∈ T,q)
    have hp : 0 < ∏ q ∈ T,q := prod_pos fun q hq => lt_trans Nat.zero_lt_one (ht q hq).1
    obtain ⟨b,hb,hh⟩ := many_adjacent h D L M
    refine ⟨b,hb,L,(Nat.le_mul_of_pos_right (D+1) hp),?_⟩
    intro q hq r hr
    rw [one_mul]
    exact_mod_cast full_interval hh hr (dvd_mul_of_dvd_right (dvd_prod_of_mem id hq) _)
  obtain ⟨B,δ,η,hδ,hη,he⟩ := class_density h
  refine ⟨B,δ/2,by positivity,?_⟩
  intro T ht M D
  have hs := (eventually_all_finset T).mpr (fun q hq => he _ (ht q hq))
  obtain ⟨Y,hy,hm,hD⟩ := (hs.and ((fixed_level hη M).and
    ((eventually_gt_atTop D).filter_mono scales_le))).exists
  have hv := Nat.le_self_pow (by decide : 100 ≠ 0) Y
  refine ⟨2*Y^100,by omega,2*Y^100,by omega,?_⟩
  intro q hq r hr
  have hh : hits (2*Y^100) (2*Y^100) M = high (Y^100) M := by
    unfold hits high
    rw [show 2*Y^100+2*Y^100=4*Y^100 by omega]
  rw [hh,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hy q hq M hm r hr]

end A239428.Classes

namespace A239428.Moment
open Finset Filter OMA.S_oeis_a239428 A239428.Sift
open Triple (unitFactor base unit_pos base_pos base_log)
open Real (log)
open scoped Classical


noncomputable def rest (K Y : ℕ) (P : Finset ℕ) :=
  ∏ p ∈ primes K Y \ P, unitFactor p

theorem rest_pos (K Y : ℕ) (P : Finset ℕ) : 0 < rest K Y P :=
  prod_pos fun _ h => unit_pos (prime_info.mp (mem_sdiff.mp h).1).1

theorem product {K Y : ℕ} {P : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) :
    (base K*log Y*rest K Y P)^4 ≤ ∏ p ∈ P, (1+Translates.v 4 p) := by
  have hp (p) (h : p ∈ P) : 2*4 < p := hk.trans_lt (prime_info.mp (hs h)).2.1
  have h₀ : 0 ≤ ∏ p ∈ P, (1+Translates.v 4 p) := prod_nonneg fun p h =>
    add_nonneg zero_le_one (Translates.v_bounds (by decide) (hp p h)).1.le
  have h₁ : 1 ≤ (∏ p ∈ P, (1+Translates.v 4 p)) * (∏ p ∈ P, unitFactor p)^4 := by
    rw [← prod_pow,← prod_mul_distrib]
    exact one_le_prod fun p h => Translates.bernoulli (hp p h)
  have h₂ : base Y = rest K Y P * (∏ p ∈ P, unitFactor p) * base K := by
    rw [rest,prod_sdiff hs]
    exact (prod_sdiff (Nat.primesLE_mono hy) (f := unitFactor)).symm
  have h₃ := base_log Y (by omega)
  have hl : base K*log Y*rest K Y P*(∏ p ∈ P, unitFactor p) ≤ 1 := by
    rw [h₂] at h₃
    linarith only [h₃]
  have hu := base_pos K
  have hv := rest_pos K Y P
  have hw := Real.log_natCast_nonneg Y
  have hh := pow_le_pow_left₀ (show 0 ≤ base K*log Y*rest K Y P*(∏ p ∈ P, unitFactor p)
    from mul_nonneg (by positivity) (prod_nonneg fun _ h =>
      (unit_pos (prime_info.mp (hs h)).1).le)) hl 4
  rw [mul_pow (base K*log Y*rest K Y P),one_pow] at hh
  linarith only [mul_le_mul_of_nonneg_left hh h₀,
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (base K*log Y*rest K Y P)^4 by positivity)]

end A239428.Moment

namespace A239428.Moment
open Finset Filter OMA.S_oeis_a239428 A239428.Sift
open Triple (unitFactor base unit_pos base_pos base_log)
open Real (log)
open scoped Classical


theorem sieve {K Y X : ℕ} {P A : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hs : P ⊆ primes K Y) (hx : Y^160 ≤ X) (hA : A ⊆ range X)
    (ha : ∀ p ∈ P, (support A p).card + 4 ≤ p) :
    A.card*(base K*log Y*rest K Y P)^4 ≤ 4*X := by
  have ht : Tests v4 P (test v4 A) := by
    apply admissible_aux (fun _ h => (prime_info.mp (hs h)).1)
      (fun _ h => v4_bounds (by have := (prime_info.mp (hs h)).2.1;omega))
    intro p h
    have hp := (prime_info.mp (hs h)).2.1
    apply cost_aux (v4_bounds (show 9 ≤ p by omega)).1 (by have := ha p h;omega)
    have hl : (9:ℝ) ≤ p := by exact_mod_cast (show 9 ≤ p by omega)
    have hu : ((support A p).card:ℝ)+4 ≤ p := by exact_mod_cast ha p h
    rw [v4,div_mul_eq_mul_div,div_le_iff₀ (by linarith : (0:ℝ) < p-4)]
    nlinarith
  have hh := sieve_bound ht (Y := Y^4) (Nat.one_le_pow 4 Y (by omega))
    (by rwa [← pow_mul]) hA (by intro x h p _;exact if_pos (mem_image.mpr ⟨x,h,rfl⟩))
  have he := (product hk hy hs).trans (Translates.keep hk hy (by decide : 1≤4) hk hs)
  have hv : Translates.v 4 = v4 := by ext; simp [Translates.v,v4]
  rw [hv] at he
  linarith only [hh,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) A.card)]

structure Gate (A : Finset ℕ) (N Y v : ℕ) : Prop where
  small : A ⊆ good N (2*N)
  hy : Y ≤ N
  hv : 0 < v
  prime : ∀ x ∈ A, (2*x-1).Prime ∧
    ((2*x+v-1).Prime ∨ ∃ t : ℕ, Y < t ∧ t.Prime ∧ 2*t = 2*x+v-1)

def offset (j : ℕ) (b : Bool) := if b then 2*j else 2*j+1

theorem affine {j x Y : ℕ} {b : Bool} (hx : Y < x) (hg : gateAt j b x) :
    (2*x+offset j b-1).Prime ∨
      ∃ t : ℕ, Y < t ∧ t.Prime ∧ 2*t = 2*x+offset j b-1 := by
  cases b
  · exact Or.inr ⟨x+j,by omega,hg,by simp [offset];omega⟩
  · left
    rwa [show 2*x+offset j true-1=2*(x+j)-1 by simp [offset];omega]

end A239428.Moment

namespace A239428.Moment
open Finset Filter OMA.S_oeis_a239428 A239428.Sift
open Triple (unitFactor base unit_pos base_pos base_log)
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N Y v p d K r : ℕ}

def line (p v x : ℕ) := (2*x+(v-1))%p

theorem avoid (g : Gate A N Y v) (hp : p.Prime) (hl : 2 < p) (hu : p ≤ Y)
    {x : ℕ} (hx : x ∈ A) : line p v x ≠ 0 ∧ line p v x ≠ v := by
  have hv := g.hv
  have h := (mem_Ioc.mp (mem_filter.mp (g.small hx)).1).1
  have hy := g.hy
  obtain ⟨h₁,h₂⟩ := g.prime x hx
  unfold line
  constructor
  · intro he
    have hs : p ∣ 2*x+v-1 := by
      rw [show 2*x+v-1=2*x+(v-1) by omega]
      exact Nat.dvd_iff_mod_eq_zero.mpr he
    rcases h₂ with h₂|⟨t,ht,hpr,heq⟩
    · exact Nat.not_prime_of_dvd_of_lt hs hp.two_le (by omega) h₂
    rw [← heq] at hs
    have ht' := (hp.dvd_mul.mp hs).resolve_left (fun hd => hl.not_ge (Nat.le_of_dvd (by decide) hd))
    exact Nat.not_prime_of_dvd_of_lt ht' hp.two_le (by omega) hpr
  · intro he
    have hh : 2*x-1+v ≡ 0+v [MOD p] := by
      rw [show 2*x-1+v=2*x+(v-1) by omega,zero_add]
      exact he.trans (by rw [← he,Nat.mod_mod])
    have ht : (2*x-1)%p=0 := by simpa [Nat.ModEq] using Nat.ModEq.add_right_cancel' v hh
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_iff_mod_eq_zero.mpr ht) hp.two_le (by omega) h₁

def rows (A : Finset ℕ) (d : ℕ) := A.filter fun x => x+d ∈ A

theorem line_count (A : Finset ℕ) (v : ℕ) (hp : p.Prime) (hl : 2 < p) :
    (support A p).card ≤ (A.image (line p v)).card := by
  apply card_le_card_of_injOn (line p v)
  · intro r hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    refine mem_image.mpr ⟨x,hx,?_⟩
    rw [line,line,Nat.add_mod,Nat.add_mod (2*(x%p)),Nat.mul_mod_mod]
  · intro r hr s hs he
    have ht : 2*r+(v-1) ≡ 2*s+(v-1) [MOD p] := he
    have hc := hp.coprime_iff_not_dvd.mpr (show ¬p ∣ 2 by
      intro h;exact hl.not_ge (Nat.le_of_dvd (by decide) h))
    have hh := Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_right_cancel' _ ht)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
    unfold Nat.ModEq at hh
    rwa [Nat.mod_mod,Nat.mod_mod] at hh

end A239428.Moment

namespace A239428.Moment
open Finset Filter OMA.S_oeis_a239428 A239428.Sift
open Triple (unitFactor base unit_pos base_pos base_log)
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N Y v p d K r : ℕ}

theorem slots (g : Gate A N Y v) (hp : p.Prime) (hl : 2 < p) (hu : p ≤ Y)
    (hv : v < p) (hd : v < d)
    (h₁ : ¬p ∣ 2*d) (h₂ : ¬p ∣ 2*d+v) (h₃ : ¬p ∣ 2*d-v) :
    (support (rows A d) p).card+4 ≤ p := by
  let z := Residues.back p 0 ((2*d)%p)
  let w := Residues.back p v ((2*d)%p)
  have hz : z < p := Nat.mod_lt _ hp.pos
  have hw : w < p := Nat.mod_lt _ hp.pos
  have he : (2*d+z)%p=0 := by
    rw [← Nat.mod_add_mod]
    exact Residues.back_add hp.pos (Nat.mod_lt _ hp.pos)
  have hf : (2*d+w)%p=v := by
    rw [← Nat.mod_add_mod]
    exact Residues.back_add hv (Nat.mod_lt _ hp.pos)
  have h₀ := g.hv
  have hza : z ≠ 0 := by
    intro h
    rw [h,add_zero] at he
    exact h₁ (Nat.dvd_iff_mod_eq_zero.mpr he)
  have hzb : z ≠ v := fun h => h₂ (Nat.dvd_iff_mod_eq_zero.mpr (by rwa [← h]))
  have hwa : w ≠ 0 := by
    intro h
    rw [h,add_zero] at hf
    have hh : 2*d-v+v ≡ 0+v [MOD p] := by
      rw [Nat.sub_add_cancel (by omega),zero_add]
      exact hf.trans (Nat.mod_eq_of_lt hv).symm
    apply h₃
    rw [Nat.dvd_iff_mod_eq_zero]
    simpa [Nat.ModEq] using Nat.ModEq.add_right_cancel' v hh
  have hwb : w ≠ v := by
    intro h
    rw [h] at hf
    have hh : 2*d+v ≡ 0+v [MOD p] := by
      rw [zero_add]
      exact hf.trans (Nat.mod_eq_of_lt hv).symm
    apply h₁
    rw [Nat.dvd_iff_mod_eq_zero]
    simpa [Nat.ModEq] using Nat.ModEq.add_right_cancel' v hh
  have hzw : z ≠ w := by intro h;rw [h,hf] at he;omega
  let B : Finset ℕ := {z,w,v,0}
  have hb : (B : Finset ℕ).card=4 := by
    simp [B,hza,hzb,hwa,hwb,hzw,h₀.ne']
  let F := (rows A d).image (line p v)
  have hdis : Disjoint F B := by
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    have h := avoid g hp hl hu hx
    have h' := avoid g hp hl hu hx'
    have hs : line p v (x+d) = (2*d + line p v x)%p := by
      rw [line,line,Nat.add_mod_mod,show 2*(x+d)+(v-1)=2*d+(2*x+(v-1)) by ring]
    simp only [B,mem_insert,mem_singleton] at hy'
    rcases hy' with ha|ha|ha|ha
    · exact h'.1 (by rw [hs,ha,he])
    · exact h'.2 (by rw [hs,ha,hf])
    · exact h.2 ha
    · exact h.1 ha
  have sub : F ∪ B ⊆ range p := by
    intro t ht
    apply mem_range.mpr
    rcases mem_union.mp ht with hh|hh
    · obtain ⟨x,_,rfl⟩ := mem_image.mp hh
      exact Nat.mod_lt _ hp.pos
    simp only [B,mem_insert,mem_singleton] at hh
    omega
  have hcard := card_le_card sub
  rw [card_union_of_disjoint hdis,hb,card_range] at hcard
  exact (Nat.add_le_add_right (line_count _ _ hp hl) _).trans hcard

end A239428.Moment

namespace A239428.Moment
open Finset Filter OMA.S_oeis_a239428 A239428.Sift
open Triple (unitFactor base unit_pos base_pos base_log)
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N Y v p d K r : ℕ}

def excluded (K Y d v : ℕ) :=
  ((primes K Y) ∩ (2*d).primeFactors) ∪ ((primes K Y) ∩ (2*d+v).primeFactors) ∪
    ((primes K Y) ∩ (2*d-v).primeFactors)

def allowed (K Y d v : ℕ) := primes K Y \ excluded K Y d v

theorem rows_le (g : Gate A N Y v) (hk : 8 ≤ K) (hy : K ≤ Y) (hn : Y^160 ≤ N)
    (hv : v ≤ K) (hd : v < d) :
    ((rows A d).card:ℝ)*(base K*log Y*rest K Y (allowed K Y d v))^4 ≤ 12*N := by
  have ht : rows A d ⊆ range (3*N) := by
    intro x hx
    have := mem_Ioc.mp (mem_filter.mp (g.small (mem_filter.mp hx).1)).1
    exact mem_range.mpr (by omega)
  have hs : allowed K Y d v ⊆ primes K Y := sdiff_subset
  have h (p) (hp : p ∈ allowed K Y d v) : (support (rows A d) p).card+4 ≤ p := by
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
    obtain ⟨hp',hl,hu⟩ := prime_info.mp h₁
    simp only [excluded,mem_union,mem_inter,h₁,true_and,Nat.mem_primeFactors,hp'] at h₂
    exact slots g hp' (by omega) hu (by omega) hd (by intro h; apply h₂; simp [h];omega) (by intro h; apply h₂; simp [h];omega)
      (by intro h; apply h₂; simp [h];omega)
  have hh := sieve hk hy hs (by omega : Y^160 ≤ 3*N) ht h
  push_cast at hh
  linarith

theorem penalty (hp : p.Prime) (hk : 24*r ≤ K) (hl : K < p) :
    1 ≤ unitFactor p ^ (12*r) * (1+(K:ℝ)/p) := by
  have h₀ := hp.pos
  have h₁ : (K:ℝ) ≤ p := by exact_mod_cast hl.le
  have h₂ : (24:ℝ)*r ≤ K := by exact_mod_cast hk
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hh : 1-(12:ℝ)*r/p ≤ unitFactor p ^ (12*r) := by
    have he := one_add_mul_le_pow
      (show (-2:ℝ) ≤ -(p:ℝ)⁻¹ by linarith [inv_le_one_of_one_le₀ hp']) (12*r)
    push_cast at he
    simpa [unitFactor,sub_eq_add_neg,div_eq_mul_inv] using he
  apply le_trans _ (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 1+(K:ℝ)/p))
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) r),
    mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) p)]

end A239428.Moment

namespace A239428.Moment
open Finset Filter OMA.S_oeis_a239428 A239428.Sift
open Triple (unitFactor base unit_pos base_pos base_log)
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N Y v p d K r : ℕ}

noncomputable def extra (K : ℕ) (B : Finset ℕ) :=
  ∏ p ∈ B, (1+(K:ℝ)/p)

theorem extra_nonneg (K : ℕ) (B : Finset ℕ) : 0 ≤ extra K B :=
  prod_nonneg fun _ _ => by positivity

theorem extra_union (K : ℕ) (B C : Finset ℕ) :
    extra K (B ∪ C) ≤ extra K B * extra K C := by
  have he : 1 ≤ extra K (B ∩ C) :=
    one_le_prod fun i _ => le_add_of_nonneg_right (by positivity)
  exact (le_mul_of_one_le_right (extra_nonneg K _) he).trans_eq prod_union_inter

theorem excluded_sub (K Y d v : ℕ) : excluded K Y d v ⊆ primes K Y := by
  intro p hp
  simp only [excluded,mem_union,mem_inter] at hp
  tauto

noncomputable def burden (K Y d v : ℕ) :=
  Collision.weight K Y (2*d) + Collision.weight K Y (2*d+v) + Collision.weight K Y (2*d-v)

theorem paid (hk : 24*r ≤ K) (Y d v : ℕ) :
    1 ≤ rest K Y (allowed K Y d v) ^ (4*r) * burden K Y d v := by
  let P := excluded K Y d v
  let B := burden K Y d v
  have hb : 0 < B := add_pos (add_pos (Collision.positive ..) (Collision.positive ..))
    (Collision.positive ..)
  have hm : extra K P ≤ B^3 := by
    have h₁ := (Collision.positive K Y (2*d)).le
    have h₂ := (Collision.positive K Y (2*d+v)).le
    have h₃ := (Collision.positive K Y (2*d-v)).le
    apply le_trans (extra_union K _ _)
    apply le_trans (mul_le_mul_of_nonneg_right (extra_union K _ _) (extra_nonneg K _))
    change Collision.weight K Y (2*d) * Collision.weight K Y (2*d+v) *
      Collision.weight K Y (2*d-v) ≤ _
    rw [pow_succ,sq]
    unfold B burden
    gcongr <;> linarith
  have hr : rest K Y (allowed K Y d v) = ∏ p ∈ P, unitFactor p := by
    rw [rest,allowed,Finset.sdiff_sdiff_eq_self (excluded_sub ..)]
  let t := rest K Y (allowed K Y d v)
  have ht : 1 ≤ t^(12*r)*extra K P := by
    unfold t
    rw [hr,extra,← prod_pow,← prod_mul_distrib]
    apply one_le_prod
    intro p hp
    have h := prime_info.mp (excluded_sub K Y d v hp)
    exact penalty h.1 hk h.2.1
  have hs : 0 < t := rest_pos ..
  have hu := ht.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [show 12*r=(4*r)*3 by ring,pow_mul,← mul_pow] at hu
  change 1 ≤ t^(4*r)*B
  exact le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    (by rw [one_pow];exact hu)

end A239428.Moment

namespace A239428.Moment
open Finset Filter OMA.S_oeis_a239428 A239428.Sift
open Triple (unitFactor base unit_pos base_pos base_log)
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N Y v p d K r : ℕ}

theorem row_power (g : Gate A N Y v) (hk : 8 ≤ K) (hy : K ≤ Y) (hn : Y^160 ≤ N)
    (hv : v ≤ K) (hd : v < d) (hr : 24*r ≤ K) :
    (((rows A d).card:ℝ)*(base K*log Y)^4)^r ≤ (12*(N:ℝ))^r * burden K Y d v := by
  have h := rows_le g hk hy hn hv hd
  rw [mul_pow (_*_)] at h
  rw [← mul_assoc] at h
  have hb := paid hr Y d v
  have ht := rest_pos K Y (allowed K Y d v)
  have hu : 0 < burden K Y d v := add_pos (add_pos (Collision.positive ..) (Collision.positive ..))
    (Collision.positive ..)
  refine (le_mul_of_one_le_right (by positivity) hb).trans ?_
  rw [← mul_assoc,pow_mul,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h r) hu.le

theorem weight_sum {I : Finset ℕ} {f : ℕ → ℕ} {X : ℕ}
    (hk : 1 ≤ K) (hy : K ≤ Y) (hi : Set.InjOn f ↑I)
    (hx : ∀ d ∈ I, 0 < f d ∧ f d ≤ X) :
    ∑ d ∈ I, Collision.weight K Y (f d) ≤ X*(3:ℝ) := by
  rw [← sum_image hi]
  have hs : I.image f ⊆ Icc 1 X := by
    intro z hz
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
    exact mem_Icc.mpr (hx d hd)
  apply le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => (Collision.positive ..).le))
  have he : Icc 1 X = (range X).image (·+1) := by
    ext d
    simp only [mem_image,mem_Icc,mem_range]
    constructor
    · intro h
      exact ⟨d-1,by omega,by omega⟩
    · rintro ⟨i,hi,rfl⟩
      omega
  rw [he,sum_image (by intro x _ y _ he;exact Nat.add_right_cancel he)]
  exact Collision.mean hk hy _

theorem burden_sum (N v : ℕ) (hk : 1 ≤ K) (hy : K ≤ Y) :
    ∑ d ∈ Ioc v (5*N), burden K Y d v ≤ 135*(N:ℝ) := by
  have ht {f : ℕ → ℕ} (hi : Set.InjOn f ↑(Ioc v (5*N)))
      (hx : ∀ d ∈ Ioc v (5*N), 0 < f d ∧ f d ≤ 15*N) :=
    weight_sum hk hy hi hx
  simp only [burden,sum_add_distrib]
  have h₁ := ht (f := fun d => 2*d) (by intro x _ y _ he;dsimp at he;omega)
    (by intro d hd;have := mem_Ioc.mp hd;omega)
  have h₂ := ht (f := fun d => 2*d+v) (by intro x _ y _ he;dsimp at he;omega)
    (by intro d hd;have := mem_Ioc.mp hd;omega)
  have h₃ := ht (f := fun d => 2*d-v) (by
    intro x hx y hy he
    have := mem_Ioc.mp hx
    have := mem_Ioc.mp hy
    dsimp at he
    omega) (by intro d hd;have := mem_Ioc.mp hd;omega)
  push_cast at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃]

end A239428.Moment

namespace A239428.Moment
open Finset Filter OMA.S_oeis_a239428 A239428.Sift
open Triple (unitFactor base unit_pos base_pos base_log)
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N Y v p d K r : ℕ}

theorem small_rows (g : Gate A N Y v) (d K : ℕ) :
    ((rows A d).card:ℝ)*(base K*log Y)^4 ≤ (12*(N:ℝ))*log Y^4 := by
  have hu : base K ≤ 1 := by
    apply prod_le_one (fun _ h => (unit_pos (Nat.mem_primesLE.mp h).2).le)
    exact fun _ _ => sub_le_self _ (by positivity)
  have hh : (rows A d).card ≤ 12*N := by
    apply le_trans (card_le_card ((filter_subset ..).trans
      (g.small.trans (filter_subset ..))))
    rw [Nat.card_Ioc]
    omega
  have ht := base_pos K
  have hw := Real.log_natCast_nonneg Y
  exact mul_le_mul (by exact_mod_cast hh)
    (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left hw hu) _) (by positivity) (by positivity)

theorem sum_rows (g : Gate A N Y v) (hk : 8 ≤ K) (hy : K ≤ Y) (hn : Y^160 ≤ N)
    (hv : v ≤ K) (hr : 24*r ≤ K) (hs : ((v:ℝ)+1)*(log Y)^(4*r) ≤ N) :
    (∑ d ∈ Icc 0 (5*N), (((rows A d).card:ℝ)*(base K*log Y)^4)^r) ≤
    136*N*(12*(N:ℝ))^r := by
  let f := fun d => (((rows A d).card:ℝ)*(base K*log Y)^4)^r
  have h₁ : ∑ d ∈ range (v+1), f d ≤ N*(12*(N:ℝ))^r := by
    calc
      _ ≤ ∑ _ ∈ range (v+1), ((12*(N:ℝ))*log Y^4)^r :=
        sum_le_sum fun d _ => pow_le_pow_left₀ (by positivity) (small_rows g d K) r
      _ = ((v:ℝ)+1)*log Y^(4*r)*(12*(N:ℝ))^r := by
        rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add_one,mul_pow (12*_),pow_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (by positivity)
  have h₂ := sum_le_sum (s := Ioc v (5*N))
    (fun d hd => row_power g hk hy hn hv (mem_Ioc.mp hd).1 hr)
  rw [← mul_sum] at h₂
  have hu := h₂.trans (mul_le_mul_of_nonneg_left (burden_sum N v (by omega) hy) (by positivity))
  have he : Icc 0 (5*N) ⊆ range (v+1) ∪ Ioc v (5*N) := by
    intro x hx
    simp only [mem_union,mem_range,mem_Ioc,mem_Icc] at *
    omega
  have hd : Disjoint (range (v+1)) (Ioc v (5*N)) := by
    simp only [disjoint_left,mem_range,mem_Ioc]
    omega
  apply le_trans (sum_le_sum_of_subset_of_nonneg (f := f) he (by
    intro i _ _;unfold f;positivity))
  rw [sum_union hd]
  unfold f at *
  linarith only [h₁,hu]

theorem negligible (K r : ℕ) : ∀ᶠ Y : ℕ in atTop,
    ((K:ℝ)+1)*log Y^(4*r) ≤ ↑(Y^200:ℕ) := by
  filter_upwards [(Short.log_power (4*r)).eventually (gt_mem_nhds
    (by positivity : (0:ℝ)<1/(K+1:ℝ))),eventually_gt_atTop 0] with Y hh hy
  have he := (div_lt_div_iff₀ (by positivity : (0:ℝ)<Y)
    (by positivity : (0:ℝ)<K+1)).mp hh
  apply le_trans _ (Nat.cast_le.mpr (Nat.le_self_pow (by decide : 200 ≠ 0) Y))
  linarith

end A239428.Moment

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


def differences (A : Finset ℕ) (t : ZMod P) :=
  (A ×ˢ A).filter fun z => (z.1:ZMod P) - z.2 = t
def sums (A : Finset ℕ) (t : ZMod P) :=
  (A ×ˢ A).filter fun z => (z.1:ZMod P) + z.2 = t
def corr (A : Finset ℕ) (Y : ℕ) (t : ZMod P) : ℝ :=
  log Y^4/P*(differences A t).card
def counts (A : Finset ℕ) (Y : ℕ) (t : ZMod P) : ℝ :=
  log Y^4/P*(sums A t).card

theorem pairs_small (g : Gate A N Y v) {x : ℕ} (hx : x ∈ A) :
    N < x ∧ x ≤ 2*N := mem_Ioc.mp (mem_filter.mp (g.small hx)).1

theorem forward (g : Gate A N Y v) (hp : P=5*N) {t : ZMod P} (ht : t.val ≤ 2*N)
    {x y : ℕ} (h : (x,y) ∈ differences A t) : x=y+t.val ∧ y ∈ rows A t.val := by
  obtain ⟨h,he⟩ := mem_filter.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp h
  have h₁ := pairs_small g hx
  have h₂ := pairs_small g hy
  have hh : (x:ZMod P)=↑(y+t.val) := by
    rw [Nat.cast_add,ZMod.natCast_zmod_val,add_comm]
    exact sub_eq_iff_eq_add.mp he
  have hw := congrArg ZMod.val hh
  rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at hw
  exact ⟨hw,mem_filter.mpr ⟨hy,by rwa [← hw]⟩⟩

theorem small_side (g : Gate A N Y v) (hp : P=5*N) {t : ZMod P} (ht : t.val ≤ 2*N) :
    (differences A t).card ≤ (rows A t.val).card := by
  apply card_le_card_of_injOn Prod.snd
  · rintro ⟨x,y⟩ h
    exact (forward g hp ht h).2
  · rintro ⟨x,y⟩ h ⟨x',y'⟩ h' he
    exact Prod.ext (by
      have := (forward g hp ht h).1
      have := (forward g hp ht h').1
      change y=y' at he
      change x=x'
      omega) he

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


theorem orientation (g : Gate A N Y v) (hp : P=5*N) (t : ZMod P) :
    (differences A t).card ≤ (rows A t.val).card ∨
    (differences A t).card ≤ (rows A (-t).val).card := by
  by_cases ht : t.val ≤ 2*N
  · exact Or.inl (small_side g hp ht)
  right
  rcases (differences A t).eq_empty_or_nonempty with he|⟨⟨x,y⟩,hx⟩
  · simp [he]
  have hn : (-t).val ≤ 2*N := by
    obtain ⟨h,he⟩ := mem_filter.mp hx
    obtain ⟨hx,hy⟩ := mem_product.mp h
    change (x:ZMod P)-y=t at he
    have := pairs_small g hx
    have := pairs_small g hy
    rcases le_total y x with h'|h'
    · rw [← Nat.cast_sub h'] at he
      rw [← he,ZMod.val_natCast_of_lt (by omega)] at ht
      omega
    · rw [← he,neg_sub,← Nat.cast_sub h',ZMod.val_natCast_of_lt (by omega)]
      omega
  apply le_trans _ (small_side g hp hn)
  apply card_le_card_of_injOn Prod.swap
  · rintro ⟨x,y⟩ h
    obtain ⟨h,he⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,by rw [← he,neg_sub];rfl⟩
  · exact Prod.swap_injective.injOn

theorem transport (g : Gate A N Y v) (hp : P=5*N) (f : ℕ → ℝ)
    (hf : Monotone f) (h₀ : ∀ x, 0 ≤ f x) :
    (∑ t : ZMod P, f (differences A t).card) ≤ 2*∑ d ∈ Icc 0 (5*N), f (rows A d).card := by
  let F := fun t : ZMod P => f (rows A t.val).card
  have ht (t : ZMod P) (_ : t ∈ univ) : f (differences A t).card ≤ F t + F (-t) := by
    rcases orientation g hp t with h|h
    · exact (hf h).trans (le_add_of_nonneg_right (h₀ _))
    · exact (hf h).trans (le_add_of_nonneg_left (h₀ _))
  apply (sum_le_sum ht).trans
  have he : (∑ t, F (-t)) = ∑ t, F t := Equiv.sum_comp (Equiv.neg (ZMod P)) F
  rw [sum_add_distrib,he,← two_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hs : univ.image (ZMod.val : ZMod P → ℕ) ⊆ Icc 0 (5*N) := by
    intro x hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨by omega,by have := t.val_lt;omega⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => h₀ _))
  rw [sum_image (ZMod.val_injective P).injOn]

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


def scale (K : ℕ) : ℝ := 12/(base K)^4

theorem scale_pos (K : ℕ) : 0 < scale K := by
  have := base_pos K
  unfold scale
  positivity

theorem moment (g : Gate A N Y v) (hp : P=5*N)
    (hk : 8 ≤ K) (hy : K ≤ Y) (hn : Y^160 ≤ N) (hv : v ≤ K)
    (hr : 24*r ≤ K) (hs : ((v:ℝ)+1)*(log Y)^(4*r) ≤ N) :
    (∑ t : ZMod P, corr A Y t ^ r) ≤ 60*P*scale K^r := by
  have hh := sum_rows g hk hy hn hv hr hs
  let f := fun x : ℕ => ((x:ℝ)*(base K*log Y)^4)^r
  have h : Monotone f := by
    intro a b hab
    unfold f
    gcongr
  have he := (transport g hp f h (fun x => by unfold f;positivity)).trans
    (mul_le_mul_of_nonneg_left hh (by norm_num))
  have hb := base_pos K
  have hP : (P:ℝ) = 5*N := by exact_mod_cast hp
  have hq : 0 < (P:ℝ) := by exact_mod_cast NeZero.pos P
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((P:ℝ)*base K^4)^r)
  rw [sum_mul, mul_assoc (60*_),← mul_pow]
  have hs' (t : ZMod P) :
      corr A Y t ^ r * ((P:ℝ)*base K^4)^r = f (differences A t).card := by
    rw [← mul_pow,corr]
    unfold f
    congr 1
    field_simp
  simp_rw [hs']
  apply he.trans
  rw [show scale K*(P*base K^4)=12*(P:ℝ) by unfold scale;field_simp]
  rw [← mul_assoc]
  exact mul_le_mul (by linarith only [hP,Nat.cast_nonneg (α := ℝ) N])
    (by gcongr;omega) (by positivity) (by positivity)

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open AddChar ZMod

def synth (w : ZMod P → ℂ) (t : ZMod P) : ℂ :=
  ∑ z, w z * stdAddChar (z*t)

theorem orth (a : ZMod P) :
    ∑ t : ZMod P, stdAddChar (a*t) = if a=0 then (P:ℂ) else 0 := by
  split_ifs with h
  · simp only [h,zero_mul,map_zero_eq_one,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one]
  · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar P h)

theorem ortho (a b : ZMod P) :
    ∑ t : ZMod P, stdAddChar (a*t) * conj (stdAddChar (b*t)) =
      if a=b then (P:ℂ) else 0 := by
  simp only [← map_neg_eq_conj,← map_add_eq_mul,← neg_mul,← add_mul,← sub_eq_add_neg,
    orth,sub_eq_zero]

theorem energy {ι : Type*} [Fintype ι] (a : ι → ZMod P) (w : ι → ℂ) :
    ((∑ t : ZMod P, ‖∑ i, w i * stdAddChar (a i*t)‖^2 : ℝ):ℂ) =
      (P:ℂ) * ∑ i, ∑ j, if a j=a i then w j * conj (w i) else 0 := by
  simp only [Complex.ofReal_sum,Complex.sq_norm,← Complex.mul_conj,map_sum,map_mul,
    sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  calc
    _ = w j * conj (w i) * ∑ t : ZMod P, stdAddChar (a j*t)*conj (stdAddChar (a i*t)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro t _
      ring
    _ = _ := by rw [ortho];split <;> ring

theorem parseval (w : ZMod P → ℂ) :
    ∑ t : ZMod P, ‖synth w t‖^2 = P * ∑ i, ‖w i‖^2 := by
  apply Complex.ofReal_injective
  unfold synth
  rw [energy (fun i => i) w]
  simp [Complex.mul_conj,Complex.sq_norm]

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open AddChar ZMod

def coeff (A : Finset ℕ) (Y : ℕ) (z : ZMod P) :=
  ((log Y:ℝ):ℂ)^2 / (P:ℂ) * ∑ x ∈ A, stdAddChar (z*(-(x:ZMod P)))

def power (A : Finset ℕ) (Y : ℕ) (z : ZMod P) : ℝ := ‖coeff A Y z‖^2

theorem expansion {ι : Type*} (I : Finset ι) (F : ι → ZMod P) (Y : ℕ) (t : ZMod P) :
    synth (fun z => (((log Y:ℝ):ℂ)^2/(P:ℂ))^2 *
      ∑ x ∈ I, stdAddChar (z*(-F x))) t =
      (((log Y^4/P*(I.filter fun x => F x=t).card : ℝ)):ℂ) := by
  unfold synth
  simp only [mul_assoc,sum_mul,← map_add_eq_mul,← mul_add]
  rw [← mul_sum,sum_comm]
  have h (x : ι) : ∑ z : ZMod P, stdAddChar (z*(-F x+t)) =
      if F x=t then (P:ℂ) else 0 := by
    simp_rw [mul_comm _ (-F x+t)]
    simp only [orth,neg_add_eq_zero]
  simp_rw [h]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  push_cast
  have hp : (P:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne P
  field_simp

theorem sum_series (A : Finset ℕ) (Y : ℕ) (t : ZMod P) :
    synth (fun z => coeff A Y z ^ 2) t = (counts A Y t:ℂ) := by
  rw [counts,sums,← expansion]
  congr 1
  funext z
  rw [coeff,mul_pow,sq (∑ _ ∈ A,_)]
  simp only [sum_product,sum_mul,mul_sum,← map_add_eq_mul,← mul_add,neg_add]
  rw [sum_comm]

theorem corr_series (A : Finset ℕ) (Y : ℕ) (t : ZMod P) :
    synth (fun z => (power A Y z:ℂ)) t = (corr A Y t:ℂ) := by
  rw [corr,differences,← expansion]
  congr 1
  funext z
  rw [power,Complex.sq_norm,← Complex.mul_conj,coeff,map_mul,map_div₀,map_pow,
    Complex.conj_ofReal,map_natCast,map_sum,mul_mul_mul_comm,← sq]
  simp only [sum_product,sum_mul,mul_sum,← map_neg_eq_conj,← map_add_eq_mul,← mul_neg,
    ← mul_add,neg_neg,neg_sub]
  rw [sum_comm]
  simp_rw [sub_eq_neg_add]

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open AddChar ZMod

theorem char_prod {ι : Type*} (s : Finset ι) (f : ι → ZMod P) :
    stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, stdAddChar (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [map_zero_eq_one]
  | insert i s hi ih => rw [sum_insert hi,prod_insert hi,map_add_eq_mul,ih]

def multi (w : ZMod P → ℝ) (f : Fin r → ZMod P) := ∏ i, w (f i)
def freq (f : Fin r → ZMod P) := ∑ i, f i

theorem raised (w : ZMod P → ℝ) (r : ℕ) (t : ZMod P) :
    synth (fun z => (w z:ℂ)) t ^ r =
      ∑ f : Fin r → ZMod P, (multi w f:ℂ) * stdAddChar (freq f*t) := by
  rw [← Fin.prod_const]
  unfold synth
  rw [Fintype.prod_sum (κ := fun _ => ZMod P)
    (fun _ : Fin r => fun z => (w z:ℂ)*stdAddChar (z*t))]
  apply sum_congr rfl
  intro f _
  rw [prod_mul_distrib,multi,Complex.ofReal_prod,freq,sum_mul,char_prod]

def mass (w : ZMod P → ℝ) (f g : Fin r → ZMod P) :=
  if freq g=freq f then multi w g * multi w f else 0

theorem moment_identity (w : ZMod P → ℝ) (r : ℕ) :
    ∑ t : ZMod P, ‖synth (fun z => (w z:ℂ)) t‖^(2*r) =
      P * ∑ f : Fin r → ZMod P, ∑ g : Fin r → ZMod P, mass w f g := by
  have he := energy (freq (r := r)) (fun f : Fin r → ZMod P => (multi w f:ℂ))
  apply Complex.ofReal_injective
  simp_rw [mul_comm 2 r,pow_mul,← norm_pow _ r,raised]
  rw [he]
  simp [mass,apply_ite Complex.ofReal]

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


def fresh (u : ZMod P → ℝ) (f : Fin r → ZMod P) :=
  if Function.Injective f then multi u f else 0

theorem extend_sum (u : ZMod P → ℝ) (r : ℕ) :
    (∑ f : Fin (r+1) → ZMod P, fresh u f) =
    ∑ f : Fin r → ZMod P, fresh u f * ∑ z ∈ univ \ univ.image f, u z := by
  let e := Fin.consEquiv (fun _ : Fin (r+1) => ZMod P)
  rw [← e.sum_comp (fresh u),Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro f _
  rw [show (univ \ univ.image f) = univ.filter (fun z => z ∉ Set.range f) by
    ext z; simp [Set.mem_range],sum_filter,mul_sum]
  apply sum_congr rfl
  intro z _
  change fresh u (Fin.cons z f) = _
  by_cases hf : Function.Injective f <;> by_cases hz : z ∈ Set.range f <;>
    simp [fresh,Fin.cons_injective_iff,hf,hz,multi,Fin.prod_univ_succ,mul_comm]

theorem distinct_mass {u : ZMod P → ℝ} (hu : ∀ z, 0 ≤ u z)
    {ε : ℝ} (he : 0 < ε) (hw : 2*ε ≤ ∑ z, u z)
    (hs : ∀ z, (r:ℝ)*u z ≤ ε) : ε^r ≤ ∑ f : Fin r → ZMod P, fresh u f := by
  induction r with
  | zero =>
    have h (f : Fin 0 → ZMod P) : fresh u f = 1 := by
      simp [fresh,multi,Function.Injective]
    simp [h]
  | succ r ih =>
    have hl (z) : (r:ℝ)*u z ≤ ε := by
      have := hs z
      rw [Nat.cast_add_one] at this
      linarith [hu z]
    rw [extend_sum,pow_succ]
    apply (mul_le_mul_of_nonneg_right (ih hl) he.le).trans
    rw [sum_mul]
    apply sum_le_sum
    intro f _
    have hf : 0 ≤ fresh u f := by
      rw [fresh,multi]
      split
      · exact prod_nonneg fun _ _ => hu _
      · exact le_rfl
    apply mul_le_mul_of_nonneg_left _ hf
    have ht : ∑ z ∈ univ.image f, u z ≤ ε := by
      have hh := sum_le_sum (s := univ.image f) fun z _ => hs z
      rw [← mul_sum,sum_const,nsmul_eq_mul] at hh
      have hc : (univ.image f).card ≤ r+1 :=
        card_image_le.trans (by simp)
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < ↑(r+1:ℕ) by positivity)
      exact hh.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) he.le)
    rw [sum_sdiff_eq_sub (subset_univ _)]
    linarith

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


omit [NeZero P] in
theorem permuted (w : ZMod P → ℝ) (f : Fin r → ZMod P) (σ : Equiv.Perm (Fin r)) :
    mass w f (f ∘ σ) = (multi w f)^2 := by
  have he : freq (f ∘ σ) = freq f := Equiv.sum_comp σ f
  have hh : multi w (f ∘ σ) = multi w f := Equiv.prod_comp σ (fun i => w (f i))
  rw [mass,if_pos he,hh,sq]

theorem orbit {u w : ZMod P → ℝ} (hw : ∀ z, 0 ≤ w z) (hu : ∀ z, 0 ≤ u z)
    (hle : ∀ z, u z ≤ w z ^ 2) (f : Fin r → ZMod P) :
    (r.factorial:ℝ)*fresh u f ≤ ∑ g, mass w f g := by
  have hn (g : Fin r → ZMod P) : 0 ≤ mass w f g := by
    have hm (j : Fin r → ZMod P) : 0 ≤ multi w j := prod_nonneg fun _ _ => hw _
    rw [mass]
    split
    · exact mul_nonneg (hm _) (hm _)
    · exact le_rfl
  rw [fresh]
  split
  · rename_i hf
    let G := fun σ : Equiv.Perm (Fin r) => f ∘ σ
    have hg : Function.Injective G := by
      intro σ τ he
      apply Equiv.ext
      intro i
      exact hf (congrFun he i)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image G))
      (fun i _ _ => hn i))
    rw [sum_image hg.injOn]
    have ht : multi u f ≤ multi w f ^ 2 := by
      rw [multi,multi,← prod_pow]
      exact prod_le_prod (fun _ _ => hu _) fun _ _ => hle _
    simp only [G,permuted,sum_const,nsmul_eq_mul,card_univ,Fintype.card_perm,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  · rw [mul_zero]
    exact sum_nonneg fun g _ => hn g

theorem lower_moment {w u : ZMod P → ℝ} (hw : ∀ z, 0 ≤ w z)
    (hu : ∀ z, 0 ≤ u z) (hle : ∀ z, u z ≤ w z ^ 2)
    {ε : ℝ} (he : 0 < ε) (hm : 2*ε ≤ ∑ z, u z)
    (hs : ∀ z, (r:ℝ)*u z ≤ ε) :
    (P:ℝ)*(r.factorial*ε^r) ≤
      ∑ t : ZMod P, ‖synth (fun z => (w z:ℂ)) t‖^(2*r) := by
  rw [moment_identity]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_left (distinct_mass hu he hm hs) (by positivity :
    (0:ℝ) ≤ r.factorial)).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  exact fun f _ => orbit hw hu hle f

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


def constant : ℝ := 60*(12*(44/base 8)^4)^4

theorem constant_pos : 0 < constant := by
  have := base_pos 8
  unfold constant
  positivity

theorem scale_cap (hk : 8 ≤ K) (hl : 1 ≤ log K) :
    60*(scale K)^4 ≤ constant*(log K)^16 := by
  have h₁ := base_pos K
  have h₂ := base_pos 8
  have h₃ : 0 < log K := by linarith
  have hb : 1/base K ≤ 44/base 8*log K := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ h₁ h₂]
    linarith only [Triple.base_lower hk,mul_le_mul_of_nonneg_right hl h₁.le]
  calc
    _ = 60*(12*(1/base K)^4)^4 := by rw [div_pow,one_pow];unfold scale;ring
    _ ≤ 60*(12*(44/base 8*log K)^4)^4 := by gcongr
    _ = _ := by unfold constant;ring

theorem large_index {ε : ℝ} (he : 0 < ε) (H : ℕ) :
    ∃ d : ℕ, H+1 ≤ d ∧ 60*(scale (96*d))^4 < d*ε^2 := by
  have hc := constant_pos
  have ht := (Short.log_power 16).eventually (gt_mem_nhds
    (by positivity : (0:ℝ) < ε^2/(96*constant)))
  have hl := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (1:ℝ))
  obtain ⟨D,hD⟩ := eventually_atTop.mp (ht.and hl)
  let d := D+H+1
  have hd : H+1 ≤ d := by unfold d;omega
  obtain ⟨h₁,h₂⟩ := hD (96*d) (by unfold d;omega)
  refine ⟨d,hd,lt_of_le_of_lt (scale_cap (by omega) h₂) ?_⟩
  have h₃ : 0 < d := by omega
  have h := (div_lt_div_iff₀ (by positivity : (0:ℝ) < ↑(96*d:ℕ))
    (by positivity : (0:ℝ) < 96*constant)).mp h₁
  rw [Nat.cast_mul,Nat.cast_ofNat] at h ⊢
  linarith only [h]

theorem beats_factorial {ε : ℝ} (he : 0 < ε) (H : ℕ) :
    ∃ s K : ℕ, 0 < s ∧ H+8 ≤ K ∧ 24*(2*s) ≤ K ∧
      60*(scale K)^(2*s) < s.factorial*ε^s := by
  obtain ⟨d,hd,h⟩ := large_index he H
  have ht : d^d ≤ (2*d).factorial :=
    calc
      d^d ≤ (d+1)^d := Nat.pow_le_pow_left (by omega) _
      _ ≤ d.factorial * (d+1)^d := Nat.le_mul_of_pos_left _ (Nat.factorial_pos d)
      _ ≤ _ := by rw [two_mul];exact Nat.factorial_mul_pow_le_factorial
  refine ⟨2*d,96*d,by omega,by omega,by omega,?_⟩
  have hs := scale_pos (96*d)
  calc
    _ ≤ (60*scale (96*d)^4)^d := by
      rw [mul_pow,← pow_mul,show 2*(2*d)=4*d by omega]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
    _ < ((d:ℝ)*ε^2)^d := by gcongr;omega
    _ ≤ _ := by
      rw [mul_pow,← pow_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


def budget (H : ℕ) := 60*(scale (H+48))^2

theorem budget_pos (H : ℕ) : 0 < budget H := by
  have := scale_pos (H+48)
  unfold budget
  positivity

theorem power_nonneg (A : Finset ℕ) (Y : ℕ) (z : ZMod P) : 0 ≤ power A Y z := sq_nonneg _

theorem corr_norm (A : Finset ℕ) (Y : ℕ) (t : ZMod P) :
    ‖synth (fun z => (power A Y z:ℂ)) t‖ = corr A Y t := by
  rw [corr_series,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  unfold corr
  positivity

theorem norm_sum (A : Finset ℕ) (Y : ℕ) (t : ZMod P) :
    ‖synth (fun z => coeff A Y z ^ 2) t‖ = counts A Y t := by
  rw [sum_series,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  unfold counts
  positivity

theorem power_mass {H : ℕ} (g : Gate A N Y v) (hp : P=5*N) (hv : v ≤ H)
    (hy : H+48 ≤ Y) (hn : Y^160 ≤ N) (hs : ((H:ℝ)+1)*log Y^(4*2) ≤ N) :
    ∑ z : ZMod P, power A Y z ^ 2 ≤ budget H := by
  have h := moment (P := P) (K := H+48) (r := 2) g hp (by omega) hy hn (by omega)
    (by omega) ((mul_le_mul_of_nonneg_right
      (show (v:ℝ)+1 ≤ H+1 by exact_mod_cast Nat.succ_le_succ hv) (by positivity)).trans hs)
  have he := parseval (fun z : ZMod P => (power A Y z:ℂ))
  simp only [corr_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (power_nonneg ..)] at he
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < P by exact_mod_cast NeZero.pos P)
  rw [← he,budget]
  linarith only [h]

theorem counts_sq (A : Finset ℕ) (Y : ℕ) :
    ∑ t : ZMod P, counts A Y t ^ 2 = P*∑ z : ZMod P, power A Y z^2 := by
  have he := parseval (fun z : ZMod P => coeff A Y z ^ 2)
  simp only [norm_sum A Y,norm_pow] at he
  exact he

theorem small_mass {s : ℕ} {ε : ℝ} (he : 0 < ε)
    (hg : 60*scale K^(2*s) < s.factorial*ε^s)
    (g : Gate A N Y v) (hp : P=5*N)
    (hk : 8 ≤ K) (hy : K ≤ Y) (hn : Y^160 ≤ N) (hv : v ≤ K)
    (hr : 24*(2*s) ≤ K) (hs : ((v:ℝ)+1)*(log Y)^(4*(2*s)) ≤ N) :
    ∑ z ∈ (univ : Finset (ZMod P)).filter (fun z => (s:ℝ)*power A Y z^2 ≤ ε),
      power A Y z ^ 2 < 2*ε := by
  let u := fun z : ZMod P => if (s:ℝ)*power A Y z^2 ≤ ε then power A Y z^2 else 0
  by_contra! h
  rw [sum_filter] at h
  have hu (z) : 0 ≤ u z := by unfold u;split <;> positivity
  have hl (z) : u z ≤ power A Y z^2 := by unfold u; split <;> first | exact le_rfl | positivity
  have ht (z) : (s:ℝ)*u z ≤ ε := by unfold u;split <;> simp_all only [mul_zero,he.le]
  have hh := lower_moment (power_nonneg A Y) hu hl he h ht
  simp_rw [corr_norm] at hh
  have hv' := hh.trans (moment g hp hk hy hn hv hr hs)
  have hP : (0:ℝ)<P := by exact_mod_cast NeZero.pos P
  linarith only [hv',mul_lt_mul_of_pos_left hg hP]

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open AddChar ZMod

def heavy (A : Finset ℕ) (Y s : ℕ) (ε : ℝ) (P : ℕ) [NeZero P] :=
  (univ : Finset (ZMod P)).filter fun z => ε < (s:ℝ)*power A Y z^2

theorem heavy_size {H s : ℕ} {ε : ℝ} (he : 0 < ε)
    (hb : ∑ z : ZMod P, power A Y z^2 ≤ budget H) :
    ((heavy A Y s ε P).card:ℝ) ≤ s*budget H/ε := by
  rw [le_div_iff₀ he]
  have h := sum_le_sum (s := heavy A Y s ε P) fun _ hz => (mem_filter.mp hz).2.le
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)).trans hb)
    (by positivity))

def err (A : Finset ℕ) (Y : ℕ) (u : ZMod P) :=
  ∑ t : ZMod P, (counts A Y (t+u) - counts A Y t)^2

theorem difference_energy (A : Finset ℕ) (Y : ℕ) (u : ZMod P) :
    err A Y u = P * ∑ z : ZMod P, power A Y z^2 * ‖stdAddChar (z*u)-1‖^2 := by
  let f := fun z => coeff A Y z ^ 2 * (stdAddChar (z*u)-1)
  have h (t : ZMod P) : synth f t =
      (↑(counts A Y (t+u)-counts A Y t) : ℂ) := by
    rw [Complex.ofReal_sub,← sum_series,← sum_series,synth,synth,synth,← sum_sub_distrib]
    apply sum_congr rfl
    intro z _
    unfold f
    rw [mul_add z,map_add_eq_mul]
    ring
  have ht := parseval f
  simp only [h,Complex.norm_real,Real.norm_eq_abs,sq_abs] at ht
  rw [err,ht]
  simp only [f,power,norm_mul,norm_pow,mul_pow]

theorem phase_bound (z u : ZMod P) : ‖stdAddChar (z*u)-1‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by rw [AddChar.norm_apply,norm_one];norm_num)

theorem repeated (z u : ZMod P) (j : ℕ) :
    ‖stdAddChar (z*((j:ZMod P)*u))-1‖ ≤ j*‖stdAddChar (z*u)-1‖ := by
  induction j with
  | zero => simp [map_zero_eq_one]
  | succ j ih =>
    let x := stdAddChar (z*((j:ZMod P)*u))
    let y := stdAddChar (z*u)
    rw [Nat.cast_add_one,Nat.cast_add_one,add_mul,one_mul,mul_add z,map_add_eq_mul]
    change ‖x*y-1‖ ≤ ((j:ℝ)+1)*‖y-1‖
    rw [show x*y-1=x*(y-1)+(x-1) by ring]
    apply (norm_add_le ..).trans
    rw [norm_mul,show ‖x‖ = 1 from norm_apply ..,one_mul]
    change ‖x-1‖ ≤ (j:ℝ)*‖y-1‖ at ih
    linarith

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open AddChar ZMod

theorem phase_difference (z x y : ZMod P) :
    ‖stdAddChar (z*(y-x))-1‖ = dist (stdAddChar (z*y)) (stdAddChar (z*x)) := by
  rw [dist_eq_norm]
  calc
    _ = ‖(stdAddChar (z*(y-x))-1)*stdAddChar (z*x)‖ := by
      rw [norm_mul,AddChar.norm_apply,mul_one]
    _ = _ := by rw [sub_mul,one_mul,← map_add_eq_mul,← mul_add,sub_add_cancel]

theorem period_bound {D s H : ℕ} {ρ ε : ℝ}
    (hb : ∑ z : ZMod P, power A Y z^2 ≤ budget H)
    (hs : ∑ z ∈ (univ : Finset (ZMod P)).filter (fun z => (s:ℝ)*power A Y z^2 ≤ ε),
      power A Y z ^ 2 < 2*ε)
    {x y : ZMod P}
    (hxy : ∀ z ∈ heavy A Y s ε P, dist (stdAddChar (z*y)) (stdAddChar (z*x)) ≤ ρ)
    {j : ℕ} (hj : j ≤ D) :
    err A Y ((j:ZMod P)*(y-x)) ≤ P*(budget H * ((D:ℝ)*ρ)^2 + 8*ε) := by
  rw [difference_energy]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let small := fun z : ZMod P => if (s:ℝ)*power A Y z^2 ≤ ε then power A Y z^2 else 0
  apply le_trans (b := ∑ z : ZMod P, (power A Y z^2*((D:ℝ)*ρ)^2 + small z*4))
  · apply sum_le_sum
    intro z _
    unfold small
    split
    · apply le_add_of_nonneg_of_le (by positivity)
      have h := phase_bound z ((j:ZMod P)*(y-x))
      have ha := pow_le_pow_left₀ (norm_nonneg _) h 2
      norm_num at ha
      exact mul_le_mul_of_nonneg_left ha (by positivity)
    · rename_i ht
      rw [zero_mul,add_zero]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      apply (repeated z (y-x) j).trans
      rw [phase_difference]
      exact mul_le_mul (by exact_mod_cast hj)
        (hxy z (mem_filter.mpr ⟨mem_univ _,lt_of_not_ge ht⟩)) dist_nonneg (by positivity)
  · rw [sum_add_distrib,← sum_mul,← sum_mul]
    apply add_le_add (mul_le_mul_of_nonneg_right hb (by positivity))
    rw [sum_filter] at hs
    change (∑ z : ZMod P, small z) < 2*ε at hs
    linarith

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open Metric ZMod

theorem phase_coloring {ρ : ℝ} (hr : 0 < ρ) (R : ℕ) :
    ∃ J : ℕ, ∀ (P : ℕ) [NeZero P] (T : Finset (ZMod P)), T.card ≤ R →
      ∃ f : ℕ → Fin J, ∀ x y : ℕ, f x = f y →
        ∀ z ∈ T, dist (stdAddChar (z*(y:ZMod P))) (stdAddChar (z*(x:ZMod P))) ≤ ρ := by
  obtain ⟨S,_,hs,h⟩ := (isCompact_closedBall (0:ℂ) 1).finite_cover_balls (half_pos hr)
  let U := hs.toFinset
  have hx (w : {z:ℂ // ‖z‖ = 1}) : ∃ i : U, dist w.val i.val < ρ/2 := by
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (h (show w.val ∈ closedBall (0:ℂ) 1 by
      simp [mem_closedBall,w.property]))
    obtain ⟨hz,hd⟩ := Set.mem_iUnion.mp hz
    exact ⟨⟨z,hs.mem_toFinset.mpr hz⟩,mem_ball.mp hd⟩
  choose c hc using hx
  refine ⟨(U.card+1)^R,?_⟩
  intro P _ T hT
  let code := fun (x:ℕ) (z:T) => c ⟨stdAddChar (z.val*(x:ZMod P)),AddChar.norm_apply ..⟩
  have hn : Fintype.card (↥T → ↥U) ≤ (U.card+1)^R := by
    rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (by omega) hT)
  let e := (Fintype.equivFin (↥T → ↥U)).toEmbedding.trans (Fin.castLEEmb hn)
  refine ⟨fun x => e (code x),?_⟩
  intro x y hxy z hz
  have he := congrFun (e.injective hxy) (⟨z,hz⟩ : T)
  have hd (a : ℕ) : dist (stdAddChar (z*(a:ZMod P))) (code a ⟨z,hz⟩).val < ρ/2 :=
    hc ⟨_,AddChar.norm_apply ..⟩
  apply (dist_triangle_right _ _ (code x ⟨z,hz⟩).val).trans
  have hy := hd y
  rw [← he] at hy
  linarith [hd x]

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


theorem tolerance {γ : ℝ} (hg : 0 < γ) (D H : ℕ) :
    ∃ ρ ε : ℝ, 0 < ρ ∧ 0 < ε ∧ budget H * ((D:ℝ)*ρ)^2 + 8*ε ≤ γ := by
  have h : Tendsto (fun x : ℝ => budget H * ((D:ℝ)*x)^2 + 8*x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
    have hc : Continuous (fun x : ℝ => budget H * ((D:ℝ)*x)^2 + 8*x) := by fun_prop
    simpa using (hc.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto
  obtain ⟨x,hx,h'⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and (h.eventually (gt_mem_nhds hg))).exists
  exact ⟨x,x,hx,hx,h'.le⟩

def Calm (A : Finset ℕ) (Y P D : ℕ) [NeZero P] (γ : ℝ) (x y : ℕ) :=
  ∀ j : ℕ, j ≤ D → err A Y ((j:ZMod P)*((y:ZMod P)-(x:ZMod P))) ≤ P*γ

theorem coloring {γ : ℝ} (hg : 0 < γ) (D H : ℕ) :
    ∃ J : ℕ, ∀ᶠ Y : ℕ in atTop,
    ∀ (P : ℕ) [NeZero P], P = 5*Y^200 →
    ∀ (A : Finset ℕ) (v : ℕ), Gate A (Y^200) Y v → v ≤ H →
      ∃ f : ℕ → Fin J, ∀ x y, f x = f y → Calm A Y P D γ x y := by
  obtain ⟨ρ,ε,hr,he,hm⟩ := tolerance hg D H
  obtain ⟨s,K,_,hk,hk',hfac⟩ := beats_factorial he H
  obtain ⟨J,hJ⟩ := phase_coloring hr ⌈s*budget H/ε⌉₊
  refine ⟨J,?_⟩
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop (H+48),
    negligible H 2,negligible H (2*s)] with Y hy hy' h2 hs
  intro P _ hp A v g hv
  have hn : Y^160 ≤ Y^200 := Nat.pow_le_pow_right (by omega) (by decide)
  have hb := power_mass g hp hv hy' hn h2
  have ht := small_mass he hfac g hp (by omega) hy hn (by omega) hk'
    ((mul_le_mul_of_nonneg_right
      (show (v:ℝ)+1 ≤ H+1 by exact_mod_cast Nat.succ_le_succ hv) (by positivity)).trans hs)
  obtain ⟨f,hf⟩ := hJ P (heavy A Y s ε P)
    (Nat.cast_le.mp ((heavy_size he hb).trans (Nat.le_ceil _)))
  refine ⟨f,?_⟩
  intro x y hxy j hj
  exact (period_bound hb ht (hf x y hxy) hj).trans (mul_le_mul_of_nonneg_left hm (by positivity))

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open Sift OMA.S_oeis_a239428

theorem large_gate {H Y N : ℕ} (hh : ∀ x : ℕ, ∃ i ≤ H, ¬(intervalCount (x+i)).Prime)
    (hH : 0 < H) (hy : 2*H+8 ≤ Y) (hn : N = Y^200)
    (hm : (N:ℝ)/2 ≤ (enters N).card * log N ^ 2) :
    ∃ A : Finset ℕ, ∃ v ≤ 2*H+1, Gate A N Y v ∧
      (1/(160000*(H:ℝ)))*N ≤ A.card * log Y ^ 2 := by
  let J := Icc 1 H ×ˢ (univ : Finset Bool)
  let C := fun z : ℕ × Bool => (enters N).filter (gateAt z.1 z.2)
  have hY : Y ≤ N := hn.symm ▸ Nat.le_self_pow (by decide) Y
  have hj : J.card = H*2 := by simp [J,Nat.card_Icc]
  have hs : enters N ⊆ J.biUnion C := by
    intro x hx
    obtain ⟨j,hj,b,hb⟩ := gate_of_gap (by omega) hh hx
    exact mem_biUnion.mpr ⟨(j,b),mem_product.mpr ⟨hj,mem_univ _⟩,mem_filter.mpr ⟨hx,hb⟩⟩
  have hc : (enters N).card ≤ ∑ z ∈ J, (C z).card :=
    (card_le_card hs).trans card_biUnion_le
  obtain ⟨z,hz,hmx⟩ := exists_max_image J (fun z => (C z).card)
    (card_pos.mp (by rw [hj];omega))
  have ht := hc.trans (sum_le_card_nsmul J _ _ hmx)
  rw [smul_eq_mul,hj] at ht
  have hj' := mem_Icc.mp (mem_product.mp hz).1
  refine ⟨C z,offset z.1 z.2,by unfold offset;split <;> omega,
    ⟨(filter_subset ..).trans (filter_subset ..),hY,by unfold offset;split <;> omega,?_⟩,?_⟩
  · intro x hx
    obtain ⟨hx,hg⟩ := mem_filter.mp hx
    have he := enter_info (by omega) hx
    exact ⟨he.2.2.2,affine (by omega) hg⟩
  · have he : ((enters N).card:ℝ) ≤ (H:ℝ)*2*(C z).card := by exact_mod_cast ht
    have hl : log N = 200*log Y := by rw [hn,Nat.cast_pow,Real.log_pow]; norm_num
    rw [hl] at hm
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [hm,mul_le_mul_of_nonneg_right he (sq_nonneg (log Y))]

theorem eventual_gate (hh : ¬Sift.Runs) :
    ∃ (H : ℕ) (c : ℝ), 0 < c ∧ ∀ᶠ Y : ℕ in atTop,
      ∃ A : Finset ℕ, ∃ v ≤ H, Gate A (Y^200) Y v ∧ c*↑(Y^200:ℕ) ≤ A.card * log Y ^ 2 := by
  unfold Sift.Runs at hh
  push Not at hh
  obtain ⟨H,hH⟩ := hh
  have hp : 0 < H := by
    obtain ⟨i,hi,hn⟩ := hH 4
    by_contra! h
    rw [show i=0 by omega] at hn
    exact hn (by decide)
  refine ⟨2*H+1,1/(160000*(H:ℝ)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*H+8),
    (tendsto_pow_atTop (by decide : 200 ≠ 0)).eventually enter_many] with Y hy he
  exact large_gate hH hp hy rfl he

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


theorem total_counts (A : Finset ℕ) (Y : ℕ) :
    (∑ t : ZMod P, counts A Y t)*P = ((A.card:ℝ)*log Y^2)^2 := by
  have hp : (0:ℝ) < P := by exact_mod_cast NeZero.pos P
  have hh : (A ×ˢ A).card = ∑ t : ZMod P, (sums A t).card :=
    card_eq_sum_card_fiberwise (f := fun z : ℕ × ℕ => (z.1:ZMod P)+z.2)
      (fun _ _ => mem_univ _)
  simp only [counts,← mul_sum,← Nat.cast_sum,← hh,card_product,Nat.cast_mul]
  field_simp

theorem first_moment {c : ℝ} (hc : 0 < c) (hp : P = 5*N)
    (ha : c*N ≤ A.card*log Y^2) :
    4*(c^2/100)*P ≤ ∑ t : ZMod P, counts A Y t := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < P by exact_mod_cast NeZero.pos P)
  rw [total_counts,hp,Nat.cast_mul,Nat.cast_ofNat]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) ha 2)
  exact le_of_eq (by ring)

variable {ι : Type} {I : Finset ι} {τ : ℝ} {u : ι → ZMod P}

def origins (A : Finset ℕ) (Y : ℕ) (τ : ℝ) (I : Finset ι) (u : ι → ZMod P) :=
  (univ : Finset (ZMod P)).filter fun t => ∀ i ∈ I, τ < counts A Y (t+u i)

theorem local_cost (ht : 0 < τ) (t : ZMod P) :
    τ*counts A Y t ≤ 2*τ^2 + τ*(if t ∈ origins A Y τ I u then counts A Y t else 0) +
        ∑ i ∈ I, (counts A Y (t+u i) - counts A Y t)^2 := by
  have h0 : 0 ≤ ∑ i ∈ I, (counts A Y (t+u i) - counts A Y t)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  split
  · linarith [sq_nonneg τ]
  · rename_i h
    simp only [origins,mem_filter,mem_univ,true_and] at h
    push Not at h
    obtain ⟨i,hi,hh⟩ := h
    have hl := single_le_sum (f := fun i => (counts A Y (t+u i) - counts A Y t)^2)
      (fun _ _ => sq_nonneg _) hi
    have he : 0 ≤ (counts A Y (t+u i) - counts A Y t + τ/2)^2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hh ht.le]

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


variable {ι : Type} {I : Finset ι} {τ : ℝ} {u : ι → ZMod P}

theorem origin_mass (ht : 0 < τ) (hm : 4*τ*P ≤ ∑ t : ZMod P, counts A Y t)
    (he : ∑ i ∈ I, err A Y (u i) ≤ P*τ^2) :
    τ*P ≤ ∑ t ∈ origins A Y τ I u, counts A Y t := by
  have hh := sum_le_sum (s := univ) (fun t _ => local_cost (A:=A) (Y:=Y) (I:=I) (u:=u) ht t)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
    card_univ,ZMod.card,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter,sum_comm
    (s:=univ) (t:=I)] at hh
  unfold err at he
  apply le_of_mul_le_mul_left _ ht
  linarith only [hh,he,mul_le_mul_of_nonneg_left hm ht.le]

theorem many_origins {H : ℕ} (ht : 0 < τ) (hm : 4*τ*P ≤ ∑ t : ZMod P, counts A Y t)
    (hb : ∑ z : ZMod P, power A Y z^2 ≤ budget H)
    (he : ∑ i ∈ I, err A Y (u i) ≤ P*τ^2) :
    τ^2/budget H*P ≤ ((origins A Y τ I u).card:ℝ) := by
  have hp : (0:ℝ) < P := by exact_mod_cast NeZero.pos P
  have hh := pow_le_pow_left₀ (by positivity) (origin_mass ht hm he) 2
  have he' := hh.trans (sq_sum_le_card_mul_sum_sq.trans
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun _ _ _ => sq_nonneg _)) (by positivity)))
  rw [counts_sq] at he'
  have h := he'.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hp.le)
    (by positivity))
  rw [div_mul_eq_mul_div,div_le_iff₀ (budget_pos H)]
  apply le_of_mul_le_mul_right _ hp
  linarith only [h]

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open OMA.S_oeis_a239428

omit [NeZero P] in
theorem sum_val (g : Gate A N Y v) (hp : P = 5*N) {t : ZMod P} {z : ℕ × ℕ}
    (hz : z ∈ sums A t) : z.1+z.2 = t.val := by
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  have h₁ := pairs_small g hx
  have h₂ := pairs_small g hy
  rw [← Nat.cast_add] at he
  exact (ZMod.val_natCast_of_lt (n:=P) (a:=z.1+z.2) (by omega)).symm.trans (congrArg ZMod.val he)

theorem location (g : Gate A N Y v) (hp : P = 5*N) {t : ZMod P}
    (ht : 0 < counts A Y t) : 2*N < t.val ∧ t.val ≤ 4*N := by
  have he : 0 < (sums A t).card := by
    by_contra! h
    simp [counts,show (sums A t).card=0 by omega] at ht
  obtain ⟨z,hz⟩ := card_pos.mp he
  have hv := sum_val g hp hz
  have h := mem_product.mp (mem_filter.mp hz).1
  have h₁ := pairs_small g h.1
  have h₂ := pairs_small g h.2
  omega

theorem lower_a (g : Gate A N Y v) (hp : P = 5*N) {t : ZMod P} {τ : ℝ}
    (ht : τ < counts A Y t) : τ*P < (2:ℝ)*a t.val*log Y^4 := by
  have h : (sums A t).card ≤ 2*a t.val := by
    apply le_trans _ (fiber_le N (2*N) t.val)
    apply card_le_card
    intro z hz
    have hc := mem_product.mp (mem_filter.mp hz).1
    exact mem_filter.mpr ⟨mem_product.mpr ⟨g.small hc.1,g.small hc.2⟩,sum_val g hp hz⟩
  have hh : ((sums A t).card:ℝ) ≤ 2*a t.val := by exact_mod_cast h
  rw [counts,div_mul_eq_mul_div] at ht
  apply ((lt_div_iff₀ (by exact_mod_cast NeZero.pos P : (0:ℝ)<P)).mp ht).trans_le
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hh (by positivity)

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open OMA.S_oeis_a239428
variable {ι : Type} {I : Finset ι} {τ : ℝ} {w : ι → ℕ} {s M : ℕ}

def active (b L M : ℕ) (I : Finset ι) (w : ι → ℕ) : Finset ℕ :=
  (Ioc b (b+L)).filter fun n => ∀ i ∈ I, M < a (n+w i)

def shifts (P : ℕ) (w : ι → ℕ) (s : ℕ) (i : ι) : ZMod P := (w i:ZMod P)-s

theorem transfer (g : Gate A N Y v) (hp : P = 5*N) (ht : 0 < τ)
    (hm : 2*(M:ℝ)*log Y^4 ≤ τ*P)
    (hw : ∀ i ∈ I, w i < N) (hs : ∃ i ∈ I, w i = s) :
    (origins A Y τ I (shifts P w s)).card ≤ (active N (3*N) M I w).card := by
  obtain ⟨i,hi,rfl⟩ := hs
  have h₀ (t) (hh : t ∈ origins A Y τ I (shifts P w (w i))) :
      2*N < t.val ∧ t.val ≤ 4*N := by
    apply location g hp
    simpa only [shifts,sub_self,add_zero] using ht.trans ((mem_filter.mp hh).2 i hi)
  have hh := hw i hi
  apply card_le_card_of_injOn (fun t => t.val-w i)
  · intro t h
    have h' := h₀ t h
    change t.val-w i ∈ active N (3*N) M I w
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,?_⟩
    intro j hj
    have h₁ := hw j hj
    have he : (t + shifts P w (w i) j).val = t.val-w i+w j := by
      have : t + shifts P w (w i) j = ↑(t.val-w i+w j) := by
        rw [Nat.cast_add,Nat.cast_sub (by omega),ZMod.natCast_zmod_val,shifts]
        ring
      rw [this,ZMod.val_natCast_of_lt (by omega)]
    have hc := hm.trans_lt (lower_a g hp ((mem_filter.mp h).2 j hj))
    rw [he] at hc
    by_contra! hle
    exact hc.not_ge (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hle) (by norm_num)) (by positivity))
  · intro t h t' h' he
    have ha := h₀ t h
    have hb := h₀ t' h'
    apply ZMod.val_injective P
    change t.val-w i = t'.val-w i at he
    omega

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open Classes

def width (Y : ℕ) := max 1 (5*Y^200)

instance width_ne (Y : ℕ) : NeZero (width Y) :=
  ⟨by unfold width;omega⟩

theorem width_eq : ∀ᶠ Y : ℕ in scales, width Y = 5*Y^200 := by
  apply Eventually.filter_mono scales_le
  filter_upwards [eventually_gt_atTop 0] with Y hy
  exact max_eq_right (show 0 < 5*Y^200 by positivity)

theorem select {α : Type} {Q : ℕ → α → Prop}
    (h : ∀ᶠ Y : ℕ in scales, ∃ x, Q Y x) :
    ∃ f : ℕ → α, ∀ᶠ Y in scales, Q Y (f Y) := by
  obtain ⟨Y,x,_⟩ := h.exists
  let f := fun y => if he : ∃ x, Q y x then he.choose else x
  refine ⟨f,?_⟩
  filter_upwards [h] with y hy
  simpa [f,hy] using hy.choose_spec

theorem freeze {J : ℕ} (f : ℕ → ℕ → Fin J) :
    ∃ c : ℕ → Fin J, ∀ x, ∀ᶠ Y in scales, f Y x = c x := by
  have h (x : ℕ) : ∃ i : Fin J, ∀ᶠ Y in scales, f Y x = i := by
    by_contra h
    have he : ∀ᶠ Y in scales, ∀ i, ¬f Y x = i :=
      eventually_all.mpr fun i => scales_neg (fun hi => h ⟨i,hi⟩)
    obtain ⟨Y,hY⟩ := he.exists
    exact hY _ rfl
  exact Classical.axiomOfChoice h

def Supply (A : ℕ → Finset ℕ) (H : ℕ) (c : ℝ) :=
  ∀ᶠ Y in scales, ∃ v ≤ H, Gate (A Y) (Y^200) Y v ∧ c*↑(Y^200:ℕ) ≤ (A Y).card*log Y^2

theorem fixed_colors {A : ℕ → Finset ℕ} {H : ℕ} {c γ : ℝ}
    (h : Supply A H c) (hg : 0 < γ) (D : ℕ) :
    ∃ (J : ℕ) (f : ℕ → Fin J), ∀ x y, f x = f y →
      ∀ᶠ Y in scales, Calm (A Y) Y (width Y) D γ x y := by
  obtain ⟨J,hJ⟩ := coloring hg D H
  have hf : ∀ᶠ Y in scales, ∃ f : ℕ → Fin J, ∀ x y, f x = f y →
      Calm (A Y) Y (width Y) D γ x y := by
    filter_upwards [h,hJ.filter_mono scales_le,width_eq] with Y hh hc hp
    obtain ⟨v,hv,g,_⟩ := hh
    exact hc _ hp _ v g hv
  obtain ⟨f,hf⟩ := select hf
  obtain ⟨u,hu⟩ := freeze f
  refine ⟨J,u,?_⟩
  intro x y he
  filter_upwards [hf,hu x,hu y] with Y hc hx hy
  exact hc _ _ (hx.trans (he.trans hy.symm))

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open Classes
variable {ι : Type} {I : Finset ι} {τ : ℝ} {w k : ι → ℕ} {s : ℕ}
  {J : ℕ → ℕ} {f : ∀ k, ℕ → Fin (J k)}

def rate (k : ℕ) : ℝ := (1/2:ℝ)^k

theorem rate_pos (k : ℕ) : 0 < rate k := by unfold rate; positivity

structure Pattern {J : ℕ → ℕ} (f : ∀ k, ℕ → Fin (J k))
    (I : Finset ι) (w k : ι → ℕ) (s : ℕ) : Prop where
  anchor : ∃ i ∈ I, w i = s
  cost : ∑ i ∈ I, rate (k i) ≤ 1
  periods : ∀ i ∈ I, ∃ x y j : ℕ, j ≤ k i+1 ∧ f (k i) x = f (k i) y ∧ s+j*y = w i+j*x

def Stable {J : ℕ → ℕ} (f : ∀ k, ℕ → Fin (J k)) (A : ℕ → Finset ℕ) (τ : ℝ) :=
  ∀ k x y, f k x = f k y →
    ∀ᶠ Y in scales, Calm (A Y) Y (width Y) (k+1) (τ^2*rate k) x y

theorem stable_supply {A : ℕ → Finset ℕ} {H : ℕ} {c : ℝ} (h : Supply A H c)
    (ht : 0 < τ) : ∃ J : ℕ → ℕ, ∃ f : ∀ k, ℕ → Fin (J k), Stable f A τ := by
  have hh (k : ℕ) := fixed_colors h (mul_pos (pow_pos ht 2) (rate_pos k)) (k+1)
  choose J f hf using hh
  exact ⟨J,f,hf⟩

theorem pattern_error {A : ℕ → Finset ℕ} (hf : Stable f A τ)
    (h : Pattern f I w k s) :
    ∀ᶠ Y in scales, ∑ i ∈ I, err (A Y) Y (shifts (width Y) w s i) ≤ width Y*τ^2 := by
  have he : ∀ᶠ Y in scales, ∀ i ∈ I,
      err (A Y) Y (shifts (width Y) w s i) ≤ (width Y:ℝ)*(τ^2*rate (k i)) := by
    apply (eventually_all_finset I).mpr
    intro i hi
    obtain ⟨x,y,j,hj,heq,ha⟩ := h.periods i hi
    filter_upwards [hf _ _ _ heq] with Y hy
    have hw : shifts (width Y) w s i =
        (j:ZMod (width Y))*((y:ZMod (width Y))-(x:ZMod (width Y))) := by
      have h' := congrArg (Nat.cast : ℕ → ZMod (width Y)) ha
      simp only [Nat.cast_add,Nat.cast_mul] at h'
      unfold shifts
      linear_combination -h'
    rw [hw]
    exact hy j hj
  filter_upwards [he] with Y hy
  apply (sum_le_sum hy).trans
  rw [← mul_sum,← mul_sum,← mul_assoc]
  exact mul_le_of_le_one_right (by positivity) h.cost

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open Classes
variable {ι : Type} {I : Finset ι} {τ : ℝ} {w k : ι → ℕ} {s : ℕ}
  {J : ℕ → ℕ} {f : ∀ k, ℕ → Fin (J k)}

theorem scale_level (ht : 0 < τ) (M : ℕ) :
    ∀ᶠ Y : ℕ in scales, 2*(M:ℝ)*log Y^4 ≤ τ*width Y := by
  filter_upwards [fixed_level ht (2*M),width_eq,
    (eventually_gt_atTop 0).filter_mono scales_le] with Y h hp hy
  rw [Nat.cast_mul,Nat.cast_ofNat] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) ht.le)
  rw [hp]
  exact (Nat.pow_le_pow_right hy (by decide : 100 ≤ 200)).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem pattern_mass {A : ℕ → Finset ℕ} {H : ℕ} {c : ℝ} (ha : Supply A H c)
    (hc : 0 < c) (hf : Stable f A (c^2/100))
    (h : Pattern f I w k s) (M : ℕ) :
    ∀ᶠ Y in scales, (c^2/100)^2/budget H * ↑(3*Y^200:ℕ) ≤
      ((active (Y^200) (3*Y^200) M I w).card:ℝ) := by
  have ht : 0 < c^2/100 := by positivity
  have hw : ∀ᶠ Y in scales, ∀ i ∈ I, w i < Y^200 :=
    (eventually_all_finset I).mpr fun i _ =>
      ((tendsto_pow_atTop (by decide : 200 ≠ 0)).eventually
        (eventually_gt_atTop (w i))).filter_mono scales_le
  filter_upwards [ha,hw,pattern_error hf h,width_eq,scale_level ht M,
    (eventually_ge_atTop (H+48)).filter_mono scales_le,
    (negligible H 2).filter_mono scales_le] with Y hy hh he hp hm hk h2
  obtain ⟨v,hv,g,hs⟩ := hy
  have hb := power_mass g hp hv hk (Nat.pow_le_pow_right (by omega) (by decide)) h2
  have hl := many_origins ht (first_moment hc hp hs) hb he
  refine le_trans ?_ (hl.trans (Nat.cast_le.mpr (transfer g hp ht hm hh h.anchor)))
  have := budget_pos H
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (by positivity)

structure Law {J : ℕ → ℕ} (f : ∀ k, ℕ → Fin (J k)) (δ : ℝ)
    (b L : ℕ → ℕ) : Prop where
  pos : 0 < δ
  start : Tendsto b scales atTop
  length : Tendsto L scales atTop
  high : ∀ (I : Finset ℕ) (w k : ℕ → ℕ) (s : ℕ), Pattern f I w k s → ∀ M : ℕ,
    ∀ᶠ Y in scales, δ * L Y ≤ ((active (b Y) (L Y) M I w).card:ℝ)

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open Classes Sift

theorem law :
    ∃ (δ : ℝ) (J : ℕ → ℕ) (f : ∀ k, ℕ → Fin (J k)) (b L : ℕ → ℕ), Law f δ b L := by
  by_cases h : Sift.Runs
  · choose b hb hh using fun Y : ℕ => many_adjacent h Y (Y+Y) Y
    have ht : Tendsto id scales atTop := scales_le
    refine ⟨1,fun _ => 1,fun _ _ => 0,b,id,one_pos,
      tendsto_atTop_mono (fun Y => (hb Y).le) ht,ht,?_⟩
    intro I w k s _ M
    filter_upwards [(eventually_ge_atTop M).filter_mono scales_le,
      (eventually_ge_atTop (I.sup w)).filter_mono scales_le] with Y hy hw
    rw [one_mul]
    apply Nat.cast_le.mpr
    have he : (Ioc (b Y) (b Y+Y)).card = Y := by simp
    apply le_trans he.ge
    apply card_le_card
    intro n hn
    refine mem_filter.mpr ⟨hn,?_⟩
    intro i hi
    have hl := mem_Ioc.mp hn
    have hu := (le_sup hi (f:=w)).trans hw
    exact hy.trans_lt (hh Y _ (mem_Ioc.mpr ⟨by omega,by omega⟩))
  obtain ⟨H,c,hc,he⟩ := eventual_gate h
  obtain ⟨A,hA⟩ := select (he.filter_mono scales_le)
  have ha : Supply A H c := hA
  obtain ⟨J,f,hf⟩ := stable_supply ha (show 0 < c^2/100 by positivity)
  have ht : Tendsto (fun Y : ℕ => Y^200) scales atTop :=
    (tendsto_pow_atTop (by decide)).mono_left scales_le
  have := budget_pos H
  exact ⟨(c^2/100)^2/budget H,J,f,fun Y => Y^200,fun Y => 3*Y^200,by positivity,ht,
    tendsto_atTop_mono (fun Y => Nat.le_mul_of_pos_left _ (by decide : 0 < 3)) ht,
    fun _ _ _ _ hp M => pattern_mass ha hc hf hp M⟩

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open Classes
variable {δ : ℝ} {b L J : ℕ → ℕ} {f : ∀ k, ℕ → Fin (J k)}

theorem finite_window (h : Law f δ b L) {I : Finset ℕ} {w k : ℕ → ℕ} {s : ℕ}
    (hp : Pattern f I w k s) (M B : ℕ) :
    ∃ a > B, ∃ l > B, δ*l ≤ ((active a l M I w).card:ℝ) := by
  obtain ⟨Y,hy,hu,hv⟩ := ((h.start.eventually (eventually_gt_atTop B)).and
    ((h.length.eventually (eventually_gt_atTop B)).and (h.high I w k s hp M))).exists
  exact ⟨b Y,hy,L Y,hu,hv⟩

theorem progression {D x y : ℕ} (hxy : x < y) (he : f D x = f D y) :
    Pattern f (range (D+1)) (fun j => j*(y-x)) (fun _ => D) 0 := by
  refine ⟨⟨0,mem_range.mpr (by omega),zero_mul _⟩,?_,?_⟩
  · rw [sum_const,card_range,nsmul_eq_mul,rate,one_div,inv_pow,← div_eq_mul_inv,
      div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast Nat.lt_two_pow_self (n:=D)
  · intro i hi
    have := mem_range.mp hi
    exact ⟨x,y,i,by omega,he,by rw [zero_add,← mul_add,Nat.sub_add_cancel hxy.le]⟩

theorem collision {J : ℕ} (f : ℕ → Fin J) {X : Finset ℕ} (h : J < X.card) :
    ∃ x ∈ X, ∃ y ∈ X, x < y ∧ f x = f y := by
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun x : X => f x.val)
    (by rw [Fintype.card_fin,Fintype.card_coe];exact h)
  rcases lt_or_gt_of_ne (show x.val ≠ y.val from fun h => hne (Subtype.ext h)) with h|h
  · exact ⟨x,x.property,y,y.property,h,he⟩
  · exact ⟨y,y.property,x,x.property,h,he.symm⟩

theorem common_progressions :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D : ℕ, ∃ J : ℕ, ∀ X : Finset ℕ, J < X.card →
    ∃ x ∈ X, ∃ y ∈ X, x < y ∧ ∀ M B : ℕ, ∃ a > B, ∃ l > B,
      δ*l ≤ ((active a l M (range (D+1)) (fun j => j*(y-x))).card:ℝ) := by
  obtain ⟨δ,J,f,b,L,h⟩ := law
  refine ⟨δ,h.pos,fun D => ⟨J D,?_⟩⟩
  intro X hX
  obtain ⟨x,hx,y,hy,hxy,he⟩ := collision (f D) hX
  exact ⟨x,hx,y,hy,hxy,finite_window h (progression hxy he)⟩

end

end A239428.Spectrum

namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open Classes
variable {δ : ℝ} {b L J : ℕ → ℕ} {f : ∀ k, ℕ → Fin (J k)}

theorem thinning (f : ∀ k, ℕ → Fin (J k)) {X : Set ℕ} (hx : X.Infinite) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ (∀ n, u n ∈ X) ∧
      ∀ i j, i ≤ j → f (i+1) (u i) = f (i+1) (u j) := by
  let a := Nat.nth (fun n => n ∈ X)
  have hX : (Set.ofPred (fun n => n ∈ X)).Infinite := hx
  have ha : StrictMono a := Nat.nth_strictMono hX
  have hb (i : ℕ) : ∃ t, ∀ᶠ Y in scales, f (i+1) (a Y) = t := by
    obtain ⟨c,hc⟩ := freeze (fun Y _ => f (i+1) (a Y))
    exact ⟨c 0,hc 0⟩
  choose t ht using hb
  have hh (n : ℕ) : ∃ᶠ Y : ℕ in atTop, ∀ i ∈ range (n+1), f (i+1) (a Y) = t i := by
    have he : ∀ᶠ Y in scales, ∀ i ∈ range (n+1), f (i+1) (a Y) = t i :=
      (eventually_all_finset _).mpr fun i _ => ht i
    exact he.frequently.filter_mono scales_le
  obtain ⟨g,hg,hc⟩ := extraction_forall_of_frequently hh
  refine ⟨a ∘ g,ha.comp hg,fun n => Nat.nth_mem_of_infinite hX _,?_⟩
  intro i j hij
  exact (hc i i (mem_range.mpr (by omega))).trans (hc j i (mem_range.mpr (by omega))).symm

theorem cost_bound (n : ℕ) : ∑ i ∈ range n, rate (i+1) ≤ 1 := by
  suffices (∑ i ∈ range n, rate (i+1)) + rate n = 1 by linarith [rate_pos n]
  induction n with
  | zero => simp [rate]
  | succ n ih =>
    rw [sum_range_succ]
    have he : rate (n+1) = rate n/2 := by unfold rate;rw [pow_succ];ring
    linarith

theorem chain {u : ℕ → ℕ} (hu : ∀ i j, i ≤ j → f (i+1) (u i) = f (i+1) (u j))
    (r : ℕ) : Pattern f (range (r+1)) u (fun i => i+1) (u r) := by
  refine ⟨⟨r,mem_range.mpr (by omega),rfl⟩,cost_bound _,?_⟩
  intro i hi
  have := mem_range.mp hi
  exact ⟨u r,u i,1,by omega,(hu i r (by omega)).symm,by ring⟩

theorem infinite_patterns :
    ∃ δ : ℝ, 0 < δ ∧ ∀ X : Set ℕ, X.Infinite →
    ∃ u : ℕ → ℕ, StrictMono u ∧ (∀ n, u n ∈ X) ∧
    ∀ r M B : ℕ, ∃ a > B, ∃ l > B, δ*l ≤ ((active a l M (range (r+1)) u).card:ℝ) := by
  obtain ⟨δ,J,f,b,L,h⟩ := law
  refine ⟨δ,h.pos,?_⟩
  intro X hx
  obtain ⟨u,hu,hh,he⟩ := thinning f hx
  exact ⟨u,hu,hh,fun r => finite_window h (chain he r)⟩

end

end A239428.Spectrum
