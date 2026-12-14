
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

omit [NeZero P] in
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

namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


def pack (w : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => pack w f j ||| ((f j &&& (2^w-1)) <<< (w*j))

def expand (w s : ℕ) := (s <<< w) - s

theorem pack_end (w : ℕ) (f : ℕ → ℕ) (m : ℕ) (hi : w*m ≤ i) :
    (pack w f m).testBit i = false := by
  induction m with
  | zero => simp [pack]
  | succ j ih =>
    rw [Nat.mul_succ] at hi
    simp [pack,ih (by omega),show ¬i-w*j < w by omega]

theorem read_pack (f : ℕ → ℕ) (hj : j < m) (hk : k < w) :
    (pack w f m).testBit (w*j+k) = (f j).testBit k := by
  induction m with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hl
    · rw [pack,testBit_or,pack_end _ _ _ (by omega)]
      simp [hk]
    · have h := Nat.mul_le_mul_left w hl
      rw [Nat.mul_succ] at h
      simp [pack,ih hl,show ¬w*j+k ≥ w*n by omega]

theorem pack_add (w : ℕ) (f : ℕ → ℕ) (j : ℕ) :
    pack w f (j+1) = pack w f j + (f j &&& (2^w-1)) * 2^(w*j) := by
  have h : pack w f j < 2^(w*j) :=
    Nat.lt_pow_two_of_testBit _ fun _ hi => pack_end w f j hi
  rw [pack,Nat.shiftLeft_eq,add_comm,mul_comm, Nat.two_pow_add_eq_or_of_lt h, Nat.or_comm]

end A239428.Batch

namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


def units (w m : ℕ) := pack w (fun _ => 1) m

theorem units_at (hw : 0 < w) (hj : j < m) : (units w m).testBit (w*j) = true := by
  simpa [units] using read_pack (fun _ => 1) hj hw

theorem units_only (hw : 0 < w) (h : (units w m).testBit i = true) :
    ∃ j < m, i = w*j := by
  by_cases hi : m ≤ i/w
  · rw [units,pack_end _ _ _ (by rw [mul_comm];exact (Nat.le_div_iff_mul_le hw).mp hi)] at h
    contradiction
  have he : i = w*(i/w)+i%w := (Nat.div_add_mod i w).symm
  have hh := read_pack (fun _ => 1) (lt_of_not_ge hi) (Nat.mod_lt i hw)
  rw [← he] at hh
  rw [units,hh,show (1:ℕ)=2^0 by rfl,Nat.testBit_two_pow] at h
  have : 0 = i%w := of_decide_eq_true h
  exact ⟨_,lt_of_not_ge hi,by omega⟩

def Pins (w m s : ℕ) := ∀ i, s.testBit i = true → (units w m).testBit i = true

theorem pins_eq {s : ℕ} (hw : 0 < w) (hs : Pins w m s) :
    s = pack w (fun j => (s.testBit (w*j)).toNat) m := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : m ≤ i/w
  · have hh : w*m ≤ i := by rw [mul_comm];exact (Nat.le_div_iff_mul_le hw).mp hi
    rw [pack_end _ _ _ hh]
    exact Bool.eq_false_iff.mpr fun h => Bool.noConfusion ((hs _ h).symm.trans (pack_end _ _ _ hh))
  have he : i = w*(i/w)+i%w := (Nat.div_add_mod i w).symm
  have hh := read_pack (fun j => (s.testBit (w*j)).toNat) (lt_of_not_ge hi) (Nat.mod_lt i hw)
  rw [← he] at hh
  rw [hh]
  by_cases h : i%w = 0
  · rw [h,add_zero] at he
    rw [h,← he]
    cases s.testBit i <;> decide
  · have hn : (units w m).testBit i = false := by
      unfold units
      have hc := read_pack (fun _ => 1) (lt_of_not_ge hi) (Nat.mod_lt i hw)
      rw [← he] at hc
      rw [hc,show (1:ℕ)=2^0 by rfl,Nat.testBit_two_pow]
      simp [Ne.symm h]
    have hf : s.testBit i = false := Bool.eq_false_iff.mpr fun hh =>
      Bool.noConfusion ((hs _ hh).symm.trans hn)
    rw [hf]
    symm
    apply Nat.testBit_lt_two_pow
    have := Nat.lt_two_pow_self (n:=i%w)
    cases s.testBit (w*(i/w)) <;> simp; omega

end A239428.Batch

namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


theorem expand_pack (hw : 0 < w) (f : ℕ → Bool) :
    expand w (pack w (fun j => (f j).toNat) m) =
      pack w (fun j => if f j then 2^w-1 else 0) m := by
  have h : 1 < 2^w := (show 1 ≤ w from hw).trans_lt Nat.lt_two_pow_self
  unfold expand
  rw [Nat.shiftLeft_eq,← Nat.mul_sub_one]
  induction m with
  | zero => simp [pack]
  | succ m ih =>
    rw [pack_add,pack_add,add_mul,ih]
    cases f m
    · simp
    · simp only [Bool.toNat_true,if_true,Nat.and_self,Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt h,one_mul]
      rw [mul_comm (2^(w*m))]

theorem expand_bit {s : ℕ} (hj : j < m) (hk : k < w) (hs : Pins w m s) :
    (expand w s).testBit (w*j+k) = s.testBit (w*j) := by
  have hw : 0 < w := by omega
  conv_lhs => rw [pins_eq hw hs,expand_pack hw (fun j => s.testBit (w*j)),read_pack _ hj hk]
  cases s.testBit (w*j) <;> simp [hk]

theorem pins_mask (w m x : ℕ) : Pins w m (x &&& units w m) := by
  intro i hi
  rw [testBit_and,Bool.and_eq_true] at hi
  exact hi.2

theorem pins_xor {x y : ℕ} (hx : Pins w m x) (hy : Pins w m y) : Pins w m (x ^^^ y) := by
  intro i hi
  rw [testBit_xor] at hi
  cases h : x.testBit i
  · exact hy _ (by simpa [h] using hi)
  · exact hx _ h

theorem pins_and {x : ℕ} (y : ℕ) (hx : Pins w m x) : Pins w m (x &&& y) := by
  intro i hi
  rw [testBit_and,Bool.and_eq_true] at hi
  exact hx _ hi.1

end A239428.Batch

namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}



def move (up dn eq q : ℕ) :=
  (up &&& (q >>> 1)) ||| (dn &&& (q <<< 1)) ||| (eq &&& q)

def shift (B u x y q : ℕ) :=
  let z := x &&& y
  let up := expand (2*B+1) (y ^^^ z)
  let dn := expand (2*B+1) (x ^^^ z)
  let eq := expand (2*B+1) (u ^^^ (x ^^^ y))
  move up dn eq q

def Tape (B j t v q : ℕ) (P : ℕ → Prop) :=
  ∀ d, t ≤ d → d+t ≤ 2*B → q.testBit ((2*B+1)*j+d) = true → P (v+d-B)

variable {t v v' q x y : ℕ} {P : ℕ → Prop}

theorem shift_tape (hj : j < m) (ht : Tape B j t v q P)
    (hx : Pins (2*B+1) m x) (hy : Pins (2*B+1) m y)
    (hv : v' + (x.testBit ((2*B+1)*j)).toNat = v + (y.testBit ((2*B+1)*j)).toNat) :
    Tape B j (t+1) v' (shift B (units (2*B+1) m) x y q) P := by
  intro d hd hu h
  have hk : d < 2*B+1 := by omega
  have hz := pins_and y hx
  have he : Pins (2*B+1) m (units (2*B+1) m) := fun _ h => h
  simp only [shift,move,testBit_or,testBit_and,expand_bit hj hk (pins_xor hy hz),
    expand_bit hj hk (pins_xor hx hz),expand_bit hj hk (pins_xor he (pins_xor hx hy)),
    testBit_xor,units_at (by omega : 0 < 2*B+1) hj,
    testBit_shiftRight,testBit_shiftLeft] at h
  have ha := ht (d+1) (by omega) (by omega)
  have hb := ht (d-1) (by omega) (by omega)
  have hc := ht d (by omega) (by omega)
  have h₁ : 1+((2*B+1)*j+d) = (2*B+1)*j+(d+1) := by omega
  have h₂ : (2*B+1)*j+d-1 = (2*B+1)*j+(d-1) := by omega
  cases h₃ : x.testBit ((2*B+1)*j) <;> cases h₄ : y.testBit ((2*B+1)*j) <;>
    simp [h₁,h₂,h₃,h₄,show (2*B+1)*j+d ≥ 1 by omega] at h hv
  · rw [hv]; exact hc h
  · rw [hv,show v+1+d = v+(d+1) by omega]; exact ha h
  · rw [show v'+d=v+(d-1) by omega];exact hb h
  · rw [hv];exact hc h

theorem tape_center (ht : Tape B j t v q P) (hb : t ≤ B)
    (hq : q.testBit ((2*B+1)*j+B) = true) : P v := by
  simpa using ht B hb (by omega) hq

end A239428.Batch

namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


def read (w m a d : ℕ) := (a >>> d) &&& units w m

def mark (B m q t : ℕ) := read (2*B+1) m q B <<< t

theorem read_bit (a d : ℕ) (hw : 0 < w) (hj : j < m) :
    (read w m a d).testBit (w*j) = a.testBit (w*j+d) := by
  simp only [read,testBit_and,units_at hw hj,Bool.and_true,testBit_shiftRight,add_comm d]

theorem mark_at {t q : ℕ} (hk : k < B) (ht : t < B)
    (h : (mark B m q t).testBit ((2*B+1)*j+k) = true) :
    k=t ∧ q.testBit ((2*B+1)*j+B) = true := by
  rw [mark,testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨l,hl,he⟩ := units_only (by omega : 0 < 2*B+1)
    (pins_mask (2*B+1) m (q >>> B) _ h.2)
  have hlj : l = j := by
    rcases lt_trichotomy l j with h'|h'|h'
    · have hh := Nat.mul_le_mul_left (2*B+1) h'
      rw [Nat.mul_succ] at hh
      omega
    · exact h'
    · have hh := Nat.mul_le_mul_left (2*B+1) h'
      rw [Nat.mul_succ] at hh
      omega
  subst l
  have ha := h.2
  rw [he,read_bit _ _ (by omega) hl] at ha
  exact ⟨by omega,ha⟩

def sweep (B m a b : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, r => (r,0)
  | t+1, q, r =>
    let step := B-(t+1)
    let x := read (2*B+1) m a (step+1)
    let y := read (2*B+1) m b (2*step+1)
    let q' := shift B (units (2*B+1) m) x y q
    let r' := shift B (units (2*B+1) m) x y r
    let result := sweep B m a b t q' r'
    (result.1,result.2 ||| mark B m q' step)

def Events (B j i a b : ℕ) :=
  ∀ t < B, (a.testBit ((2*B+1)*j+(t+1)) = true ↔ (i+t+1).Prime) ∧
    (b.testBit ((2*B+1)*j+(2*t+1)) = true ↔ (2*(i+t)+1).Prime)

theorem advance {a b t : ℕ} (hi : 0 < i) (hj : j < m) (he : Events B j i a b)
    (ht : t < B) :
    intervalCount (i+t+1) + ((read (2*B+1) m a (t+1)).testBit ((2*B+1)*j)).toNat =
    intervalCount (i+t) + ((read (2*B+1) m b (2*t+1)).testBit ((2*B+1)*j)).toNat := by
  rw [read_bit _ _ (by omega) hj,read_bit _ _ (by omega) hj]
  have h := step_eq (i+t) (by omega)
  simp only [← (he t ht).1,← (he t ht).2] at h
  cases hx : a.testBit ((2*B+1)*j+(t+1)) <;> cases hy : b.testBit ((2*B+1)*j+(2*t+1)) <;>
    simpa [hx,hy] using h

end A239428.Batch

namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


theorem sweep_spec {a b d t q r v : ℕ} (hi : 0 < i) (hj : j < m)
    (he : Events B j i a b) (hd : t+d = B)
    (hq : Tape B j t (intervalCount (i+t)) q Nat.Prime)
    (hr : Tape B j t (intervalCount (i+t)) r (fun z => z=v)) :
    ((sweep B m a b d q r).1.testBit ((2*B+1)*j+B) = true → intervalCount (i+B)=v) ∧
    ∀ k < B, (sweep B m a b d q r).2.testBit ((2*B+1)*j+k) = true →
      (intervalCount (i+k+1)).Prime := by
  induction d generalizing t q r with
  | zero =>
    have ht : t = B := by omega
    subst t
    exact ⟨tape_center (P:=fun z => z=v) hr le_rfl,fun k _ h => by simp [sweep] at h⟩
  | succ d ih =>
    let x := read (2*B+1) m a (t+1)
    let y := read (2*B+1) m b (2*t+1)
    have hx : Pins (2*B+1) m x := pins_mask _ _ _
    have hy : Pins (2*B+1) m y := pins_mask _ _ _
    have hv := advance hi hj he (show t < B by omega)
    have hq' := shift_tape hj hq hx hy hv
    have hr' := shift_tape hj hr hx hy hv
    have hh := ih (t:=t+1) (by omega) hq' hr'
    rw [sweep,show B-(d+1)=t by omega]
    refine ⟨hh.1,?_⟩
    intro k hk h
    rw [testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact hh.2 k hk h
    · obtain ⟨rfl,hh⟩ := mark_at hk (show t < B by omega) h
      exact tape_center hq' (by omega) hh

def seed (B C j : ℕ) := B + ((C &&& (2^20-1)) + (((C >>> 20) &&& (2^20-1))*j)/1024 +
  ((C >>> (40+9*j)) &&& 511))

def label (B C j : ℕ) :=
  if seed B C j - B ≤ seed B C (j+1) then 1 <<< (seed B C (j+1)-(seed B C j-B)) else 0


theorem seed_ge (B C j : ℕ) : B ≤ seed B C j := Nat.le_add_right ..

theorem label_spec {d : ℕ} (h : (label B C j).testBit d = true) :
    seed B C j+d-B = seed B C (j+1) := by
  have := seed_ge B C j
  unfold label at h
  split at h
  · rw [Nat.one_shiftLeft,testBit_two_pow,decide_eq_true_eq] at h
    omega
  · simp at h

end A239428.Batch

namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


def process (B m C p a b : ℕ) :=
  let q := pack (2*B+1) (fun j => p >>> (seed B C j-B)) m
  let r := pack (2*B+1) (label B C) m
  sweep B m a b B q r

def test (B m C p a b : ℕ) :=
  let result := process B m C p a b
  let s := pack B (fun j => result.2 >>> ((2*B+1)*j)) m
  (read (2*B+1) m result.1 B == units (2*B+1) m,s)

def SoundPrime (p : ℕ) := ∀ k, p.testBit k = true → k.Prime

theorem lane {p a b : ℕ} (hi : 0 < i) (hj : j < m)
    (he : Events B j i a b) (hp : SoundPrime p)
    (hc : intervalCount i = seed B C j)
    (ht : (test B m C p a b).1 = true) :
    intervalCount (i+B)=seed B C (j+1) ∧
    ∀ k < B, (test B m C p a b).2.testBit (B*j+k) = true →
      (intervalCount (i+k+1)).Prime := by
  let q := pack (2*B+1) (fun l => p >>> (seed B C l-B)) m
  let r := pack (2*B+1) (label B C) m
  have hq : Tape B j 0 (intervalCount (i+0)) q Nat.Prime := by
    intro d _ hd h
    rw [add_zero,hc,show seed B C j+d-B=seed B C j-B+d by have := seed_ge B C j;omega]
    unfold q at h
    rw [read_pack _ hj (by omega),testBit_shiftRight] at h
    exact hp _ h
  have hr : Tape B j 0 (intervalCount (i+0)) r (fun z => z=seed B C (j+1)) := by
    intro d _ hd h
    unfold r at h
    rw [read_pack _ hj (by omega)] at h
    rw [add_zero,hc]
    exact label_spec h
  have hh := sweep_spec hi hj he (zero_add B) hq hr
  constructor
  · apply hh.1
    change (read (2*B+1) m (process B m C p a b).1 B == units (2*B+1) m) = true at ht
    have hb := congrArg (fun z : ℕ => z.testBit ((2*B+1)*j)) (eq_of_beq ht)
    simp only [read_bit _ _ (by omega : 0 < 2*B+1) hj,units_at (by omega : 0 < 2*B+1) hj] at hb
    exact hb
  · intro k hk h
    change (pack B (fun l => (process B m C p a b).2 >>> ((2*B+1)*l)) m).testBit (B*j+k) = true at h
    rw [read_pack _ hj hk,testBit_shiftRight] at h
    exact hh.2 k hk h

end A239428.Batch

namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


def Valid (i s : ℕ) :=
  ∀ k : ℕ, s.testBit k = true → (intervalCount (i+k+1)).Prime

theorem test_spec {p a b : ℕ} (hi : 0 < i) (hb : 0 < B)
    (he : ∀ j < m, Events B j (i+B*j) a b) (hp : SoundPrime p)
    (hc : intervalCount i = seed B C 0)
    (ht : (test B m C p a b).1 = true) :
    intervalCount (i+B*m) = seed B C m ∧ Valid i (test B m C p a b).2 := by
  have hj (j : ℕ) (h : j ≤ m) : intervalCount (i+B*j) = seed B C j := by
    induction j with
    | zero => simpa using hc
    | succ j ih =>
      rw [mul_succ,← add_assoc]
      exact (lane (by omega) (show j < m by omega) (he j (by omega))
        hp (ih (by omega)) ht).1
  refine ⟨hj _ le_rfl,?_⟩
  intro k hk
  have hl : k < B*m := by
    by_contra! h
    change (pack B (fun l => (process B m C p a b).2 >>> ((2*B+1)*l)) m).testBit k = true at hk
    rw [pack_end _ _ _ h] at hk
    contradiction
  have hkm : k/B < m := (Nat.div_lt_iff_lt_mul hb).mpr (by rwa [mul_comm])
  have hd := Nat.div_add_mod k B
  have ht' := (lane (by omega : 0 < i+B*(k/B)) hkm (he _ hkm) hp
    (hj _ hkm.le) ht).2 (k%B) (Nat.mod_lt k hb)
  rw [add_assoc i,hd] at ht'
  exact ht' hk

def p0 := sieve 5000 13 70
def cross (A L : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 =>
    let d := r+2
    let q := cross A L r
    if p0.testBit d then q ||| (multiples d (L+d) 21 >>> (A%d)) else q

def chunk (A L : ℕ) := (2^L-1) ^^^ (cross A L 4100 &&& (2^L-1))

def p1 := p0 ||| (chunk 5000 530000 <<< 5000)


theorem p0_spec {d : ℕ} (hd : d < 5000) : p0.testBit d = true ↔ d.Prime :=
  sieve_spec hd (by decide) (by decide)

theorem multiples_mod {A L d : ℕ} (hd : 0 < d) (hl : L+d ≤ 2^21) (hk : k < L) :
    (multiples d (L+d) 21 >>> (A%d)).testBit k = true ↔ d ∣ A+k := by
  have h := Nat.mod_lt A hd
  rw [testBit_shiftRight,multiples_spec (by omega)]
  have he : d ∣ A+k ↔ d ∣ A%d+k := by
    simp only [Nat.dvd_iff_mod_eq_zero,Nat.mod_add_mod]
  rw [he]
  exact ⟨fun ⟨q,_,hq⟩ => ⟨q,hq.symm⟩,fun ⟨q,hq⟩ =>
    ⟨q,by have := Nat.le_mul_of_pos_left q hd;omega,hq.symm⟩⟩

end A239428.Batch

namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


variable {A L r : ℕ}

theorem cross_spec (hr : r ≤ 4100) (hl : L+4101 ≤ 2^21) (hk : k < L) :
    (cross A L r).testBit k = true ↔ ∃ d ≤ r+1, d.Prime ∧ d ∣ A+k := by
  induction r with
  | zero =>
    rw [cross,show (0:ℕ).testBit k=false by simp,Bool.false_eq_true,false_iff]
    rintro ⟨d,hd,hp,_⟩
    have := hp.two_le
    omega
  | succ r ih =>
    have hu : (cross A L (r+1)).testBit k = true ↔
        (cross A L r).testBit k = true ∨ (r+2).Prime ∧ r+2 ∣ A+k := by
      rw [cross]
      split
      · rename_i h
        rw [testBit_or,Bool.or_eq_true,multiples_mod (by omega) (by omega) hk,
          and_iff_right ((p0_spec (by omega : r+2 < 5000)).mp h)]
      · rename_i h
        rw [← p0_spec (by omega : r+2 < 5000)]
        simp [h]
    rw [hu,ih (by omega)]
    constructor
    · rintro (⟨d,hd,hp⟩|h)
      · exact ⟨d,by omega,hp⟩
      · exact ⟨_,le_rfl,h⟩
    · rintro ⟨d,hd,hp⟩
      rcases eq_or_lt_of_le hd with rfl|h
      · exact Or.inr hp
      · exact Or.inl ⟨d,by omega,hp⟩

theorem chunk_spec (ha : 5000 ≤ A) (hl : L+4101 ≤ 2^21) (hu : A+L ≤ 4102^2)
    (hk : k < L) :
    (chunk A L).testBit k = true ↔ (A+k).Prime := by
  have he : (cross A L 4100).testBit k = true ↔ ¬(A+k).Prime := by
    rw [cross_spec le_rfl hl hk]
    constructor
    · rintro ⟨d,hd,hp,h⟩
      exact not_prime_of_dvd_of_lt h hp.two_le (by omega)
    · intro h
      have hn := minFac_sq_le_self (show 0 < A+k by omega) h
      have hs : (A+k).minFac ≤ 4101 := by nlinarith
      exact ⟨_,hs,Nat.minFac_prime (by omega),minFac_dvd _⟩
  rw [chunk,testBit_xor,testBit_and,testBit_two_pow_sub_one,decide_eq_true hk]
  cases h : (cross A L 4100).testBit k <;> simp [h] at he ⊢ <;> tauto

theorem outside (hk : ¬k < L) (v : ℕ) :
    ¬ ((2^L-1) ^^^ (v &&& (2^L-1))).testBit k = true := by
  simp [hk]

theorem p1_sound : SoundPrime p1 := by
  intro k h
  rw [p1,testBit_or,Bool.or_eq_true] at h
  rcases h with h|h
  · by_cases hk : k < 5000
    · exact (p0_spec hk).mp h
    · exact (outside hk (composites 5000 13 70) h).elim
  · rw [testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases hk : k-5000 < 530000
    · have hh := (chunk_spec (by decide : 5000 ≤ 5000) (by decide) (by decide) hk).mp h.2
      rwa [Nat.add_sub_of_le h.1] at hh
    · obtain ⟨_,hs⟩ := h
      exact (outside hk (cross 5000 530000 4100) hs).elim

end A239428.Batch

namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


def sm := 3929296275749774733082393322688615740243730513090837649247915694660965800288462314547084224287756508992680565844371230860969091848313027775749834124279928144856863173983484478577469959676129629625798739150279505378803416628916103691690136126746254092132387985535050520547979736705144874796567857013433074024760294663252260691246276694350911550310994370698197587637648273564834389990201153181751145001844686417137197084561243999434403653353528986544020806965002437070818708834835704090460754073126550236117801979835181773795932082806187611419281447212336822913188125371927735601803084405372872874518639157103756014666268513324507589873410975862373433209608933833190667579953331518024542893568282997586843083847070341890273916510158502784875081765632082235884672094338816819750313537384986326364070382420974124101592263839686543719559058751255572611866373480594047004290291365699044942897429856385935556197330720067797075545542150362702794837166110800768592894090324429714950255751549359591919909025327581858945666398005593903216122120873583380627729313122040901605879606880626246827526711903558186408724295830960787914741937311377234654349201016380055613808072902301715191113737184624664033468944181147415979555701030154866877911075519141386682278858449569092861599736012650490424438878208325092621667925833018806171321602599025959817285331938256

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1500000 in
theorem sm_scan : sm = scan (sieve 9003 14 93) 4499 1 1 0 := by decide +kernel

theorem sm_sound : SoundMask sm := by
  have hp : ∀ k < 9003, (sieve 9003 14 93).testBit k = true ↔ k.Prime :=
    fun _ hk => sieve_spec hk (by decide) (by decide)
  have h := scan_sound (j:=4499) hp (by decide : 1 ≤ 1) (by decide)
    (show SoundMask 0 by intro k hk; simp at hk)
  rw [show intervalCount 1 = 1 by decide] at h
  rw [sm_scan]
  exact h

def rows (s : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | k+1 =>
    let t := rows s k
    if sm.testBit (k+1) then
      let r := s <<< (k+1)
      (t.1 ||| r,t.2 ||| (t.1 &&& r))
    else t


theorem row_at {s : ℕ} (hs : Valid i s) (hi : k ≤ i)
    (hk : sm.testBit k = true) {t : ℕ} (ht : (s <<< k).testBit t = true) :
    k ∈ reps (i+t+1) := by
  rw [testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at ht
  have h₁ := sm_sound _ hk
  have h₂ := hs _ ht.2
  rw [show i+(t-k)+1 = i+t+1-k by omega] at h₂
  have := pos_of_good h₁
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,h₁,h₂⟩

end A239428.Batch

namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


theorem rows_spec {s : ℕ} (hs : Valid i s) (hi : k ≤ i) (t : ℕ) :
    ((rows s k).1.testBit t = true → ∃ r ≤ k, r ∈ reps (i+t+1)) ∧
    ((rows s k).2.testBit t = true → 1 < a (i+t+1)) := by
  induction k with
  | zero => simp [rows]
  | succ k ih =>
    specialize ih (by omega)
    rw [rows]
    split
    · rename_i hk
      simp only [testBit_or,testBit_and,Bool.or_eq_true,Bool.and_eq_true]
      constructor
      · rintro (h | h)
        · obtain ⟨r,hr,he⟩ := ih.1 h
          exact ⟨r,by omega,he⟩
        · exact ⟨k+1,le_rfl,row_at hs hi hk h⟩
      · rintro (h|⟨h,h'⟩)
        · exact ih.2 h
        obtain ⟨r,hr,he⟩ := ih.1 h
        exact Finset.one_lt_card.mpr ⟨r,he,k+1,row_at hs hi hk h',by omega⟩
    · refine ⟨?_,ih.2⟩
      intro h
      obtain ⟨r,hr,he⟩ := ih.1 h
      exact ⟨r,by omega,he⟩

def lower (i B m : ℕ) :=
  pack (2*B+1) (fun j => chunk i (B*m+1) >>> (B*j)) m

def upper (i B m : ℕ) :=
  pack (2*B+1) (fun j => chunk (2*i) (2*(B*m)+1) >>> (2*(B*j))) m

theorem events_at (hi : 5000 ≤ i) (hl : B*m ≤ 1000000)
    (hu : i+B*m ≤ 8400000) (hj : j < m) :
    Events B j (i+B*j) (lower i B m) (upper i B m) := by
  intro t ht
  have hh := Nat.mul_le_mul_left B hj
  rw [Nat.mul_succ] at hh
  constructor
  · rw [lower,read_pack _ hj (by omega),testBit_shiftRight,
      chunk_spec hi (by omega) (by omega) (by omega)]
    rw [show i+(B*j+(t+1))=i+B*j+t+1 by omega]
  · rw [upper,read_pack _ hj (by omega),testBit_shiftRight,
      chunk_spec (by omega) (by omega) (by omega) (by omega)]
    rw [show 2*i+(2*(B*j)+(2*t+1))=2*(i+B*j+t)+1 by omega]

end A239428.Batch

namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


def Verified (i c : ℕ) :=
  intervalCount i = c ∧ ∀ n, 53 ≤ n → n ≤ i+4608 → 1 < a n

theorem start : Verified 50001 4459 := ⟨midpoint,fun _ hl hu => through_100000 hl (by omega)⟩

def certify (i B m C k c d : ℕ) : Bool :=
  let z := test B m C p1 (lower i B m) (upper i B m)
  seed B C 0 == c && seed B C k == d && z.1 &&
    window (rows z.2 4500).2 4500 (B*m-4500) == 2^(B*m-4500)-1

theorem advance_many {c d : ℕ} (hi : 5000 ≤ i) (hb : 0 < B)
    (hl : B*m ≤ 1000000) (hu : i+B*m ≤ 8400000)
    (hk : B*k+4608 ≤ B*m)
    (hc : Verified i c) (ht : certify i B m C k c d = true) :
    Verified (i+B*k) d := by
  let z := test B m C p1 (lower i B m) (upper i B m)
  change (seed B C 0 == c && seed B C k == d && z.1 &&
    window (rows z.2 4500).2 4500 (B*m-4500) == 2^(B*m-4500)-1) = true at ht
  simp only [Bool.and_eq_true,beq_iff_eq] at ht
  obtain ⟨⟨⟨h₀,h₁⟩,hz⟩,hw⟩ := ht
  have hs := hc.1.trans h₀.symm
  have hh := test_spec (by omega : 0 < i) hb (fun _ hj => events_at hi hl hu hj) p1_sound hs hz
  constructor
  · have ht' (j : ℕ) (h : j ≤ m) : intervalCount (i+B*j) = seed B C j := by
      induction j with
      | zero => simpa using hs
      | succ j ih =>
        rw [mul_succ,← add_assoc]
        exact (lane (by omega) (show j < m by omega) (events_at hi hl hu (by omega))
          p1_sound (ih (by omega)) hz).1
    have hm : k ≤ m := le_of_mul_le_mul_left (by omega : B*k ≤ B*m) hb
    exact (ht' _ hm).trans h₁
  intro n hn hn'
  by_cases h : n ≤ i+4608
  · exact hc.2 _ hn h
  have hr := from_window (n:=n-(i+1)) (by omega) (by omega) hw
  have ha := (rows_spec hh.2 (by omega : 4500 ≤ i) _).2 hr
  rwa [show i+(n-(i+1))+1 = n by omega] at ha

def block (i c d k C : ℕ) := certify i 128 1024 C k c d

theorem next {c d : ℕ} (hi : 5000 ≤ i) (hu : i+131072 ≤ 8400000) (hk : k ≤ 988)
    (hc : Verified i c) (ht : block i c d k C = true) :
    Verified (i+128*k) d :=
  advance_many (C:=C) hi (by decide : 0 < 128) (by decide : 128*1024 ≤ 1000000)
    hu (by omega) hc ht

end A239428.Batch

namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


open Finset

theorem units_formula (hw : 0 < w) :
    units w m = (2^(w*m)-1)/(2^w-1) := by
  have h : 1 < 2^w := (show 1 ≤ w from hw).trans_lt Nat.lt_two_pow_self
  have he : units w m*(2^w-1)+1 = 2^(w*m) := by
    induction m with
    | zero => simp [units,pack]
    | succ m ih =>
      unfold units at ih ⊢
      rw [pack_add,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt h,one_mul,
        Nat.mul_succ,pow_add,add_mul,Nat.mul_sub_one (2^(w*m))]
      have hh : 2^(w*m) ≤ 2^(w*m)*2^w := Nat.le_mul_of_pos_right _ (by omega)
      omega
  rw [← he,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by omega)]

theorem pack_count (hw : 0 < w) (f : ℕ → Bool) :
    pack w (fun j => (f j).toNat) m ≡
      ((range m).filter (fun j => f j)).card [MOD 2^w-1] := by
  have h : 1 < 2^w := (show 1 ≤ w from hw).trans_lt Nat.lt_two_pow_self
  induction m with
  | zero => simp [pack,Nat.ModEq]
  | succ m ih =>
    have he : 2^(w*m) ≡ 1 [MOD 2^w-1] := by
      have ht : (2:ℕ)^w ≡ 1 [MOD 2^w-1] := by
        symm
        exact (Nat.modEq_iff_dvd' h.le).mpr (dvd_refl _)
      rw [pow_mul]
      simpa using Nat.ModEq.pow m ht
    rw [pack_add,range_add_one,filter_insert]
    cases f m
    · simpa using ih
    · simp only [Bool.toNat_true,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt h,
        one_mul,if_true,card_insert_of_notMem (show m ∉ (range m).filter (fun j => f j) by simp)]
      exact ih.add he

def strip (m s r : ℕ) := ((s >>> r) &&& ((2^(32*m)-1)/(2^32-1))) % (2^32-1)

theorem strip_le (m s r : ℕ) :
    strip m s r ≤ ((range m).filter (fun j => s.testBit (32*j+r))).card := by
  let x := read 32 m s r
  have he := pins_eq (by decide : 0<32) (show Pins 32 m x from pins_mask _ _ _)
  have h : x ≡ ((range m).filter (fun j => s.testBit (32*j+r))).card [MOD 2^32-1] := by
    conv_lhs => rw [he]
    have hh := pack_count (m:=m) (by decide : 0<32) (fun j => x.testBit (32*j))
    refine hh.trans ?_
    unfold Nat.ModEq
    apply congrArg (fun z : ℕ => z % (2^32-1))
    congr 1
    apply filter_congr
    intro j hj
    rw [show x.testBit (32*j) = _ from read_bit s r (by decide : 0 < 32) (mem_range.mp hj)]
  unfold strip
  rw [← units_formula (by decide : 0 < 32)]
  exact le_trans (le_of_eq h) (Nat.mod_le ..)

end A239428.Batch

namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


open Finset

def tally (m s : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => tally m s r + strip m s r

theorem tally_bound (m s r : ℕ) :
    tally m s r ≤ ∑ u ∈ range r, ((range m).filter (fun j => s.testBit (32*j+u))).card := by
  induction r with
  | zero => simp [tally]
  | succ r ih => rw [tally,sum_range_succ];exact Nat.add_le_add ih (strip_le m s r)

theorem tally_spec {s : ℕ} (hs : Valid i s) (m : ℕ) :
    tally m s 32 ≤ (good i (i+32*m)).card := by
  apply (tally_bound m s 32).trans
  let g := fun u => (range m).filter (fun j => s.testBit (32*j+u))
  rw [← card_sigma (range 32) g]
  apply card_le_card_of_injOn (fun z => i+(32*z.2+z.1)+1)
  · intro z hz
    obtain ⟨hu,hj⟩ := mem_sigma.mp hz
    obtain ⟨hl,hh⟩ := mem_filter.mp hj
    have hu' := mem_range.mp hu
    have hl' := mem_range.mp hl
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by dsimp;omega,by dsimp;omega⟩,hs _ hh⟩
  · rintro ⟨x,y⟩ h ⟨x',y'⟩ h' he
    have hx := mem_range.mp (mem_sigma.mp h).1
    have hx' := mem_range.mp (mem_sigma.mp h').1
    dsimp at he hx hx'
    have : x=x' := by omega
    have : y=y' := by omega
    subst x' y'
    rfl

theorem good_split {b u : ℕ} (hb : b ≤ u) :
    (good 0 u).card = (good 0 b).card + (good b u).card := by
  have he : good 0 u = good 0 b ∪ good b u := by
    unfold good
    rw [← filter_union,Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hb]
  rw [he,card_union_of_disjoint]
  rw [disjoint_left]
  intro x hx hy
  have h := mem_Ioc.mp (mem_filter.mp hx).1
  have h' := mem_Ioc.mp (mem_filter.mp hy).1
  omega

end A239428.Batch

namespace A239428.Batch
open Nat OMA.S_oeis_a239428 Seg
variable {w B C m j k i : ℕ}


def bits (i C : ℕ) :=
  test 128 1024 C p1 (lower i 128 1024) (upper i 128 1024)

def recordAt (i c d k C v : ℕ) : Bool :=
  block i c d k C && tally (4*k) (bits i C).2 32 == v

def Prefix (i c g : ℕ) := Verified i c ∧ g ≤ (good 0 i).card

theorem first : Prefix 50001 4459 0 := ⟨start,Nat.zero_le _⟩

theorem count_next {c d g v : ℕ} (hi : 5000 ≤ i) (hu : i+131072 ≤ 8400000)
    (hk : k ≤ 988) (hc : Prefix i c g) (ht : recordAt i c d k C v = true) :
    Prefix (i+128*k) d (g+v) := by
  rw [recordAt,Bool.and_eq_true,beq_iff_eq] at ht
  refine ⟨next hi hu hk hc.1 ht.1,?_⟩
  rw [good_split (Nat.le_add_right i (128*k))]
  apply Nat.add_le_add hc.2
  have hh := ht.1
  change (seed 128 C 0 == c && seed 128 C k == d && (bits i C).1 &&
    window (rows (bits i C).2 4500).2 4500 (128*1024-4500) == 2^(128*1024-4500)-1) = true at hh
  simp only [Bool.and_eq_true,beq_iff_eq] at hh
  have he := test_spec (by omega : 0 < i) (by decide : 0 < 128)
    (fun _ hj => events_at hi (by decide : 128*1024 ≤ 1000000) hu hj)
    p1_sound (hc.1.1.trans hh.1.1.1.symm) hh.1.2
  rw [← ht.2,show 128*k=32*(4*k) by omega]
  exact tally_spec he.2 (4*k)

end A239428.Batch

namespace A239428.Batch
open OMA.S_oeis_a239428
set_option maxRecDepth 240000
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem passed {i c d k C v : ℕ} (h : recordAt i c d k C v = true) :
    block i c d k C = true := by
  rw [recordAt,Bool.and_eq_true] at h
  exact h.1

def data50001 : ℕ :=
  55298785454428434034119943450362926602297986634040378871775581887707441969979069390233047504052890408257816622206556388018654564038417900069492732809583228544760507450138755377538705935519495119891458382566924007660648526858705269126920945685182904565383518516905129202648383485731834039353858208313814972726905109105499894126647828756859258939696978681732816921809090638959295589292474775502584859663705591495691978725228481721488999310525157831801689405623888823040505418584651282820428646183223060751346267644594455695339492630471690975548241410598342763299963997752354288817201845433848898482838099601071810469828147639258255418459466393653619456128824966216655595682962011568615279719737436849978744274471747197706661763483014056297306731163146011679647104538174994820701965322937143149108554476703932466995786851593571059546496905050068096566479924738694978052867614093577374681951595001131951455851302352867262646340745794235493659098031088531362750445345806131007017219090088902191654905560089910301134329952713807513665847092959698110744173395357363837379553343126866788087121019144608748374858747097051910313934499424098250470161738055090588090120159278572848596671964509025127236144313079583941851230858714655049881678097059783367184660899294885414123642616258163140680006418406308289243780295379316492037599338208814716120736134142559666578792754643082317721419043700316257164655529918985416000299776749367278467835474212239003007629299787935561363049500558326171005128353862438800873433654098158026160646613636388033238956451758035225254092930279160736646411505201506454592758486062945993995902384919914012275206537096452002243556421793287208703452822450224353746606585512851463539348851793671913718168062849066852136291566763684241760820465998129187626381230178690388526615588055324253753428751958549056064858171945995814075909056128686799726815814139469351352332487192521200114840058538121897476482392082371774493701817322054601484485106858620434318756325086296626353742515303850772411357311230740877692815441226503689306260187234769877490861054923067513167132000475398784449604915541933143531338163743589791251388894429615647370358835484435690338228115535045360412819428446839025970855845529949833118554775177459547289656950453322395912147368976441833994712537075313090348048364029629143218448482733831149547256279879068636747859759773379260202061338990391547799021413801297719611378826552763615698612346575333556292920305240337975359531882233617278022248674852138661402098735973453564885009011631420395125584320016000664679557290271600625240736937942123209905357375189424288737180097833916211097767156381288414016141989954048890152906337036649298232599700016212983491311952759572608122337786634152616623473968834629095875827444697368945275469628261557957940116804898656235

theorem joint50001 : recordAt 50001 4459 14171 988 data50001 13492 = true := by decide +kernel

theorem packet50001 : block 50001 4459 14171 988 data50001 = true :=
  @passed 50001 4459 14171 988 data50001 13492 joint50001

theorem stage176465 : Prefix 176465 14171 13492 :=
  count_next (i:=50001) (k:=988) (c:=4459) (d:=14171) (g:=0) (C:=data50001) (v:=13492)
    (by decide) (by decide) (by decide) first joint50001

def data176465 : ℕ :=
  55300476398547064939154080493406761749721647944160573845387080473660955836457172890354631781788582951466732042672890647374271320027180401395518116316567560448321261244816808907292784701223047725063379886670346082452669875519620369055849669087235257134658049210454124625538443252876463210567627161459299752575689217536532937778285325415228200457673068190895725939830013699513167620909330930664869036677873003829713722326300758536000002546716447298030949901985768106343416527985439189838448181945908273382800435479949667944039897605648961896475844203926406828710510973888840882705189564350938794961161098541802361954033528222417009837564764089151759162239302065570936694350722447099512687464027839034858365537212227432390588885768479630161304329387524258828178946899779668695343798423167261175749106518877765916494870917281472687668523987405918565399349699708132831001193774025446124154297445677298370981716369734629019120415087884515194940192113714507093703386182834033537343005832035200726795479355353802835742215727119783092852291185824777042741101281849256676948985137757433875364978084841700457661798998531621883114749518599816466501304795406958052863472850723657642390731626861654468483162564634569233458435973412618129450383501418411879926191304189897893882450812723590210139809852018573403342249242899586210548617135410306367687489703570256838856744236657045769995941218129403469101730202274133917635157193665267786009883774442269633401897061420245405227312246030800610286819130646023783025574927389367838295344688572516410221955904846951318247767337930999946197064849398024779402544498561291327937937869668031357994659099520894002720973505801111247531138744128507336647770787833592435755344760992172108906743041921193518712096670995478680292258276789566871524317126857048124871498363801628310533763943247120950278903944188392880309567511559184310634563129156142217539771135942865996210225316893202429456401411962943558766207977044980417987685612079126920308970666786472889748102515702661146627111271631220427760862076928546051785665574138192270054620053194658181689473806532124845508765790799749172098881092528373071771151264656810212322312520698529390792537037426121449617402499659134606557318636631398579530661093480904150392439308344937737846622828664993920942589598531205535194712262763491931549061680257869539635860402214814015346193335849959637759343309078237660299163579996942341526343418982897125879216939222257829254016779351120609927137635863382062836482860719536716724145980148936139980976360372450181639874407605142120658534027720126995018699079644943613271349423114958043689984143528627547078968831359588334847680775738834030883737639355538335759767155825969698471742911874940842789567695541931651087253120349531194700177524634643772025248328066479565373524241465488859

theorem joint176465 : recordAt 176465 14171 23310 988 data176465 12637 = true := by decide +kernel

theorem packet176465 : block 176465 14171 23310 988 data176465 = true :=
  @passed 176465 14171 23310 988 data176465 12637 joint176465

theorem stage302929 : Prefix 302929 23310 26129 :=
  count_next (i:=176465) (k:=988) (c:=14171) (d:=23310) (g:=13492) (C:=data176465) (v:=12637)
    (by decide) (by decide) (by decide) stage176465 joint176465

def data302929 : ℕ :=
  55301320202397604173839632377315429962490076717400987831805857684848913091224361452181982710156178524515074445621721488673903099538889978326375725350110908095821817106285705262059959808977641625541325764361821858820419816922253640011859752928243747901321391777624578509634946223182144852770292151510559720478781276765571962185067194285318515018669987022239311063511561868393727418799230189379736774396604199757721065872549188105914988078247370031622641202962702151994503465722989651513310985786323623099392351214571315216592456537348293874908490053844846960915040575933318329669326974090612194968584639665081819185857692134805527973521042572482933257599554311521499067917966772937551143475138323520512122396108532589753484094283285542477832725027397973931021716763946663460231558656825779840065115145318155900692401781751109181526958778780289807186850405548832618092960144547989920256773316494581236981979733073308843209927111474713546626314320276404343477483000598104043039614130904495296583819221637092309544301345122845613742627154452583241632194763617238657811370529579912517832232910584448203227093673297434091187234869547949341703230236318128071720909332658328178004696994311310324875805690091552553479398774434108812745105137594686746215974633319458551124663298535069604329516791399802256029294515665030326818454563812274360906897987863795131200166868825765997196872796332212713263752926212566228542568748048267724084051031664605909735588182980016709684894077620604193412672023335818491041214966812676041439205812872441434633421213630161481381597329909887699567965289651353409219677571508058767634893359431969071138322405672929481909137449814325038357575954799715502444345499709499099089211749561287910479790557574045250088256222001322846837277657958827983124193739127831492134386113383831924631190437193129228552689689521337672491482371313460748791172808397915123431302523704727806034407735996593650253493135176165031802397967347751420103029983353875095671657768010338055954082234810059710598799560783699385978185464053767904626555400798970950789696069028019805322602996917303239871051526839121864558983274001459043864487290278359892379948795126745945828930753288367059965923276044713403125063329656408829567607106655077372115442277386359377928362175547119271909946549935082513489227791881257104230802864631747617724819795867152369193946527828359254618769126104360178369126361713546351662602853429577783601208763065973089338133312666930789223150646012094893627235017240980004084326436147224812687166922510873173520871947060803175297715331257524894099171576848782496940055197835924175344695645237137695590122381607348866367513053291915558926397210465868982406206800785978261875363725688116101925648630162555331613776784043034651950609635612787087136276745719445723584176270903105934

theorem joint302929 : recordAt 302929 23310 32152 988 data302929 11865 = true := by decide +kernel

theorem packet302929 : block 302929 23310 32152 988 data302929 = true :=
  @passed 302929 23310 32152 988 data302929 11865 joint302929

theorem stage429393 : Prefix 429393 32152 37994 :=
  count_next (i:=302929) (k:=988) (c:=23310) (d:=32152) (g:=26129) (C:=data302929) (v:=11865)
    (by decide) (by decide) (by decide) stage302929 joint302929

def data429393 : ℕ :=
  55297523032750208824784868227658014321697519159283256146391930909637024097151670571342914214565332747816053667379886823289784650167135700769864968056751606709400790981425402015107344367990817465694478564306481926603869930873044184427609831687764632938981087127791185314723639605064781759649687115669142285904636910154649190181516339882848770221277270014391645355125140122105655720341172838952789989448030590176034317944744131737840862947283968152263186733722340452004384015511450130234259173994609007685112442555185709249098034643414151846705998732906999528994958405753633329670082461381871128187611660735577748917785910573016447573140291071726444250766261128686792484751815962370048305580206860032229440155821136600510030066878668527652041698906581916722893402195073191251836263584304996166599026882397305424119261476920921112136189530497311454047550747068757309729456040264160578031205791680679470279428655223875051084920080589575476568524269983066072020942001769709598343037333198473717910270761437662083047062931008753029322682724746074903386297228623273883819978866747297096397429439893825409836859810305356705613778647757548065503261172699742540586631159725827387478593905754493148791944612077421142723127378147609968599713270087508532911561053811827936977606846856468554804720527343926874433285786787712625706946531559118125105515337568857342673294326852355966423227464644611874637616904448093389743155965836396794420563003760452184938498551350229557859880733239192296170291489020086303901466342853859502542093690470981596729829381673118794118788890858264300750789394439828135746200001121726793578205222742572136379717310035995854324818750639561746293996319906596179132972477628698021727757445659623029177855071863130741596153763317259462276513239409403042600984328035254231021874959117296266798706931976561229137358448574488669891779666707806199761318441815550308429353259584878234250797437285073771015811437763378465071567766282957700021496793038416335940697326764775026964371180364306792102817469855942290621234594964877634533047174372703330554834483529952903037077644499917327007944202061414332757965353615226143134468961397130297532702075608680363953026015804675975373460246273288723379100346345054336082317780683415812823726217830988440072191921997125929884939641792247064834502667617135558304370445100100702174716108075706062063453863047900936278986294907462815029353234981632163732588198269025804902526599602164802609738446568540212097685276007275075057242894558100582425730190173239115792006691449026175662234031162164865813742671686684291440438975774151492263850586290212666936118238860282584737173308347290120315669733038008975501812440497729869319794738056369336713361655202204103792503263126711761959603682358705263396534448371472039230775703685837270290052172957645848

theorem joint429393 : recordAt 429393 32152 40822 988 data429393 12532 = true := by decide +kernel

theorem packet429393 : block 429393 32152 40822 988 data429393 = true :=
  @passed 429393 32152 40822 988 data429393 12532 joint429393

theorem stage555857 : Prefix 555857 40822 50526 :=
  count_next (i:=429393) (k:=988) (c:=32152) (d:=40822) (g:=37994) (C:=data429393) (v:=12532)
    (by decide) (by decide) (by decide) stage429393 joint429393

def data555857 : ℕ :=
  55300899117271136175589411050450341884023614734841792180714753946346721554440612041723376134638995340864394397138386235683167803082352822234403035659573401466103638385838908380771257239497555253910298232498469060392360756780535194673541405042375077866574105480076587226546726918621059484329254586360875572393288573341771021179258728226053218069664450470068456339028481272963773311092310596600998631949516855465730839445725252703988983832300633303490820413217218534657578039313254592314401649662531476542531687673666403981690011767198571573994843510421448186646939182096744667985077907586766362305477660667023191088984312977613231935552475640219290885130803507814146078599964299943538358560030179107377034840091307871493973060586066786418554637964166732672116885519597405341988066809350903387013476086075275612337860599458206805656821016018574719522211645339500791440654199952135188172425537841984602260922827558003752851181684463014925340080684697575161474906574302648124485730650499472051408488773574741470093809037917026972284044795955999044238511129810741138072809010709360673248368743055749552782710934090773362375294748916122841697231355211457941839985473020345998708385001017748517090997178843268808959686833625352129153944790948638992957816260229705614620603945949848276136113269021453979152374037453526236581778234475494004986386527111857986702415008520333385238877496024394608932849171434373979314191984498811057776126718690679704021439864146634327943960612831451687757951917593825250568314482420116591457432889960392003676334140955038904663453006423657930290746612670363179550225289135125957420839504790120188212765363353623918530009827843406997874989806658126547739754767561578046829949217420770359077632636557009328975394238635248750968191260098740670379244959895163584118131937522138807956011551360665389814844728208307159660692140295896490611375017745513389510008002326708396527138934306830744815841673601173822956477979558724357396802286750934790926107531024407553071794759762619358113474426475807551516275711830901614431958657047600829097223546829067985601613102780290464301952134199331830795995973322185335769679539508924478270714664773608854821260184074766501917653764941117214872467813340343458434258724258106127032587136542098779369361511714618343049167593410482240841096164621084786852681901961264830275731804330040129068173216693860063226039777111700234830376142334927730691553802884810370740234484161268365509623322346143285285210932222062315865850746837583285768186215471788738889571448071510274421616699572447599019252436527502721178191496170023708720374553939727119185878540253010636112089099189220945613141914313651386578752882936055708036744960061089273263942493277756531982451194169688281630196352893417741425573704752153494787162329290113564479073765025684982

theorem joint555857 : recordAt 555857 40822 49353 988 data555857 12056 = true := by decide +kernel

theorem packet555857 : block 555857 40822 49353 988 data555857 = true :=
  @passed 555857 40822 49353 988 data555857 12056 joint555857

theorem stage682321 : Prefix 682321 49353 62582 :=
  count_next (i:=555857) (k:=988) (c:=40822) (d:=49353) (g:=50526) (C:=data555857) (v:=12056)
    (by decide) (by decide) (by decide) stage555857 joint555857

def data682321 : ℕ :=
  55303428925795410126764243435559360878465003182275868668906991631004197037983128275898136960191012586526193713035604373797673755598478966230846812470726614377691770247031945787970207229881922715415055277669661178677822075959715808013114869631854886501222813232582126232286111882238902299264946443738950842542664722443881683233812527436158067476918975040178459228863361503785078185111115369942050115517541403286856224801044923683990941164064424163722714748026934650875464323618738404993990906652308213440714855982350996163425885970675579622640211386860683768032600225686989328865814137731106052264908450874169260726280869367406729009573631548205173162488769473328256869184270477159946111597822739763411363900867276759906251984019613587337915217579603671303226466034241021786338259163099974322370797680650847309203962444477192653776015707139319575670843307335525236188024339419282478954727399369719782660681240602613760651660174863896248442341650812374313578859781979197674614131980850466007747943205876986794296624398266042550261086892069285590539471003382925268179647751986428060726428163842297398448081789140261718786178327124510870567724358622551047357088844694793229127098454654780517206160756597152371307302078198926110958149709937889124873006982285982606193261890531024812671814712915739531578285817928756449956175960023109754837307570348156693736861083025964757249898329645119485752280321818209902632027030499162017667581006846997394610560066629278721069803642682864466377400138588431501011609262565928637284672620691309829839902627264180174461614234646716716745804783940152792708934322908087581645444119423816906808290499512810663003779799882988620829828754561492521658965048718998340649393859892572188624566379487194121655298601027777568220343118760896991333131916688673713135719303273918838799002484953156866011260748683627503535812175389350229156530060128456985114615335641771325478177663473925774287957242548108767466015221375637025286290658362888217047671802407985554715356914239410230788938008898927100631466398027792822867822209521329098396165905398822271613362642481579231471188784748602600853162637301850256206275711018544279717036831074968186298741335578493114880331542545686787616266722614519603408328660183437475469542348419775859225000164801823397646401916309909782358265190356819419130240607159651742561787751784251511135468609425057250905480665167987600310014938488211570941412717741937371425079407301135499320318285117628564458382489455809872617484057959581670085306222735760677155974208881649471507831324415558411463378844377292205389541886061845715007595304550830810839428207851821343770659827022700340218272067497522898472768625878180972845168945530642701182453246075875193066338463804875038072098404804220195301644310770121324102363779772115289705690180392894281

theorem joint682321 : recordAt 682321 49353 57773 988 data682321 12501 = true := by decide +kernel

theorem packet682321 : block 682321 49353 57773 988 data682321 = true :=
  @passed 682321 49353 57773 988 data682321 12501 joint682321

theorem stage808785 : Prefix 808785 57773 75083 :=
  count_next (i:=682321) (k:=988) (c:=49353) (d:=57773) (g:=62582) (C:=data682321) (v:=12501)
    (by decide) (by decide) (by decide) stage682321 joint682321

def data808785 : ℕ :=
  55303010312836980960807983008473677142258017658701673269082218195396035537473544972275926124506047223300567307363236164876384301996751960473070550538323972669838115489484695210550775162040643055079933577377974673693321451178396254520720982152603927661351091447981100059690131693144766932698469158270870610016494985231254779641859642103314260490058254315067260192331792373834718771325921521456960748718850517751107161147692864938972856000577557828109864431788681375582188933508236315317727190297248270346552442635583117045047357924930510418388044469927924304922651362177521051965603722696141211050628563424099058478358882625103215608933716684696474871239978919279050613249814188606676855271790875518394244130664801094413388991262776456957391174352881380771886067809980932407687972529854085668004489722745320036172121545160844901602640520908162791594359788226216485591517584301177793960053530571065548644226657495110102463770951923668017049752836724105519185350546640926633788290825109483418930302671355384408557884139066863217952759979516239206452099649130074699715934233501161291570808800156565010980529289585209256622955951364300960567227050468695637379247858547369730032685652780074688035370119029896667102824370065939431692693652599491603495600622298608828416418004126136375669145343704773448182106672052967942771282174573445665747222260490982693101742171703962503669340497820285808172164602828051251948521087719065696305779412980739010473639130262898143732558692379493106245849038789658064909958734757354949562562593600109289311597096365089150445455868316949643668236643225727923378054303891869722351163750026571825315252345126624625117133328730569392794860150657850011471005409456454073711450885783882335584314780725087811573185207279569115051596531961803784679888002482915567301298686024415486381509117283818650081212451482554808927882791865987528932810732040271990734927408289877587896492450554132974565920681766021053037639674492697286869316560839459183911712546252295285291292765080090669031772024914443790611130016448636927807135194551364021220785255047337103768170218151313409258700791936564228186199780186336390207114255820830457295324408813790769695373365650365877044634041058672148161047609849937036866550763220712879627458805631619015465740013482877946422574467839915274422607666031223126999158842483730162647246938289483541343077257192211296945446580995104971257988235995973645710236499793632309778076033125847259066003871458405982542906172897380552422667633870955637492764419664621795433495505200656847053052782490476431077629670970098979169849497717289223521702081800025003434988293414066111504149265071978585361362711616209284793666963008511989290224597649269170149267528025191592060399214540115312267239323676097839594507075347011098347701817308469076847853508925382701

theorem joint808785 : recordAt 808785 57773 66132 988 data808785 11242 = true := by decide +kernel

theorem packet808785 : block 808785 57773 66132 988 data808785 = true :=
  @passed 808785 57773 66132 988 data808785 11242 joint808785

theorem stage935249 : Prefix 935249 66132 86325 :=
  count_next (i:=808785) (k:=988) (c:=57773) (d:=66132) (g:=75083) (C:=data808785) (v:=11242)
    (by decide) (by decide) (by decide) stage808785 joint808785

def data935249 : ℕ :=
  55300896649984860669493074410025674098204220234563122182447447442643051001875738052604178809622642709582679608291888803538808837722530853175071080663903576850408520410339543989767695053286838254550838099491148609739650868359062382863269387130024251943162393253381978002005460551505019299244744620502100742675394112939190035578957236634301384979369578332162250875995222318364047205395705404605455157075789604691740996328772219476798861899235106556338929708443665213110662508302246578256535964985762567885287559482417122340372231244958819655318515567930999194418855793092263825208983526235830438457479042243834388347814279897532354456574691843161163402943877745544872514297254125727559015782215663892025400506724589743829237508788153073546157142657982744642439548645004961173947589616437990768743667815386074887588018090190372304453241512822153266977748537694228260754254774827900424123192641011653282608185462512356941637024492761051596211755275102024424498499427751225578469554513840452331787350415285044631127753339704839053065396566537389258467698631812388129703241212052748341056758250790566677959300311427386895065192142313451295364150190154429063986992391484129234693778735943885521688603159741120427487643009322879579398204815303353680029140531241421157331699416665596737727332522990424832356793807827736517666743214158532633733747110772538638971875263410400426526568131511935173465985714736077042726671523931587362761267700336229812807280469590870363388792673394144921582158097878430330487749853473445585374495048949673060110036001489430874708416868394775814054854846273201732371962436822633709473305355009912732833594914447219603338353276954685801820712647785009098847511302800666513923837404924312954253501915730050925567455968946153487281629407318656341340883463413622754552871367795293185753661835983711612401853299758168780135978913925201482596659383565817749906377527120829865294476112738994006799726652859980544140720371221745550993778011384961592458657457756016954624786999721496564750459224882138907902569552536105966420027526779342351664022970245953018931849411798390296553503679360757970235368936512301860782014544478531772031330284451126210876232141623788097328488926269711375140943344519006539758592530027112590487986939450697114820567965322408605585204841803641449752713576337685882498837264712022866666458845533737650393981265903582805165924857526643023357167685746335661758419971840125960164738196577921203396120002167466414872594428845356262517748102831517484568816817485524112748931636320354893771403935576634213278646532205981434363623538062360004443082962648466546757159265471932307849719931939401853636199205206837363034807763811813941850888520493883709106242464003679390648795537046403798835202426506669021462707356397909521644758133252056190460107144748400852

theorem joint935249 : recordAt 935249 66132 74469 988 data935249 11047 = true := by decide +kernel

theorem packet935249 : block 935249 66132 74469 988 data935249 = true :=
  @passed 935249 66132 74469 988 data935249 11047 joint935249

theorem stage1061713 : Prefix 1061713 74469 97372 :=
  count_next (i:=935249) (k:=988) (c:=66132) (d:=74469) (g:=86325) (C:=data935249) (v:=11047)
    (by decide) (by decide) (by decide) stage935249 joint935249

def data1061713 : ℕ :=
  55302588403644071155262088649197280102757686497517202563722103606395864394604399838537562253824897676689615105806475871387744182021793099272642005093544119926828257478189377029037220427292890411137565091089874247074217689446053012589058970215042187603194903849695944248179545566860370867537351308394422351810879334791360504189110301564302688659955244656246155283504121688599329718490246721027789181765790148538122940181088181625078994649120207131258677891964867851655420326042319437145018464394024588544496349249481531379569561217136250734049170512016587133103097282820557688729202671926354976195506443416021803331236015764098219982007471434455951140544695673768483662675119157450197429900050227836231282936984106012446929801880730087776739392693174220515838578906579670082042500993993909788526207229463956584825943084358924781022421669875742205816231086665148448323806981920354543963445985059234408258028745381696193902552606987864581731935662248540690818637346051784033473725193990636902136193634399459709147868892210889401076206947450599974175019024648586517627432521927901662154513155295435004924463056647350192786721792483829660104776338798941032400042597080011741207502528760319883200325654232090950500995723757930441225473189658242438740811764848194258426181441363581802077005652698652976662963913867339914110267659040540148370823864403946125255764476957985543607104545825536659817244518432859366284131047079597989886289545638094724054535824620248411096301088198837276240491524252625703687075693946136634943952340083453491266699133297342320268690980642218830819251545593540499763761925563646775896255668835124193805152597390794236000172211117357417589564180701523150775051652134121185734529026698399920349141927812556339136312454903672324862214606852000512568504687795462433729526912354258659919379433229151827655971625357729866480248560827657327898365540649150990484686188497331769276851779392583535491688470685356634999877351533323689079617081186564724117623652701677466223321413284655342444616495386072723795670535573241082294396656639633528866786135265376377765844630089005679609899487319969795942736985321177550759618219675136259049662018216365612676756482571795061478488132059557746191957390812436659591827076961935846316243847028308358705860729556641071245835269862957422654394382497778154708406534279626025814477244001643755889536594742015241167983298765680472745598441890059200911935789703886775362553930524876534163777102701287861225956448808944515738533270551814114777769415511239728011461841705690754292997603071930734721807170330179090818071786790587009066404969093515962130293845447448300388692520470093981867863822674428007777511197945154800378390757514862911689515555019383526417924113625905434822065940470642535225404995141807715359778632277905032388837290640744805

theorem joint1061713 : recordAt 1061713 74469 82580 988 data1061713 10842 = true := by decide +kernel

theorem packet1061713 : block 1061713 74469 82580 988 data1061713 = true :=
  @passed 1061713 74469 82580 988 data1061713 10842 joint1061713

theorem stage1188177 : Prefix 1188177 82580 108214 :=
  count_next (i:=1061713) (k:=988) (c:=74469) (d:=82580) (g:=97372) (C:=data1061713) (v:=10842)
    (by decide) (by decide) (by decide) stage1061713 joint1061713

def data1188177 : ℕ :=
  55299638345281928560348474786785870681685637283739510777270404948187810001969680331118315923814345206201778480425117520715284691993345799084979653652935840779554397347794179856702850486745453243107031506297670707781996013044224700675008251103885655226611331538345935125062014092706970245339873053073176497495862874200926923076117438148359995027091690110271451422681246154119399384344438956311488496328655151385758714425059918931317333294467185387512922066430259537267028659000202998156942867387531572884650388000471381621779458534815617421682492504097324932857387720691723165739949478540746673609481335626353023811146103319312233927134413205125907528877187191650722661574402333981050666508983860754470797145486245003965233788607688934587379254062130068559782340677136206576589987528651993672242225983223287106049460431950183247458511754913050442719671700151532506030097850328307617598755460646300706636032993223085702546263165659370642644294326139786920029226373110439683919143844377130103998892178729082294118787079576950616800725091419750109519134130756243728394156573927824043638469448698823467803897234432215798462113413887060834740406668401180567188116787398656284336320312801736845853349042007279136125820226887017771794647505843044218624779699569787246588722332989961672195819903775257988560137927520937283780707875126349235243664949849188544482651521753620716757325032445255800073819945302533476903585342280119720560244624508037311888528137419459467053831711249965081613897319818491190898000049274735955495559881940527681389902873003120511181267990340222542376249689182367257413797660162755689322492638379567242835881799438813442876197316372832034443630748207678564647754785367960642708003626324169924371723602610398267020910476669919843444682037531609933684140869576650143365887612935881322630906805403070772183612619388655052679786366879299208271039669527567860789189454139791482153573169508629831519703718615370378009528593953695708643908976577226149729458214765469598903965918962965010769849585902756941325452728702941725691202863530299923320723493260398768454254858797455922861090304573879580545773539475051980495372624683470098185924575316283261000919112884856742029899329993091560926395016335757487326916695006509970077242746619699701018895815868767878372506906379488002276223197114093671349698585018003336939262969338641996559359966762550352879256105543611409505144061927640008574719728891267706181741066633788854001490281454183248603520860240531293779795036032086926686592974146357895474745401390881019642795021409537880460335166049877984766061305787311358483378713590524539615078054735729733755987427000089470546528518042060039924934876056299096848901227015650465436355663276109212121377960782310299544031981902533985980544112025404124686101685585168838348699242587046164

theorem joint1188177 : recordAt 1188177 82580 90772 988 data1188177 11111 = true := by decide +kernel

theorem packet1188177 : block 1188177 82580 90772 988 data1188177 = true :=
  @passed 1188177 82580 90772 988 data1188177 11111 joint1188177

theorem stage1314641 : Prefix 1314641 90772 119325 :=
  count_next (i:=1188177) (k:=988) (c:=82580) (d:=90772) (g:=108214) (C:=data1188177) (v:=11111)
    (by decide) (by decide) (by decide) stage1188177 joint1188177

def data1314641 : ℕ :=
  55300058604738761068955379665959205964561216489127509697565484837685666539597376434318416779203068837973231447971321944339369643377632515152106817983133423689295202803834011234843850879178865768925324326533626767556715698641423082380574871843396749718464810256821172482135596030609036532182886846659821969310238826791343628194144513193285952800956182919752847137535240015296300306352211068241993211880589121615622484356449800985724841921742935717640698286090343867065189531103681537983977083750355740251538418953245867051399058660911194181228030623808301438703346024535108977406181863353654618350558272007795674544053057519945004889192714659497373900286041225616356805864175033076653299156216336103851620130547248304866067810462520731067437147875788984705184535667617899027009059874071148849228158229798267006674818517655562440070428975518858499653548348448778748323141437284797926565422126497812993695736194877036823251899142012923264489478454678648200214677373450748857433299156370450420688788326871346634180723636510883135055181659753896228732821685384466287265725056720137392313450325292622160935740570457616903044841782344814476150917977617900483727911322399468961377392681185379012047603860958251974454371768517562712007971219383229245758860228399911255460373637307690452302872839556139852336568803252292528391015756653150364189254809967565298484259004746564670977857855135818182247450618320454399681559012705933369454015365435443577546858067431890319819782875675848448563106106631891652164452959708432569289716834110162325935233478388755627890067384398595883824349234289244982927967653758374556810134526099075567472863874487962191473651045485105889982391360921584040831197858421214633799027759741747643212351427560560984710520468873879879570315507261053109534691139301808913211232464033831251941185406560116842708658739409580913297709761621407475679676733342310575169101095183094989966287973343833616955271091348917513217960103143879046642489999290763013961151390188271890542494970027136737144997454820891913574205428400448539194363200945167414868141958645075303472165470317606924080475944418370472082544723186078113307399500692287816490247031761323199923976444342105412760012038166279568017385625520924563831661515060914920447946374271632259468997568203953054443230890285668699215635351020208316187128476697216829213576912563422582314866646633498778004224281148362848924433505739323081863727058707167469642749901868431981619732117628771116773992211042379261568969399635056795889795724965195635673304593381667257349529631151366076985464294144196427923487003181632085107749170128176207733326332680815074251612371053430655870867199818959579569362958806576151236512337644989224643967751306583821360692158619931028488294794386433467951033629690084311992643989520844996352958792232689940

theorem joint1314641 : recordAt 1314641 90772 98917 988 data1314641 11020 = true := by decide +kernel

theorem packet1314641 : block 1314641 90772 98917 988 data1314641 = true :=
  @passed 1314641 90772 98917 988 data1314641 11020 joint1314641

theorem stage1441105 : Prefix 1441105 98917 130345 :=
  count_next (i:=1314641) (k:=988) (c:=90772) (d:=98917) (g:=119325) (C:=data1314641) (v:=11020)
    (by decide) (by decide) (by decide) stage1314641 joint1314641

def data1441105 : ℕ :=
  55299637519653139667651545208478330574691307434703247291861021378587982418341850056161688615592409056885429687437823073614721565444275456908916788892685816818241123733949956008514149072016297103902546227174213717175387341168319584848033246714666804832316273364753123165102763139798199665002140725693513122731253794396663238025714009774975607131837984971362744986848241235487054483971505864121942686506043413736028244981027048496256376805300006869375723810262986372765852479712496787401741309028960472361148703793467599182575138577690995738658470098701920368248409558283111252509135333557748366986064966325041761662593686629837909751267658903730880154995429466797367622178172769460632893416355452719392511936355183486648583487142371374554669641618919464736246357828247888018907852982090947076445989760992823234026604416588907762742955528750062210041190117219938779649418222474316286379544619033531373681893938341367894019557928248380492068993238164393778197236316693709110099864132150755635642787841640259391084568282894672948553371876825511931786836602184189023639150372660332304418344178390566296337159465800320640935194432178137651267381360654616184736002845374224657052244041844817766672454136060171918240336290916747672850224910740572696398617904726663168037566463972632723644932772900148331986412369518763785621058202722404985109896004510630065537138949661839550231136947410583317282916040002466255033581757859329134439409998612284286610505764320557896355987422978333246329053148729903239605162626666783135583806480030293171534350066579778723854563099080166311945584525537473561823190563603744261935549417165760856580471990747792484371281136872034836433681392888355484849722281355817033174093241378834751836149662806161326645886924860362273164467685608506568115783894120929378437389737281083751867540520806240388767208460532367434720035574568177660255548659968132569258354195066856736562912130727886843450606128220358012271072331964392325128511492070059463258013449601652821774707772731432100219763285075438866824703813137702680027077332888674193754003948141148705380441887320618316283521506555950746343763495791324208920917742890223493772865066777935222552379846910934182943384784158445518706155236320440996453481679310568431002649082670067457913753955655493353010856865363200682629486199798828565497945408074367793006097191359685720656540889611450549937334954946464251197360561239311159551279617158095269923885140236216558807190822597818512923165644770097747567218534709756071533226526732208205141239714069095918628911559841173648578166489790025923530835310152574712400775032005081783239127966907205528214629768264524714322036448422229196955374452496324367617757008008155766698513620154823380362175489133763349104530845633380471741062287842538107884654005565506096013372521830252773

theorem joint1441105 : recordAt 1441105 98917 106955 988 data1441105 11129 = true := by decide +kernel

theorem packet1441105 : block 1441105 98917 106955 988 data1441105 = true :=
  @passed 1441105 98917 106955 988 data1441105 11129 joint1441105

theorem stage1567569 : Prefix 1567569 106955 141474 :=
  count_next (i:=1441105) (k:=988) (c:=98917) (d:=106955) (g:=130345) (C:=data1441105) (v:=11129)
    (by decide) (by decide) (by decide) stage1441105 joint1441105

def data1567569 : ℕ :=
  55297949873284215113004268344684132024026934583982426142987236886537453368452398722341848032757951090889729429858997180330355813465258617915443789853990865093568488408575967068583616485799685820812951201965664479174627142537038730110561445225570662082996639679912573569872112312422510832067129466485982983708050959976562806750466325140840807059088102467071663899971146845563874087890776202984959900874294171534370639049622741297396015660931175509604181634342844938466667792178609895080512857091225603195949215492110665240979541880617297341920770104096644290744504656604738861578872517512728217197819607559631596868781385870329679431274081340897309655730760592137332978837649998517601861138305099194942299858714453833833785362643473057112492827383401611078753564659083895882417676811549268278419996456323443363661915490783571781603273720669086998369964504360153386202649168780099925295814241240951667083817408828387374533941400745966082594446196535119088971915640327119794662907897166315530072917856170074703028476382578580835047327769646214725076860139516408473735375953703580016633642988826999807928028605949213190623474859750199066831471587041194318492377134329826868265515037032309563914349127778943828478897450829876954249298255690800450104286927474708326433391478395093340067610988383876692961949240459295784758574871008842716250607230281436055300669400371922272290430153742442485169499499227448700496382151763689019395276182764392149561178166573998159034452620827945756485137382633092587972464856480685994667583212340773622817522994929644656774644918849036654474558469164416986074016000385712189479949054760275553554670902452356283195487112565642960663603253652196121526217611618988265837013861308856694373292652867277197118303204234009678409241676941498804900694549068521986460111469009010538124701511957816222542613141290732417756706579898877919410181099123082018187501403630581462608825400881841981164565295432765385733314390144402759294567409247843570413478301021763814123344784145364653744744365050390937908197210564625991352423904808009874686332636701130680035905071020138962893346734286074086050179984164422352633605822639297418714156402619153413930887992309642797992765945990730893168746942662476975971927202986079979416737580786883158069283064345283056287516909688972768973062988181081791440152189603369617013223803636038098052523076843302923087790311183834575346097201644890532182212857407255903144336627650049385433489810344805829979236961592357752900037807027849746809325712305825736404240933935616994340804998424554595189799624422816743884353420916017562211798522435847825354795144247939735872451871317598982534422230934523743855046887030822516016400516829164486149763018877782859190080293184708415757962351837462529745311663111227066948803872660332082101508363592507467

theorem joint1567569 : recordAt 1567569 106955 115044 988 data1567569 10518 = true := by decide +kernel

theorem packet1567569 : block 1567569 106955 115044 988 data1567569 = true :=
  @passed 1567569 106955 115044 988 data1567569 10518 joint1567569

theorem stage1694033 : Prefix 1694033 115044 151992 :=
  count_next (i:=1567569) (k:=988) (c:=106955) (d:=115044) (g:=141474) (C:=data1567569) (v:=10518)
    (by decide) (by decide) (by decide) stage1567569 joint1567569

def data1694033 : ℕ :=
  55299218905016098738355710100690260410018587969341309997602651536107387499474305284872584152504926818518743598566328499708820815272837734805558969224782542920411987627032203567681233757527325629238406369324105680858337167781627306469910676294486963583814508658960135897156214474959252706256048136852932081887326626860388427349169133892521379045568422745221449542743682400722417606532429859422265345098043766465585833269320173347623467938512184153177830832926076970609537494072714190163578678348881204851092881866520960736310825715978824866781022169103767455601587420820507195991734084191617259197851553919340261286072836684711760130760902067658228588425093877502641593685012766824462652060183228409456449160117237224179249970380132610238294554591387825604766767281908668018180893990561162873967868333364213517667996421843415834027987639184134743274390491663489006998281739181048982640880247252275379978145748407972901359288143941531628675904226670022786845060013962142256850574935665168846022621977127049550599274627494307763660415285168903759877541568458700770342393999228197390534427525191041497120362833307531877505795497847991810046793015390674871006972389003083225017709423586180525804356973503623467958423305968530134550677974470545586458922590579237350417880090447253054904422651907522922000685908274746507578968785595485121256236615121349933376137006635026774639396275163120591632013394071020253833154491360461345492948512195382858443532059732335553706321205184295237543463809795061499728409950614502990626880153601679657191769505663797030322296516971047689603472020140521654428188905512644038287162792768939844793829245570458887854970780674110710341954186258669958555092835242381155393831369443418137596337809598983918507498864253373787341500527067090280439981084900013662510001071016593358704385052774999831582955136313846260721856034353526857240243644504090877563843538670996675529059670342172122840771793506884042585592830297476636590009084979467441190760971758284111326103236346442152828232433752374963680952086008713197895061384937563568578194543598095504888523508353794910242555462340770896846962996976559650491755878055324745256303905369925894623723934342406931290214493220177502177557884547657900400530318074432354626833528218889748812949845179454635636482828791893711765175478850049901959387076344646021891855032794650389296508231743487060184849077018423936704525764835646798645530377961845366783774606254497625554468808323688264992002519599065088265808101690026290880230664456931997781156871622898879944875627506262649814690884648567681296799855843861264692089153299432467631655769458933832662689778955560239963943751340986292356755695831078232645204447068461103329323708936171117124312223379546237697925133168164677831730156709000994029165491039859626017100149979987940

theorem joint1694033 : recordAt 1694033 115044 123006 988 data1694033 11203 = true := by decide +kernel

theorem packet1694033 : block 1694033 115044 123006 988 data1694033 = true :=
  @passed 1694033 115044 123006 988 data1694033 11203 joint1694033

theorem stage1820497 : Prefix 1820497 123006 163195 :=
  count_next (i:=1694033) (k:=988) (c:=115044) (d:=123006) (g:=151992) (C:=data1694033) (v:=11203)
    (by decide) (by decide) (by decide) stage1694033 joint1694033

def data1820497 : ℕ :=
  55304271918530596555911329409866195564213687568799933056816934256143169195255620708955822880751639442487702795093896423437646907447892182895100580519923920894766853115078425374629649034054548025952191996948722829866968502269995607200008312642189442459709928676972390783369176671022305056048735889970800731395571655470698803908451756291960362786982430193426034165911484283814391080908386501864081645243091617404908308098194735039502928380628043906663323258678867043647850824942849068689656938774981232594420661204965414464787822745822291763639072663738010879004175765567706878429712224240711484434689646761333814059530245851588956804213632104732793241045667117973858171378267762862167448238630138035581914154347848293661795876566570238986229912614697697498616832144828285890069951295081194937204752159977132925704273955392598562458904242957358777808931669821130659622063266525781004934271168589073190192036632867645995205994308434977208162192225972475405791416969481164310989760965844742995641242228016442044062805035169812080639111120312516813918274859294474681340489582261041481913337396063521752979302493868407001960430479323915744667501971977136834007296020364869494014729170236811536288771020173823938098108112197258795074127587107387513953223496576170245149544260287809729019812252933050015799742974635341870681074217090174969727399909092201630328929201243270275419118143587492230194667952770746101057922738539795361082762210358864400381482717436705003591485481508751656573786047703058036286981548009133206510898228584367975411552314224609343179289815657001982774774113398642996641750492562377530291186797799657441041096528233052131034124099502170740484337774920373431559130499168040585291666897119005185456004651093494143437685012634577647130272688057036683526035357083452247068707212392493618779272096290313605185982453975160195325806438898871899774207919404215579748449734285891723254764356258843931305671211163147949624601927310356282757683792171310758613091131920378730781238384747560904446067842085112516342572501974568041209769137618519257672839838763985094128186450458692228877497681483627998970845532727492195547316788502246386593561364297704357660906908525739909207049375844373330848841847362146962125785340597421392224622023232124856941869530251937125963467175068003925116985723910942211787405785806314121441553500037343681054179599546828159202620851725000492737816356833877483642122401428024081828590847124543152724204777729549838705731341135463711702512909154523328217532343698938126301706914193879233949037741668930448648234621045426960378822978937382181119031983654440755236224243460087773621144169011894492912123215013676668198706970947024911562601130838078796365188248890886783330221214554833625503042526098889920644839040107536848646281019461810028386031372357197566

theorem joint1820497 : recordAt 1820497 123006 130901 988 data1820497 10627 = true := by decide +kernel

theorem packet1820497 : block 1820497 123006 130901 988 data1820497 = true :=
  @passed 1820497 123006 130901 988 data1820497 10627 joint1820497

theorem stage1946961 : Prefix 1946961 130901 173822 :=
  count_next (i:=1820497) (k:=988) (c:=123006) (d:=130901) (g:=163195) (C:=data1820497) (v:=10627)
    (by decide) (by decide) (by decide) stage1820497 joint1820497

def data1946961 : ℕ :=
  55300896643546976242182088575852625964965314230183368151753223563228027811142500109704790018891695412865847965647222741712015807661975996605559841329099695464612755799512161446329745867194620923825310077307210801979004710785379817623721961142340268958797159355240677411795620440642519139922857065434726236730073470187178476345804318984110051188519923267940380547494516688090820502673768975521940965234417519974213530548331027459737079620812240382578184435143813037665999950879281203407885002191405354213966382132059252945429666789132335673112970575776183691567382805470219523879236794331622266896358963587310892847960337827552894562969184796321198407579115989905668977911129252595020808934824943088722773015851577543993963004889454886141326999227826128246763274027881307139349782655292724619320125828270485408320711222886766664301876723720240086889077796533912263270054395804755512873852498239579784591419761207122530658374528010176268165311767548723686207039432556770287258840733961995419123419779805460113591256072748701334765962500133224147662725147901356364408885334267720307318427432373027065410578788810282855796521315815693475445483899755734582320097087705387497094548285171399930527176827752253844771897687693789239921384253541957112681707381031379647595322673702138519957887766077635497085493756973660742338754735762720158622203451936247467994143045898916969987330076882976663853894925018824054635412409701036211987321936357626464314142257752509482642514105718784677133020640765386777992004296090298202681579084872376365942435059902187938792471088971421978844047724154336969396706191268107753545231499128746891291178814684033114484291697070513445904785211405354954345089196648054472645903505544257603661455891189480897006371103468122446586131201968563979376423190081533489823914346957268586501585170099171108869384371995080448321795912258793756105021804534031658779557980675413905585960903905119564032086087729617037296981353467644305159152175820079988380765991873288025426604708096083874048115845059377124174139671713618511508041127219304515420913867200080011768682757509314015917281443388141567707922827255448472687670774372498193703895094417334054699492349591805601277737051679211711088243242876874690581046173834666832226768229346479221238822853718735265336280748559926104274469794484438906112874986909062614355452727449509069482347341158964878980646590615719406830396931589029557260885858766569430882881180115919978520295162094099708961707317041870791466508200069898140719495805358209857744788251019051695941988262462762174737495775345860188764733284232055402476609822201562350026831548617065140526879449876052344262515297337586504659961768402136305903417489243888150258065489706058707840265269678179250262872148307152071659921028305557781402385536632600184212405470652136917

theorem joint1946961 : recordAt 1946961 130901 138781 988 data1946961 11134 = true := by decide +kernel

theorem packet1946961 : block 1946961 130901 138781 988 data1946961 = true :=
  @passed 1946961 130901 138781 988 data1946961 11134 joint1946961

theorem stage2073425 : Prefix 2073425 138781 184956 :=
  count_next (i:=1946961) (k:=988) (c:=130901) (d:=138781) (g:=173822) (C:=data1946961) (v:=11134)
    (by decide) (by decide) (by decide) stage1946961 joint1946961

def data2073425 : ℕ :=
  55298790403520616011909325877002240088054965016123973207348077665361619747326598621574018109277232117122228273608300971427535572708934452236644987124302387397691394043149127218094040922342658813587365388264818115709376275258618886988549589843969444830587838380138945675808392537110214829934389512470763383978678279719465477852223446003832183690749114342415906325553059675070569088468667840274945558512363804677878628590705713557073212115138122448647469495832235998650419227188412242896689782945090668746694857822246271809680633731474990160040183840564247914497927407575579453547741314482143095769115087009902079767741228389963273157415638562876651636509443823973494398107354182354036357113688464697430907199069053432140613191104851306428578775159488814879799865078621782812927047573039542858768862662808695551803283097468179305080924145056027818488072572736403287162582606406409141023614430375298221885797914833008112686537410848726396414049265842544459840256373022122286373174039394879099743075930308342743324709228742485028286558088078192691687088965319910598525487920495897066972419225146540208923072211323150837786611207887801822768720568507739268945995537116231971327615356487081350398192200991154087270710035571067731530536421136538919141240915226244295424413922673892170895933477809193451297964194010148462404770144893590164219586375619667415256561542337035045342837256784360379698082790398213984328506920451681611541235497345485997588069273177700027797796219182221412000608915255423243996737562115826746718630212075718981579876936486939889846819438738525540369896174630903998062661134025445495598073965422214561619837697763800823154988485558213101456065137798275912172319911782015543477768391376862728418858076220287070521256378082554341177120776491444825873168772588917358759729407946048977644782534193740405762756296471517387742345067499221772035341852072369976428724033168060781486798248256847981654690946500257551368389926067127499005982439418074161210374034009241773060672999592471180211248724501538141417102875166243748973683251357842842754027558536771399689680046258851221606940764026074833500194959577764782166454031287525482004635971594622803970775147722778749242720638626211183227530152584547071831118378924220134883838088033009688981204308271932749085844232857002851010215247807245925299510302695266153876693525239774863287571003760169087164361516419170588453994965300886142370786611229485653961439407734080738953170867864261148403850672199898993701000042124913559762970212209318168429253847862270446073954456490821498326382876549954386759901584042593978826880699917865448218047686388701540419627120021870845471646985532348008359329643368480173807632053909768966023414170118995707213484611491243246727466362264984513642151496721590201714483655879683319538402322525854877

theorem joint2073425 : recordAt 2073425 138781 146666 988 data2073425 10280 = true := by decide +kernel

theorem packet2073425 : block 2073425 138781 146666 988 data2073425 = true :=
  @passed 2073425 138781 146666 988 data2073425 10280 joint2073425

theorem stage2199889 : Prefix 2199889 146666 195236 :=
  count_next (i:=2073425) (k:=988) (c:=138781) (d:=146666) (g:=184956) (C:=data2073425) (v:=10280)
    (by decide) (by decide) (by decide) stage2073425 joint2073425

def data2199889 : ℕ :=
  55303853303902948954164228855405426792079902711565027842476676993311014972361123146478779839467738344754904672052400269581999952342528100186054349788331936280667515481802444253843637523502384176175302137223800944166635107895733568164686285558105607912337988936380534152322634453661106442476447576543631544182524375657238807200256332376642924469748596099370458845980515117133121568705801781990707329634338199872558377434560783080836476029107560624843923077805990078325090140405463914957838312922147875148163229471694313852985768493316292225009499441837813694618970865201352939548206003550970077536839080161881805523467210718751433906453509904177599837967366652165266450174647814384199837513235554100330331413483193031173398055937590029581207929372041296965319874318845041077406919129963577211804998171895121270663227950416593804774339708723931677481384134321753427885863479462015118722891138834749779523401431064059803367696539851457688583339792542359251886887567619951690710560413526016696333073619582667027119313595180670532001198827424417007411771091400867981279274426633990510137794781820349015354120753170144882339383534055137940623243366100776528170800671741413774043093340059087770497892334319333997427724132311360300622146737270572549788757804601933666160629518949727611951257607933997124629503110102356167689668243127090588537797596906480663737370141353621016746092494477210296009912220258479987988344416268992851975755223749877061328763334179210837098793335854943806235243040338996010113545783721023227134246409519826286248179590272416391093854122754802085946971977369775993441106152178698664776192154015731150777486911419865559647360760325458591335186475825545544886937349975317186518916043646925608537636888594844526078422784992342335227265794347489967323057135250760893177151529159899977913222576372926039263423887373759830173695365011519868739291135444291303362955817731787429116956723335389147842484509919812641309818256133077160191299503142789934954591678521378173516766908408976921854921204300378232370144769717624926250355758296781759914396957218116197444079208102249253966876818443290163500137867496211036098057208853439172497020395986510573911842750843335251888575167231529181632441777783451874698320406154414209494326515568451379741960653550237980073929879409368576744595758773003597990151784640801211742837841263866021424401951633439474496706195851041252187437209596631778435155295110822848275296623739258146081727521175820318187531746365086474840953253147693299195334301110632177358388712742645161512551499858594470714576996280240899498806457312284759956403126608541981057745373948908624766376722625724380150574078688708222154331203314970245165181910429232649972033950851030618654617921430284058299567248287994155163736143429031263414767481860447762772083763072613226

theorem joint2199889 : recordAt 2199889 146666 154589 988 data2199889 10714 = true := by decide +kernel

theorem packet2199889 : block 2199889 146666 154589 988 data2199889 = true :=
  @passed 2199889 146666 154589 988 data2199889 10714 joint2199889

theorem stage2326353 : Prefix 2326353 154589 205950 :=
  count_next (i:=2199889) (k:=988) (c:=146666) (d:=154589) (g:=195236) (C:=data2199889) (v:=10714)
    (by decide) (by decide) (by decide) stage2199889 joint2199889

def data2326353 : ℕ :=
  55301317727082910589327220548688062877566806967737444545904247336788380477294840897567524763866372950901370446142208196779020901086867248230344362602018710755163250567969264923176280323234191894097603183643388314519220230680178939037063676366504746268817345668602492739711130722425822241772454258231224132340035607742798710999786002438032454751757061392622971019034172468130980009596165359609156036214975885235749846716490613157818050737838029721235513123160371507516474432940284494144734610251908279334850562308090700398673890779090086888420785510920299109554892887505031129292206378829007561327233989522806343132094733130759591204275862633578258291398885097762354482330420160581599510547404049229797613784413603011971978688114100217805379305447312583278284131827619191043607001552648632563690555591409453638019051512119624715036640113762924300946004583634227204055221331335854031720359201450098340305630380432482198662205446179598299084731541442178206461578073844764206106230084351113988467686974341753827341356935594182787765132551824169661555913175143132741233331881466817598493620316811693095035352772160438047423077432621877181718643470389217837273902619432447030215529104165484202202542994128737851574209712668453493726928407355951448057927609725362682060668792863740079551066477096054043932474057040940975033508781653158481174814526829956003577821369776498951714595376199841312725193067422442210516951208626125236767663550271205135725202508345367341349912117583437416611477304156779089770096904103175003971708799930732153723482424821128984809675982407486961041960511503672431278756387421552285584497332224245276538891247248746095850699693200019447716326137995406867960049407429609403007303235766967889787761296886282689062710719234487552296370608013419813888657797883084993426696634066176070112700876302432631510254973271811799390514642443064827818430587443057395371878068744075135164036429407049692279880521470963054257909789022195857042582555862581093090304365246911977621989147701306795112504369961134326231036959252548025862682703409807653058138163813909806535952510720005077317483615876832845573295678697404963887945559676445030510399134180235480864755293023415273055503386943777525918700604267408692713892964343024890137398253602146315359999316659907088325500247895772096839300470465556193198017029319531557428264696460856766800081453397123337802762810079074048098213034647031700292936305503153608477857500991336795299944462121033143501027761970030627826468082879196365261216266784163956367595840411347903995977499452301991224651608381215613079968973734782223811923448386377040190682973492388925615296877767205874613565093986670424533225816980994184335299132440656708267075670605864101044086037606102753390533967540332611115098001866975908183336745138620207266805655625947741

theorem joint2326353 : recordAt 2326353 154589 162481 988 data2326353 9880 = true := by decide +kernel

theorem packet2326353 : block 2326353 154589 162481 988 data2326353 = true :=
  @passed 2326353 154589 162481 988 data2326353 9880 joint2326353

theorem stage2452817 : Prefix 2452817 162481 215830 :=
  count_next (i:=2326353) (k:=988) (c:=154589) (d:=162481) (g:=205950) (C:=data2326353) (v:=9880)
    (by decide) (by decide) (by decide) stage2326353 joint2326353

def data2452817 : ℕ :=
  55300482152376551633177598587674671880946188333758070827753679359206796823292315156296635230849798710770911314947986774521459688739113630755536885642592573768576705388243438511595845574371245294138225153798566522618818606865061448867403948259322792989632706324030875221980260530798267183160338069925937642397247315607957573526414630566062494762347035605542928097497509772190066492019998938728756081837022129140639809842724967709861955143379869832481293249092457729521211444959974693873138519186160228511236614580721918168817012518394906191534649610150846423199883972598778451428910448819511856323734154463234479477032517997561522801314375005159415966280047366242297996138873614792769859107930383113559238792063554121761778002139977033562718377392666092158378513681584763139213076817234664396618154097469780459143702671222475610760369309656375490881399334745006172402075881525671365900628735557247665509025137425228912321007350335164404935608525636110470789573237686895769237003831769499182364583085695392301613677882250473349154793869005559788463357904826463059539855739087264484960227576954657744346570482659913990957418854178847616152726852342585543497614246298112167461831253490087627542730430405065969228000012667430279210130866255911137923038199757142577737877574209568516670591544677479778403534446836058836508464755846105172784368179869360055151082479377858988611030674897844079539432568982326653296000361924557965473123682348938331911310845870542397562136713590649818243449179369145953287214463007570770081183029443450273321325216034609813707178531010003216548944589566418810658138675805593975438963877046882298213126877487110634765427258943440250928725827317221331685691676533432073742430938815820222956180607812868385634713675420859285029179107009420077911268744511571631847822951877839658217825124280463423594554243399021720690822177192988660001088268141373432487755370688422717766326609499059734719577338793743532015591276317522995734253999444903524677956287978088932358258834436272894572362623430535919781730153490806652592625411979034054969254832438840588647809566488641648739809289774747046416009252319820807388186883993932280175858424464457907536023190619589737071388977518377521285723870150009676928438970825248502291947558024000396254702093345634774586370892118048815467782034837354336810536495750061830927835476546456560822312867530606435485636222901506933298861897008438464674624458414813472193780933897554449605274609937969599869182166828447251051963992506866922607838095395998767999307520855391085775550634192032353407717504207711499218071713349408548918483205313133404605147287083291334548966295907745118571005447702999021340117745508122632746408266220479171783443893365593976143701352497701212783650559249255507664680226955579455244527171786071386922051850318543153

theorem joint2452817 : recordAt 2452817 162481 170289 988 data2452817 10508 = true := by decide +kernel

theorem packet2452817 : block 2452817 162481 170289 988 data2452817 = true :=
  @passed 2452817 162481 170289 988 data2452817 10508 joint2452817

theorem stage2579281 : Prefix 2579281 170289 226338 :=
  count_next (i:=2452817) (k:=988) (c:=162481) (d:=170289) (g:=215830) (C:=data2452817) (v:=10508)
    (by decide) (by decide) (by decide) stage2452817 joint2452817

def data2579281 : ℕ :=
  55300058585431572783774435383733100796064021513708428958291331198278186802967284325571524289826032407488749050817158578989197300130589237908119577360216984102734838314246877364896798704831962698020240865633510324058345912523801128153232209514089160106944535398481717540600265716733214422766053338768637388424900843684591715162097839710299092607416004988399938934892764941279323004954959527975108181590554220477067309685638983292964665631438509431917548886003284682343411500757843800976345010079406134955089621965857962427769214638663245651148458245925778606400401111732465460062634065846136943403692075439803880859966800396020701254595386041937069785422827529881250528097739638808279418431370394345566823139697130146573157036868788344531870643573762301527572185184237250689592955117082033547467761206480532655039769049963847652805535351155193518097122247898372365038818828965893423367934027849162344553202941679754755493452792958870187338567235304165302785903243068230902488666628268997830712253293793090680801384933939506444161470632455720533444430164565951493352691267710758784969089703214699791843246122890038321531904728974073279696617783264226947735309148825789941681338481593903955875757485230787579501200302549394739125046039256272629338722919558002699059493075790041301963963319942053828583923525427018096177242094026507557756282678258694420497052893401342401719194662755465867836135702607595907789945212121904483655744867669503153984452238549501465012125759749900382778310083381211167226737475476721758324660064831015758657546143064742349829911704469310442766846870144758608646577808683041498030632178847726057291678276811906679208477910353087658660675750161608768283969813122889915228830721169265084085570797256851378153346798790865614290133733176632119774351779397061593891480919574408343313864277449125508772446196157788684952969667830907007200992985959987788115905799457822432045756101010587121739934842839505252626765987421478323691608776633142498662743775708493701190588682207334065316352214460835688393941501751873347758437228588658849653787218826729152051711565789511590943431268135422644342605029018376160211292984156871239989678393400428765694076666453700851827890434840865634483999118964548221185686746777345104877115091463768671459638833309412668546809185578917483452739348815021723381520201251864530620141344856489445877098821741440693976232953600265603381949980919879494974300153055021945941301685404057991959050581913560656749025563075964094507869842792829827912870150844483375788713217582500377454670787871712600330185212839005541481964499269460834918904396390382755755144941695775292982973870128397189430043733157956223826817409664555762530065766741077571237990835447420800842075693482574842274057829038931316004205458414412686002462955029466543700889109344196529

theorem joint2579281 : recordAt 2579281 170289 178063 988 data2579281 10551 = true := by decide +kernel

theorem packet2579281 : block 2579281 170289 178063 988 data2579281 = true :=
  @passed 2579281 170289 178063 988 data2579281 10551 joint2579281

theorem stage2705745 : Prefix 2705745 178063 236889 :=
  count_next (i:=2579281) (k:=988) (c:=170289) (d:=178063) (g:=226338) (C:=data2579281) (v:=10551)
    (by decide) (by decide) (by decide) stage2579281 joint2579281

def data2705745 : ℕ :=
  55305545880012858717665193606012871146308179328385371678448989172665864815834356131339117903585594082378689381391132716171859559636358997409078674882531557709354737253337408973687920747177090186197251568771866534825572335677255964642115845973331794528376298855159064109220170874834459692733375877009874282797822946116467582452003907636991992127622937139951370822906238215180392301645305113163896829096479060751165516973168524995215924913413851857653630875246749837677788850665950025109920465593974017069338886290794350033615482739336858564019583941217974814027030313967271569739905728014785097194261375255650883760871262706947903803545305634775518933537012675815732882709156684121184664789469448781297199647276660842704914542628722635530200131194049840138327081267347140089767803222720610583796974824283808179773745741581789933169985178664762784977556320286518818782877431125464805470707541774806876837122760750175161185068643823496713845594478825719255281845450040524170082285140673499635930081066218049195949468821402181937886638642525985515466205797404105281449237144604014873717520187161293927593715559091359659513559189067161401655019912097094565967159838985856807420636695187270638312944332357970560248914177686051655135723321280458931656692129010597448546156477944484643056872896198360096374278347512100746524084108569015797821730921554984728527078861582939636772379842120892296511449280467102581839722344904470805425912397594316049183526649314972585584492537313722956762689859117518394846355885464404915053225516805545453777908911062572694755456302195351024125830695432063935043576301276240403931825923057497539625076073775274536480720623372013613242373978171765284801182374183104335560813804058449629011632364689141323009928554730690247030205721362784932852983292215930032877660168310422316838035918720787686678509282681823932822644133269915192011265772681990051935239185223303715396313005691729930049326150955322005661559496354820635847773370777187108927385031691567827273353666904533661468829537569072767421117526067705866349321621194265779621801298854665943380185533900043998228276818924549165182131499736146806131516805156021291164056143622727218823813396538999775088713674389526417262332983792583688765322117777963906718430941800857435533497215477890748296550696255938683449509732744805944444488465089404419463902922916535483928639169997563562146679517632095496182193167386576149652484453350938903535246118779904898484939327827839340015759667564762242496798144210103428712039042868908511345031590544443294917609074837370170776997037862202338752452469421594448286976664546096871583994295201561237861730664203368182313840395382665071435897730992242443937092888745244616655423186229846113824385862536196794617723236879271298380084706757164068058551095668070243076819584124368399

theorem joint2705745 : recordAt 2705745 178063 185740 988 data2705745 10490 = true := by decide +kernel

theorem packet2705745 : block 2705745 178063 185740 988 data2705745 = true :=
  @passed 2705745 178063 185740 988 data2705745 10490 joint2705745

theorem stage2832209 : Prefix 2832209 185740 247379 :=
  count_next (i:=2705745) (k:=988) (c:=178063) (d:=185740) (g:=236889) (C:=data2705745) (v:=10490)
    (by decide) (by decide) (by decide) stage2705745 joint2705745

def data2832209 : ℕ :=
  55303423986416545047093817678732487381021931216295062595385902245358112654302514032313155059423028384348895533102098136385043843652181986023054596978841578144100260567471892948999769196158514285023206735116543244213647881503599112450054304369513161604013477586738661682777438443807420332610403503039851486217867110999839460398492050567244298156680776495168805805196591513295415038573132925899484830489118911031552777296255770840387871100916776595083340303225566046565929294840857858670093392005940050197171731210723034278835714433568756491996449946820957662903717840773219986027648021289576479816426370142126138259244901971834883017718806867337028957933749752333671385193808094841248655951234173972131803370372007032623118362997639802763313390065117322986874543612733705454617000154978575611088651221971782080450128248116021071286963083419445029347406827998509440290431961112186509739240639579632830016602656238761738851613112793875199733371046323608886087798866932257472662874123362423472219869147862407684337181570579711430430091315050434196100445234204424461066644560401225504955432521256063322137467703427504635747126937756560800946480884827067674909124342795017952389964379991113209129345280696705349572824938533010634667572899792234485143528021238450621185915094886513322654176948884553848821181709003504090023789485340416575080666561602227546811197414322446890288705020507920014376461434687982907756238491557154116418214692547331460229965512709507443116158908065712238531403768713162489760139639894844444795426258739740920953414345120364193731031350665482062475887298738788016684864512515948931838643700294628222616827114836188722145860760332675276464239332106148914113761859946019004231723901782745082918822673148327134788515021878233105329984514341187394336843827537026932388394537432252522749700954548182757886321331298763746950171736128998658764966605698397684380386172593401393801247025458370072193139098768935870023506421497145107273542453009646859100181079099369164649765189051771170809229121952987451071997763258130243475138786211952132600179425415222605342177546089613218199018617547562592275491193404525921195584874399019093910509409531120324963165521601391870093682099194002532238051741182640395510285088656569734497601760551908288865216912921203568765865801733379955322457374152601906688339173751831781527201235224116945132415608944958524925917334820790626842723772093545530411834985698434835951899560900070744307516721712750994275478748147472077985790930064944818838909706389595415293923686523423767234203694464546233615842777589926654177822585259505730477654543140366480837408181232985245211450559234248338308204371948016918323952857506294153325270712125282650439127317806838723382734846800166543557202931573830376169642811293938145722372900918223157672033118047097868

theorem joint2832209 : recordAt 2832209 185740 193554 988 data2832209 10689 = true := by decide +kernel

theorem packet2832209 : block 2832209 185740 193554 988 data2832209 = true :=
  @passed 2832209 185740 193554 988 data2832209 10689 joint2832209

theorem stage2958673 : Prefix 2958673 193554 258068 :=
  count_next (i:=2832209) (k:=988) (c:=185740) (d:=193554) (g:=247379) (C:=data2832209) (v:=10689)
    (by decide) (by decide) (by decide) stage2832209 joint2832209

def data2958673 : ℕ :=
  55301744596577677877131558147853324385363818189437211136756614665903158556104561566498924635989981694827930960614342326018758666843403641316560118650792308005649283242827436087000754874732252516259655686823825243989793177346804740564484324644851472116897544732474374207464247817088536207432208789148001329561296120863298200298451974063165397887019557779930516964793175591736952551451685360715250085119406791619335094701098208197138815241472979655911495029017049692699462162433768540055417101356863117324168227462556159204461244485668655873674145604901121720628794627906869329791082413367505722513054409656442415287834540015344441607716052746556570639743042047502828060986425650927072085019033620851578041011376169362894313163801679328520435096018992231405150406669295073885023010947872492302853472987550743838553658450375782493698886828600676227620840605044644967346001876089554152644128601085337658447215802252556162016846242475021024069577467718750091300414806657311638451505220877271775268825728730894866759211672518280738628948149257752965932077272770071075438949499981673502121141404703294414992621832415466454078933076039977254011684008479951683808221862274052832893040966206129523676483654997027961432555356190351789442097455865900159939952818055963211520290294495377608004883737580964193788402424978257967993930078387272670643566800130412575599131065474977174328612436438511074917990048061718236613941119042071898969300461862594260341450522701249544417970902013855278688903508496665357151627252123663000556318772718435746770856023692708494120450772600925721395696169120088199832960212356537424577397055569264396733088433672063526951163471439231652043987600804087972389564372087674141257794619673970210487926828469712123566688192058510755383795270103740709790332782187158166913573958428959704819416078510015410775155816460826188473259598509484951798406967262455407887559022526029667162687207292166630479080968089305185225080573526000986465773665770109278404014349482868215741216900152183278802192429010999335334868760912451436546183248021871430284423263173412292166610796412520475605351426777878097017132136610094495785434168523627236145295990355763374577365365814428332417217204273157730200902739601818387653025446322001920984125243565946735070370933801411422810961045835871382707342883837150996717676090863045428484002260927287278388774915916095633957665548638679182167426622596929027761854940557318089209376603995986239720147050478397682851749067134000759851588054729433865979571492682520882663659909776437556848664759420131756679034408756363071369177938463487068589530682226283429857775549755569201474853178775452433499592333465920991048611361780116190041113018317040249658205682766915323248124862772495500164459167262732113013261081612082572371924375424746208285823440821351058

theorem joint2958673 : recordAt 2958673 193554 201266 988 data2958673 10054 = true := by decide +kernel

theorem packet2958673 : block 2958673 193554 201266 988 data2958673 = true :=
  @passed 2958673 193554 201266 988 data2958673 10054 joint2958673

theorem stage3085137 : Prefix 3085137 201266 268122 :=
  count_next (i:=2958673) (k:=988) (c:=193554) (d:=201266) (g:=258068) (C:=data2958673) (v:=10054)
    (by decide) (by decide) (by decide) stage2958673 joint2958673

def data3085137 : ℕ :=
  55302168961787597169537333839092450069903560749662890496143438145411975760527514589642419630867461909712919984569036549036166363622560527923460152607681164838417859746841881682694933304918731629896361397230174010490836821730953803685417163599468356181597970718892191139846884465433875969107453740163766316082917233381081919352156679348350130582086362763591076187321159552020767494965765264505342099163640866864699822998145999910707082090613446215940402267667361935706248820406407482381103160222653612443556583907839204534161162416732016277935346676006778205828892458939841929388164548766822833593679120760670028896556055727536191583947511088230564303432871201737593617527327082033021194135555498130565753233963671574966277120879562543067164785121136164217633492332245262206338242951262962553374343508052825464528025774688573651347523862507981811686411314219414918450758217192190485250535791021108634794235777072379076481380671507026710609660407695023029952464393596699906073535383154760369780516332635752648791296329327047221660394259948473020154413085802866474205112281142672788697125583028603963233291923904468525247891142462240574934768626173275563494875447297002343019364544648583976625175600400872678790503916099365796295372150277755871677204949292860675463576263610939767548285606471405583253480042166013738116441180649542097766001847311454598094474021159615176703890588048719205478312715918151013143051227281245595771975818328666071422164465490533072445434069426095641665089451616535193491395442201000197579534322796303045910544288367470548130620007844714512458705812732510592303697140080024547741731766134933037407634208735776785654682052430634498260783302822834705978431527313161763686751290177755612674737687432928575424118996223350239235445117435571110208265956258960580883639136792233588821286002717810635270429554001493571400230428801892351731820956148032292074763400343730687278685646532102114467804588324275073544959394978302555607392322851857364859857935904447205725740139990480220071233720021829220878780813744380599141745907161896460673882594667125910154238211157970899413937344704283803150524373057640526642140620448187545408033534834256759356043475509463829324941545384193212238441472529078403701708069077568157957561452721171500992900285981781814970966571902264157423565083231631502193124500017127786521872549256188091999276160955132032595052703791067534295494606939515419271345133766919044570079782510795044704080971942168934040350745152788815364165389065015863214202572296173848210059382812154778526400127103653198347576654182318065534265860651182109584802432655724769434286017253512227634544852378646620542164814381672300820604754858647156539710739373449925742168214779737270175552779389215212149181297600302607778208124570079753186068406747953889361479283079581874

theorem joint3085137 : recordAt 3085137 201266 208867 988 data3085137 10467 = true := by decide +kernel

theorem packet3085137 : block 3085137 201266 208867 988 data3085137 = true :=
  @passed 3085137 201266 208867 988 data3085137 10467 joint3085137

theorem stage3211601 : Prefix 3211601 208867 278589 :=
  count_next (i:=3085137) (k:=988) (c:=201266) (d:=208867) (g:=268122) (C:=data3085137) (v:=10467)
    (by decide) (by decide) (by decide) stage3085137 joint3085137

def data3211601 : ℕ :=
  55305123982108118814066397145475764112107394387445959244160362039686233960185420492450564476709841499665717801981011678798022283712202722334344487269095677942600079331079937916183573985183698484133196015925448694193048453548450428630191591879776908097927311963122070098229364433818792332470217096874429515340160329818822901762405044877584165122393662808026215692756719179564209957154369242678108731994348519811930138996849189890517833932211933777099906369807484920299725470529933606010551674639801021230229364075888092366819423973651453268575807877723848388430864228945565370460747257633224678216898104553775338553625105911515905937575872543419448131898418533836765361588252374256308180764018189430038332442618379647438188580964692547683938803999429308368360733690712999797243689033055500717447340605717104483802847040691090651680210536423175384150155772829653520809398921852891451166655398274038488381018945882043576359671630047224473985394300607760191277949395644510735521140768947671192921359924606720059477132968798738433253739448647135808626936961258648521062231114253787387892739369889034648107852418578296379509352060006731682520507582578856614335495382176946052514814689842784534698150452983068926464441203485889411331557856864412903040297420713401274785654051650599267091468016449614105202865501997232930329215810964236048973594086806270528532241902195829646103850796818405639277668000055463376609141478062772663959785322151139420147936294836335325903830067885149551129001258951643664916865810606995367781958785439158620584972072270889568699255997001652280856121106776577140606504683293651164351249907624725668027204908249741639657350645961642541009407689668463407716969528521704576871250524797912099405101232682168863679252843610931026084407575922715175911283350493872853896883388295971777589302526155165102584848499289909082471685664466506067895012891643448439403617614541873560982342201897514404052457094439847983679587901362304686411912532892721636046280014463068986687826957160654099634357831683166394876603349021138202489780187720290089969357605634679868472621003549358915448062330605459653513890765568586175930493563170227803006923481492043459334641818121071346256956677553315611650833580120791306025961537741046598207005536529569773814697617381286501766282917040048268484741830918264709967849715865871461841870927675837305812527404436753899566436715332866464073220480970621648440696363019514677466637059190270877785167687401568663351871855496184570775202237170049763857680599154835994151377928612345713595435024581108325474732386041674576115148608299874169206867693632239158175558391226836843883956321236647412763937221756920432218548643315573384066379135155126931950171213213058671033322089235148313610354488197903235021789906903884467837516208931993929778260524880047715

theorem joint3211601 : recordAt 3211601 208867 216559 988 data3211601 10289 = true := by decide +kernel

theorem packet3211601 : block 3211601 208867 216559 988 data3211601 = true :=
  @passed 3211601 208867 216559 988 data3211601 10289 joint3211601

theorem stage3338065 : Prefix 3338065 216559 288878 :=
  count_next (i:=3211601) (k:=988) (c:=208867) (d:=216559) (g:=278589) (C:=data3211601) (v:=10289)
    (by decide) (by decide) (by decide) stage3211601 joint3211601

def data3338065 : ℕ :=
  55300474740817086103248024493783562296571841481356662618703134107806270482445797448757696748145941477228541748139551005711322442689888525920331668695263270673295170208539625187339623212146280651139560549044086125687736660974253196694423964237772546107986586367149052942300483242145748115808947212442623967411450956048073111311021147021036456635184007254917846897043822363471814270116091594088636059408090985168069576944260631006174294637406455862346057432672924157353316179897324264562467516195261906368661183323845296527266202251788820639458024591406983885396577471363290659100672527139946071364032306371980512369735597983377664925865485353087818666434590113957414184225799122431907594379829655746995445676576655995260666691666757098271872169764687175766989192123709604056584039381746064834895514027472620172851504747173667745476368181964545627647251127760624556359185867965473644877638589009907404518863994388913122253395978691633882685503173600154142705212903452573011944663863174075040049079359454438377395405536295099568115658875794121303227779743276850716401663825510781720823146501896034808693623237026145819158709462492240846335200112984890472174329594656743620711161728927939217378636325794851675000608373491146533676200230810811324377766650941347730445052862846847045945076771185371619706358349860531302019683615976685538857030408428021076989887244454084519186169049673794661527959400767284684475607014463967602819454360076255796654331067631881463742342451597704325729520838143516091359785667003613024179340233343537427762028628690578693255042882037405913069288671823286290209904383517468663434991143129518109334121559780780236222896113961596273942707475956811436979721750261795097559457714821453898357917086120354977482088239095062018109439734369792268210338755923185346001687249449887387088109225122746049659504892575055504262475746196682086791403352562996570935272694631060959569949161332065500371603711376640773400146919338288416751585063538009650941372464206806885583990442999719555689702621568128238400245796849650540257322735099636424475596047530700873771393525013583079864260071835220126305749679929421910114754643083547371909363432977571840608682312150099883832705747046097074146501238817276698793691898095903391623971141583376439155423244445348858951632572293619280399290943221192033530307999343300971528839387085553777322951526125273794284004828777134844091859042513623159321124323121518738376862184763050850056967363350777673809721219501253848676677423600866753818327397734267318160506624027981668625459535189802992787217685375444251972072897184995866143440062432949211461253474258586974600359408547457813084313939125672229929265272219943814219058092951409830386741110713034113625098773284191007424950371470416790136225312694560937806756486831244547952115205115432047

theorem joint3338065 : recordAt 3338065 216559 224269 988 data3338065 10386 = true := by decide +kernel

theorem packet3338065 : block 3338065 216559 224269 988 data3338065 = true :=
  @passed 3338065 216559 224269 988 data3338065 10386 joint3338065

theorem stage3464529 : Prefix 3464529 224269 299264 :=
  count_next (i:=3338065) (k:=988) (c:=216559) (d:=224269) (g:=288878) (C:=data3338065) (v:=10386)
    (by decide) (by decide) (by decide) stage3338065 joint3338065

def data3464529 : ℕ :=
  55297525492001767120267549342147795026987504141672126425353946813011697647440270110539385702912700866970007214741481253715348906228611582305336458933967830414778976454152598684170897317743200741837130133170267032752636115081853604020435487137822286123029180521148997002260133161491141016570381692213135889223804297738682226223625746547114708040524285417324347486298936957025638190702331538313844454955913260730263588289106651174853291188106378371090730315105539698108751009178507608855205592295004134200272658919226790984010065833403709669437867722012653098913609018957381201834452807137892083811155568610471223195481975670914230204674443518607423857517183423993627827423103260904462687980231721135488371735238566431092237817161698819513265166919854468464996334376532143918008097243372283452953222270653072974404852961276163559333836537274452722320612025503455869430080632022661437608318175007409139790129694691794760547079217503168976024484740402065275680020378875456412338578259436100342586243382998472354250852025810433668791430259419134970735538704769185929180422044820242107055537007040248063386324451759535662149448928968701337548264999149119531966658049109863985215769859110162437898203750142266643241645395648492260815118377979449444310359253550932740126409766696114139156571586714558677565510048190654275957760048565250632036036954485551217944034573086405838609806280408288694825411847094288612488814230364717864460660016984971227892567251365907842435337843639022389646859086525744514550473543131727981360611185156378140996039926077223947412540437965188167944381847543074131402363770830549762399839748933081953266630559438291416226436121814066701809813074651107456411464087074553922162677789987792080572361349938344108772931831381980382998446114513911133115293879886799116105058299038914762350727229705521369803649396283982976379100222360199515150039464337992917232667032941704151809211008033766426131331727323598423525598065748745056192032938411231685106303216648903707684649957141890608666950510002412786132506789015833368230316054449914368879859925822126803425492665971934858693561503081314463414376072600866100510727932600946462005481388286970730032434028709741757847786470809084350807070811428908216824187562570312512856063509498280833319149839204459075362105580452876598865527174305633262037544133284740764484390610360120348007825090479761765424717499650985093631383293848545270108520251504242625955462440296435971617843856909104844057144069551051917120746924624862542862681592937560610203582295389292373938938817946473755138102429441293121035331842511557839334741893577940184659423269098217460388256880262757718387070145498226556970789670703318746913120166132994930488256886948216124142011989772037077705297970831278387395097915850887470143043952495676212787352527119280781

theorem joint3464529 : recordAt 3464529 224269 232053 988 data3464529 10040 = true := by decide +kernel

theorem packet3464529 : block 3464529 224269 232053 988 data3464529 = true :=
  @passed 3464529 224269 232053 988 data3464529 10040 joint3464529

theorem stage3590993 : Prefix 3590993 232053 309304 :=
  count_next (i:=3464529) (k:=988) (c:=224269) (d:=232053) (g:=299264) (C:=data3464529) (v:=10040)
    (by decide) (by decide) (by decide) stage3464529 joint3464529

def data3590993 : ℕ :=
  55302173904397898419619430246160371044893938103865957597858237153025245108413808960172216413512266135258107317531091523048097053622633163201942617576378960343288024463913368814991451359215045696467666582722257649187573281865599864703905375703860660638737354964193525775126289046004210804559660578618525664149529620579509840124283698912406161542823478317091075004766717721404819130242959934008948545526263058689727102762273020859250360317581498257797827997931625726039981469447644886818467405808262347876775749943413404864037697648798874311006851670241407937218000661093367024655927011876090190614435309418009012775466360684951093625785234421893573010643337274756797052522990088677888602168486550340814450326273567968854072207423677716561976723459623525324351763337062073310328095433784231797671461300731134780199622499723162219873709672526974782032288267277976231947067275147105296198059118621604828847176479202723027513173520920439681129155742443640116616599284531920105687119621792990428474067983681040880757560023453637133050135229543101634878702957446488808196690231945647205606893245546102499371759917597728508243836742753430294343140888212590006313818087233114020394537963589175497786515961102781333545581692429468399415489676003598026928363176427600074502369506464780934302728479458233377514223986491137331949064881660095326403273722728588799166105408017148526584646426601083399426741268304375145971369355521188083439773175974766281738821350937219469534446728098115664168373620315127182720491795719571630355420384010869342755166740672010446226343199043995503355176419959451345111362709862932603194596587705018595005534098423464354596652276412360578441271920063280162706079376235846890417361045774965754511064406785773186345086151234580541643402213833805132266484584088927484608083456308169946543496862128001883973358168599983668708647229983507463535501707941845604824343178927096538708095462292781948643848839763776546153871855995928321048682902235521043913965436598308518047462957642612744002225645314021497435723187940623934059925326637260501248702958195601094985853502210333716679402870552236087922365959402042635046252483879053033667678133154228986130388771707250798991767020560116075779684557352887747405544325397315721171431198013141745002948829975413838450328319748319294252010302196659698639947118784668166775182203092829403504500731329283823881527720962572937684104147225248704207795019115865316122108519499891217986853719532968804731416978967637512906278088029967256698591696014200973152695720694922826910036670859900617884286454168137873874266572637840784558438101078905857724198191083643382036096611307268481041113265738160507942526766482870757107561872427884707911963008735372309978041250912971505926580813391230114209800750480825103337623552939842714483252975274002677

theorem joint3590993 : recordAt 3590993 232053 239626 988 data3590993 9828 = true := by decide +kernel

theorem packet3590993 : block 3590993 232053 239626 988 data3590993 = true :=
  @passed 3590993 232053 239626 988 data3590993 9828 joint3590993

theorem stage3717457 : Prefix 3717457 239626 319132 :=
  count_next (i:=3590993) (k:=988) (c:=232053) (d:=239626) (g:=309304) (C:=data3590993) (v:=9828)
    (by decide) (by decide) (by decide) stage3590993 joint3590993

def data3717457 : ℕ :=
  55299636697186624875101488534996835542568972171072879313253555296461361114406815171585423657073043804329450834067312948207924294815800834819585814913946542581598973799056401311305857567180112313090473919485705413027988610881640799996761561992193147426262908571526028092607613987961683778331104964013334206233357253220368195627560846977513499457296692853313497625140038046681970543438191301106019776864410985524156457869839847605369598399053179707658487571705157342693531337670257345349414060606553955772261156259259757293632611179783234752549303530537498937569237836205337408662928089899496588445057182116558094707220721874699076614819428210973090238543038295030458462409037967779426711925926803737181331876355818391162942073213974940345162438417458876540173794226520618367937303860802348174453506954086962603765885106470017633947658434282176996358088006301489015021402352734184838106364348893194884942607103817701617631376915434804033762767872860101045998297099636108622452881572432490328383210904237191731415512076192629140079982036440045578452906323867089166471790251211025252596718367619384025354329985735737651757565107269042600996266464730600622702103555995041958411061766123491335054056459188310002313368493731997134067028774069138663947379304087229618533244240708747424127348646453666272608075377155215178265862845230063085961553824657683024935994455875052676206259776836890037649268904252072150181004086144035855579866504260485565405195863199708147636468511787997188649474830709611912516442474891715206209617344030145987343434722606343646251694968107969969294668889077660093208564953035800748828617095920718171061509612814799675635303340144456200281913904162433102240212074520682521212897675903596080079487823496289451288884161128285417385916271512083681909129574420267921593876125587098018384654218843263284865897389480741404674102554807007418045471892358752542857842815025779271257749878317199907855105569150393035416165589291372893965073629310941407149182327569638444699709619362557033190589590078025501526981060797711641562820270640133874972332723013893200244310944334272982939608372591636790970097281833233525416202506698198069839682449737058691743099676469339822179310455319371663774730811129541059825708654263161741738352570970585901760558600726204691629245037725684898543685361062249613860311180239636614471673769281089903137858414913018925639380935794919761889752501570026467902060879168921570707456443055464488577502510049420245997136148740781757816505290063264838922284411186798100442945207002614799641496485174612180860347067735154641804558419947618238642619293530771517311044675200598859058015184172029723040015975663948529427111035807924543926325879409060236048456369936433210739965808818007252219516444223532420079512637972594930194543596547570422131867923113027210

theorem joint3717457 : recordAt 3717457 239626 247216 988 data3717457 10537 = true := by decide +kernel

theorem packet3717457 : block 3717457 239626 247216 988 data3717457 = true :=
  @passed 3717457 239626 247216 988 data3717457 10537 joint3717457

theorem stage3843921 : Prefix 3843921 247216 329669 :=
  count_next (i:=3717457) (k:=988) (c:=239626) (d:=247216) (g:=319132) (C:=data3717457) (v:=10537)
    (by decide) (by decide) (by decide) stage3717457 joint3717457

def data3843921 : ℕ :=
  55302590056573967567792707992077493417556687531538636034275154266427758627624741913426777645509655481975243100173389750178372784902472190569358305622986670128526382228366537333759872310414703682426544796638891323662718222470987634042640968494135393641449305425578298335466531272123222794381197451430397588753491469373054900270343563254645554790227645663181969496533257427890718612786988055925526997724095434165946436645585548960421951148421798949895951347686244174733612043937736139173853753762780425866902332149894554636975564396550094356283541418023190286531291098307092787790157635115968013741127390505362396458547082543842810219265162409335730476804389309743314510845519430778252835801452093448957459081343866844696839052104419901096419290504748039450868295310168769061453112714611646917820523792126623690477989658852124138450697070460195276323473022192852994442076378308742366399411659578795019370763966533081731209935024206788247817266087621938852450414029531668227413019658205183762750646903409544303832611040696319895010655631966351100550318162945776462047931176741671633901434657281265224106941667955502766760575210594772331101719591888685085209624016878050679555998736306861318494772382429481670022818785176408059425083588735112038558836008721811301752613761392150210329491817795228037424166609305011502751558804015200229647434314005783336847331294051958589837949559167928595129577897832267384079598213439589805820932375657803293831564854290424902620942765544179024520348985239243524359329523615901211219472069215063064676544240000496140005768765294520326519660745338446236092658804757082457614236036152532559732960194144382533383143874995844155228439283406986986628845422686468002242515266167667830641336909386098635318868329743821233823295501143856833378237191452718310130156199185596054951669619039392599210735447656241041556427373579223626245548777157294187445829802471615535081052224258451928362163692482160844906211591223784861446241477320762986126708971147107164621346072382587820605219116594836883634656773566247581035890642541879232528543780531078044342619244144332163838322508588794062689040727763385454506842310998480737095437371885222406278502391471187028822567345477705573738682105780010879294895509425957640543721232609452082234441341995819935235012656221528246581970801929871109836855362502586702439913162602918786243930045665387149229869682353818387934756239891016016579033666804224685009474521372309866985878198595732123363985696505080297330560367165681205118324487183573310667851487613378807053534867305591764871796040374753101724526054422182673240746955049972459201450039466455103764845276277030112324972683138804080582102812588022808057857479728534277440479765398455315512424529164567378131501214221072118825505238020561327704044477492758286129484584012989488

theorem joint3843921 : recordAt 3843921 247216 254831 988 data3843921 10264 = true := by decide +kernel

theorem packet3843921 : block 3843921 247216 254831 988 data3843921 = true :=
  @passed 3843921 247216 254831 988 data3843921 10264 joint3843921

theorem stage3970385 : Prefix 3970385 254831 339933 :=
  count_next (i:=3843921) (k:=988) (c:=247216) (d:=254831) (g:=329669) (C:=data3843921) (v:=10264)
    (by decide) (by decide) (by decide) stage3843921 joint3843921

def data3970385 : ℕ :=
  55299635868310627238634281042723802889819793603720539688859766741999799550204969264270435339506856128048044582687061517121875398393214228287623777666085131731877043190915990192885023652428436543258529546215580240471069636259435568780821277814041667957426461323337952603295129757315360552607099735378145307745957419405365635024204471653836312907225376431163457292071732349265278757729263652173211940779014238316470199192945844144758297729839737080796061345860489789168071878521898140088754464781854467396257618020970758924062268434709514180399795247189958685429928120025101620492131679081587942601278524823595119202260994046432424701305748326272172284630664898334313599655958664240829227868779107753884480882848554978350998305807463507268967871253339668386746760252414903361518535720972504220049169956124315276295941855753297942225382786979158877420556367951619675476822826586970553000723650791730225484891646975653253088132978402000517076243508150429447289113113164799475309836350049581908407939334862698273529836065562704959282926025947726050387914327596715106027313336399618963015690729090452623478492445505543534456210321574675642653778765435367402321776430375112988523936103737403496589705189979291219949496582540547017955951521704138826828203102814028148791751525700438735654639417694139787673830236218637248181614995182865251207681051235559665183059172957327977558264099772093436662853529005165093344541827521992743655710020132597659001830254075752891077726324514451627814252298039415650444275884434329571700940047898122575390280080066062212978209583129581381046342342531614422808436107532759621176660403891704229325458307291180359294305385308383336009072613599429931635555133358171670793226753175577318802218472886578309185161382733096590891364386170949410754296199844599206629899506517761607664707116842453007258719306627646774061183446455680080867100082613684287059652911633950870773951508855927687528049958296753275861377656589110682438227601125715864730364728212362125921595826292062932176182795938646805152230160113215146842096651441110282109100217736500014433974438901019623957649344562401920753256343219516518860371304750430151531131554462651927205212282016520826881255996910367989061403529432687653787339526187367479857809496937752964571074311397558873329930443690707745491124853997336697948761591959125994243761764410453176877706879191537120733821992875716057646595945458017989597738338208326680994133249612740304343721649870647212856731268953507788300062853284411311758907249604675808864049398293644462548829442529112276063054311871849972697236464692977806728981388192108724477486584719160607994692490043091378958111352578153784963463503059794385545443394258022294909628266117410763465319936917669384687330050321402523606228178214692096488809939976446815116035469778084335

theorem joint3970385 : recordAt 3970385 254831 262353 988 data3970385 10000 = true := by decide +kernel

theorem packet3970385 : block 3970385 254831 262353 988 data3970385 = true :=
  @passed 3970385 254831 262353 988 data3970385 10000 joint3970385

theorem stage4096849 : Prefix 4096849 262353 349933 :=
  count_next (i:=3970385) (k:=988) (c:=254831) (d:=262353) (g:=339933) (C:=data3970385) (v:=10000)
    (by decide) (by decide) (by decide) stage3970385 joint3970385

def data4096849 : ℕ :=
  55298789561781539938312132627674238016885076839603353958454762832218389758191720482694736681150127402792618515944978635578804946423153418674746180622765303469487333984217800092348655623009905968337683262636815302316085315544826133646823671624311715381093947691081828886524841990507818393319570535253906314844608379438838748997762504736832811095672941113731581376036152088538553681219206748192669562467401258059030477319165393252885497659621844156408373329163603860793324440006087300070546562661788472229459154850390587058009633923256053368548898120315380699857621660176037837637173580093528699879157484481155155188943797017396668450264195384177122550598657416291399935620455012324591948415835486895108819292493535004257127220273977590006062815325490287232343102924078118893235738046864107270781975390582464674615278471017841752635722415186723711142676424043623684992015609402195136807791125311678135472713804746033538944715351369366781623295277580653657469867631703941800033925722483063167685615444717528327404256968011286284198350588089500459778095988230461050408732024925046748261553484678354673167665747041689770847548020133263112949148778863477515910164160938308580579819422846771272690037544222962713414536251152456396028238450144458960384712115735330710290591490766310249900063606703279575517209178342162852588047504147505328721478525909569585520115702337763054173076043622597005799374379943843712049612667908341790448588250960178685510306436193783754837297778258765371788024422955313995748908718632722512490966218447583437430262106862475723283298955561662429822571141264858304954614724752490936885481516599229437434567975626281364975813125564080556147365045188296942572465045283507246876853330751089897256669200663206508205033185477897718866224710964535394443356858280568014350017609177473369747035650617579361179606911326213304929256781600311392487866869407188369465789130968484677943379442620600018222358040810228256013547314649864188390457563433494827875808150680096144861617291095643404180251561154258557110078365765302116313387713454242418205252196838601789372015229119489280304445182193178180744184933717327876716946953975177803574455602867671999124833412473652695364327707074136840578038341878506504837036894686424823533562197688649282975133061878044620128849297909732337007242279248972070625953121810526519060186142093499751245911389785887443576935805549811154729902553898545164266526010976165965359674398789619422174592388426851634220101001220466411332642820446927660798953516435303012655743526001623208589674467817151276720451874075725423884414327439575243245961997345476276715554545388851855742065476075797701061735912938053764222404646742509062749693815251645063445200545927578850575347576578896919207287492598776063382581605939492913594083249512651206749053900055379793

theorem joint4096849 : recordAt 4096849 262353 269896 988 data4096849 10292 = true := by decide +kernel

theorem packet4096849 : block 4096849 262353 269896 988 data4096849 = true :=
  @passed 4096849 262353 269896 988 data4096849 10292 joint4096849

theorem stage4223313 : Prefix 4223313 269896 360225 :=
  count_next (i:=4096849) (k:=988) (c:=262353) (d:=269896) (g:=349933) (C:=data4096849) (v:=10292)
    (by decide) (by decide) (by decide) stage4096849 joint4096849

def data4223313 : ℕ :=
  55301744585305255942747207692815969545061571628129053750820482064771472964336333647669148551689971497160336383366807662116475840727159919466538367636780505802473943861992147389367092203192461407206999662203731357843049115698562614809832804065485140901985286913201275651995157765816581275964123395316116351316544272375999449558080285952634536341764814779533626568047830450185312994655480457633091393910608525572236751665934699478835163294380123189787630849834748057691153925724427859120735410971714096065678805314153619635830420621038226509543353337866188939087122727528984409858152239422375742851452708132462708930357116019683422304061522597988454869570331722394649639664435673603831327005507236403065996012904042912076936397168938243625469779719185478870257760914929280796071081625439260153909575288911139399854710895020044802428867908214980356255118516143673472179009475268069156270601477409327522632589160874901122806960725921396070016392641145511767333132084108468523137055795693529208408380488303893033663169572321655162926761484285139156434821101575981446235247081223524577805500838298844286935349020030887380622804496255249610126679115830935133854229837348576328638922130275397908371115993321013897448619241154486163841938753159312340439653361818328874022876839664413477303873584042727514442504769260060136102073968293544259429708304093616597958620132213535574965952846999152482140002441701396639676550663386154720267377381998376954298787508440494394051650533778712976560676467971786894569113380001558084768305190306953053932922761142051170801389126792156627929944277269951266884236499948694904687182479199706215059601878524642200844411053571409591564408410599773215890987785852118839940510801948827346527594889214320528416173644264785893343009211993564459640639736450519973057194991124154166927417193133389853471743266969500868145991752072271309367799282506822237821246193057365299831055730016992073660841354904289639990854025888548422363465126220397637869009192437063893770294677645746571742790286241541706584996659591051874479153285137517956704612649705432448723581016938353011668855319523806851276834357238358482102696132086821919737750692053261919402066412808711401050492368141609846580234643403177066967087060696534766379489584749043756275461482523099406566775339252478128525295380416964431776693549852120499850447115225783180663550300326532277689783482307273754251271143616932649036390080861000882038922943721480293095049526893851088981237547882963886910681740600949454440582317260884227370816415795071262688103332551652617152787068509591259021472031769079626550797893176238190019754512519712648179877842558030607252743166433166948676001234368980949275174119781625840975497910054169718306032824929097847801657355536571324500331520990764962280674272602687177827996556447718600

theorem joint4223313 : recordAt 4223313 269896 277614 988 data4223313 9894 = true := by decide +kernel

theorem packet4223313 : block 4223313 269896 277614 988 data4223313 = true :=
  @passed 4223313 269896 277614 988 data4223313 9894 joint4223313

theorem stage4349777 : Prefix 4349777 277614 370119 :=
  count_next (i:=4223313) (k:=988) (c:=269896) (d:=277614) (g:=360225) (C:=data4223313) (v:=9894)
    (by decide) (by decide) (by decide) stage4223313 joint4223313

def data4349777 : ℕ :=
  55303008664729189392731660359491270724613004095799722032198479244414289600197038238731625477035614216637685773910544935218835558713530835484225100586044001205047965043270267153192237869592761325112483840665407830418834002416316233003576186545172599881389231601180197497871794086972239033305725030939955402716442077412248864435815967022998834011435681650524943066287193865742187264700064944587555513139192863307752569017461753976431750508979376036464815904617635324168929349652166300746076876735275849285588403392822138261227264407066994053449208865548919640387997681959627587188502168480573588049666683975087210080509507188558711205629555493440987008891062752044950497508043442406989945235121635606346656479076580184516330881981757697725247678716524365275841560124942379422227316216050937091596482147573815959131467447680558582599127820781137408467408263668665870811121750878820358149026917702668526788017882684488254657797680227503549483874974999233794514959343495012984050926155830773279604941264235101868768960141351662380946931392375232806663468837139049010057117472753636682421359203184211520110882369278948585877606153142395741347543308795721240097225758036813578953164525152602832685881757060413897280387573056823088334656914188828692119006640059770119846763761872018939547376427473057780290163912151853618000935932717677672857240096737092226935282292307551335126989569123134447539141237836494389407246641667629465400890527584916485906937805803742798518848199473871507671593437086135595063839825966068603002840742847319319746199782408097072889528886264807381590064620428426331047910597818158697060325576430146268596736405234886506487707689837016563723791597830399774658629020411724717766503343699024788842926555223488010873872491346808881123556080916452229372138828239185443676726036643360230158473413001555042533359181632814299363778097303507643574354269031732908897802057439836145473724144650567471605955076116690731435368940169555621329763687028594105559747100583316969930828558749894425208987149538751601074873166952816094839235646191728954847685112760331909912768711232782749487527714945519026186850070567469352891365541512047281924156417328837034834607770353587281922425620568318917028158862403710612729675358746762204420143464879300591824253078573024142093650733962344721471075195989818261096352314655983552604686583684330713955243825229551804834028780753532238312708491739087657298844371991820675103693382032408552938537295120255444520773350055487579309872294949720583016051341370807298577043065848205159089538335661024565435827200453157587303197314685360816688872655056994138259833578319444496888179481941458550295436858990072314999265564434383767375806693621678126830462627071362160482826610792164188210907676204922982737699280729039515160105830139627645285729236476508910

theorem joint4349777 : recordAt 4349777 277614 285142 988 data4349777 9843 = true := by decide +kernel

theorem packet4349777 : block 4349777 277614 285142 988 data4349777 = true :=
  @passed 4349777 277614 285142 988 data4349777 9843 joint4349777

theorem stage4476241 : Prefix 4476241 285142 379962 :=
  count_next (i:=4349777) (k:=988) (c:=277614) (d:=285142) (g:=370119) (C:=data4349777) (v:=9843)
    (by decide) (by decide) (by decide) stage4349777 joint4349777

def data4476241 : ℕ :=
  55302583465830604259489566078882410286254557454914701688327110457379277387865304700522291700831522086526521782712301965588282331234966408532590095687026713263684848193646215659917547231933616289392362039491389034750734599806486307274020320327576026499703914039167338984295457636587548875796468963013364285333458234921835743851613634685828026095469911705152175968294746328946499512150133895554803022544859162125491878693151772569983289642792556106359049155486507570094449961655600934767237475123879120629098693020568182052417750040714573455126767194778239520017786954385642152869447481337304436348074834402074827846793003855869006527907565175224383651687475225196755198739962374750177827933559526853361239051212802622615631061026511432800366946145451165176551290466618894351215991289471676035706377712687652953488400773315964624434600927279891849059886050697006034912616349369063370016857249527343789912779880029117927468846459896806239397232725781501198416517296726527442102429344147177936308329925044039601525034527383897378428300766838898526347778295330595248765857518771694159958315541629971078305614006842767406624306729947787710416573947090729311582891914362581069216580844267399507546093225588607638749164878666479746956358868572029354295228006693574718243853706839775833288159200007139810017390608961534050605828515511683838903933151164257347667494811155436809392053657280934801788965899006956789691894340785523843343880612397942749650703488759430954047011171652737238661971411937216769982267709159644826381300133719918614834835833571655306241168374285400056039300826879586199347681239677989155079112934949087186211284757577357803826872973000117049537367779928588267083465012976915930305958557597920286031618566755729453247045849969537407059625818547204801180124018798956536486116198032726897263190766202761619483325715590956208756512039417837664789167885984610850587419833068173854254675520819713606443811186591071655664361674382997418858347408209834762688671887685581754293510173032619655393336022923591243130668969747002728935255041271142266719445525292743439695130230763050473820058149177498952157426930851706592635981467522963676597098814706560947913601645780871230010712858299052613496882740477333018724839966547643524753981018716830089706577592770554240632108874897555956760339363770126486964183317311833585291726236056394513402644894719307018058506352435145773143462555426273863031682054832781829911300649460772694773940315139043998360426177283552040780331231058955117134408569538021511294815670017287222205599908172476360383030518180248947347415652289327019093860794342454330269571973243469775652870261547607268576658051845718455806339677819386470590507510941094122882333564279747979255717069963312589032758517519609035050735401198619183207829477662670698843103029297961046

theorem joint4476241 : recordAt 4476241 285142 292625 988 data4476241 9643 = true := by decide +kernel

theorem packet4476241 : block 4476241 285142 292625 988 data4476241 = true :=
  @passed 4476241 285142 292625 988 data4476241 9643 joint4476241

theorem stage4602705 : Prefix 4602705 292625 389605 :=
  count_next (i:=4476241) (k:=988) (c:=285142) (d:=292625) (g:=379962) (C:=data4476241) (v:=9643)
    (by decide) (by decide) (by decide) stage4476241 joint4476241

def data4602705 : ℕ :=
  55297951526226734563347005733761611918941240141140591278758956511751759988258825927513686219442293005458930265780684294498291484212589877645225577142327160536671838101271984501557647065536401068933433027131835215269292498134114147547845890883280462627559517233072251535647386804824070513157257897067100185156712667366800280449110668916489014275663665728086465715781521802290542602197287659375342172827885995083275486280331823818285231844701932607959837252459389255446093373051930122254106601024076228465664325800253607811651468283815440797395305728203785167496742203930115245869918722506503592188749620295342967665837565316896222417124111130048275629206801418031248294141096724097559652974787930944916958240076520111723759733725380933332526491441822516803833444958562579579554496831508712607540502597458077067881224839376817428680770658765582035428672177641675529114584547790471196675091075703296612338588466422182701749604297466604302981920984841916296893357105810077974882290994250026582168850248724068433263999245626412790005776329640035520599508327238975992808948574753181275512363182228937446605110194588414657129404994135868867542811830720732512355463024835490707214230962688588623006374291085606838807270979763896807031334991687845106816218200155173814797787684876376211209015989155342869933170312690621233548725726913706392576302947640664120710445920244707563989705515512190283498486148631612607607171129078718965659713042009360478415726314693036176229321918489181024498866959434582775332586987133117086243023219044020556099531046004507895953184909513037197756264516147449565275617696878090424710882963446786975671340524374795636176724331015718622416042311256776372556403776515528809320829988573040529737621578894433732001843312913723577053013530303937728139624190011575591178552407584504940606954543754908520957623696591344415075980501335096798351436497700972409582693905984636619489619676952030890104951886506160338027076459082208757782795149307691145374247855345153745018534969138842263815721016517574993228252188436775847419765155320815239687478228553929062634469034614370797611833765732046070822914224217373564335018303897147684305008461703434316618524911708509798640404256008990293046573687006030818717223783904834446452005728715982232294408615514013003983636465671325667547901742637534921865920686705418794803042724974493982966718991266027890885084916178753359397666250512238297814070985829149376544377711029427028321635711554695945042189277560502574005439771910124912379067767482783628763415050136042507744627545926088572126201491026275848148849306569559962970173063251028434362607993636679788967125379439627667115027312936120019786621429185533338520334472520977888878915529430998231162542891976440671691902741929902765260698444955613918513544867560922556092658484723873169

theorem joint4602705 : recordAt 4602705 292625 300137 988 data4602705 9884 = true := by decide +kernel

theorem packet4602705 : block 4602705 292625 300137 988 data4602705 = true :=
  @passed 4602705 292625 300137 988 data4602705 9884 joint4602705

theorem stage4729169 : Prefix 4729169 300137 399489 :=
  count_next (i:=4602705) (k:=988) (c:=292625) (d:=300137) (g:=389605) (C:=data4602705) (v:=9884)
    (by decide) (by decide) (by decide) stage4602705 joint4602705

def data4729169 : ℕ :=
  55300059422357955807448865455281181078415374124075119557285685590344744365168332076997990216760528402438716575902025317000196341778132389066617495253608677401788408101389316884703256324774738799041401208865358221957980451561786604092323198783712965878903115766900010783816546146238531535249926846572964702464701291575458535136530840484191308454123215452465913565994854270202113264760388773738658244498095113394845822288790173151670142585795767560029640332644595887826488759740601069540105880248313686007889784001295202324778777775556945910966846561013094940304614539639485668986048318984028945437852202031608963663789609849915958662666513576331151903358803551617844541751311011168753182279251097016604584084689414847588078838973988527469215488825514382687118668380362105300246063509469459847890752607644092222910456089938962320227626375438963236036221006612447954509389787957797769742507466695115385432665310055592495406390923514978968139098851839255949009842830355394321833313630883043628920048299441992881161298578866325544511985892754865417338781291516871852081388249978511228165687110689566445617533053531309024836250371819696746594814219435446907690568089869467005731661844242130509452081074252940893395328590866116364388323952730013688164078022641845519417399092521122215648512143537894050189619465180141471951829344495042916842154147893848423801480800022861429664203739692229687839038201727565769042301997596373228257925179417273820318794095609881297229216735527509346476378275902389521710709167762572727661812627998287090259661919556775205238098914435892904409390070078301598998063875059750271346123869135591657556160044228133315134198953590226701719611725718144485920908389359924311412290000297709489895125478612687968671253488949506908253105390976458976457788700897342347096424144492286560036610157747220771623416251343622800824751409101278229286763093402879592739777136582350767720391290165945115996841752207957995755308305721286403170901210609325642183743210474441916173335653503095849821714899397379738019401130244969717650821535264303941306232306475365186811007837587137794716166513221819801834159038306383815880536016476732770257469327407385620943996256714942964672421401531398835205548634931170912270996781640123721089496652381568550649182811607876468800130701199818175028673222551071714961606146585564311867186580872794577865049618176429872618917004842712295421924777654032052019083241500143104745983119480967123290815378168878332850822017511432793291933038067571025388371962726700925004238363070292380374298250733429475903336447985251703331924903136522185021791250425024784069733865034876536408239668808627053611123072947811743399610336331344108333182701261666143268554836005023210992835813513085183270712722732692971812749569743852720500588014210240035782250964455822057

theorem joint4729169 : recordAt 4729169 300137 307691 988 data4729169 10808 = true := by decide +kernel

theorem packet4729169 : block 4729169 300137 307691 988 data4729169 = true :=
  @passed 4729169 300137 307691 988 data4729169 10808 joint4729169

theorem stage4855633 : Prefix 4855633 307691 410297 :=
  count_next (i:=4729169) (k:=988) (c:=300137) (d:=307691) (g:=399489) (C:=data4729169) (v:=10808)
    (by decide) (by decide) (by decide) stage4729169 joint4729169

def data4855633 : ℕ :=
  55298788763485226352195196742884402137868381419988514482665688767992980884966907129029889305722481608302877156155560814315289573239367316811434937652531448333175010383800885269586210550584050783392066253984161016304558999464252138707827014786193308646414484156841185297648533573166375744391336989165867327585811440036649492280633739985167253300054267516603484385631170840042306507752255101715316267325800799025296503180347849823178948251808427942920869133195970597547263434132273532044821955753207739643150824876631168832265568606474066285431230631406996379250015760023112769214368994709285605980357503721544007146568580919936587073707643078331697277627623917868420279399627022366080400795100452633330939380929321220069608633558314582099291449774073840814998299619750749009942932363653877623551474894078700972879920144434223253134997190916104502401873651257871700816512755312990804887088474926503360270950005909729814332911893471288931213147319417131810881491670518344409496761559955215439727240452964119657437401601951569601479317020615245990876752474973807075026618296680504912619389892341351643076431427013637633556267406364152659187633991709743337902341088741130164684558431850306630138279265145169308602634592741765867648136307941994509282916340076105195515485684578321163178275841631381039998819885999307780459889110244195507308952298827134219118609517464332392760418399335453655325670815531487524072688605409262481213107179850651645925251987212434435154589295683585080554295725755778891418069359102629031479650264363745200872996115894357733869051780061657819365917521141430063363763147815630547489999236839497953493128490212242899104151305285868096622275098237558440529100110666972822271350148267883649358098048072557281089040716166292585875990280841386513163161354649937679744950246087791430668194018146356918927280058514082495321117868499168159093443302019905678364461798057215036769620239011326731751748829622425296707215917288502625490001048202344990432536002648865158489564376248930003402649687192892115226714161037430691770766766644478169246786846280257719955946439296620197414739255146634836086040850656290906912644899420713038697832731414793157299898638317333849225439543259231382704333783108779560916063764824458411718020610570313140529139547747264611714346173726423125253483921761739356449152052294889299500638371099969295831181198757195912170472022342747829457091001118818186604415271947798489253781343144244843787784899686713940309060415953123441460110383124359343778492054761742711741049447922383151915056373900515384031815100385837870954723837450841244043500466163384314414583106673281580423634827058759540288249609060543360759085175788652484780448711215099838354826279570007805400097627102173597309226781438441505968823232628419400133311218882417395281486688823849067

theorem joint4855633 : recordAt 4855633 307691 315057 988 data4855633 9775 = true := by decide +kernel

theorem packet4855633 : block 4855633 307691 315057 988 data4855633 = true :=
  @passed 4855633 307691 315057 988 data4855633 9775 joint4855633

theorem stage4982097 : Prefix 4982097 315057 420072 :=
  count_next (i:=4855633) (k:=988) (c:=307691) (d:=315057) (g:=410297) (C:=data4855633) (v:=9775)
    (by decide) (by decide) (by decide) stage4855633 joint4855633

def data4982097 : ℕ :=
  55303431394732006553199129022087271390345496686519798457881533235919368038957387097722476386248360638422888878877171185407498028593305347256141874649814630230466242607279058555529433782079232554360218888525144204541430023258994787979365912091461700277689775344999214608139232965469162765617441829243596459455955195201978377366834449513059252057546457905164407944254124064345946979429448794159647079969932575746380544131258186730991738587937640660812257205895619433629475958292993020633048564435057987775680442483243687029277336293694845092689341942910477888977010586991513975400525607401966837751606254706259751042326932369179152609958964537782305402529956754816257673177053462072188699456970427156798970869004024984766435852945764576061816280107721193174171470555681705226424361591600183102724105370154415384295897406293237144965519876371834329971748892217553886933599736720708719354830781234014730405054193412720164778720580154196251603611084365572011513830224027560476161094291807906819613584199231203403870218784247035111855366825462461340875874341101705643423501227050245752822931423018671103424620507549949978503505267703250096872488017495019530759075758011158087747818184410962757209793173495135821175062499469013917952294410851721035657031129644009349333857285053526399196827595184486755089075864724768245148538142816361351453359163313754479539053470508775767332722825912662176961762121037873573108659032673293996766703366946130310213022824917229450385874977052546923728039364724275774979171149530516742497210425952328736886447160699390860531716207050799053787589337281791890654307217122472896420790768290056378938496682353958722843982874089679539024935732298542564367249455767708572660816148257911672172705202381588830911228576695235421070663678406869999222671721428678607470093065987918210722614761791478479504784384078952632689384734220084352433600833462098386273448784213624137618385989033483328734612545765419327364808497660581871796539080288020629699360960224222340041441564418444952702348929125743707871833055394364572851343254376475325521987411820514279810469436440411179595025505616800053309633295026356451473425068576731846339355569442078700848516431371991374276669067279181175995815760627802936292570257436860468826364131389434815450012541953696819690739892710776322881600919110482993976309372569733596383531612034467047394383961415348088144951519804496351436853062359570154788770231208750167366349772513571410209013473953620382638460736330504976357621271103547052147743026702944569683372539035836810444252805201085739272924055980040572950938591100830356053723284413005682788487333430843940072278777808080659674987913440129015926670308246998134362527402199511199296967020996042877377507624718309136859376128772197042093409717805183876565844730442920750288578933741112625

theorem joint4982097 : recordAt 4982097 315057 322505 988 data4982097 10515 = true := by decide +kernel

theorem packet4982097 : block 4982097 315057 322505 988 data4982097 = true :=
  @passed 4982097 315057 322505 988 data4982097 10515 joint4982097

theorem stage5108561 : Prefix 5108561 322505 430587 :=
  count_next (i:=4982097) (k:=988) (c:=315057) (d:=322505) (g:=420072) (C:=data4982097) (v:=10515)
    (by decide) (by decide) (by decide) stage4982097 joint4982097

def data5108561 : ℕ :=
  55300485442094702540711247209159013414331510984744083987026087864301565979718864375605083394793673811727653864752739402572572641782994954635960986611609639213404308262921827529377161366694909720478578223482406724938974039839249398431848314364541089027188509105913869318371647042957843206633958636800370104150478296924045700892300071229335491532461387713274961596065784577950612790668828349452868155140552695277601161322500683151689682278489702862894568975125534229534451918064975318104241399788576637442658088893762100440639017112855897843704913739393607283920519279589830304621095385156571756461831855927208923814700624673565170251569369968534597957512768816907329662264065313627531446322982912346051744419168883848762614169520197497281485728780957266621363186139873281979457000671366446555105156225351818201376768016337178506763613527476088779332841650089938062505326914456874507090664518929547314992787796388267652652797900695750435298980154796775332901361929320351060366869078065284210103995434499372551800340842005237753695463174994187965898572096442556204367897981734335669080110761226487200126888161641909070444484913569686451731971313336005826681919163760014695413912299704662587503776145678097683661453680571022621096759018688558743353815190849853250183635719224087401740898173560539269124928928776531008067829653646452295028347893816853761210362459066041441262508133477427804584632129667112397259533587917514645820582139532340706963019729163510307542463868692062877152154508308953861335743224865061658933040085554145391939647869990597569927699198851655703738148903807622408639089417181830614849345677986511138300491504601293037288296633544163053516800780358993727961002740385197115080555728538347312794083406108323021077345641775130049728882433491127463719245425698598837916767722429351639072869504879676063774628299756596896877814913958517819934165098596521412193902202889121350569019419944290115718217026938634369559846488383991880258206314416752388414256280673242222751081552557679080975029965830174079381255976185917915837596990816519183265794318097700447982476979479986113517567862448832030497239168500145514113123412735556781139270753611318790555318921455525019875290660376636974002250624761024660577534632236724577257725211500977674637906239909324067317180885748304451056520051663490744783221698684165988226166175316518038033800434003447617575655977171929236844797243438734412240836871178234383718330245911035935263153827918201518011002879963388139924216673052064393483172911309078030017789391181950795471521167305530341397993009458956168368358747328619516212384763205261616635965743528484493512822964457134595501078994748640169977607595770661018325738915116422742325916858816422092669207197765115723433132696370021203880561400026218284793266450009270864112587178308332105

theorem joint5108561 : recordAt 5108561 322505 330062 988 data5108561 9755 = true := by decide +kernel

theorem packet5108561 : block 5108561 322505 330062 988 data5108561 = true :=
  @passed 5108561 322505 330062 988 data5108561 9755 joint5108561

theorem stage5235025 : Prefix 5235025 330062 440342 :=
  count_next (i:=5108561) (k:=988) (c:=322505) (d:=330062) (g:=430587) (C:=data5108561) (v:=9755)
    (by decide) (by decide) (by decide) stage5108561 joint5108561

def data5235025 : ℕ :=
  55299211487018767283884493986824766112060745045899997895019271102477181903596562083489564338389267071059303147756591589607955317836073027470463074120326066096473784560734731809211453109897974372386473686974548250605583146763478578773236184085193853824685488744868480205225341483742251768219930493530691159534152131124277294491795815105289303191033573037134758084150154219191669883948241918938945386180990847331312749703648619933275967806829477270668478413049417782335079780058766024110748528049527182915396812731125039399124039075045927481953267329245892410858207634833230323034453622527396915961741412268308291342796528101277214087505105397839653264267855721935879151906588750875774738335423718953082091894366649294458184994750531502743974937660468895842694715943622551193842989184028497123998733313383811732680738135213954086952505415677519532555387856801382877889174594839167842414423758489838265850023968590075046264980652989557000033328978973348557869733558955875077955174885717844793219702445129260730682538378231125451469603497902003909191244572029254169763456113111600224169174573001278608361448382876872834966525031085831105227901552491732517145625182529870785426628335624126484005130356516664063288103019094947233610547839839035134222727857758724246636067299377007318234174665877986257248494763958397363670621874764236838600883378562657713432992451201815950298494478092331529952125904418348389495527194127761424130080738019309958332790773386493986967059914737057018718255221312681233380689000364488890262987925062486767533297344322761936071696255522714487165085845156675344702461062918083503970649616129504684400622380057189702154197862168832300115534377892196176173475567844184094553272812675337491720840549352541933048690730042760069238955724502055948916886746150773956049658757680054863082684728214244718802893774403424464277289401105413595599517751269348920702699583359262627537608919611372601116479093919964483169319553608198472058158553441048169473221225693385092264662704175752011530416232416921791686732989009786337050418674480256455927479928507338710726685898220787839487848029842663331768330661505337246992336435984605811168273591403428719120643799034737427580974648896502430592654185689530962525410623401816946932808446348202068356207343700673710293091859740484254386487739435547380821111023172342314351695067435308302589806737002151317398613075706661561275933527337213698919031167864538605227439728146187939629235532745388156272977347683867743877531357249107154243159673426439746758273933502957093606299722857542234747057652216693325865025412514256266644085977140781185382395117984862492389984608012393981968735042034878181789317783999875390998628320260156554513059802901339804077153964213407320856334428719644275401807668177836128132712802239622335355459829198292942

theorem joint5235025 : recordAt 5235025 330062 337580 988 data5235025 9984 = true := by decide +kernel

theorem packet5235025 : block 5235025 330062 337580 988 data5235025 = true :=
  @passed 5235025 330062 337580 988 data5235025 9984 joint5235025

theorem stage5361489 : Prefix 5361489 337580 450326 :=
  count_next (i:=5235025) (k:=988) (c:=330062) (d:=337580) (g:=440342) (C:=data5235025) (v:=9984)
    (by decide) (by decide) (by decide) stage5235025 joint5235025

def data5361489 : ℕ :=
  55298363529191194397172847977688091250420550976499150025264132880804542123187044587155749643782429140241624153612265481199789694479767716212107891904806653645352465651034763501997255176878294574670888073425860816116576252983046410089248396261361774731662831144881795391652992851513907249221056750375365691654471547621166119268981621313471122638853806036870219340475952812737343299027457015799175613912378551561370210118056837713951460128730877264582743161099372364162506240533059104804880320240048592045085711111212084051849109419970401454041295369678961507875540872967253435157602261982601034499325702314736001482199524836832308328079753838601277505684382795174134858112905320252888187951860035275931037574222010690729256021477190759853727852057464522119107923720898022022499543879153596213387018049079311955668061556911371930177261410056327910631056354046329990539857337332078509753217453228566164310282642462439553931372979688476424404433988578279297198879995545040535661394504808867408708601153479425802673375473005441689734193295723906843084632502965501840623509975527433165461586117026254078362211471235483945387405036087953769259334789257319267187796213365321099473532574128207520812199659278586270419168608083892136794879638983187460192997743531805362208648172068570205559012050734076263097779078617545949645565356561594812555749673147978027167890627401474287428851832221195033327252341166224084902021665320790034678608481728899110995986794313908582003684452896382671133264873076758318083169784715799959229640082494220683096290052676929024778691446976346099634716356792282155473313290414815314711316698750252334182368247226526548095894326627415426540287441371447736135085780661252219676493059590928954358034564612708287412417786761512091495768031160294067941506587173569900960043220887605046321654603802034862599099788604368480722281491185053591308961386814102493922195283323377564831231200341559375353443439225626999331580029968586926989579759306682243142080258020458782480658320284948599420360944211465528321003695415921168622992530108243725544732287372834900886836654651119751478212954779982679600748797607175920701546878147448897196747392391504804766283492254598074451025516301575222239839331458562336540156757204209778140777069437711302371039342946324557588725560720831899779019247637162885510151804505536912351783254115355462237504550160248589509280268332641217912060190497056338123984228140609649863062049663385216200976732666653356591668817192170090354117025509118058122649082928069554139481827352031688709046364552521780151011048699038716956256844358601353779994312063188853642957828242251394003603695010341813667027365152777966975881328527922147731270385168529106719748641406410403709437100286048596782971848894115065708136462518994136628551583684967774865187642119890220

theorem joint5361489 : recordAt 5361489 337580 345017 988 data5361489 9879 = true := by decide +kernel

theorem packet5361489 : block 5361489 337580 345017 988 data5361489 = true :=
  @passed 5361489 337580 345017 988 data5361489 9879 joint5361489

theorem stage5487953 : Prefix 5487953 345017 460205 :=
  count_next (i:=5361489) (k:=988) (c:=337580) (d:=345017) (g:=450326) (C:=data5361489) (v:=9879)
    (by decide) (by decide) (by decide) stage5361489 joint5361489

def data5487953 : ℕ :=
  55299212303022280768624926582131713749186160961765610376603905133042567852228674990651275447739586936574879191262299725500335069385370491969830566376851626306958100532371822806711787487010152834230145484212670627046717656109012396925288425916314657131712609823199818215229399119335720287402495111796355280353391906321986067345157708169470315781848398661954539740218880427862227080735949574665828308638599641403542196807848846357201447782519607652868397839026882952174446996179396832445915624174932606557546815013917872980532148350328268842787508993393079655620860911369364973467802388537193872400703946715313468782308104284718453508353968770261591307483994793940611104401106136400435751173769160413363388940616324896247083803861803052702329733706928627646478522977885733206367777322406622253118736573705641205386909061991419589207675388018802548919377776424678219824469570566001411728052780599987294445157866455883099096754831591992968921544561611950539107276574968932907763108930382579662850989252850827004105453277689396517595096848838804314989853303007367758922042665766980208197312604576985352457352485973986436595554663562311715842182296436550801911570929627099902714062997160582960784001394428191924300113933698408618393176722927470008024849727047937964155096281492128745270377757938660024544542999007801390577986198889398820526228517646180877936262171798237453402592732261463863740754775990004239846286449361782029879906684402218315992953679512268605054364972197279738688688355003927960838030826238361515040280679550452273755025389306828168913157318144834151550575216536315803114044226427540185830809665218099277198329764342341059548800272503884748665699630365053050580374357622480662006382222853310185002294059173857457537732192710775593341506796513529177496560342178533952535073846563847568371169627302227156280585345531206107230284749734029755059305146770381164546410834612104608589763864634276850104918953157593635928506073399209493803966305795225196949502379277955354556906302465978712500973243213116706973111888301162989514942219431334355630113607406221721274884525952416713289676868900370422909628555451477058798439835141797474346127740644240767045800783769666318490364188609593486532397614856889109233007662079650275501981756577145278444898754145694170010568539608128050718746529599905797624002024712231220351647317316913791711800137751376267208797989807885691044847826110016937833577178823995580084491362384778302715037639905116498653829381105905337648912202526974521469752734273033134456750199646990689485782793021496187385593813420386123123724478081251860652491407165114341759405823725081911429815424378513400694093815927788668221582136019119870526670634310756542261450941378073341404515399221427615888329096972203240818817450460645355693572700542060236476771559877722681

theorem joint5487953 : recordAt 5487953 345017 352512 988 data5487953 9975 = true := by decide +kernel

theorem packet5487953 : block 5487953 345017 352512 988 data5487953 = true :=
  @passed 5487953 345017 352512 988 data5487953 9975 joint5487953

theorem stage5614417 : Prefix 5614417 352512 470180 :=
  count_next (i:=5487953) (k:=988) (c:=345017) (d:=352512) (g:=460205) (C:=data5487953) (v:=9975)
    (by decide) (by decide) (by decide) stage5487953 joint5487953

def data5614417 : ℕ :=
  55301320195950393642678023711716807659988189653723341466125397127219138030437675979079584794143942424544077295499810134166530145403927937177464650544226806127018025370628480279860305376189647389793349617837651772152421172044887634174382368026664413609347699234908135308326779162172788256368351503143957601301688206496920405304533962804535959123259715122554939634896053244671649162808261135117037914728571061519202969473517711067104210593110060593449752123275455123768722319557921587359171117355583925149532762573930684847821748017594045715351765318797279383636301292744989530330599319056166150555030774076685847156569456373210161878412150490048788380062575752951530170755648134050078291060373495003079845652904389216794886015491864611203892605938005463455272086898226896141647475374761918442752402382052644609593888204285528562916247485719712675205239235798448869708595707547613662525593211242643369232845939931273494919106832434232435307134570327940503353052759851860832711334172335493153041084730415991774985004600986502305877141232112473847228478801294214760217044970744752112680549964908317318692304827289099638348462694354109611643713441730256653638589671497094311322179224874438334595796600618791196806117811794497476860313616058548211026766520408186105784367338310327652402660463777985280625200990464099360497162799232930123720045277478537016219427319283992044440538461399089702354183230745969702012238782862454641121242171736199583896647494624526274583702267261349154998349765005703442837662149298540812361492127685032002954085910098126387401924969590795331440202901681924955057584477887876060719496678057338298909644825782667248430369715954699821134079121175735551872300964008979538444006160779886547749995320876058678791509502672166288726530773319574385120810055230725916874673367687139512173233179767893265945611002246120490768840920172397015730682325497476197076191298552023106256641876549374575460912581153199423323170606260405634533143430720288656295634412137029061808213239053165946324118593106233587549881842533902910044043794054966825754284599678418126055070249168361338155695381042683788030898088802614102325583006545667418010350826968278298395660379623001451100834162350694118192864978632149730817330151971170949234893046031866700637713890215225632843175095663045847610290920606682889544012895383514828234720815259325176383822081217686283217734392791757253899457182230905084855005633937867319535432735062123315941065190206240641641285434916346411821323555040204339535889705100130764152737036261230049041622926662631459625903571500371148617044425372170928772379910979984879273021287945476453984966220700688828407737603842914227412044164938200284383612001377208113640786436328433023187239901249552572452918017376790308707873672155544822927471483393181516576839767917158272

theorem joint5614417 : recordAt 5614417 352512 359952 988 data5614417 9384 = true := by decide +kernel

theorem packet5614417 : block 5614417 352512 359952 988 data5614417 = true :=
  @passed 5614417 352512 359952 988 data5614417 9384 joint5614417

theorem stage5740881 : Prefix 5740881 359952 479564 :=
  count_next (i:=5614417) (k:=988) (c:=352512) (d:=359952) (g:=470180) (C:=data5614417) (v:=9384)
    (by decide) (by decide) (by decide) stage5614417 joint5614417

def data5740881 : ℕ :=
  55300059427198927577157370099524183458899251941848769841666702755559218895241493192259707875392540408774674927622746755700156173881586266257055514701715982491314290217284487576334504888780753369108422531195716254054823766093358177985567482117344582362997238509589128603375773163173520952972627517023551868897944502003672819329862035564719349978549471332751183630785082226817559140261182743203188147842305861067453511382850525371363680181071551953918440749498847916122698045892070212555765948143839466962991725336359710884396369010531830436802342362090169988561506427449724399080928908764740813939132343302055168334563038106891027147694631604828206785800879881981290147412944795290412534268850057145220645073295264075188839652422169004766328323493007946896000229722029947753911169106903244854537598317161070184767665581413450968305303620132531875062488230738970437793707571064789938877194532140545224508848436535353652830270201934287871590238674063990465881964755224602873992453813152317951272507516746495632242113519285962677232771224965104317315771978946325729236087681834679349299955323297551031548535050457251780343056961316572984541853272256689196341295469137297488036333801075634858165776414700693989757117710812369350668982637277000530798255066433127717748882686757617328220294851128038378118850037435276668631929325660999624905346190453040620909990457473035300120641118195126638331596877929063866015171710436017885291772626825669377997541673399908420131116655495597305174002882173061947379242388478332311043803705647465630382824741245904963133244577730552141176038472792922165372420248095920659763853111823487682651600537868066839977554814505945318042218777970022437423730113300246780645270456300743930164505378698767567464897335811895895786756081664658623089649549354395188309214335854409634989067605473224236944654058704238942064991212012153629582332571248545069278637693453662016352190625283082786604098535228091889691922759709909965109202861632463858967921172291328251014930719728266419435308365447847090802695583633790775098277059636652785956489141648831181071287288442744945908824297426651597813904809310294176991284208937451099938534195054727379887071651263870181236470074545147811357057159893219528466035782386108609550997256161873369950184804782389618969308954569287534368008133363170964305233456738747636362903174218687129013722009396734732121962648523560245657670518972910881310172850917647409610533171339181482664158828108544024196321545339090909110331979768174589290889011969168966241432520273364642403713308547603249455469133591647425912614350165607767569487520997055859976044452720061274681022680159204652224048050447028621583695318360650945919899275659349689722631809708387687423787212294960339298546691392464846574048467468226632950338158573800114481059755900370064

theorem joint5740881 : recordAt 5740881 359952 367459 988 data5740881 9384 = true := by decide +kernel

theorem packet5740881 : block 5740881 359952 367459 988 data5740881 = true :=
  @passed 5740881 359952 367459 988 data5740881 9384 joint5740881

theorem stage5867345 : Prefix 5867345 367459 488948 :=
  count_next (i:=5740881) (k:=988) (c:=359952) (d:=367459) (g:=479564) (C:=data5740881) (v:=9384)
    (by decide) (by decide) (by decide) stage5740881 joint5740881

def data5867345 : ℕ :=
  55300057767824890390876882920834155420173371542658952813568890631717582902846123019937643970818587805283858843723640383736957112733974595918802312237336282042996029666216403533602852697672209483173612373135400973239757062525423650777746509117267791688052597349231614072358307367004573892513429022804001923160458048472108702974444016630993582431024723012545122804828751680866315898792215978575585396472635945567305333502788655041425863077315984744813813232169255606403463122053051778399893731460353293751731515961537874510011214974052023837288399824168084223130634996418092558650442984944281143486298540788576617004539065724577148261860310683288221017804284617633622018537115275254868409952074369987560587140305367446367078280698546671495862026614825033565909050820348126057133542527199999774508395260505321919354993324198867314666258168373587918032486064337719327015325366386331115994850615667444771306842064711786285456780805673345117470308915791302980663854397351051211508432170565803835233991383637216455484590177723305369787292382149197111890094460276024840540426502094708522894990484431914604516334839422667997879371524214693741445068241007945650860172339524442296088283549685689200128451343345399149719691978272041102241235727269801098297085684414636668527178733275489439817045932942919716274500558841361243907528234291394019247899847289455556420001159230167817136649056203108690297401915966674346798378437445712776992412397083159403633136815080409970348287456373744791791723309505803929016070751714606247063862438755739746465140395497788061678398719748959844089656006388809722391955950150450297788087814734862174918316978896930510719853961066716886396229077013848854376226755300548939600259301340480064354279010095575049841970561160626619511035771863369146884447960622883580027565732051429271702446673515188074761745467329468541389194407532610158290490086674110211913690971322505630189305340238107921988623351177142346518847513293303160382877447921188585396420320247706153687521495337909143757071324410492707816384655906626909083381108929870367771771137247958614385110191283992333884730834319123414449581745854141664551249363101025585208314736534079217957875303665943360721150195207230200788865920828726246028590900978908556207128526819947267149128550201308916993229690151463450012854350849233626309603098564541662741102568779582488609817295986323726002438840397963731742064739489591235775439548809624421808563406055231499069100798985150291212230873906609051585265561446257658831538250022807811230421016995125282221898347679988710204247526502756328386729193323012689920766132872173470824580079562833033705961581798879877454806590802860452945086639067267231048042048351559761323198682997705407408363731889716124110616847774120732292732896731050595947060729938102798980384979541137891

theorem joint5867345 : recordAt 5867345 367459 374845 988 data5867345 9972 = true := by decide +kernel

theorem packet5867345 : block 5867345 367459 374845 988 data5867345 = true :=
  @passed 5867345 367459 374845 988 data5867345 9972 joint5867345

theorem stage5993809 : Prefix 5993809 374845 498920 :=
  count_next (i:=5867345) (k:=988) (c:=367459) (d:=374845) (g:=488948) (C:=data5867345) (v:=9972)
    (by decide) (by decide) (by decide) stage5867345 joint5867345

def data5993809 : ℕ :=
  55299213130276254862705098557871907806942862783530146642359368977491359254867452089118698766197606922885441799735090524204632836411068588511782855114087219498820738684701342627892371098394161346736057839362861593907943281426526825605264070985659796550511715257454491414494115739287838758636013519153899113660536408967400897055573740955890093149595156480403382334303928736650781585002982911249596336809330632237971241743193407170345980049251514335705504906959309752202273918318808208335653833553668345338250732328062343248633524255697063896954206445312289070621405628849105033416264325230865546392067544578918704580147104529329499317391224880259345281991198281107145782709929956563007122010341688996042157404184931667595517479470507319378446776934273787883312400499457017631961322224379812420265681865453369285873607045129472700109964865199772900508971957192573794004428666849604178606104041374604962043116890872362800863921785925052041505182075387833696368931832590869935602415968400734058302291678696036265548829183584697481854112213356651973823395440729377947944183649369595949882800107161057218991857975778266455244626910002969662783066100013664788251333860046988473885112610701684717249233959210707426070286668545721524901796514522242475796910805532564554185628777154179035866336574284173125343328878640502302273504911936092073023222595825295311206551374836642695510339814248050248583514513820086019949675112922561266575873454621120690855860929526813844313625958442902758558261818716909946737628622361731183890442468267309868552177311970853119131769909196601057873799249977123339504971221217717238359647106614774432370703943104186239797389704347309424089962256067651179123295170530744841836080988504548770222578163397845065122091108713533551255873381908778339487650326449304749392366688665781124364402516315349242157847880021945258989459420872133399052310942956547312871039130200992017401241041628312517369693558792807429379429158557889104107467022918480238977559382870562055847583638189413852191836202275983654302748507386409442616441703015287729427934225570528253290195520713884277211097249182671072018979933155470267909588143733555016442958111962614370684092482901169239181392024350392939395236904573245379380052753136225487200997862446217081629316682406567711199498325118577785198045763348562863794649269653671326961213705783755415373625958627462732052636217763076344223882199536128401825794658539466558992414687916803317709276503097591178249996458886382273401241999242417300105393283435865455249410231249965493313081356868762702408489613857064808571476260329922928378547121369933384087169690805932729408917542354581229351763542229925871899417794237337647753696061233848186671362456308162620798399975649753288527819920295519058694882634618445410776222142291526639944851613898094269

theorem joint5993809 : recordAt 5993809 374845 382230 988 data5993809 9362 = true := by decide +kernel

theorem packet5993809 : block 5993809 374845 382230 988 data5993809 = true :=
  @passed 5993809 374845 382230 988 data5993809 9362 joint5993809

theorem stage6120273 : Prefix 6120273 382230 508282 :=
  count_next (i:=5993809) (k:=988) (c:=374845) (d:=382230) (g:=498920) (C:=data5993809) (v:=9362)
    (by decide) (by decide) (by decide) stage5993809 joint5993809

def data6120273 : ℕ :=
  55299637501911386440236726095691509275889019804159451695049308624413388736112287401989842653532932235827768729290261608431550642970033107152116994298545073120036577482672976837602055434063527508450442753584898722814662013874035046195041639976199291120391238616868339580374140160342564509235232968842822550002498266077364483346760103741056068685308518736003700567362194261511324790913692960068361139169361039164852778181653827703936736409813224634425071911470176330535897129505338685650986530269930029885851190438518677213705410528967920341018549312036246000685712025796680334043937878867092475401983135865494813715547767819983899561933046011720833115213670834826122619728483239331975850857063460841676979903060182379234059802452158082274256759595522292892844503931289163439173335228536334634095035131677393994764497953682124194189077500128388662772004098125587479401571932988385525810573514624824142263372402444183719197836011704392521702621931742333946911736058267427446777040208077746479434814716529341529983410184031958804805446146626727907973214181996145263264936557250387903922163158006250807798355896030055151800515221409790491200523786663663874709196036124097798368478504630812541517790040716511750106375695611071556053603206418896218454822590855260699558560626983461589799509656838658509098140683127538055381136740170980545820815795967661153568172516875384584548985455161374022912500666929367782590214080869568450359257120011053749472385925119174593677570050120804392322899291219043657218852161488619083978630888114943607052542199171072917997478953005772231364680522243556429343309230100469563226683976286464993821613951576809866759637094530562312679577269492474562295789302400567646980200252291324608225043244554809832496281215059974953919491846124951308514758169261458133307418535406216341630822724338396852445681159965920264493599520478771272342637485818828102577569869697531919457787260026604635382794895963157307779145048144335575626886098563358979291214085786552490004435029689517419024563423250549326018228284724424751518082921304339446977634469054697826053301196777143348863262156776647952312264604091982251526408382568472466353604843487977156575538167768897667442662442102504756642913433512357155804559010518462048002012835904592925090376571111629332588745757701629953462660242385591341776653600745180347326015986431317717957084999092310150739010769405898511081212449674686921795175330556549070395312905771629191536772151518757070072502483043108875913503200477467846728358950129235207179242257067251650187342010428454826357182714497077943435280971098235096157810451816896236183041190682712979696260657208670534773492668605110565173750865589903708021474283258166368316747260448045390685046195739519759570145883375641410127857203391016820890808203617226192750843514666210198

theorem joint6120273 : recordAt 6120273 382230 389724 988 data6120273 10068 = true := by decide +kernel

theorem packet6120273 : block 6120273 382230 389724 988 data6120273 = true :=
  @passed 6120273 382230 389724 988 data6120273 10068 joint6120273

theorem stage6246737 : Prefix 6246737 389724 518350 :=
  count_next (i:=6120273) (k:=988) (c:=382230) (d:=389724) (g:=508282) (C:=data6120273) (v:=10068)
    (by decide) (by decide) (by decide) stage6120273 joint6120273

def data6246737 : ℕ :=
  55298787094457548856359916231988407221196494909788506345412174015770697527032150089650883030785921516093613897510683035050391164019332368661419077566471471485903761835129929471661494877564717980927856994451757136204169577818714759451988885555956823307476122253991276382653025707416660391554335242583030293512893034407984992428649099039661801050172483021909886951070547953653616305208993231183614801207877374423932937158234562793438263874092845057802367283422192324281161520158317308509248950898020902784898121435215096785445945250778362595136875846076263317903112762704494742419801429551777492250614222192614729779680956717734099111277437231380490022920548121072667876222626766401650750340344506380349129956302949899142958320051273200966750887076373302696827940579936995811845788846667052807567037833938507647716390378458049017321853466127994354610470411497734153840992489310416107502652961965854611908860611743254837268784299525366780022703523543329577100666525087973633728056937508736737029786101470786409566561904465976033871618038402434466512222060885457816200954148131192684597965166442254852113438302789275336152564611637921371832273680202138886798499728832748977481113225570112981196488728503284627559392309938364513396178162856444494221728148465309186658802647589847038474939416392221861460699847573697745408524164838659810266783195490416252956313823264024915961947780783172838841978857070437371617743672380054988863087210057683031531323997981762197621599489189702292737877451974228553897952537506399262599655913376797921930217857822174469136238730978561936463583341712120689970922798590331556254792444156992656335526445388244632021053595642750431250871951152720333397143898704891334003488435956936865759931229870715969465851687680295286094061258331748554853163999051219122625806493453230654926108110366973068938390612086227158438615931845092432063265498758612723088464345037117766513859985956566297042982847860639326645933343180031955901454431946239641391085902927854629132492009981585185624961692816077948362527949283553365598118813475738623875945827070600931253036438250046713414297505235650893716371514870680359919870238283377154623060004447878619457606239991240028397193674490634506687865713997183920257601698346820765742787592634234806618492926478110229974682761911709700929657438686866895750206328571531535811016764311083775656069260172247440174825275428086179603691431314932165966740206122426996127536278562320943692749703173966307635463298911779162528080198076564076809543887236415000536393825608568477357649258010393053257443115745696612965889163247030223936783341853301026136533240366542271901488310005227525472809327773464474083972225722809839363770386079763851411318110853951870386795871592631201556354818571155753460774964630195589735332461365136085920009687408177372

theorem joint6246737 : recordAt 6246737 389724 397098 988 data6246737 10142 = true := by decide +kernel

theorem packet6246737 : block 6246737 389724 397098 988 data6246737 = true :=
  @passed 6246737 389724 397098 988 data6246737 10142 joint6246737

theorem stage6373201 : Prefix 6373201 397098 528492 :=
  count_next (i:=6246737) (k:=988) (c:=389724) (d:=397098) (g:=518350) (C:=data6246737) (v:=10142)
    (by decide) (by decide) (by decide) stage6246737 joint6246737

def data6373201 : ℕ :=
  55300905711220794322960654874161827056136422322422288728456166335395201232921715116755990004071581076246086003462225966537472157962837705977927896847257232174282563661018276477338309251778778488205856855665182895137924100785526006483046994706694224529123347396927602601339496744121705542354495556260286078032616577842746807974281983236548605477284768843122678995785412901548716930103817218135710039640724453268467695773512257103879055333943659654054679205036436078821963488233227269485660840103992234864681470523337430185716337440363705183924874574562872595712929096101119598430438015866083566505256598811849591553478028515002532821966477140554720290292963646105110409133159038142684918102436614676265443872279449681867878728891357319675695304378708069132120526504975536832195356906282343291402774314128020010537820449013571011764439624002011918504508808825652095410097572527009187527888549976342891862570260618380307634179043173028458155702472817339443560361064264394758421304366712242120939491565228995055092058804502964969577272976204189738996695471280540968333034258373700936610729097208504779400010184240181084318960229162116536373636412495852763978500044180399028956561305016345285373929363810090910942797663484977202472655713502187565446501527123474614175102460948492470041149004879139191096281801133808413876477751994983617226713635263230628469789808633225194341957026611847631394807533611861614743130371786076101987454363060813924073676333866142142638261480016319867467114153481605242704899665547284062913505173656337611178974403471797178700831597398186936614168941070066412467688143836775436312187179590353911078576430383872642104291267374599448413881289074159452877950397451368143904418100123454465574245339606443766584025892202988435038255396552381360780106780390345625811496854088440311467825802517240608104596622946603511168154836226408577334043449071965016436423724673797326685693817874463398496315339023434081591569857172851932805469582372129626181339360548719382757877822940504521293210195687641548395989621557430366763900736413194945983077823984693993039594042538049950902157184461445878309152620665079354638425799227008688254268179272380915543297336900028414759313079580001135031712963473662768588692804756240998815092664779399842832448452482718304032842064591246050752134744954605198239391884318499829418442292178073227533650147277915796177045515240740900650634608865490259819730263302055626000807686311213864276105635746251353566422293920745557282959220178915438704817175208439955818100245124953042812593472697170633295082826671778872191686278742531576897174949712649465241812070071727640439585395793131800841323239881798050321377533222183874399997607206325065948229355810696089774539896284932208777919817598868803628694306023550887490675941701161768873082383382220202

theorem joint6373201 : recordAt 6373201 397098 404469 988 data6373201 9534 = true := by decide +kernel

theorem packet6373201 : block 6373201 397098 404469 988 data6373201 = true :=
  @passed 6373201 397098 404469 988 data6373201 9534 joint6373201

theorem stage6499665 : Prefix 6499665 404469 538026 :=
  count_next (i:=6373201) (k:=988) (c:=397098) (d:=404469) (g:=528492) (C:=data6373201) (v:=9534)
    (by decide) (by decide) (by decide) stage6373201 joint6373201

def data6499665 : ℕ :=
  55300904072791692349458845657138658739182223474489292401287064861532937217275134253696576540420229495670288661477195745832907169558931509073788114462545759401180136325622451705228400480508700870053584112636201134063815534426393219987640912884070161436932487157676348358887073156465367794145145613017699288176190937054050510747745565787767001241310954511377575321633100433893784903208974228760414349168543104160087488708886394321090379047825275303161180915751485937031481027356366667888990637627971747747759805214618135708636541553023120906535973658499714957577060726473103982409916303140538814811917124380659615315449332672864037975576108350491269980299350796973106328675832896522824072906451535199348757667366807748332650952174416135503187875267483514148995742713071880317530833053798525317947356847082732035264740293426707297854699252706611136707317237549171039985685306938741259228660543050438054293516199973895978275922452527332745864485773091769727422882633730494197923877549046927562912921970383992045560392911735228228067851271864994987944029129100511559430575990786459687890193300277703827816344579990562991449225797404244012706766185106355658468774063589643826805325889475236870048320983163853644949920300175986126401357525678877247551127441235929069713721101357904155120976477378761832540131220377613807230262511675646529226387286927991525967656719556851557915354070283336879337738301687058289551263313430867621848327401885157528974868714254515189497204033793791385707167252374312053417952387077243692966417753270542582901061936760133230448440956399213711753220695542893428557149290571453486499112954314861160667036155141587900384573297535261337316225325215861715712056051942730825397493083922507701164236630781037090744721174568066579630537840607132899922004899680696263778738528447572805319611842605349559552244892090395141725052850304182554380524024529925214249855023432170083936416746342332332301035412641787537555147925223705144355518643427598995688179358837621706095420249244533346314830680298525347384917345987817616214707885467179667795651363532366074384624088281442847864816358129505097614430867460201433557792285030722170657961896961594338381416191001880905548139585600093925376846190731474789936726559189397027422275377627620379208831503957841291824770914869057329098390994678405394017276873489138951976944523884707521888917674122555530945721397262700279547882987388603509040150915280991717870564246241804236964331395788840132129004463669389525282284299831103987980590542165962478831611371446203661243501796301741078714343774762778310063530483668574112210199431999954376253181440561373964562725757813124453311767571243452563566757074858831913833996473782663772435058525947575851488383565972936148010568527326419538525089328832093084465910682274271963687955125217143413

theorem joint6499665 : recordAt 6499665 404469 411743 988 data6499665 10228 = true := by decide +kernel

theorem packet6499665 : block 6499665 404469 411743 988 data6499665 = true :=
  @passed 6499665 404469 411743 988 data6499665 10228 joint6499665

theorem stage6626129 : Prefix 6626129 411743 548254 :=
  count_next (i:=6499665) (k:=988) (c:=404469) (d:=411743) (g:=538026) (C:=data6499665) (v:=10228)
    (by decide) (by decide) (by decide) stage6499665 joint6499665

def data6626129 : ℕ :=
  55299214792831475799836608251673217030330180366338668330669366266028443824442722524032534655504531391374314316362362818320964773601060586666203591505174351572196732237853313422610678407746795725458932376195620393094498654050754195158261971884456147872209191636932233198096573099115045601784186774766897770972435819553102839166589641751796280082155043782537519791555856410400567448394731708955979767743011804203791121384177205125163445129097928956905052246111352385760977466299250604558245017338154599172401318471088267718916903990612718365682445817220473277927141628473391352746980747283367334726021109065644843929011815539581074114241990400877543405269200307335421809615449255982192056314542951631654125388759022162793382884284904961017851535994032148044043447598023116982892549855713579282326909934984183293782304067990228371510477040364326096948756681560596377736522736354679755675764439754457326565174607211920739212811477235527217886536189914962514830867211721123087920515440004427248559339615447383940840725076306856977493454939495855177266606239296315825868492965256409533665830874325633359426345031296329214702250770405484613160074823039958893197160454736228784943171123774280150139930448390008419253053459698132140509117561829048622216060615959171031551248830941063308178035005601591656998255925529081491320149409057634743104108298980905330907151377349435276135930690737002764691047898865957346311868293425185301625114148481219426578043336573265343199794886119474515114797769871010250561736461120964837761067936902121433617574732891907336513951214108893204720766027672959299980903553052974601534358746213368534252940114579461049607160575613297968968854406767208130513862126772773152243950550474140893545329331591737678564904901376979568834682353802899024751391571661223959813913894964632020719304588227652252576387289486943458607814209120557861219154476782309580747122050927467133285027573640321204795759061736936356628087872591637809674999102784552320962719276475604481387254777317517503075760427221270762716152261803426594507235593023531900181972681939786140836804277283981797707553206505331289865182427574220627740271836714369665513328448751803553830675340754329431923308713970688618121458546693710950661131952023445099625805937636222827359331371426477329358510008696639381494653591262056316275635552150212700593831610985526056358309856338425816660801747241817423901402370152746956497455954197598408412051561663873267949682336233547792035330009310700988317950120284404719683491366970812620379704452946453040293868601442416994388015474731212238872018994308922804415672426522471668913986841815979228085737776910603324909618714650354488285273790692118212784595893756723641995691682241897665451185191331425363131535326523644638031545210061799359727696074949181438824952605651125983

theorem joint6626129 : recordAt 6626129 411743 419066 988 data6626129 9445 = true := by decide +kernel

theorem packet6626129 : block 6626129 411743 419066 988 data6626129 = true :=
  @passed 6626129 411743 419066 988 data6626129 9445 joint6626129

theorem stage6752593 : Prefix 6752593 419066 557699 :=
  count_next (i:=6626129) (k:=988) (c:=411743) (d:=419066) (g:=548254) (C:=data6626129) (v:=9445)
    (by decide) (by decide) (by decide) stage6626129 joint6626129

def data6752593 : ℕ :=
  55302162374272594074972009844337308799348403425200027438336153722880371172850682609674001121198486968537077176160886707054577003839808712824207849225136996723942823497878168167142152353631722549989789910923007564788727137301485148137896044501839952792807618395180670946777539520966214812188832627442114017990615937844528323293843021920691710120592525171674507972335502723713393103274095208809963625764718519044240180556025075306269905084066180707218366953969369491568278981645790878994776036249911472176854558254036627693085119699753124355323113889740228888702818077291340592425085665832158278917601638106212184272457144044826259306251978915319094509822029333172671370972492856552877389200424403316153685669543858150265337954029604097058653746614674779973364895055699868924603757516784775331751783704057485823353559150775594778203261391182064728528632323604326472870568097535363436151046154678696282002105083426605388106348208979896919942156367690292173715962165037758486295444595265535805692678938179155232667384199270316659309248163929990672884013157138890390435762088732608263335422957481155224429080514596247972956852302963923471429775171086231843562017434244790531137222840352076931695889612481784440432179618195528486588517918438223070357415546373709022652230525755879343353049521693409586898049377425942574586044533649873114085367352754071733064652988947693985399232541960288482114838160940403871430010546311403824957323151616674779472352750866906855608511384164981630785424216084962271464537335525179623971742286401816791846675595674913735504087238333689142194813127179240319298349674431167688728808357983043206325574828541168509145812197042579854236570709785153445292520263256719358413170165667458649355306534830386427521225244094303586203223731606262003108989974949095694716865529029105198203103893702074308150676413550460632150069667721023905003018836226183170202350866358808520145085738381583332023687448931262006480026330828307879417529963168541998518297918591904074903076414123531947880427609082278650928142074286139977231246966345238115635405444068107179385914614524770424384654296937217212534016199126404455072700216606068581332629972596622157782407654836215850143098013603348639820320943400892327919278137168508122543628517475706291436747646894962808392159293903392326688242405953091087811922207280928027300389983423539723779848691383085370232452517668392332937019635645601255339124063084364145949638135812163338572446456620663504355189143896521179224804838689653012328129475403328057617365407071739972512918082854220615131589694112166205857579403663221974115008236204978628433546866417787521215415616257419873466042182452669394785833280912556140282505234066756429481862359865860781923292595357447624343347032317836245018999271684705841495995273917145889612556673693934458

theorem joint6752593 : recordAt 6752593 419066 426432 988 data6752593 9567 = true := by decide +kernel

theorem packet6752593 : block 6752593 419066 426432 988 data6752593 = true :=
  @passed 6752593 419066 426432 988 data6752593 9567 joint6752593

theorem stage6879057 : Prefix 6879057 426432 567266 :=
  count_next (i:=6752593) (k:=988) (c:=419066) (d:=426432) (g:=557699) (C:=data6752593) (v:=9567)
    (by decide) (by decide) (by decide) stage6752593 joint6752593

def data6879057 : ℕ :=
  55303431389900508081669273252288087466607743053456074753597010399694987943279389942904036638367043664143896566890284073480945408767418862039027147576515506060792610410490778616650757243070691238738048408211622222044980911350517657757752559024926627784743607584025857375747397887155024867573217405338707379094473543393012343226445330837413559390754855737228577307962465509461478858519790361650719460455487440170652933774147303946700416358262263368288312805735897188044806090893915192068050769673801186676025779849765747606426133645140776947072898040155087167884544342809518551630330801887036332374481290021498301272860847453446970890669058833429144960707662142434397143628380752040380201931667894645098069950350000360997412086879891649868684412425800060382449613297066270944851675868331927345784136462915063262987060658630907627768720784753495012331239001378000698997526500660630277681364878605653483918927645526214617243649917119577823738934882376472647349157154276486338090841713764666758506145032714193371032576231237688607170872315721366857210784396276312653669631455182639154854859913470538165695596647669043941661177775000830060676412742063310033190900060773253973489749277141250701301107332724309825060092096143308837683343988819153715120154831483656308768762058023549077536042759705325009261236597876150384791485987089870627680903049828054066449734119232318747985487166689038930681091735748689737905965048364067197301576874484880792581659336161994382811939383651685901420444068928672303580470137092315669546173225749906119714462152639733635302723293953000747245962808484528827723756901283313814690578904491505845301748919389250073013029155329337619237107216642946672353712965686103501046715681488544948568689650378531496093698865954122739021078347713445480611213838449317480255965164081739079774741845185869100787555632194287467202084950965447323606545184513994781753074208721457294945503354637512187746217501530096911332601951162954477966439773956881269972884662090212820473844692706829007239223192968728294484267254128367841959435716737013201277601377528851516914574365626089176327595674127773241785207196723301787130762401486628844420789815615216606002300451176082002430848556246937861068015569709653468538646453305956129098326149915552088026657428298585329343258179282245340364612919554644481624867131856291461488303700622205508626433614804856824013168832422194182815705647030374475876767795768662227765467928890976770893104126487356738776470471592831831908322402988777707429449130987540709257311164645352416766056824342333298015097742103951866662133811625223538729145779940434309313057670843621811347182455409266056137534741275274815866365011249451122086729933802767436978783763071119459239603312050567056458185350664872174136211408628718114307626656276512498544313877268955200

theorem joint6879057 : recordAt 6879057 426432 433757 988 data6879057 10587 = true := by decide +kernel

theorem packet6879057 : block 6879057 426432 433757 988 data6879057 = true :=
  @passed 6879057 426432 433757 988 data6879057 10587 joint6879057

theorem stage7005521 : Prefix 7005521 433757 577853 :=
  count_next (i:=6879057) (k:=988) (c:=426432) (d:=433757) (g:=567266) (C:=data6879057) (v:=10587)
    (by decide) (by decide) (by decide) stage6879057 joint6879057

def data7005521 : ℕ :=
  55300056121395661817105050488673455697455333726864096040646445188228411917539841181485679606728557311514308276171980639608342848315130468163595792322704334787503063052530378564393405749468945492134995588002258332692138327510073247903810016095569832879225603486314217783959750993782664785624544088351244684347660523107591094497579407129736119468134752271563529107805953550568247381449387922051645407852097206539021688933717694261667248769800932395572262087819839418800834166703091930608138147474283906443400109566452250075869280384170470698133661686173605271722783464578242086513053024449117838802599295230019569199675460735989114927968821682538220612505522421823848237433958487092778803792814573780111373306015364405793880956026770365989050558750182395764001634459922773190642645140383850526853613477266694213548732946458578743840781807585648059900742815247026968915034807295948581201179186676557658873263752752088956730978373068324516671501893621794930861137819774124863941568032918414574065585000610962047794784509494130363474234675684213034594421944933487394560873750836429824625053962949842603452509266737875773604821185549789403239813209725978080957468397856488246417849153331172349416210911832628261869723267567536417230843925477215171362399835510819214268030171308032245075906185773403476544680106896286144263547065240978154480755361141755430947979016294649692917968880503298320509213905731327476213828585285653389907838840725604353425656981783225297665808116028448479205010166296370343705695723699882519838157601091520187269391617230662098404486348841145657935792405920015022331940939527516715264193376235601328224510879195335272760834230324078595061035474081207047961328208579730652150454999304887771393946908512783502675245167713961517074863305416649549773700965645037478827525535108421355079428771329561488604806044306174725752486033617447027360000730060122829277456634103663254014069520533916585309835733214505056701711983786542670027857154264174432399559344160501246435672332559282340468668736812916569467817121743313220485627262190645386688398131137037364112384941825848640553897729814658288077786558971064734978975805982175721098351966270542763872379904466315660316072089349322288142014157541574489321570685887303032205377206642361319879318343078700515871345889288073956346162390561187328205183021132544302336597449099142743996025630046075580892189706430216398995844179450573626646713976245440951834840585809102565031947461675241668780870842022480049128857848201654096481786891695693674382398630292397850461302925602122975202134160105238632638624642719814706533990655501531026015307100993074166091830538439786845489221435713378229438924554484396322102077120690828098511629095288285377185914304368995850056921329398299884794342427597004113747898322179976160230911334260579549

theorem joint7005521 : recordAt 7005521 433757 441067 988 data7005521 9721 = true := by decide +kernel

theorem packet7005521 : block 7005521 433757 441067 988 data7005521 = true :=
  @passed 7005521 433757 441067 988 data7005521 9721 joint7005521

theorem stage7131985 : Prefix 7131985 441067 587574 :=
  count_next (i:=7005521) (k:=988) (c:=433757) (d:=441067) (g:=577853) (C:=data7005521) (v:=9721)
    (by decide) (by decide) (by decide) stage7005521 joint7005521

def data7131985 : ℕ :=
  55300479673802112089130069718077020335796665276366575418981409190240339076207805338015304570637606602448549577943856824394153587573657725530927035131874961450966760527686314154249434977583250835719560924790148432524676377182903669615804046692660633129181634205218677207050973940018303060774706637106115189590390505014129556882537207355466434883179942827272082690713861927541887071983328231472739808717010051669862042210917684060869754760571447247352123317329368008041080754302696913703442019034675655467814984574324568179858614903252642323843435349549931322661535974904668442464517491523372174678824122290111349067577279725820271314365175158248480187147557203286356335345385445296931284733034373100953319549529879685445180038934698793095557995804480347470364199314591583460593118412833745831193409207783160491916090496638848519904453709882184672660520421689178114356541115107056227728787845274361835798030491594251305121656249896493458225260358168124164656172694414255722915412384801333828479697985574817302002870953301936465967784613008063960936507893969008747761723521868564439525434442534296665255658365491783736315658211472998175978861186550293077779952416824565080870724365166953632927416092578586629719033377762990324716819494295552220228083367356217377634001898410135913566380152263664174682176780153028653575974929453091846007804374652951559037484465443331143783461467394888251936510428902385982987784024563330539323826380816759060078250362714571640089234459117601876003825299758859228210911249120228277490017063740358061963517294611224144281621342779659139025713600391887288782828386664290814992081327539875441792394474893912235065180355573303094408536032458169333464742037988550826730259135959601104406356419470098826246821051025651685510585121027367997719124691314253254220042795634899018837491722124005337638162685856130909305778832570467079185980966087008982342020603107325374854255190808839927247229903543663312200686025654028444930796219517131992312317038855803548879759665045237206380365084485794473416728611205895387425834616849796791531716170185340694947670087312222530593050646699696657909828281904872066273042713439218515085079013924749256317780377649827797666295013144769986207723880517679408824207595593911635212801134943363171405223191881868162009828619347898024956623496368826294969207741266269113648992096469820261957931165952613248928344405066479434616846983971906045272978674652919160484615270975636709540668779197819412597330789993846359843049015754667791794644759431117432167039964444626918908529587554406022032901995742256308256691787046414929792156600100132044609387438705843194025869411447936379900087974099738443556356880636120437648299891217980592258927410553113062043558039922514159745656015640616051463806703538660533835802794872969906331823939116251499

theorem joint7131985 : recordAt 7131985 441067 448458 988 data7131985 9406 = true := by decide +kernel

theorem packet7131985 : block 7131985 441067 448458 988 data7131985 = true :=
  @passed 7131985 441067 448458 988 data7131985 9406 joint7131985

theorem stage7258449 : Prefix 7258449 448458 596980 :=
  count_next (i:=7131985) (k:=988) (c:=441067) (d:=448458) (g:=587574) (C:=data7131985) (v:=9406)
    (by decide) (by decide) (by decide) stage7131985 joint7131985

def data7258449 : ℕ :=
  55301317735123927027342999720182204097423724425181972416806618561081745139714808181041761375495400319699689349718375685176511754952578464218428196011916792344062076423103019324530150114250367425316124947543089616513681571461129224218839841504004641552038856154960153331598016025432149916905975722300547714270599312770594048749934193428530729956749887641907221432864237675694117939446090660391008174560939595430147038290972640381260444559660762308608811799979342061710423314810199318484371437402091610983450150084841196916045522410056220095702273329095968340787411946759144900425852301995898188964224827213724125745873834994616795897200903551535906580161441810557733234749554744554605247976663062536382314763952168881161434122147342293703651638900373463806717870347784201885720805066246860249727481628150219886861546952756663279819979659256774291937687715796686716379526462328231633540960360272548005206509504810068019492647498213873262390758582157659851694408268119540299921407024632349543616370569490660473563853375456893304766194976195790850006210441178686276105961987747418596030223929592449558972906069105966369473502630418606455309902459396464708258908790240722164375717819033033526763343668439198122221984602036863161385909264892811496628562373501437592286059063047880312285423412244234590611053806246292232448897340480803504696916954060757022119621755063820999292558031729689530387690868972939020445896512609208145072861392037016227885589694598393183873544280568755047397292610074138634426273698052514215080667221566157799852920132486010070387422481206563312503960598627796695966577240344529578071448211175064666417421057283626623824282019568820059871910933798520566625495654776220546573531598589721732468852676328553046829410494151125457339802953798874318437585728196271931755503999354520963799398455513782545658058828290726656336554712968813568027342834214340609750976676285026887029002881137269934225121287704190931143597388014676370622442618159474408503730346969161475721423125038252256294358384451200389784293589251256776099540147520503621510477624884227949397980772521318395653776403398710745004346812736816412750946302449580470644964302415292935115987717572088741976298513930989125980651860040169305504686344022873386508522810140889815720478716250285956571195507857978990944129806590351752523741141860794033131803493369796816472556366621273439910690091956778204634974890062439964591012556333276917465575318586338927974729448015284866428101402373068311341760721942685196083133425478408941650149311146399143557684266778695336442775565426495594312374055678117714027372993749085728673686363846789530602382935947229856976911052881390005195346052767947165306392351613072963438232719675129998156585980429808252219005473118416144101570835897059990370456731298741940782002339078133322

theorem joint7258449 : recordAt 7258449 448458 455780 988 data7258449 10110 = true := by decide +kernel

theorem packet7258449 : block 7258449 448458 455780 988 data7258449 = true :=
  @passed 7258449 448458 455780 988 data7258449 10110 joint7258449

theorem stage7384913 : Prefix 7384913 455780 607090 :=
  count_next (i:=7258449) (k:=988) (c:=448458) (d:=455780) (g:=596980) (C:=data7258449) (v:=10110)
    (by decide) (by decide) (by decide) stage7258449 joint7258449

def data7384913 : ℕ :=
  55301325149874024987648167933906775045195575928560866860811258819004380265206228450469894173514899108960304375026648068888694012448240081493699399845747976333186524992245543361754163493765227613717226489652785815365413412016243861641977897612701084125813782503520417440924950903043423175588416860678766553902744272595153163371558223862914278497363995605529698898437712241203603360224402243031166921327089167033925161236438050416463486604426391605786776297730647709473426303527974080945703410764003126014290391446731540558594491781815238911781398730460560270509339350505639812656014161048685774314753548577270891825462928669041337034545179252091934126617348785728806678819824694970439196193028596267414478910134885979452929553424695080114497714239307449029846578123512905318290811447643406374290459590389454825906102154283418689606855629104385507428791850720906682101941159025992339897907641608930883423665524808341082249263910174220487344858527608246258349735365727737137660253952408803965414864991333121425844487850948760074526208218057136528982936929846622790585307145543245163288062786410626365544148074443157703376008370710381932355629886412569558686680968732894070404444790577037947316014851296723039406814975849852150588505781701563133033544930830196979244114752387378607104986327521461755607440961615457385220782537287763073829849203159656790036889703427263768366646382872776189815518234099872205270430894923593046540706165586494837660915368074304300002957612112899992278630846414003383695425018222012358819534032246136002234120225216285728272080134406499214355086994479851923225156107604506219666148498399080367514376877044030160541448473879954200127041214971871210304852742610532925029505507924899823996332798182894280069018451126255989964043582853345403826515298208712559585017270069741298784429971803054650276511371293474603783000279346356616838464827984914954371417472172461221935727559192118976923736922561451425853734825569108108639940795257347839340780818385931974445642752305189583335456893061878287582818946921292350807907577501766213194156569202831668509944293979101960996833177278042500152465479707614443441571731561800995236261324525804886128247051835746042424477722455909551561160285770750066614050400025094148928729586403891259680549004341590872840514040829608939200383824925302489748679916759426591173839583174406365327098329624227231636580268027722205661271764715674365442296105459025341418136120592977484100155852714898919353395552866911361519218593542979286113498087383264976920577868374704285635304681589562218356284520941415704024939829713028895730015769977700790509843506782264044444182904388256379225299985228018569098042907904570219266829841378269154414775041649748439738511646785179444973107221954225222231773752790729994106871888924819752557938951990997732

theorem joint7384913 : recordAt 7384913 455780 463119 988 data7384913 10654 = true := by decide +kernel

theorem packet7384913 : block 7384913 455780 463119 988 data7384913 = true :=
  @passed 7384913 455780 463119 988 data7384913 10654 joint7384913

theorem stage7511377 : Prefix 7511377 463119 617744 :=
  count_next (i:=7384913) (k:=988) (c:=455780) (d:=463119) (g:=607090) (C:=data7384913) (v:=10654)
    (by decide) (by decide) (by decide) stage7384913 joint7384913

def data7511377 : ℕ :=
  55300055310217365959019917719488191073399150595548989797196836363638932537540078050280520316935975723617446856477722521683296822108290932630795852108191112284075385093196660963087092096440763697343190857823425927410534798437446058562678264530963539993700012189277752967650633904831963698766334489487997805773345031038532675867889761805538168589362077905331553325413039385916646885912290781129854080734535712013336304193110968825304026742097652440313049205941058606279957061121265775502881360201098125855942144668433942626161169940612897309479488687938191581270018977211666781206039151575445125339493166809381054961652947367600412673916120530481936745219482113893936350507679153020974313754213195123735065493768083985626330007658860154375364635728091364721648705401893593843686525285217630444757682693450462534754364207936797012271321114470816772961278549617490081899666176665466590170559685642547506993731223071288036495413071382947855977603989063995965783953333786693172608119965679355234921527351444082150897342277954923131397021295691328107883777147566840519087984086310043557429487059974936047184975557219231265670669350597292492102293240092456075101340973643131900884579760055686616545213154348744037610329533156830349101418336974024335302550723923538642895112255561777274651837843656904981565127772923476867893866786080499990521667118567427353291252002626645138577906025465384189525849924546923860566213180704196860550654826937090386899642871923584317762241356034059650004476061066020231649095157748400269530191883086473342876809989571656702556464772766752374526086995521957274385188069768070301889817841874961341609432828011785340612265781335976302931880156975774370808618643040068600311223010146208098172174852396680888884942576798175766944445068773280059673718742460662584907202398669014681160960793481426008006799106994385165801899489000984185457410807958615760692609912829724062231553419955802672630196027335582865129205574817503234968720357672163438384481257996069460577954988218345937805041183199401101635125161412777161330155975009422110851613713518941433327912610424479571296594367054109548257591009935886777684395354856529004799223368285940043167533494597226266802347547572200477654196754424574857435103855878555624227498763967307163267360863106062135965395274608321597558607764898182186307780430209295889150316173227858711743487797735651819131158889486363707488516551004512569931213349944353563122646121173809311796950103418149007656294795564769993841221007209448308260892549284061763243041404979909452809094148657832151368589831811565903821668318479278310547503370958466957125831704469337706547483780227139716932407617459986290224173788112203197917847647629345838978611098661829460126873426273264863495523578544190143245815465989637660753421958770524454996761525756563343

theorem joint7511377 : recordAt 7511377 463119 470413 988 data7511377 9971 = true := by decide +kernel

theorem packet7511377 : block 7511377 463119 470413 988 data7511377 = true :=
  @passed 7511377 463119 470413 988 data7511377 9971 joint7511377

theorem stage7637841 : Prefix 7637841 470413 627715 :=
  count_next (i:=7511377) (k:=988) (c:=463119) (d:=470413) (g:=617744) (C:=data7511377) (v:=9971)
    (by decide) (by decide) (by decide) stage7511377 joint7511377

def data7637841 : ℕ :=
  55299213959136541273502019800678419732081583993761991067428661890622923880234195027266184308411399443531939811911054999673402532675663021520558805322838281050783921016007900813829603366871529698809281268323238491955575616407432948748029891304347657387937147179016122129704250940001208958750177762357024668602045835578356700507905722867684577120627240168500970007060063391783880431133454660431535970003845980438541263150338136232633066495292423363783295410258271042014811486735031686551958284224344191557113247614310875167342473027689674957353359240114578685442490043709802804593213374695884998964417864416029810434871575879197609050082806061003236859655139315863436899103919160037979526799585544796307145252034595660925967935698727687832443372891810882692131078282574948990590439468112037048317194027846340648060251114461353271169270718851122632879181842477728830258573180909020534779124481014701844172251050838613141380793942547683545101752154185031108717034834630635299022430117714900733275865573006232044339033027698433120484551278520216788468434116580273015008392805509650827291991058114255035369590749919413993006037019795676326495931439120972653790080475460974784171819190960503652273905376793648922332627428431723731912503535708300111097126296141256574118579878550078796384412049975622023321386830014169350937887234440257725748584885348823656496233379466694769631168533274282202850379803367614342977374811485107529129147099087714607652607923569213522885158382427398934398434862110731234593642772133244634088230797910095249707630830249274590216757107063075698832456239706605285437018472717180394529207162225151744139208873003168763044225480448840594100833143286896898983107330856918542745190569756823693993926853268437338429798716011826696323305208845148463005480426022296100662636415077166176159069233390010376627124026612242020763330040682849436175232871605763488307928956771258896369165692221494555669565874744334437150532442174713891014792698455290331854585779240068529783948114087002321583325897903038745911646041305353997729783528818406025653669222271431601093168312580294342694813148328681079185117240963845481588792511475760090715805893913349520030061337306912723922570096788717620105675993346331788848178275458962264483166570549265055131487095813078665233911343735102644288445778882984839598466875132166751720500488934130588470330106754087501888082941208995442175039308435591622435217908966119697442708744003902676315430386372348754760492555881351490043349622675272613543685258427105065832707105185760451106792463838042647472553148710598928750647566526566983726310901506763060244817757137401159262709845108971212501041953415683845220692928243195828711780555651937726501027112144184490462933270749887731022153356000260224154731125901563692356095951402633246980631456083553293

theorem joint7637841 : recordAt 7637841 470413 477699 988 data7637841 9696 = true := by decide +kernel

theorem packet7637841 : block 7637841 470413 477699 988 data7637841 = true :=
  @passed 7637841 470413 477699 988 data7637841 9696 joint7637841

theorem stage7764305 : Prefix 7764305 477699 637411 :=
  count_next (i:=7637841) (k:=988) (c:=470413) (d:=477699) (g:=627715) (C:=data7637841) (v:=9696)
    (by decide) (by decide) (by decide) stage7637841 joint7637841

def data7764305 : ℕ :=
  55301322689041338995063899060286070586155408083851565869603847621725924403227837499136615194756736856679322769278043868158245535000729082887969873578955126643010537658744170819775731891236099708232599584398699097121478076203184466675340445804194317465396605552735743101728073598724596251557751515756672706758384391897059448915478265831091523710335380204819955345260877565004823597486977561915842655689213648788492657611997157940391681741141113784215443263322819560482298547392911434392465918422838906698273528577518230576570733109235294833844899806019301172172213298614117387777568216405612928265856765552424993698402283686421732647950809760420524818539139481611807870682974324898847852043161710326632467369672686619946443425139032070577335293631493357631751090572217467749003538005532887244877864743658487246214608898948244777934872351995841872115394758822611124143734573132228657032040601545186698796076279281590943943215084548127404604059837600841452218460205246789042199458309928982459955237953745567383612683121128973980239292549888896128630921822150837543009444350918609246394681328637905651769756636438573973663499744277832851932235170947729534485817404571069438780155327922457808756301803843937772912838644884096166560297672382331678280735354293209416549814977304614678271355451221244300801538383737375209129142716527870735536111643964034916325446396313072842592134204717330916524005740723684984215449648910254645387107927382771297268752532548016777908456682142742075050202196997224392285307332617573062917838468563873837941059620876826062429572132163353313971998809120703691017117720870719374051273177995435210470308697520457275128378514964319839906350585400779335638274810162333075733005842227754658990171189308932622913733661440421935104930168965269594344329022357003412152313076587485790674947504061523906086086945705994978016354705090061628644013470239454071055318551178155011335168759030913825192497830382638095534381183671430324375174531406899552124402754806345561099903596156444868196678535773421708573966657043678930521689672387685339699650983883139623827546007381186710906577613671297234769436677370495894345688684341140518162314697677083012082269714923582215269156362813816983140536761277046124142139184969203878575440804778911103527489915346079934249911459864412577318823398071650336781956241934138762688694612639115101610007313427773803934011532921056039859990858865573477635788190492782019722967315887193787420393608816362172012309864290423083629472080137886406879096007604949341605381628953955296090047318019407882329176319201734365555122203577889961511418534978843153532499078718834966327675934270166779302185868195222753870474993042218623029410184793155931778739672657531548464528286311905800206140457551747310176699003394675717264520872301764078658218727087491203

theorem joint7764305 : recordAt 7764305 477699 484990 988 data7764305 10242 = true := by decide +kernel

theorem packet7764305 : block 7764305 477699 484990 988 data7764305 = true :=
  @passed 7764305 477699 484990 988 data7764305 10242 joint7764305

theorem stage7890769 : Prefix 7890769 484990 647653 :=
  count_next (i:=7764305) (k:=988) (c:=477699) (d:=484990) (g:=637411) (C:=data7764305) (v:=10242)
    (by decide) (by decide) (by decide) stage7764305 joint7764305

def data7890769 : ℕ :=
  55302587579615240179213603370066377490662149205309447734251630340917470362947830215250506266311723624679693501956238154181801602525048280292071304756452616342022710982048521173721598501528901897577683422817307917203237993821104704456044171400187807488083822308813545426052586450677609874502045116756866498724893138592188275717642994458358069583964193232652274222240494651357699477974425567942509686870438219013779652812721172680437642312078507979494542978811154328275869809470757424238061816405060564227893862168021831952632284871743057145195782668036173440344996372571336694778383572776383204892147011119003259090436893139329831726114839417946241855378162312879937195612632653783526592439939119945593908811725828928508185506313269357257552994777772562893970734648825941559737011980243092764449752859764289568844342666355611773319690697836083322115585117256510679136929010765607151406990373607868213418128571850748614551734215453807832255610769621625473353747130896364428282632029126041249846936833972385833334807564715318474003383077675246339364176038208617491273774464053734962679376696804351932764003946858617926091390840570163655618703952243861751189179336240717166237442817046666737986342101643791111071063017921774944657284431407892478336133534937691108740104650152342823594072623050407223472610804049814471252707792709349569070500290167966805314083372266134725083172416593677621201792627835579871110321434953189551278054338751878312299955198290384888758478403937077184105604110278500470446184189845536112951520086068576474114225027397550224929090134590925485773299568497211898261758979847136298428585161498177640151948901828477364122888680939825815050082936154734964292778788898971447742802076907946676533986896788363097307463682849994537935772624228270440517645770430360526594529941571119216475886189924676630204174523148103438338892336961396343191518918112606585135546739630429363099790008161836851036886036682682811175246524985186338857545312623363796264426227554094990967452541501389033405351093387502416314945088455636927744444810762609786648127632780774459314211333799517062059939958716569678014481665708285552617558351864828975926402196659051194585444954307370159156540481637499171630968203100474246650548652535226350438025361431698657904892775278477943373384718502718131116046563684777054111127179658472011755768068647388612185596872985141493609032836183880774182787595586775147734315198961959225598732224489140739870244749693742786690434049840138352439115877898627521964514355919428650745543015528245757094450008115670562204643881461214854773979105034288201172931486960602542353800660100422924195658286298600960970625033860177481444027267191569463372367055445718586333077894299849127523940934247392755647171340838339514160163123449766008422780747974073253787137618761704702

theorem joint7890769 : recordAt 7890769 484990 492348 988 data7890769 9652 = true := by decide +kernel

theorem packet7890769 : block 7890769 484990 492348 988 data7890769 = true :=
  @passed 7890769 484990 492348 988 data7890769 9652 joint7890769

theorem stage8017233 : Prefix 8017233 492348 657305 :=
  count_next (i:=7890769) (k:=988) (c:=484990) (d:=492348) (g:=647653) (C:=data7890769) (v:=9652)
    (by decide) (by decide) (by decide) stage7890769 joint7890769

def data8017233 : ℕ :=
  55299633392986540182770119761151120663546770200614540122377901738818857353043679031156011789702949633985162371048859042482612462938598113737688886585243304257738460772818743601497871520609537123251525970540632092478666336460392140451482155228428100162762663378441897608748410699155682628519124623524296282126298048589704436062032445055806824334422538464359205067616596744023808114281846659243414529821337075130389819766493214440679950762726070137007766192915284241943560240414438102500907143861056837658716839209148397118145756348579335083819936683960631817790529699118823977138088649564404692448981876828635995987778350737252841563165387633349766626056993084878714787300751249611165207098283950025011422140283900095277557134774951484937034729023778871382442809870911986560421220371902540641285395374423320466900353753351137185004430045880535970409704810406628757804599568334069769906052119790723225652842894661819865124722230075485116045782864852659983245866656902714551388701288583376990579960213092464489522651765711456379193944295913563525987463482782724755098270869511948847221820835918415713201037046255737363322574015941307879165008306430562474754424810704639594883660751604734274042554630664044425836082679777903500268930121334245951629578917196605927700431408432965586751602896634621898163265149618319192088320437939924722886200662979718165747885875387079689847340156199494875872105778401025414863001218883981213707214798825202823176821380578764989692281758186566841171424416935546603048287339333767214050041038198090126636904142069238259343020832835637145929607764792327051056189189455480480538176455087717584763365994669222753101949277695842221653490991686337484173369305489344363356191063683523240050246249034827234703127136605159944335811723636523398900184202773872178156324318478974301177790077531226269923779881159947557660263850554517325176577448057084971848471018388609220046326236891707691591390719129906370247108661776768201280704246569782338575296301468459986884650001437487394176715185203717460887000502856372615130646520971574844015219388344444875721347962873685188667826760529664631397668496334441707928121212932610795690333841514518744636516404419330838449848263836702272639698174739986733059445959295678641757432395588940218301253172814652175844246877814239058460049794582272778159102130442110782998718287423648995985766458504838266450212737998590496909430735513478155687699635972957684636106921489160460455996262671357939645800982762972008566811008522951227589114102278824711807870474721017145949672211991812790155700597347686158416669057551820095512692921135148803662567923697803972202486047054058606715122873986514905467446633589889106448325345163190108164792013419090511668022240763909496599017826257961960745199254903258019110561402407509584322872134209077692

theorem joint8017233 : recordAt 8017233 492348 499654 988 data8017233 9281 = true := by decide +kernel

theorem packet8017233 : block 8017233 492348 499654 988 data8017233 = true :=
  @passed 8017233 492348 499654 988 data8017233 9281 joint8017233

theorem stage8143697 : Prefix 8143697 499654 666586 :=
  count_next (i:=8017233) (k:=988) (c:=492348) (d:=499654) (g:=657305) (C:=data8017233) (v:=9281)
    (by decide) (by decide) (by decide) stage8017233 joint8017233

def data8143697 : ℕ :=
  55301741290761856674721794589253430047494367618862742396115577791361849836176098993848544956361927346917715012524509962457072060617390983805060461522964101890929073782021824950140678227174481504179518859254353358159479510389710954794507960566904734057906437774713785860798592071108503944200101077812814013515787734183425647910001094304447823485017619433884412100953626231834530341472367522376234774393078343780970106181655177498132932752903847711663255486240692193327790733282369370443174061027996340371428730513301574322131388950931941894839405972010971106581468462714730020068498052716540490627349307537033201410239763841074526780041554127009590162962131648383370672929506186654679687882490151481541260815964807691780567281755844412582754482955580880774926305680671616810847132834640028352388507524142171718011075148294390227971361434521715206649476721505044573385741532616894681837195193023344608895320414485041633232050842853040011235686123198571878958094553539697723621516827543054263047458044686314762767033127620785642400456760692314868333426308825960567216712274049650819736515993627253000934078310576164460552016468824163776791262330436452991539447582089856717684887662738574876609752401344606424832675087246910288933494211030614170440130622260913538968095290016090259555214522398375790131225775937970702874081970921754546791420133435237661044364947678806945342599047855612912657173846578423485657003553949901173105288246608754062414699721294553746716337110269552057953186813302295078660371942531691161603030780821479669528665487956969613091431517084897425517184041703028401611914335808031103550265209670233289052413325503443160712904518292363515744255572091970685053388907498264234390032951141470555491516421059369331372899234509401470109032955299562633053656026665622636188442810991275561632999100794258317790393000886840400985975531320051061048682057362984563591717700989191343806859143800677060223428825454488536755687684394090229159272984849263323258404731734552810175464561594915283061378355659066105942395546738842398336101374677519229133844796666743714842850614616181036750152163258142467945677649282053381050336508845054906930250330453037736289799261233988412638352007419369023313449124770468395029147490782144230684930556840546350292221498167400149234836182586025403787501855463693909777355973416114759015032359615995774416805845082667341965737632607889984279673888695395610938759254459681352600673174066699516390794214717004464659528892062076028890778375573069640786202959785312214183609067776569975664143906944495596253818078377817874993878259965269006123378263799136694718572989611129066934299318282636314274539634965424427867603394173932927313379393113220332752922585602924974282154227589077972953025327912326425220545693283360129542430112831793010068375707754929734

theorem joint8143697 : recordAt 8143697 499654 506210 900 data8143697 7898 = true := by decide +kernel

theorem packet8143697 : block 8143697 499654 506210 900 data8143697 = true :=
  @passed 8143697 499654 506210 900 data8143697 7898 joint8143697

theorem stage8258897 : Prefix 8258897 506210 674484 :=
  count_next (i:=8143697) (k:=900) (c:=499654) (d:=506210) (g:=666586) (C:=data8143697) (v:=7898)
    (by decide) (by decide) (by decide) stage8143697 joint8143697

def data8258897 : ℕ :=
  55299634212208934371605578566489108330045602516324639391002221808755111594557144417723672456230505491219814501661300655636715254422947718753455287580766468548016184348492764551298887802266953164390371712457100758773312382239011969440723499451316939136619942402565790784438346278066852839147060247272021488213349120216836192776950876202015609541666197477119743768060638505609440168840336591301751225518538357568031723633322044263607582692514300759873387411978453194989285360847620173486807105611120007064523904387116926191094674283285396953258051221577559841296903339126814612652499282672184883284561692717920530308376759295669084937882247563956825692656382368161596967430574084599481590088058759229989444193531237302787378937898511672212850168373865362796949377177808951666936342763557072772347072818180802156370436882190115690602663137878165755349884788218017157189856489056371090286560070716453071464435345690666876961009664696983076412497294811930101670555087850053207564593708622222411956168541675529821468298289908870343315347735388849898436902409760798160199112682103435693337909273531601461272666392673339965571177957166232620392545386521587311313786553434604315382200038672110750318482440183879452873134900911813840213862267801003661845164610691291203435164608405098620157276583732343221247987047805585737435399636498830499096701698927857467557178292540670929613359300734054143063698940047118670162271099743343209171906749474489699186496388648919324253573523663224848854398629207987450728502310238967171380919319121216831480789967156650003277861242643186744979316448333661191494169552793816771107206566315736518543402830698226438921822842008361868131299007892869515483704905515550593220722806102884361172514491282579532419029836244040084838312401947178245031104705798836906911350872767357291007824537566753188393236229566788226575089165119521020500937524040309367830127372855197831176103465856760439623786046474348349991281301154791272048278858075798891660420763353464303038104130045845438267287232344762257519565001596213652368858172193673963143245669830512810578053434533491110724727108657251815972002621798153675418669576590376801064603474183433957916807716040553063387444094394869492505985554484214768840153796179878251732516578603298484138776988999692914264163177378512525252774801113138394447372337597982351041631609425502406685980730297944904485234371125969535542034936240022841382023199168610853604144218234593436072260547635161600688076205767298119059095622827371886833072315733759189684997939025252469774533965934545960959782764415157446633752011890348721664372739056752627406501325335359183668458615661963695660934864914918062245778599383273895658510188860234237731495707452004906333156915518389464190105754858745764786722479230796328768528814643905151985907204579899362

theorem joint8258897 : recordAt 8258897 506210 513516 988 data8258897 9419 = true := by decide +kernel

theorem packet8258897 : block 8258897 506210 513516 988 data8258897 = true :=
  @passed 8258897 506210 513516 988 data8258897 9419 joint8258897

theorem stage8385361 : Prefix 8385361 513516 683903 :=
  count_next (i:=8258897) (k:=988) (c:=506210) (d:=513516) (g:=674484) (C:=data8258897) (v:=9419)
    (by decide) (by decide) (by decide) stage8258897 joint8258897

theorem finish : Verified 8385361 513516 := stage8385361.1

theorem through_pow23 {n : ℕ} (hl : 53 ≤ n) (hu : n ≤ 8389969) : 1 < a n :=
  finish.2 n hl hu

end A239428.Batch

namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


theorem log_increment {x : ℝ} (hx : 0 < x) :
    x * (log (x+1) - log x) ≤ 1 ∧ 1 ≤ (x+1) * (log (x+1)-log x) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
  have h' := Real.log_le_sub_one_of_pos (show 0 < x/(x+1) by positivity)
  rw [Real.log_div (by positivity) hx.ne'] at h
  rw [Real.log_div hx.ne' (by positivity)] at h'
  have ha := mul_le_mul_of_nonneg_right h hx.le
  have hb := mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ x+1)
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hx.ne'] at ha
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ (by positivity)] at hb
  constructor <;> linarith

theorem factorial_bounds (hn : 0 < n) :
    n*log n-n+1 ≤ L n ∧ L n ≤ n*log n-n+1+log n := by
  induction n, hn using Nat.le_induction with
  | base => simp [L]
  | succ n hn ih =>
    have he : L (n+1) = L n + log ↑(n+1:ℕ) := sum_range_succ _ _
    rw [he,Nat.cast_add_one]
    obtain ⟨hl,hu⟩ := log_increment (Nat.cast_pos (α:=ℝ) |>.mpr hn)
    constructor <;> linarith

theorem fixed_constant :
    39*log 2 ≤ 30*log 30 - 15*log 15 - 10*log 10 - 6*log 6 ∧
    30*log 30 - 15*log 15 - 10*log 10 - 6*log 6 ≤ 40*log 2 := by
  have h₁ := Real.log_le_log (by positivity) (show
    (2:ℝ)^39*(15^15*10^10*6^6) ≤ 30^30 by norm_num)
  have h₂ := Real.log_le_log (by positivity) (show
    (30:ℝ)^30 ≤ 2^40*(15^15*10^10*6^6) by norm_num)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at h₁ h₂
  simp only [Real.log_pow] at h₁ h₂
  norm_num at h₁ h₂
  constructor <;> linarith

end

end A239428.Explicit

namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


theorem scaled_bounds (hn : 0 < n) {k : ℕ} (hk : 0 < k) (hk' : k ≤ 30) :
    let F := (k:ℝ)*n*(log k+log n)-k*n+1
    F ≤ L (k*n) ∧ L (k*n) ≤ F + log ↑(30*n:ℕ) := by
  have h := factorial_bounds (Nat.mul_pos hk hn)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at h
  refine ⟨h.1,h.2.trans (add_le_add_right ?_ _)⟩
  rw [← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.mul_le_mul_right n hk')

theorem A_bounds (ht : 0 < t) (hd : 30 ∣ t) :
    13/10*(t:ℝ)*log 2 - 1 - 3*log t ≤ A t ∧
    A t ≤ 4/3*(t:ℝ)*log 2 + 2*log t := by
  obtain ⟨n,rfl⟩ := hd
  have hn : 0 < n := by omega
  have h₁ := scaled_bounds hn (by decide : 0 < 30) le_rfl
  have h₂ := scaled_bounds hn (by decide : 0 < 15) (by decide)
  have h₃ := scaled_bounds hn (by decide : 0 < 10) (by decide)
  have h₄ := scaled_bounds hn (by decide : 0 < 6) (by decide)
  have h₅ := scaled_bounds hn (by decide : 0 < 1) (by decide)
  have h₆ := mul_le_mul_of_nonneg_left fixed_constant.1 (Nat.cast_nonneg (α:=ℝ) n)
  have h₇ := mul_le_mul_of_nonneg_left fixed_constant.2 (Nat.cast_nonneg (α:=ℝ) n)
  rw [A,show 30*n/2=15*n by omega,show 30*n/3=10*n by omega,show 30*n/5=6*n by omega,
    show 30*n/30=n by omega]
  norm_num at h₁ h₂ h₃ h₄ h₅ ⊢
  constructor <;> linarith

theorem psi_short (n : ℕ) : psi n ≤ A n + psi (↑(n/6) : ℝ) := by
  rw [A_expand,psi_expand n 6 (by decide),psi,Nat.floor_natCast,← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  have ht := Nat.div_pos (mem_Ioc.mp hd).2 (mem_Ioc.mp hd).1
  rw [← add_mul]
  apply le_mul_of_one_le_left ArithmeticFunction.vonMangoldt_nonneg
  split
  · rcases w_cases (n/d) with h|h <;> linarith
  · rename_i h
    have hh := weight_lower ht
    rw [if_neg h,if_neg (by omega : ¬7 ≤ n/d),if_neg (by omega : ¬10 ≤ n/d)] at hh
    linarith

end

end A239428.Explicit

namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


theorem psi_stage (ht : 0 < t) {d : ℕ} (hd : 0 < d) (h : d*30 ∣ t) :
    psi (↑(t/d):ℝ) ≤ 4/3*((t:ℝ)/d)*log 2 + 2*log t + psi (↑(t/(d*6)):ℝ) := by
  have hv := Nat.div_pos (Nat.le_of_dvd ht (dvd_of_mul_right_dvd h)) hd
  have ha := (A_bounds hv (Nat.dvd_div_of_mul_dvd h)).2
  have hh := Real.log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr hv)
    (Nat.cast_le.mpr (Nat.div_le_self t d))
  have he := psi_short (t/d)
  rw [Nat.div_div_eq_div_mul] at he
  have ht' : (↑(t/d):ℝ) = (t:ℝ)/d := Nat.cast_div_charZero (dvd_of_mul_right_dvd h)
  rw [← ht']
  linarith

theorem psi_four (ht : 0 < t) (hd : 6480 ∣ t) :
    psi t ≤ 161/100 * (t:ℝ) * log 2 + 8*log t := by
  have hu := psi_stage ht (by decide : 0 < 1) (dvd_trans (by decide) hd)
  have hv := psi_stage ht (by decide : 0 < 6) (dvd_trans (by decide) hd)
  have hw := psi_stage ht (by decide : 0 < 36) (dvd_trans (by decide) hd)
  have hx := psi_stage ht (by decide : 0 < 216) (dvd_trans (by decide) hd)
  have hy := psi_le_const_mul_self (x:=↑(t/1296:ℕ)) (by positivity)
  rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow,Nat.cast_div_charZero
    (dvd_trans (by decide : 1296 ∣ 6480) hd)] at hy
  norm_num at hu hv hw hx hy
  rw [Nat.cast_div_charZero (dvd_trans (by decide : 1296 ∣ 6480) hd)] at hx
  norm_num at hx
  linarith only [hu,hv,hw,hx,hy,mul_lt_mul_of_pos_right Real.log_two_gt_d9
    (Nat.cast_pos (α:=ℝ) |>.mpr ht)]

theorem theta_gap (ht : 0 < t) :
    theta (↑(2*t:ℕ):ℝ) - theta t ≤ (intervalCount t:ℝ)*log ↑(2*t:ℕ) := by
  have hh : t.primesLE ⊆ (2*t).primesLE := Nat.primesLE_mono (by omega)
  rw [theta_eq_sum_primesLE_log,theta_eq_sum_primesLE_log,← sum_sdiff_eq_sub hh]
  have hc : ((2*t).primesLE \ t.primesLE).card = intervalCount t := by
    rw [card_sdiff_of_subset hh,Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting,intervalCount]
  rw [← hc,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro p hp
  have h := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
  exact Real.log_le_log (Nat.cast_pos.mpr h.2.pos) (Nat.cast_le.mpr h.1)

end

end A239428.Explicit

namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


theorem log_limit (ht : 0 < t) (hu : t ≤ 2^m) :
    log t ≤ m*log 2 := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hu)

theorem level_gap (ht : 0 < t) (hd : 6480 ∣ t) (hu : 2*t ≤ 2^m)
    {r : ℕ} (hr : 2*t ≤ r^2) :
    99*t ≤ 100*(m*intervalCount t + 2 + 11*m + 2*r*m) := by
  have h₀ : (1:ℝ) ≤ ↑(2*t:ℕ) := by exact_mod_cast (show 1 ≤ 2*t by omega)
  have hh : Real.sqrt ↑(2*t:ℕ) ≤ (r:ℝ) := by
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast hr⟩
  have hlog := log_limit (by omega : 0 < 2*t) hu
  have hl := log_limit ht (show t ≤ 2^m by omega)
  have hac := dvd_trans (by decide : 30 ∣ 6480) hd
  have ha := (A_bounds (by omega : 0 < 2*t) (dvd_mul_of_dvd_right hac 2)).1.trans
    (psi_sandwich _).1
  rw [Nat.cast_mul,Nat.cast_ofNat] at ha
  have he := psi_sub_theta_le h₀
  have hsum := mul_le_mul hh hlog (Real.log_nonneg h₀) (by positivity)
  have hv := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) (intervalCount t))
  have hp := theta_gap ht
  have hb := psi_four ht hd
  have hw := theta_le_psi t
  norm_num at he hsum hp hv hlog
  have hi : (99:ℝ)*t ≤ 100*((m:ℝ)*intervalCount t + 2 + 11*m + 2*r*m) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < log 2)
    linarith only [hl,ha,he,hsum,hv,hp,hb,hw,hlog,Real.log_two_gt_d9]
  exact_mod_cast hi

theorem many_levels (hd : 30 ∣ t) (hu : t ≤ 2^m) :
    13*t ≤ 10*(m*Nat.primeCounting t + 2 + 3*m) := by
  rcases Nat.eq_zero_or_pos t with h|h
  · simp [h]
  have ha := ((A_bounds h hd).1.trans (psi_sandwich _).1).trans
    (psi_le_primeCounting_mul_log t)
  have hl := log_limit h hu
  have hv := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (Nat.primeCounting t))
  have hi : (13:ℝ)*t ≤ 10*((m:ℝ)*Nat.primeCounting t + 2 + 3*m) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < log 2)
    linarith only [ha,hl,hv,Real.log_two_gt_d9]
  exact_mod_cast hi

end

end A239428.Explicit

namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


def endpoint (x : ℕ) := 6480*(x/6480)
def reach (m x : ℕ) :=
  (99*endpoint x - 100*(2 + 11*(m+1) + 2*2^(m/2+1)*(m+1))) / (100*(m+1))
def cutoff (m x : ℕ) := 30*(min (reach m x) (2^(m-4))/30)
def mass (m x : ℕ) :=
  596000 + (13*cutoff m x - 10*(2+3*(m-4))) / (10*(m-4))

theorem endpoint_le (x : ℕ) : endpoint x ≤ x := Nat.mul_div_le _ _

theorem endpoint_ge {x : ℕ} (hx : 2^24 ≤ x) : 8385361 ≤ endpoint x := by
  unfold endpoint
  omega

theorem reach_le {x : ℕ} (hx : 2^24 ≤ x) (hu : x ≤ 2^m) :
    reach m x ≤ intervalCount (endpoint x) := by
  have hh := endpoint_ge hx
  have hl := endpoint_le x
  have ht : 2*endpoint x ≤ 2^(m+1) := by rw [pow_succ];omega
  have hr : 2*endpoint x ≤ (2^(m/2+1))^2 := by
    rw [← pow_mul]
    exact ht.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h := level_gap (by omega : 0 < endpoint x) (dvd_mul_right ..) ht hr
  unfold reach
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_assoc 100]
  omega

theorem mass_le {x : ℕ} (hx : 2^24 ≤ x) (hu : x ≤ 2^m) :
    mass m x ≤ 596000 + Nat.primeCounting (intervalCount (endpoint x)) := by
  have ht : cutoff m x ≤ min (reach m x) (2^(m-4)) := Nat.mul_div_le _ _
  have hh := many_levels (t:=cutoff m x) (dvd_mul_right ..) (ht.trans (min_le_right ..))
  have he := (ht.trans (min_le_left ..)).trans (reach_le hx hu)
  unfold mass
  apply Nat.add_le_add_left
  apply le_trans _ (Nat.monotone_primeCounting he)
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_assoc]
  omega

end

end A239428.Explicit

namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


def area (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => area r k + (r (k+1)-r k)*r (8-(k+1))

def Region (b k : ℕ) (r : ℕ → ℕ) :=
  ∃ H ⊆ good 0 (k*b), H.card = r k ∧
    ∃ D : Finset (ℕ × ℕ), area r k ≤ D.card ∧
      ∀ z ∈ D, z.1 ∈ H ∧ (intervalCount z.2).Prime ∧ z.1+z.2 ≤ 8*b

theorem rectangles {r : ℕ → ℕ} {b k : ℕ} (hz : r 0 = 0)
    (hs : ∀ j < 7, r j ≤ r (j+1))
    (hr : ∀ j ≤ 7, r j ≤ (good 0 (j*b)).card) (hk : k ≤ 7) : Region b k r := by
  induction k with
  | zero => exact ⟨∅,empty_subset _,hz.symm,∅,le_rfl,by simp⟩
  | succ k ih =>
    obtain ⟨H,hH,hc,D,hl,hd⟩ := ih (by omega)
    have he : H ⊆ good 0 ((k+1)*b) :=
      hH.trans (filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.mul_le_mul_right b (by omega))))
    have hh : r (k+1)-r k ≤ (good 0 ((k+1)*b) \ H).card := by
      rw [card_sdiff_of_subset he,hc]
      exact Nat.sub_le_sub_right (hr _ hk) _
    obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hh
    have hu : Disjoint H T := by
      rw [disjoint_left]
      exact fun _ hx hy => (mem_sdiff.mp (hT hy)).2 hx
    let Y := good 0 ((8-(k+1))*b)
    have hv : Disjoint D (T ×ˢ Y) := by
      rw [disjoint_left]
      exact fun z hx hy => disjoint_left.mp hu (hd z hx).1 (mem_product.mp hy).1
    refine ⟨H ∪ T,union_subset he (hT.trans sdiff_subset),?_,D ∪ T ×ˢ Y,?_,?_⟩
    · rw [card_union_of_disjoint hu,hc,ht]
      have := hs k (by omega)
      omega
    · rw [card_union_of_disjoint hv,card_product,ht,area]
      exact Nat.add_le_add hl (Nat.mul_le_mul_left _ (hr _ (by omega)))
    · intro z hz
      rcases mem_union.mp hz with hz | hz
      · exact ⟨mem_union_left _ (hd z hz).1,(hd z hz).2⟩
      obtain ⟨hx,hy⟩ := mem_product.mp hz
      have h₁ := (mem_Ioc.mp (mem_filter.mp (mem_sdiff.mp (hT hx)).1).1).2
      have h₂ := (mem_Ioc.mp (mem_filter.mp hy).1).2
      refine ⟨mem_union_right _ hx,(mem_filter.mp hy).2,(Nat.add_le_add h₁ h₂).trans ?_⟩
      rw [← add_mul,Nat.add_sub_of_le (by omega : k+1 ≤ 8)]

end

end A239428.Explicit

namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


open Scale

theorem region_bound {b k j : ℕ} {r : ℕ → ℕ} (h : Region b k r)
    (hb : 8*b ≤ n) (hn : n < 2^j) : area r k ≤ F n j := by
  obtain ⟨H,hH,_,D,hl,hd⟩ := h
  have hu : Set.MapsTo (fun z : ℕ × ℕ => z.1+z.2) ↑D ↑(Icc (n+1-2^j) n) :=
    fun z hz => mem_Icc.mpr ⟨by omega, (hd z hz).2.2.trans hb⟩
  apply hl.trans
  rw [F,card_eq_sum_card_fiberwise hu]
  apply sum_le_sum
  intro t _
  apply card_le_card_of_injOn Prod.fst
  · intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨hx,hy,_⟩ := hd z hz
    have ht : t-z.1=z.2 := by change z.1+z.2=t at he;omega
    exact mem_ordered.mpr ⟨(mem_filter.mp (hH hx)).2,ht.symm ▸ hy⟩
  · rintro ⟨x,y⟩ h₁ ⟨z,w⟩ h₂ he
    have ha : x+y=t := (mem_filter.mp h₁).2
    have hb : z+w=t := (mem_filter.mp h₂).2
    change x=z at he
    exact Prod.ext he (show y=w by omega)

def table (m j : ℕ) := if j = 0 then 0 else mass m (j*2^(m-3))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem check_table : ∀ i : Fin 25,
    let m := i.val+27
    (∀ j : Fin 7, table m j.val ≤ table m (j.val+1)) ∧
    9*5^(m-1) < area (table m) 7*2^(m-1) := by
  decide +kernel

end

end A239428.Explicit

namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


open Scale

theorem count_good {x : ℕ} (hx : 2^24 ≤ x) (hu : x ≤ 2^m) :
    mass m x ≤ (good 0 x).card := by
  have he := endpoint_ge hx
  have hl := endpoint_le x
  have hp := levels he hl
  have hc := Batch.stage8385361.2
  have hh := Batch.finish.1
  rw [hh] at hp
  have hπ : Nat.primeCounting 513516 ≤ 87300 := by
    have := pi_upper 513516 13
    omega
  rw [Batch.good_split (he.trans hl)]
  exact (mass_le hx hu).trans (by omega)

theorem table_bound (hm : 27 ≤ m) {j : ℕ} (hj : j ≤ 7) :
    table m j ≤ (good 0 (j*2^(m-3))).card := by
  unfold table
  split
  · exact Nat.zero_le _
  · have he : 8*2^(m-3)=2^m := by
      rw [show 8=2^3 by decide,← pow_add,Nat.add_sub_of_le (by omega)]
    apply count_good
    · apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 24 ≤ m-3))
      exact Nat.le_mul_of_pos_left _ (by omega)
    · rw [← he]
      exact Nat.mul_le_mul_right _ (by omega)

theorem middle (hm : 27 ≤ m) (hm' : m < 52) (hn : 2^m ≤ n) (hu : n < 2^(m+1)) :
    9*5^(m-1) < F n (m+1)*2^(m-1) := by
  have hh := check_table ⟨m-27,by omega⟩
  dsimp only at hh
  rw [Nat.sub_add_cancel hm] at hh
  have he : 8*2^(m-3)=2^m := by
    rw [show 8=2^3 by decide,← pow_add,Nat.add_sub_of_le (by omega)]
  have hr := rectangles (r:=table m) (by simp [table])
    (fun j hj => hh.1 ⟨j,hj⟩) (fun _ hj => table_bound hm hj) (le_refl 7)
  exact hh.2.trans_le (Nat.mul_le_mul_right _ (region_bound hr (he.le.trans hn) hu))

theorem low (hn : 8389969 < n) (hm : m < 27) (hu : n < 2^(m+1)) :
    9*5^(m-1) < F n (m+1)*2^(m-1) := by
  have ht : 349933 ≤ (good 0 (n/2)).card := by
    apply Batch.stage4096849.2.trans
    exact card_le_card (filter_subset_filter _ (Ioc_subset_Ioc_right (by omega)))
  have hh : ∀ j : Fin 27, 9*5^(j.val-1) < 349933^2*2^(j.val-1) := by decide +kernel
  exact (hh ⟨m,hm⟩).trans_le (Nat.mul_le_mul_right _
    ((Nat.pow_le_pow_left ht 2).trans (top_sum hu)))

end

end A239428.Explicit

namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


open Scale

theorem compare_pow (j : ℕ) (h : 53 ≤ j) : 8192*j^4*5^j ≤ 8^j := by
  induction j, h using Nat.le_induction with
  | base => decide +kernel
  | succ j hj ih =>
    have hs : 5*(j+1)^4 ≤ 8*j^4 := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hj
      ring_nf
      gcongr <;> norm_num
    calc
      _ = 8192*(5*(j+1)^4)*5^j := by rw [pow_succ 5];ring
      _ ≤ 8192*(8*j^4)*5^j := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
      _ = (8192*j^4*5^j)*8 := by ring
      _ ≤ _ := by rw [pow_succ 8];exact Nat.mul_le_mul_right _ ih

theorem high (hm : 52 ≤ m) (hn : 2^m ≤ n) (hu : n < 2^(m+1)) :
    9*5^(m-1) < F n (m+1)*2^(m-1) := by
  have he : 4^(m+1) < 4096*(m+1)^4*F n (m+1) := by
    calc
      _ = (2^(m+1))^2 := by rw [← pow_mul,mul_comm,pow_mul];rfl
      _ < (64*(m+1)^2*(good 0 (n/2)).card)^2 :=
        Nat.pow_lt_pow_left (half_mass (by omega) hn) (by decide)
      _ = 4096*(m+1)^4*(good 0 (n/2)).card^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (top_sum hu)
  have hh : 2*5^(m+1) < F n (m+1)*2^(m+1) := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 4096*(m+1)^4)
    calc
      _ = 8192*(m+1)^4*5^(m+1) := by ring
      _ ≤ 8^(m+1) := compare_pow _ (by omega)
      _ = 4^(m+1)*2^(m+1) := by rw [← mul_pow];rfl
      _ < 4096*(m+1)^4*F n (m+1)*2^(m+1) := Nat.mul_lt_mul_of_pos_right he (by positivity)
      _ = _ := by ring
  rw [show 5^(m+1) = 5^(m-1)*25 by
    rw [show 25 = 5^2 by rfl,← pow_add,show m-1+2=m+1 by omega],
    show 2^(m+1) = 2^(m-1)*4 by
      rw [show 4=2^2 by rfl,← pow_add,show m-1+2=m+1 by omega]] at hh
  linarith only [hh,Nat.zero_le (5^(m-1))]

theorem strong_top (hn : 8389969 < n) (hl : 2^m ≤ n) (hu : n < 2^(m+1)) :
    9*5^(m-1) < F n (m+1)*2^(m-1) := by
  rcases lt_or_ge m 27 with hm|hm
  · exact low hn hm hu
  rcases lt_or_ge m 52 with hm'|hm'
  · exact middle hm hm' hl hu
  · exact high hm' hl hu

end

end A239428.Explicit

namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


open Scale Triple

def jump (n i : ℕ) := 5*F n i ≤ 2*F n (i+1) ∧ 0 < F n (i+1)

theorem iterate (ha : a n ≤ 1) (h : ∀ i ≤ m, ¬jump n i) (hm : 1 ≤ m) :
    F n (m+1)*2^(m-1) ≤ 9*5^(m-1) := by
  have h₀ : F n 0 ≤ 2 := by simpa [F] using ordered_small ha
  have h₁ : F n 1 ≤ 4 := by
    have := h 0 (by omega)
    unfold jump at this
    norm_num at this
    omega
  induction m, hm using Nat.le_induction with
  | base =>
    have := h 1 (by decide)
    unfold jump at this
    norm_num at this ⊢
    omega
  | succ m hm ih =>
    have hs := ih (fun i hi => h i (by omega))
    have hh : 2*F n (m+1+1) ≤ 5*F n (m+1) := by
      have := h (m+1) le_rfl
      unfold jump at this
      omega
    rw [show m+1-1=m-1+1 by omega,pow_succ 2,pow_succ 5]
    linarith only [Nat.mul_le_mul_right (2^(m-1)) hh,hs]

theorem necessary (hn : 8389969 < n) (ha : a n ≤ 1) :
    ∃ i ≤ order n, jump n i := by
  have hu : n < 2^(order n+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hl : 2^order n ≤ n := Nat.pow_log_le_self _ (by omega)
  have hm : 1 ≤ order n := by
    by_contra! h
    rw [show order n=0 by omega] at hu
    omega
  by_contra! h
  exact (strong_top hn hl hu).not_ge (iterate ha h hm)

theorem strict_drop {i : ℕ} (h : jump n i) :
    ∃ z ∈ shell n i, 3*(ordered (z+2^i)).card ≤ 2*(ordered z).card ∧
      0 < (ordered z).card := by
  have hs : F n (i+1) = (∑ z ∈ shell n i, (ordered z).card) + F n i := by
    have hh := Scale.split n i
    unfold count at hh
    exact_mod_cast hh
  have ht : ∑ z ∈ shell n i, (ordered (z+2^i)).card ≤ F n i := by
    have hh := shift_le n i
    unfold count at hh
    exact_mod_cast hh
  obtain ⟨h₁,h₂⟩ := h
  by_contra h
  have hm (z) (hz : z ∈ shell n i) : 2*(ordered z).card ≤ 3*(ordered (z+2^i)).card := by
    by_contra! hh
    exact h ⟨z,hz,by omega,by omega⟩
  have hp : 0 < ∑ z ∈ shell n i, (ordered z).card := by omega
  obtain ⟨z,hz,hh⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hp
  have he : 2*(ordered z).card < 3*(ordered (z+2^i)).card :=
    lt_of_not_ge fun hc => h ⟨z,hz,hc,hh⟩
  have hc := sum_lt_sum hm ⟨z,hz,he⟩
  rw [← mul_sum,← mul_sum] at hc
  omega

end

end A239428.Explicit

namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


open Scale

def bonus (m : ℕ) := 32+2^(m/2-13)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
theorem check_bonus : ∀ i : Fin 173,
    let m := i.val+27
    (∀ j : Fin 7, table m j.val ≤ table m (j.val+1)) ∧
    (bonus m + 2)*9^(m+1) < area (table m) 7*4^(m+1) := by
  decide +kernel

theorem bonus_mid (hn : 8389969 < n) (hl : 2^m ≤ n) (hu : n < 2^(m+1))
    (hm' : m < 200) :
    (bonus m + 2)*9^(m+1) < F n (m+1)*4^(m+1) := by
  rcases lt_or_ge m 27 with hm|hm
  · have ht : 349933 ≤ (good 0 (n/2)).card := by
      apply Batch.stage4096849.2.trans
      exact card_le_card (filter_subset_filter _ (Ioc_subset_Ioc_right (by omega)))
    have hh : ∀ j : Fin 27, (bonus j.val + 2)*9^(j.val+1) < 349933^2*4^(j.val+1) := by
      decide +kernel
    exact (hh ⟨m,hm⟩).trans_le (Nat.mul_le_mul_right _
      ((Nat.pow_le_pow_left ht 2).trans (top_sum hu)))
  have hh := check_bonus ⟨m-27,by omega⟩
  dsimp only at hh
  rw [Nat.sub_add_cancel hm] at hh
  have he : 8*2^(m-3)=2^m := by
    rw [show 8=2^3 by decide,← pow_add,Nat.add_sub_of_le (by omega)]
  have hr := rectangles (r:=table m) (by simp [table])
    (fun j hj => hh.1 ⟨j,hj⟩) (fun _ hj => table_bound hm hj) (le_refl 7)
  exact hh.2.trans_le (Nat.mul_le_mul_right _ (region_bound hr (he.le.trans hl) hu))

theorem bonus_compare (j : ℕ) (h : 200 ≤ j) : 4096*j^4*27^j ≤ 32^j := by
  induction j, h using Nat.le_induction with
  | base => decide +kernel
  | succ j hj ih =>
    have hs : 27*(j+1)^4 ≤ 32*j^4 := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hj
      ring_nf
      gcongr <;> norm_num
    calc
      _ = 4096*(27*(j+1)^4)*27^j := by rw [pow_succ 27];ring
      _ ≤ 4096*(32*j^4)*27^j := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
      _ = (4096*j^4*27^j)*32 := by ring
      _ ≤ _ := by rw [pow_succ 32];exact Nat.mul_le_mul_right _ ih

end

end A239428.Explicit

namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


open Scale

theorem bonus_size (hm : 200 ≤ m) : (bonus m+2)*2^(m+1) ≤ 3^(m+1) := by
  have hh : bonus m+2 ≤ 2^(m/2) := by
    have ht : 1 ≤ 2^(m/2-13) := Nat.one_le_two_pow
    have he : 2^(m/2) = 2^(m/2-13)*8192 := by
      rw [show 8192=2^13 by rfl,← pow_add,Nat.sub_add_cancel (by omega)]
    unfold bonus
    omega
  apply (Nat.mul_le_mul_right _ hh).trans
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ = 2^(m/2*2)*4^(m+1) := by
      rw [mul_pow,← pow_mul,← pow_mul (2:ℕ) (m+1),mul_comm (m+1),pow_mul (2:ℕ) 2];rfl
    _ ≤ 2^(m+1)*4^(m+1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = 8^(m+1) := by rw [← mul_pow];rfl
    _ ≤ 9^(m+1) := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [← pow_mul,mul_comm,pow_mul];rfl

theorem bonus_high (hm : 200 ≤ m) (hn : 2^m ≤ n) (hu : n < 2^(m+1)) :
    (bonus m+2)*9^(m+1) < F n (m+1)*4^(m+1) := by
  have he : 4^(m+1) < 4096*(m+1)^4*F n (m+1) := by
    calc
      _ = (2^(m+1))^2 := by rw [← pow_mul,mul_comm,pow_mul];rfl
      _ < (64*(m+1)^2*(good 0 (n/2)).card)^2 :=
        Nat.pow_lt_pow_left (half_mass (by omega) hn) (by decide)
      _ = 4096*(m+1)^4*(good 0 (n/2)).card^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (top_sum hu)
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 4096*(m+1)^4*2^(m+1))
  calc
    _ = 4096*(m+1)^4*((bonus m+2)*2^(m+1)*9^(m+1)) := by ring
    _ ≤ 4096*(m+1)^4*(3^(m+1)*9^(m+1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (bonus_size hm))
    _ = 4096*(m+1)^4*27^(m+1) := by rw [← mul_pow];rfl
    _ ≤ 32^(m+1) := bonus_compare _ (by omega)
    _ = 4^(m+1)*(2^(m+1)*4^(m+1)) := by rw [← mul_pow,← mul_pow];rfl
    _ < 4096*(m+1)^4*F n (m+1)*(2^(m+1)*4^(m+1)) :=
      Nat.mul_lt_mul_of_pos_right he (by positivity)
    _ = _ := by ring

end

end A239428.Explicit

namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


open Scale Triple

theorem growth {j B : ℕ} (ha : a n ≤ 1)
    (h : ∀ i < j, 4*F n (i+1) ≤ 9*F n i+B*2^i) :
    (F n j+B*2^j)*4^j ≤ (B+2)*9^j := by
  induction j with
  | zero =>
    have h₀ : F n 0 ≤ 2 := by simpa [F] using ordered_small ha
    simp
    omega
  | succ j ih =>
    have ht := ih fun i hi => h i (by omega)
    have he := Nat.mul_le_mul_right (4^j) (h j (by omega))
    rw [pow_succ 2,pow_succ 4,pow_succ 9]
    linarith only [ht,he]

theorem sharp (hn : 8389969 < n) (ha : a n ≤ 1) :
    ∃ i ≤ order n, 9*F n i+bonus (order n)*2^i < 4*F n (i+1) := by
  have hu : n < 2^(order n+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hl : 2^order n ≤ n := Nat.pow_log_le_self _ (by omega)
  by_contra! h
  have hh := growth (j:=order n+1) ha (fun i hi => h i (by omega))
  have he := (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans hh
  rcases lt_or_ge (order n) 200 with hm|hm
  · exact (bonus_mid hn hl hu hm).not_ge he
  · exact (bonus_high hm hl hu).not_ge he

theorem sharp_drop {i : ℕ} (hj : 9*F n i+bonus (order n)*2^i < 4*F n (i+1)) :
    ∃ z ∈ shell n i, 5*(ordered (z+2^i)).card + bonus (order n) < 4*(ordered z).card := by
  have h' : 9*(F n i:ℝ)+bonus (order n)*(2:ℝ)^i < 4*(F n (i+1):ℝ) := by
    exact_mod_cast hj
  obtain ⟨z,hz,h⟩ := Scale.drop (B:=bonus (order n)) (n:=n) (i:=i)
    (by norm_num : (2:ℝ) ≤ 9/4) (by positivity) (by linarith)
  refine ⟨z,hz,?_⟩
  unfold count at h
  have he : 5*((ordered (z+2^i)).card:ℝ)+bonus (order n) < 4*((ordered z).card:ℝ) := by
    linarith only [h]
  exact_mod_cast he

end

end A239428.Explicit

namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


theorem cubic (hm : 23 ≤ m) : 530*(m+2)^3 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ 2]
    have h : (m+1+2)^3 ≤ 2*(m+2)^3 := by
      obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hm
      ring_nf
      omega
    linarith

structure Band (n G : ℕ) : Prop where
  big : 25 ≤ G
  lo : 2^(G-2) ≤ n
  hi : n < 2^(G-1)
  cube : 530*G^3 ≤ n

variable {G : ℕ}

theorem Band.square (h : Band n G) : 13250*G^2 ≤ n := by
  linarith only [h.cube,Nat.mul_le_mul_right (G^2) h.big]

theorem Band.linear (h : Band n G) : 330000*G ≤ n := by
  linarith only [h.square,Nat.mul_le_mul_right G h.big,h.big]

theorem Band.large (h : Band n G) : 8250000 ≤ n := by
  have := h.linear
  have := h.big
  omega

def startAt (n : ℕ) := 6480*(n/25920+1)
def lowerCut (n G : ℕ) := 6480*(90*n/(100*G*6480)+1)
def upperCut (n G : ℕ) := 6480*(2*startAt n/((G-4)*6480)+1)

theorem Band.ends (h : Band n G) :
    n < 4*startAt n ∧ 4*startAt n ≤ n+25920 ∧ startAt n ≤ endpoint n ∧
    n ≤ endpoint n+6480 ∧ 2*endpoint n ≤ 2^G ∧ 2^(G-4) ≤ startAt n := by
  have he : 2^(G-2)=4*2^(G-4) := by
    rw [show G-2=2+(G-4) by have := h.big;omega,pow_add];rfl
  have hh : 2^G=2*2^(G-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (by have := h.big;omega)]
  have := h.large
  have := h.lo
  have := h.hi
  unfold endpoint startAt
  omega

end

end A239428.Explicit

namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


variable {G : ℕ}

theorem Band.divisor (h : Band n G) {a : ℕ} (ha : 0 < a) (ha' : a ≤ 160) :
    ∃ r : ℕ, n ≤ (a+1)*r*G ∧ a*r*G ≤ n := by
  have hg := h.big
  let r := n/(a*G)
  have hh : n < (r+1)*(a*G) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have he : r*(a*G) ≤ n := Nat.div_mul_le_self _ _
  have ht : 160 ≤ r := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < a*G)).mpr
    apply le_trans _ h.linear
    linarith only [Nat.mul_le_mul_right G ha',hg]
  exact ⟨r,by linarith only [hh,Nat.mul_le_mul_right G (ha'.trans ht)],by linarith⟩

theorem Band.reach (h : Band n G) : 94*n ≤ 100*(G*intervalCount (endpoint n)) := by
  obtain ⟨r,hr,h'⟩ := h.divisor (by decide : 0 < 64) (by decide)
  have h₀ := h.large
  have ht := h.ends.2.2.2.1
  have hu := h.ends.2.2.2.2.1
  have he : 2*endpoint n ≤ r^2 := by
    apply le_trans (Nat.mul_le_mul_left 2 (endpoint_le n))
    apply le_of_mul_le_mul_right _ (show 0 < n by omega)
    linarith only [pow_le_pow_left₀ (Nat.zero_le _) hr 2,
      Nat.mul_le_mul_left (r^2) h.square,Nat.zero_le (r^2*G^2)]
  have hh := level_gap (by omega : 0 < endpoint n) (dvd_mul_right ..) hu he
  linarith only [hh,h',ht,h.linear,h.big]

theorem Band.lower_properties (h : Band n G) :
    90*n < 100*G*lowerCut n G ∧ lowerCut n G ≤ intervalCount (endpoint n) ∧
    400*G^2 ≤ lowerCut n G := by
  have hg := h.big
  let d := 100*G*6480
  have hd : 0 < d := by unfold d;positivity
  have h₁ : 90*n < 100*G*lowerCut n G := by
    unfold lowerCut
    rw [← mul_assoc,mul_comm (100*G*6480)]
    exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have h₂ : 100*G*lowerCut n G ≤ 90*n+100*G*6480 := by
    unfold lowerCut
    rw [← mul_assoc,Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_div_le ..) _
  refine ⟨h₁,le_of_mul_le_mul_left (by linarith only [h₂,h.linear,h.reach]) (by positivity : 0 < 100*G),?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 100*G)
  linarith only [h₁,h.cube,Nat.zero_le (G^3)]

end

end A239428.Explicit

namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


theorem theta_lower (ht : 0 < t) :
    (intervalCount t:ℝ)*log t ≤ theta (↑(2*t:ℕ):ℝ)-theta (↑t:ℝ) := by
  have hh : t.primesLE ⊆ (2*t).primesLE := Nat.primesLE_mono (by omega)
  rw [theta_eq_sum_primesLE_log,theta_eq_sum_primesLE_log,← sum_sdiff_eq_sub hh]
  have hc : ((2*t).primesLE \ t.primesLE).card = intervalCount t := by
    rw [card_sdiff_of_subset hh,Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting,intervalCount]
  rw [← hc,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro p hp
  have h := (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2
  apply Real.log_le_log (by positivity)
  apply Nat.cast_le.mpr
  exact le_of_not_ge fun hh => (mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨hh,h⟩)

theorem interval_upper {r G : ℕ} (ht : 0 < t) (hd : 6480 ∣ t) (hl : 2^(G-4) ≤ t)
    (hu : 2*t ≤ 2^G) (hr : t ≤ r^2) :
    100*((G-4)*intervalCount t) ≤ 192*t + 100*(2+11*G+2*r*G) := by
  have hl' : ((G-4:ℕ):ℝ)*log 2 ≤ log t := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hl)
  have h₀ : (1:ℝ) ≤ t := by exact_mod_cast ht
  have h₁ : Real.sqrt t ≤ (r:ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast hr⟩
  have h₂ := log_limit (by omega : 0 < 2*t) hu
  have h₃ := log_limit ht (show t ≤ 2^G by omega)
  have he := psi_sub_theta_le h₀
  have hsum := mul_le_mul h₁ h₃ (Real.log_nonneg h₀) (by positivity)
  have hc := (A_bounds ht (dvd_trans (by decide : 30 ∣ 6480) hd)).1.trans
    (psi_sandwich _).1
  have hp := (mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg (α:=ℝ) _)).trans (theta_lower ht)
  have hb := (theta_le_psi _).trans (psi_four (by omega : 0 < 2*t) (dvd_mul_of_dvd_right hd 2))
  norm_num at h₂ hp hb
  have hi : 100*(((G-4:ℕ):ℝ)*intervalCount t) ≤ 192*t + 100*(2+11*G+2*r*G:ℝ) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < log 2)
    linarith only [h₂,h₃,hc,he,hsum,hp,hb,Real.log_two_gt_d9]
  exact_mod_cast hi

end

end A239428.Explicit

namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


variable {G : ℕ}

theorem Band.start_value (h : Band n G) :
    (G-4)*intervalCount (startAt n) ≤ 2*startAt n := by
  obtain ⟨r,hr,h'⟩ := h.divisor (by decide : 0 < 160) le_rfl
  obtain ⟨ha,hb,hc,_,hd,he⟩ := h.ends
  have h₀ := h.large
  have hl : startAt n ≤ r^2 := by
    have hh : 3*startAt n ≤ n := by omega
    apply le_of_mul_le_mul_right _ (show 0 < n by omega)
    linarith only [pow_le_pow_left₀ (Nat.zero_le _) hr 2,
      Nat.mul_le_mul_left (r^2) h.square,Nat.zero_le (r^2*G^2),Nat.mul_le_mul_right n hh]
  have ht := interval_upper (by omega : 0 < startAt n) (dvd_mul_right ..) he (by omega) hl
  linarith only [ht,h',ha,h.linear,h.big]

theorem Band.upper_properties (h : Band n G) :
    intervalCount (startAt n) ≤ upperCut n G ∧
    8*G*upperCut n G ≤ 5*n ∧ 800*G ≤ upperCut n G := by
  have hg := h.big
  have hp : 0 < G-4 := by omega
  obtain ⟨ha,hb,_⟩ := h.ends
  have h₁ : 2*startAt n < (G-4)*upperCut n G := by
    unfold upperCut
    rw [← mul_assoc,mul_comm ((G-4)*6480)]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have h₂ : (G-4)*upperCut n G ≤ 2*startAt n+(G-4)*6480 := by
    unfold upperCut
    rw [← mul_assoc,Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_div_le ..) _
  have hh : 40*((G-4)*upperCut n G) ≤ 21*n := by
    linarith only [h₂,hb,h.linear,h.large,Nat.mul_le_mul_right 6480 (Nat.sub_le G 4)]
  refine ⟨le_of_mul_le_mul_left (h.start_value.trans h₁.le) hp,?_,?_⟩
  · have he : 21*G ≤ 25*(G-4) := by omega
    linarith only [hh,Nat.mul_le_mul_right (upperCut n G) he]
  · apply le_of_mul_le_mul_left _ (show 0 < G by omega)
    linarith only [h₁,ha,h.square,Nat.mul_le_mul_right (upperCut n G) (Nat.sub_le G 4),
      Nat.zero_le (G^2)]

end

end A239428.Explicit

namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


variable {G : ℕ}

theorem theta_low (hg : 25 ≤ G) (hd : 30 ∣ t) (hu : t ≤ 2^G) (hs : 400*G^2 ≤ t) :
    118/100*(t:ℝ)*log 2 ≤ theta t := by
  have ht : 0 < t := lt_of_lt_of_le (by positivity) hs
  have h₁ : (1:ℝ) ≤ t := by exact_mod_cast ht
  have h₂ : 20*(G:ℝ) ≤ Real.sqrt t := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [mul_pow,show (20:ℝ)^2=400 by norm_num]
    exact_mod_cast hs
  have h₃ := mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg (t:ℝ))
  rw [Real.mul_self_sqrt (by positivity)] at h₃
  have hh := (A_bounds ht hd).1.trans (psi_sandwich _).1
  have hl := log_limit ht hu
  have he := psi_sub_theta_le h₁
  have ha : 1000*(G:ℝ) ≤ t := by
    exact_mod_cast (by nlinarith : 1000*G ≤ t)
  have hb : (25:ℝ) ≤ G := by exact_mod_cast hg
  have hc := Real.log_two_gt_d9
  linarith only [hh,he,hl,hb,hc,mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg (t:ℝ)),
    mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ log 2),
    mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ log 2),
    mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ log 2)]

theorem theta_high (hg : 25 ≤ G) (hd : 6480 ∣ t) (hu : t ≤ 2^G) (hs : 800*G ≤ t) :
    theta t ≤ 162/100*(t:ℝ)*log 2 := by
  have ht : 0 < t := by omega
  have hh := (theta_le_psi _).trans (psi_four ht hd)
  have hl := log_limit ht hu
  have he : 800*(G:ℝ) ≤ t := by exact_mod_cast hs
  linarith only [hh,hl,mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ log 2)]

end

end A239428.Explicit

namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


variable {G : ℕ}

theorem theta_span {z y : ℕ} (hzy : z ≤ y) (hy : y ≤ 2^G) :
    theta y-theta z ≤ ((Nat.primeCounting y-Nat.primeCounting z:ℕ):ℝ)*(G*log 2) := by
  have hh := Nat.primesLE_mono hzy
  rw [theta_eq_sum_primesLE_log,theta_eq_sum_primesLE_log,← sum_sdiff_eq_sub hh]
  have hc : (y.primesLE \ z.primesLE).card = Nat.primeCounting y-Nat.primeCounting z := by
    rw [card_sdiff_of_subset hh,Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting]
  rw [← hc,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro p hp
  have h := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
  exact log_limit h.2.pos (h.1.trans hy)

theorem Band.prime_gap (h : Band n G) :
    n ≤ 25*G^2*(Nat.primeCounting (lowerCut n G)-Nat.primeCounting (upperCut n G)) := by
  obtain ⟨ha,hb,hc⟩ := h.lower_properties
  obtain ⟨_,hd,he⟩ := h.upper_properties
  have hg := h.big
  have hzy : upperCut n G ≤ lowerCut n G := by
    apply le_of_mul_le_mul_left _ (by omega : 0 < G)
    linarith only [ha,hd,Nat.zero_le n]
  have hy : lowerCut n G ≤ 2^G := by
    have hh := interval_le_add 0 (endpoint n)
    rw [zero_add,show intervalCount 0=0 by decide,zero_add] at hh
    exact hb.trans (hh.trans (by have := h.ends.2.2.2.2.1;omega))
  have h₁ := theta_low hg (dvd_trans (by decide : 30 ∣ 6480) (dvd_mul_right ..)) hy hc
  have h₂ := theta_high hg (dvd_mul_right ..) (hzy.trans hy) he
  have h₃ := theta_span hzy hy
  let d := Nat.primeCounting (lowerCut n G)-Nat.primeCounting (upperCut n G)
  have h₄ : 118/100*(lowerCut n G:ℝ)*log 2-162/100*(upperCut n G:ℝ)*log 2 ≤
      (d:ℝ)*(G*log 2) := (sub_le_sub h₁ h₂).trans h₃
  have hx : 90*(n:ℝ) < 100*G*lowerCut n G := by exact_mod_cast ha
  have hz : 8*(G:ℝ)*upperCut n G ≤ 5*n := by exact_mod_cast hd
  have hh : (n:ℝ) ≤ 25*G^2*d := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < log 2)
    linarith only [mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α:=ℝ) G),
      mul_lt_mul_of_pos_right hx (by positivity : 0 < log 2),
      mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ log 2),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  exact_mod_cast hh

end

end A239428.Explicit

namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


open Triple (order)
variable {G : ℕ}

theorem Band.good_mass (h : Band n G) :
    n ≤ 25*G^2*(good (n/4) n).card := by
  obtain ⟨ha,_,hc,_,_,_⟩ := h.ends
  have hl := levels hc (endpoint_le n)
  have ht := Nat.monotone_primeCounting h.lower_properties.2.1
  have hu := Nat.monotone_primeCounting h.upper_properties.1
  refine h.prime_gap.trans (Nat.mul_le_mul_left _ ?_)
  apply le_trans (b:=(good (startAt n) n).card) (by omega)
  exact card_le_card (filter_subset_filter _ (Ioc_subset_Ioc_left (by omega)))

theorem make_band (hn : 2^23 ≤ n) : Band n (order n+2) := by
  have hm : 23 ≤ order n := Nat.le_log_of_pow_le (by decide) hn
  have hp : 2^order n ≤ n := Nat.pow_log_le_self 2 (by omega)
  exact ⟨by omega,by simpa using hp,Nat.lt_pow_succ_log_self (by decide) _,(cubic hm).trans hp⟩

theorem quarter (hn : 2^23 ≤ n) :
    n ≤ 25*(order n+2)^2*(good (n/4) n).card :=
  (make_band hn).good_mass

theorem abundant (hn : 2^23 ≤ n) :
    21*(order n+2) < (good (n/4) n).card := by
  have hh := make_band hn
  by_contra! h
  have he := Nat.mul_le_mul_left (25*(order n+2)^2) h
  linarith only [he,hh.good_mass,hh.cube,show 0 < (order n+2)^3 by positivity]

theorem summand (hn : 2^23 ≤ n) :
    ∃ x, n < 4*x ∧ x ≤ n ∧ (intervalCount x).Prime := by
  obtain ⟨x,hx⟩ := card_pos.mp ((Nat.zero_le _).trans_lt (abundant hn))
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  have := mem_Ioc.mp hx
  exact ⟨x,by omega,by omega,h⟩

end

end A239428.Explicit

namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


open A239428.Basis
open Triple (order)

theorem remove_one {x : ℕ} (hx : x ∈ good ((n-53)/4) (n-53)) :
    53 ≤ n-x ∧ 4*((n-x)-53) < 3*(n-53) ∧ defect n ≤ defect (n-x)+1 := by
  obtain ⟨hx,hp⟩ := mem_filter.mp hx
  have := mem_Ioc.mp hx
  have hh := add_extra hp (defect_spec (by omega : 53 ≤ n-x))
  rw [Nat.sub_add_cancel (by omega)] at hh
  exact ⟨by omega,by omega,defect_le hh⟩

theorem defect_cap {k : ℕ} (hn : 53 ≤ n) (hk : 3^k*(n-53) ≤ 4^k*8389916) :
    defect n ≤ k := by
  induction k generalizing n with
  | zero =>
    simp at hk
    exact defect_le ((zero_extra hn).mpr (Batch.through_pow23 hn (by omega)))
  | succ k ih =>
    by_cases hu : n ≤ 8389969
    · exact (defect_le ((zero_extra hn).mpr (Batch.through_pow23 hn hu))).trans (Nat.zero_le _)
    obtain ⟨x,hx⟩ := card_pos.mp ((Nat.zero_le _).trans_lt (abundant (by omega : 2^23 ≤ n-53)))
    obtain ⟨hl,hr,hd⟩ := remove_one hx
    apply hd.trans
    apply Nat.succ_le_succ
    apply ih hl
    rw [pow_succ 3,pow_succ 4] at hk
    linarith only [hk,Nat.mul_le_mul_left (3^k) hr.le]

theorem third_choices (hn : 8389969 < n) (hu : n ≤ 11186607) :
    ∃ T : Finset ℕ, 21*(order (n-53)+2) < T.card ∧ ∀ x ∈ T,
      (n-53) < 4*x ∧ (intervalCount x).Prime ∧ 53 ≤ n-x ∧ 1 < a (n-x) := by
  refine ⟨_,abundant (by omega : 2^23 ≤ n-53),?_⟩
  intro x hx
  obtain ⟨hl,hr,_⟩ := remove_one hx
  have := mem_Ioc.mp (mem_filter.mp hx).1
  exact ⟨by omega,(mem_filter.mp hx).2,hl,Batch.through_pow23 hl (by omega)⟩

end

end A239428.Explicit

namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

theorem tent_symm (l r d : ℕ) : tent l r d = tent r l d := by unfold tent; omega

theorem last_profile {n x : ℕ} (hx : x ∈ ordered n) (hl : x+1 ∉ ordered n) (d : ℕ) :
    profile n x d = (tent (back x) (back (n-x)) d : ℤ) := by
  by_cases he : endsAt x
  · rw [profile,choices_end he]
  have hp := back_pos (mem_ordered.mp hx).2
  have hh : back (n-x) = 1 := by
    by_contra hh
    exact hl ((next_iff hx).mpr ⟨he,by omega⟩)
  rw [profile,choices_inner he (mem_ordered.mp hx).2,hh]
  unfold tent
  split <;> omega

theorem pair_set {n x y : ℕ} (ha : a n ≤ 1) (he : x+y=n)
    (hx : (intervalCount x).Prime) (hy : (intervalCount y).Prime) :
    ordered n = {x,y} := by
  have h₁ : x ∈ ordered n := mem_ordered.mpr ⟨hx,by rwa [show n-x=y by omega]⟩
  have h₂ : y ∈ ordered n := mem_ordered.mpr ⟨hy,by rwa [show n-y=x by omega]⟩
  ext k
  simp only [mem_insert,mem_singleton]
  constructor
  · intro h
    have := collapse ha h h₁
    omega
  rintro (rfl|rfl) <;> assumption

theorem at_diagonal {n x : ℕ} (ha : a n ≤ 1) (he : x+x=n) (hx : (intervalCount x).Prime)
    (d : ℕ) : residual n d = (tent (back x) (back x) d : ℤ) := by
  have hh : ordered n = {x} := by simpa using pair_set ha he hx hx
  have h : x ∈ ordered n := by simp [hh]
  rw [residual_sum,hh,sum_singleton,last_profile h (by simp [hh]),show n-x=x by omega]

theorem apart {n x y : ℕ} (ha : a n ≤ 1) (he : x+y=n)
    (hx : (intervalCount x).Prime) (hy : (intervalCount y).Prime)
    (hl : x+1 < y) (d : ℕ) :
    residual n d = 2*(tent (back x) (back y) d : ℤ) := by
  have hh := pair_set ha he hx hy
  have h₁ : x ∈ ordered n := by simp [hh]
  have h₂ : y ∈ ordered n := by simp [hh]
  have h₃ : x+1 ∉ ordered n := by simp [hh]; omega
  have h₄ : y+1 ∉ ordered n := by simp [hh]; omega
  rw [residual_sum,hh,sum_pair (by omega : x ≠ y),last_profile h₁ h₃,last_profile h₂ h₄,
    show n-x=y by omega,show n-y=x by omega,tent_symm (back y),two_mul]

end A239428.Runs

namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

theorem adjacent {n x : ℕ} (ha : a n ≤ 1) (he : x+(x+1)=n)
    (hx : (intervalCount x).Prime) (hy : (intervalCount (x+1)).Prime) (d : ℕ) :
    residual n d = (tent (back x+1) (back x+1) (d+1) : ℤ) := by
  have hh := pair_set ha he hx hy
  have hn : ¬endsAt x := fun h => h.2 hy
  have hp : (intervalCount (n-x)).Prime := by rwa [show n-x=x+1 by omega]
  have h₂ : x+1 ∈ ordered n := by simp [hh]
  have h₃ : x+1+1 ∉ ordered n := by rw [hh,mem_insert,mem_singleton];omega
  rw [residual_sum,hh,sum_pair (by omega : x ≠ x+1),last_profile h₂ h₃,show n-(x+1)=x by omega,
    back_succ hy,profile,choices_inner hn hp]
  unfold tent
  split <;> omega

def Shape (n : ℕ) (R : ℕ → ℤ) :=
  (∀ d > 0, R d = 0) ∨
  (n % 2 = 0 ∧ ∃ L > 0, ∀ d > 0, R d = (tent L L d : ℤ)) ∨
  (n % 2 = 1 ∧ ∃ L > 0, ∀ d > 0, R d = (tent (L+1) (L+1) (d+1) : ℤ)) ∨
    ∃ L > 0, ∃ K > 0, ∀ d > 0, R d = 2*(tent L K d : ℤ)

theorem shape {n : ℕ} (ha : a n ≤ 1) : Shape n (residual n) := by
  rcases (ordered n).eq_empty_or_nonempty with h | ⟨x,hx⟩
  · exact Or.inl (fun d _ => by simp [residual_sum,h])
  obtain ⟨h₁,h₂⟩ := mem_ordered.mp hx
  have hp := pos_of_good h₂
  have pair : ∃ x y, x ≤ y ∧ x+y=n ∧ (intervalCount x).Prime ∧ (intervalCount y).Prime := by
    rcases le_total x (n-x) with h|h
    · exact ⟨x,n-x,h,by omega,h₁,h₂⟩
    · exact ⟨n-x,x,h,by omega,h₂,h₁⟩
  obtain ⟨u,v,huv,he,hu,hv⟩ := pair
  right
  rcases eq_or_lt_of_le huv with h|h
  · subst v
    exact Or.inl ⟨by omega,back u,back_pos hu,fun d _ => at_diagonal ha he hu d⟩
  right
  rcases eq_or_lt_of_le (show u+1 ≤ v from h) with h|h
  · subst v
    exact Or.inl ⟨by omega,back u,back_pos hu,fun d _ => adjacent ha he hu hv d⟩
  exact Or.inr ⟨back u,back_pos hu,back v,back_pos hv,fun d _ => apart ha he hu hv h d⟩

end A239428.Runs

namespace A239428.Frequent
open OMA.S_oeis_a239428 Finset Batch Explicit
open Triple (order)
open scoped Classical
variable {n m u v G : ℕ}

theorem grade_step {i c d k C v g b : ℕ} (hi : 5000 ≤ i) (hu : i+131072 ≤ 8400000)
    (hk : k ≤ 988) (hc : Batch.Verified i c) (ht : recordAt i c d k C v = true)
    (h : b ≤ i ∧ g ≤ (good b i).card) :
    b ≤ i+128*k ∧ g+v ≤ (good b (i+128*k)).card := by
  have hh := count_next hi hu hk (g:=(good 0 i).card) ⟨hc,le_rfl⟩ ht
  have he := hh.2
  have hb := h.1.trans (Nat.le_add_right i (128*k))
  rw [good_split h.1,good_split hb] at he
  exact ⟨hb,by omega⟩

def group (n : ℕ) := good (n/4) n

theorem order_le (h : m ≤ n) : order m ≤ order n := Nat.log_mono_right h

theorem group_le (hm : 2^23 ≤ m) (h : m ≤ n) :
    m ≤ 25*(order n+2)^2*(group m).card := by
  refine (quarter hm).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_))
  exact Nat.pow_le_pow_left (Nat.add_le_add_right (order_le h) 2) 2

end A239428.Frequent

namespace A239428.Frequent
open OMA.S_oeis_a239428 Finset Batch Explicit
open Triple (order)
open scoped Classical
variable {n m u v G : ℕ}

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem tail_part : 488667 ≤ (group 8385361).card := by
  have h2199889 : 2199889 ≤ 2199889 ∧ 0 ≤ (good 2199889 2199889).card :=
    ⟨le_rfl,Nat.zero_le _⟩
  have h2326353 : 2199889 ≤ 2326353 ∧ 10714 ≤ (good 2199889 2326353).card :=
    grade_step (i:=2199889) (c:=146666) (d:=154589) (k:=988) (C:=data2199889) (v:=10714)
      (g:=0) (b:=2199889) (by decide) (by decide) (by decide) stage2199889.1 joint2199889 h2199889
  have h2452817 : 2199889 ≤ 2452817 ∧ 20594 ≤ (good 2199889 2452817).card :=
    grade_step (i:=2326353) (c:=154589) (d:=162481) (k:=988) (C:=data2326353) (v:=9880)
      (g:=10714) (b:=2199889) (by decide) (by decide) (by decide) stage2326353.1 joint2326353 h2326353
  have h2579281 : 2199889 ≤ 2579281 ∧ 31102 ≤ (good 2199889 2579281).card :=
    grade_step (i:=2452817) (c:=162481) (d:=170289) (k:=988) (C:=data2452817) (v:=10508)
      (g:=20594) (b:=2199889) (by decide) (by decide) (by decide) stage2452817.1 joint2452817 h2452817
  have h2705745 : 2199889 ≤ 2705745 ∧ 41653 ≤ (good 2199889 2705745).card :=
    grade_step (i:=2579281) (c:=170289) (d:=178063) (k:=988) (C:=data2579281) (v:=10551)
      (g:=31102) (b:=2199889) (by decide) (by decide) (by decide) stage2579281.1 joint2579281 h2579281
  have h2832209 : 2199889 ≤ 2832209 ∧ 52143 ≤ (good 2199889 2832209).card :=
    grade_step (i:=2705745) (c:=178063) (d:=185740) (k:=988) (C:=data2705745) (v:=10490)
      (g:=41653) (b:=2199889) (by decide) (by decide) (by decide) stage2705745.1 joint2705745 h2705745
  have h2958673 : 2199889 ≤ 2958673 ∧ 62832 ≤ (good 2199889 2958673).card :=
    grade_step (i:=2832209) (c:=185740) (d:=193554) (k:=988) (C:=data2832209) (v:=10689)
      (g:=52143) (b:=2199889) (by decide) (by decide) (by decide) stage2832209.1 joint2832209 h2832209
  have h3085137 : 2199889 ≤ 3085137 ∧ 72886 ≤ (good 2199889 3085137).card :=
    grade_step (i:=2958673) (c:=193554) (d:=201266) (k:=988) (C:=data2958673) (v:=10054)
      (g:=62832) (b:=2199889) (by decide) (by decide) (by decide) stage2958673.1 joint2958673 h2958673
  have h3211601 : 2199889 ≤ 3211601 ∧ 83353 ≤ (good 2199889 3211601).card :=
    grade_step (i:=3085137) (c:=201266) (d:=208867) (k:=988) (C:=data3085137) (v:=10467)
      (g:=72886) (b:=2199889) (by decide) (by decide) (by decide) stage3085137.1 joint3085137 h3085137
  have h3338065 : 2199889 ≤ 3338065 ∧ 93642 ≤ (good 2199889 3338065).card :=
    grade_step (i:=3211601) (c:=208867) (d:=216559) (k:=988) (C:=data3211601) (v:=10289)
      (g:=83353) (b:=2199889) (by decide) (by decide) (by decide) stage3211601.1 joint3211601 h3211601
  have h3464529 : 2199889 ≤ 3464529 ∧ 104028 ≤ (good 2199889 3464529).card :=
    grade_step (i:=3338065) (c:=216559) (d:=224269) (k:=988) (C:=data3338065) (v:=10386)
      (g:=93642) (b:=2199889) (by decide) (by decide) (by decide) stage3338065.1 joint3338065 h3338065
  have h3590993 : 2199889 ≤ 3590993 ∧ 114068 ≤ (good 2199889 3590993).card :=
    grade_step (i:=3464529) (c:=224269) (d:=232053) (k:=988) (C:=data3464529) (v:=10040)
      (g:=104028) (b:=2199889) (by decide) (by decide) (by decide) stage3464529.1 joint3464529 h3464529
  have h3717457 : 2199889 ≤ 3717457 ∧ 123896 ≤ (good 2199889 3717457).card :=
    grade_step (i:=3590993) (c:=232053) (d:=239626) (k:=988) (C:=data3590993) (v:=9828)
      (g:=114068) (b:=2199889) (by decide) (by decide) (by decide) stage3590993.1 joint3590993 h3590993
  have h3843921 : 2199889 ≤ 3843921 ∧ 134433 ≤ (good 2199889 3843921).card :=
    grade_step (i:=3717457) (c:=239626) (d:=247216) (k:=988) (C:=data3717457) (v:=10537)
      (g:=123896) (b:=2199889) (by decide) (by decide) (by decide) stage3717457.1 joint3717457 h3717457
  have h3970385 : 2199889 ≤ 3970385 ∧ 144697 ≤ (good 2199889 3970385).card :=
    grade_step (i:=3843921) (c:=247216) (d:=254831) (k:=988) (C:=data3843921) (v:=10264)
      (g:=134433) (b:=2199889) (by decide) (by decide) (by decide) stage3843921.1 joint3843921 h3843921
  have h4096849 : 2199889 ≤ 4096849 ∧ 154697 ≤ (good 2199889 4096849).card :=
    grade_step (i:=3970385) (c:=254831) (d:=262353) (k:=988) (C:=data3970385) (v:=10000)
      (g:=144697) (b:=2199889) (by decide) (by decide) (by decide) stage3970385.1 joint3970385 h3970385
  have h4223313 : 2199889 ≤ 4223313 ∧ 164989 ≤ (good 2199889 4223313).card :=
    grade_step (i:=4096849) (c:=262353) (d:=269896) (k:=988) (C:=data4096849) (v:=10292)
      (g:=154697) (b:=2199889) (by decide) (by decide) (by decide) stage4096849.1 joint4096849 h4096849
  have h4349777 : 2199889 ≤ 4349777 ∧ 174883 ≤ (good 2199889 4349777).card :=
    grade_step (i:=4223313) (c:=269896) (d:=277614) (k:=988) (C:=data4223313) (v:=9894)
      (g:=164989) (b:=2199889) (by decide) (by decide) (by decide) stage4223313.1 joint4223313 h4223313
  have h4476241 : 2199889 ≤ 4476241 ∧ 184726 ≤ (good 2199889 4476241).card :=
    grade_step (i:=4349777) (c:=277614) (d:=285142) (k:=988) (C:=data4349777) (v:=9843)
      (g:=174883) (b:=2199889) (by decide) (by decide) (by decide) stage4349777.1 joint4349777 h4349777
  have h4602705 : 2199889 ≤ 4602705 ∧ 194369 ≤ (good 2199889 4602705).card :=
    grade_step (i:=4476241) (c:=285142) (d:=292625) (k:=988) (C:=data4476241) (v:=9643)
      (g:=184726) (b:=2199889) (by decide) (by decide) (by decide) stage4476241.1 joint4476241 h4476241
  have h4729169 : 2199889 ≤ 4729169 ∧ 204253 ≤ (good 2199889 4729169).card :=
    grade_step (i:=4602705) (c:=292625) (d:=300137) (k:=988) (C:=data4602705) (v:=9884)
      (g:=194369) (b:=2199889) (by decide) (by decide) (by decide) stage4602705.1 joint4602705 h4602705
  have h4855633 : 2199889 ≤ 4855633 ∧ 215061 ≤ (good 2199889 4855633).card :=
    grade_step (i:=4729169) (c:=300137) (d:=307691) (k:=988) (C:=data4729169) (v:=10808)
      (g:=204253) (b:=2199889) (by decide) (by decide) (by decide) stage4729169.1 joint4729169 h4729169
  have h4982097 : 2199889 ≤ 4982097 ∧ 224836 ≤ (good 2199889 4982097).card :=
    grade_step (i:=4855633) (c:=307691) (d:=315057) (k:=988) (C:=data4855633) (v:=9775)
      (g:=215061) (b:=2199889) (by decide) (by decide) (by decide) stage4855633.1 joint4855633 h4855633
  have h5108561 : 2199889 ≤ 5108561 ∧ 235351 ≤ (good 2199889 5108561).card :=
    grade_step (i:=4982097) (c:=315057) (d:=322505) (k:=988) (C:=data4982097) (v:=10515)
      (g:=224836) (b:=2199889) (by decide) (by decide) (by decide) stage4982097.1 joint4982097 h4982097
  have h5235025 : 2199889 ≤ 5235025 ∧ 245106 ≤ (good 2199889 5235025).card :=
    grade_step (i:=5108561) (c:=322505) (d:=330062) (k:=988) (C:=data5108561) (v:=9755)
      (g:=235351) (b:=2199889) (by decide) (by decide) (by decide) stage5108561.1 joint5108561 h5108561
  have h5361489 : 2199889 ≤ 5361489 ∧ 255090 ≤ (good 2199889 5361489).card :=
    grade_step (i:=5235025) (c:=330062) (d:=337580) (k:=988) (C:=data5235025) (v:=9984)
      (g:=245106) (b:=2199889) (by decide) (by decide) (by decide) stage5235025.1 joint5235025 h5235025
  have h5487953 : 2199889 ≤ 5487953 ∧ 264969 ≤ (good 2199889 5487953).card :=
    grade_step (i:=5361489) (c:=337580) (d:=345017) (k:=988) (C:=data5361489) (v:=9879)
      (g:=255090) (b:=2199889) (by decide) (by decide) (by decide) stage5361489.1 joint5361489 h5361489
  have h5614417 : 2199889 ≤ 5614417 ∧ 274944 ≤ (good 2199889 5614417).card :=
    grade_step (i:=5487953) (c:=345017) (d:=352512) (k:=988) (C:=data5487953) (v:=9975)
      (g:=264969) (b:=2199889) (by decide) (by decide) (by decide) stage5487953.1 joint5487953 h5487953
  have h5740881 : 2199889 ≤ 5740881 ∧ 284328 ≤ (good 2199889 5740881).card :=
    grade_step (i:=5614417) (c:=352512) (d:=359952) (k:=988) (C:=data5614417) (v:=9384)
      (g:=274944) (b:=2199889) (by decide) (by decide) (by decide) stage5614417.1 joint5614417 h5614417
  have h5867345 : 2199889 ≤ 5867345 ∧ 293712 ≤ (good 2199889 5867345).card :=
    grade_step (i:=5740881) (c:=359952) (d:=367459) (k:=988) (C:=data5740881) (v:=9384)
      (g:=284328) (b:=2199889) (by decide) (by decide) (by decide) stage5740881.1 joint5740881 h5740881
  have h5993809 : 2199889 ≤ 5993809 ∧ 303684 ≤ (good 2199889 5993809).card :=
    grade_step (i:=5867345) (c:=367459) (d:=374845) (k:=988) (C:=data5867345) (v:=9972)
      (g:=293712) (b:=2199889) (by decide) (by decide) (by decide) stage5867345.1 joint5867345 h5867345
  have h6120273 : 2199889 ≤ 6120273 ∧ 313046 ≤ (good 2199889 6120273).card :=
    grade_step (i:=5993809) (c:=374845) (d:=382230) (k:=988) (C:=data5993809) (v:=9362)
      (g:=303684) (b:=2199889) (by decide) (by decide) (by decide) stage5993809.1 joint5993809 h5993809
  have h6246737 : 2199889 ≤ 6246737 ∧ 323114 ≤ (good 2199889 6246737).card :=
    grade_step (i:=6120273) (c:=382230) (d:=389724) (k:=988) (C:=data6120273) (v:=10068)
      (g:=313046) (b:=2199889) (by decide) (by decide) (by decide) stage6120273.1 joint6120273 h6120273
  have h6373201 : 2199889 ≤ 6373201 ∧ 333256 ≤ (good 2199889 6373201).card :=
    grade_step (i:=6246737) (c:=389724) (d:=397098) (k:=988) (C:=data6246737) (v:=10142)
      (g:=323114) (b:=2199889) (by decide) (by decide) (by decide) stage6246737.1 joint6246737 h6246737
  have h6499665 : 2199889 ≤ 6499665 ∧ 342790 ≤ (good 2199889 6499665).card :=
    grade_step (i:=6373201) (c:=397098) (d:=404469) (k:=988) (C:=data6373201) (v:=9534)
      (g:=333256) (b:=2199889) (by decide) (by decide) (by decide) stage6373201.1 joint6373201 h6373201
  have h6626129 : 2199889 ≤ 6626129 ∧ 353018 ≤ (good 2199889 6626129).card :=
    grade_step (i:=6499665) (c:=404469) (d:=411743) (k:=988) (C:=data6499665) (v:=10228)
      (g:=342790) (b:=2199889) (by decide) (by decide) (by decide) stage6499665.1 joint6499665 h6499665
  have h6752593 : 2199889 ≤ 6752593 ∧ 362463 ≤ (good 2199889 6752593).card :=
    grade_step (i:=6626129) (c:=411743) (d:=419066) (k:=988) (C:=data6626129) (v:=9445)
      (g:=353018) (b:=2199889) (by decide) (by decide) (by decide) stage6626129.1 joint6626129 h6626129
  have h6879057 : 2199889 ≤ 6879057 ∧ 372030 ≤ (good 2199889 6879057).card :=
    grade_step (i:=6752593) (c:=419066) (d:=426432) (k:=988) (C:=data6752593) (v:=9567)
      (g:=362463) (b:=2199889) (by decide) (by decide) (by decide) stage6752593.1 joint6752593 h6752593
  have h7005521 : 2199889 ≤ 7005521 ∧ 382617 ≤ (good 2199889 7005521).card :=
    grade_step (i:=6879057) (c:=426432) (d:=433757) (k:=988) (C:=data6879057) (v:=10587)
      (g:=372030) (b:=2199889) (by decide) (by decide) (by decide) stage6879057.1 joint6879057 h6879057
  have h7131985 : 2199889 ≤ 7131985 ∧ 392338 ≤ (good 2199889 7131985).card :=
    grade_step (i:=7005521) (c:=433757) (d:=441067) (k:=988) (C:=data7005521) (v:=9721)
      (g:=382617) (b:=2199889) (by decide) (by decide) (by decide) stage7005521.1 joint7005521 h7005521
  have h7258449 : 2199889 ≤ 7258449 ∧ 401744 ≤ (good 2199889 7258449).card :=
    grade_step (i:=7131985) (c:=441067) (d:=448458) (k:=988) (C:=data7131985) (v:=9406)
      (g:=392338) (b:=2199889) (by decide) (by decide) (by decide) stage7131985.1 joint7131985 h7131985
  have h7384913 : 2199889 ≤ 7384913 ∧ 411854 ≤ (good 2199889 7384913).card :=
    grade_step (i:=7258449) (c:=448458) (d:=455780) (k:=988) (C:=data7258449) (v:=10110)
      (g:=401744) (b:=2199889) (by decide) (by decide) (by decide) stage7258449.1 joint7258449 h7258449
  have h7511377 : 2199889 ≤ 7511377 ∧ 422508 ≤ (good 2199889 7511377).card :=
    grade_step (i:=7384913) (c:=455780) (d:=463119) (k:=988) (C:=data7384913) (v:=10654)
      (g:=411854) (b:=2199889) (by decide) (by decide) (by decide) stage7384913.1 joint7384913 h7384913
  have h7637841 : 2199889 ≤ 7637841 ∧ 432479 ≤ (good 2199889 7637841).card :=
    grade_step (i:=7511377) (c:=463119) (d:=470413) (k:=988) (C:=data7511377) (v:=9971)
      (g:=422508) (b:=2199889) (by decide) (by decide) (by decide) stage7511377.1 joint7511377 h7511377
  have h7764305 : 2199889 ≤ 7764305 ∧ 442175 ≤ (good 2199889 7764305).card :=
    grade_step (i:=7637841) (c:=470413) (d:=477699) (k:=988) (C:=data7637841) (v:=9696)
      (g:=432479) (b:=2199889) (by decide) (by decide) (by decide) stage7637841.1 joint7637841 h7637841
  have h7890769 : 2199889 ≤ 7890769 ∧ 452417 ≤ (good 2199889 7890769).card :=
    grade_step (i:=7764305) (c:=477699) (d:=484990) (k:=988) (C:=data7764305) (v:=10242)
      (g:=442175) (b:=2199889) (by decide) (by decide) (by decide) stage7764305.1 joint7764305 h7764305
  have h8017233 : 2199889 ≤ 8017233 ∧ 462069 ≤ (good 2199889 8017233).card :=
    grade_step (i:=7890769) (c:=484990) (d:=492348) (k:=988) (C:=data7890769) (v:=9652)
      (g:=452417) (b:=2199889) (by decide) (by decide) (by decide) stage7890769.1 joint7890769 h7890769
  have h8143697 : 2199889 ≤ 8143697 ∧ 471350 ≤ (good 2199889 8143697).card :=
    grade_step (i:=8017233) (c:=492348) (d:=499654) (k:=988) (C:=data8017233) (v:=9281)
      (g:=462069) (b:=2199889) (by decide) (by decide) (by decide) stage8017233.1 joint8017233 h8017233
  have h8258897 : 2199889 ≤ 8258897 ∧ 479248 ≤ (good 2199889 8258897).card :=
    grade_step (i:=8143697) (c:=499654) (d:=506210) (k:=900) (C:=data8143697) (v:=7898)
      (g:=471350) (b:=2199889) (by decide) (by decide) (by decide) stage8143697.1 joint8143697 h8143697
  have h8385361 : 2199889 ≤ 8385361 ∧ 488667 ≤ (good 2199889 8385361).card :=
    grade_step (i:=8258897) (c:=506210) (d:=513516) (k:=988) (C:=data8258897) (v:=9419)
      (g:=479248) (b:=2199889) (by decide) (by decide) (by decide) stage8258897.1 joint8258897 h8258897
  apply h8385361.2.trans
  exact card_le_card (filter_subset_filter _ (Ioc_subset_Ioc_left (by decide)))

end A239428.Frequent

namespace A239428.Frequent
open OMA.S_oeis_a239428 Finset Batch Explicit
open Triple (order)
open scoped Classical
variable {n m u v G : ℕ}

structure Enough (n u v : ℕ) : Prop where
  total : u+v=n
  first : n ≤ 51*(order n+2)^2*(group u).card
  second : n ≤ 200*(order n+2)^2*(group v).card
  product : 8*n ≤ (group u).card*(group v).card

theorem large_scale (hm : 36 ≤ m) : 8*51^2*(m+2)^4 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide +kernel
  | succ m hm ih =>
    rw [pow_succ 2]
    have hh : (m+1+2)^4 ≤ 2*(m+2)^4 := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hm
      ring_nf
      omega
    linarith

theorem balanced (hn : 2^36 ≤ n) : Enough n (n/2) (n-n/2) := by
  have hh : 36 ≤ order n := Nat.le_log_of_pow_le (by decide) hn
  have hp : 2^order n ≤ n := Nat.pow_log_le_self _ (by omega)
  let G := order n+2
  have hv (x : ℕ) (hx : n/2 ≤ x) (hu : x ≤ n) :
      n ≤ 51*G^2*(group x).card := by
    have hl : 2^23 ≤ x := by omega
    have he := group_le hl hu
    change x ≤ 25*G^2*(group x).card at he
    linarith only [he,show 25*n ≤ 51*x by omega]
  have h₁ := hv (n/2) le_rfl (by omega)
  have h₂ := hv (n-n/2) (by omega) (by omega)
  refine ⟨by omega,h₁,h₂.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))),?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 51^2*G^4)
  have hc : 8*51^2*G^4 ≤ n := (large_scale hh).trans hp
  linarith only [Nat.mul_le_mul_right n hc,Nat.mul_le_mul h₁ h₂]

theorem intermediate (hn : 2^25 ≤ n) (hu : n < 2^36) :
    Enough n (n-8385361) 8385361 := by
  have hlo : 25 ≤ order n := Nat.le_log_of_pow_le (by decide) hn
  have hhi : order n < 36 := Nat.log_lt_of_lt_pow (by omega) hu
  have h₁ := group_le (by omega : 2^23 ≤ n-8385361) (Nat.sub_le n _)
  have h₂ := tail_part
  have h₃ : 27^2 ≤ (order n+2)^2 := Nat.pow_le_pow_left (by omega) _
  have h₄ : (order n+2)^2 ≤ 37^2 := Nat.pow_le_pow_left (by omega) _
  have he : n ≤ 34*(order n+2)^2*(group (n-8385361)).card := by
    linarith only [h₁,show 25*n ≤ 34*(n-8385361) by omega]
  refine ⟨by omega,he.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))),?_,?_⟩
  · exact le_trans (by omega : n ≤ 200*27^2*488667)
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ h₃) h₂)
  · linarith only [he,Nat.mul_le_mul_right (group (n-8385361)).card h₄,
      Nat.mul_le_mul_left (group (n-8385361)).card h₂,Nat.zero_le (group (n-8385361)).card]

end A239428.Frequent

namespace A239428.Frequent
open OMA.S_oeis_a239428 Finset Batch Explicit
open Triple (order)
open scoped Classical
variable {n m u v G : ℕ}

def high (n : ℕ) := (Ioc (n/4) n).filter fun t =>
  1 < a t ∧ n ≤ 40800*(order n+2)^4*a t

def cell (u v t : ℕ) :=
  (group u ×ˢ group v).filter (fun z => z.1+z.2=t)

theorem cell_bound (u v t : ℕ) : (cell u v t).card ≤ (group v).card := by
  apply card_le_card_of_injOn Prod.snd
  · exact fun _ hz => (mem_product.mp (mem_filter.mp hz).1).2
  · rintro ⟨x,y⟩ h ⟨x',y'⟩ h' he
    have hh : x+y=t := (mem_filter.mp h).2
    have hh' : x'+y'=t := (mem_filter.mp h').2
    change y=y' at he
    exact Prod.ext (by dsimp;omega) he

theorem cell_le (h : u+v=n) (t : ℕ) : (cell u v t).card ≤ 2*a t := by
  apply le_trans _ (fiber_le 0 n t)
  apply card_le_card
  intro z hz
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  have hu : group u ⊆ good 0 n :=
    filter_subset_filter _ (Ioc_subset_Ioc (by omega) (by omega))
  have hv : group v ⊆ good 0 n :=
    filter_subset_filter _ (Ioc_subset_Ioc (by omega) (by omega))
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hu hx,hv hy⟩,he⟩

theorem cell_total (h : u+v=n) : (group u).card*(group v).card =
    ∑ t ∈ Ioc (n/4) n, (cell u v t).card := by
  rw [← card_product]
  apply card_eq_sum_card_fiberwise (f:=fun z : ℕ × ℕ => z.1+z.2)
  intro z hz
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  have hu := mem_Ioc.mp (mem_filter.mp hx).1
  have hv := mem_Ioc.mp (mem_filter.mp hy).1
  exact mem_Ioc.mpr ⟨by dsimp;omega,by dsimp;omega⟩

theorem loss (h : Enough n u v) {t : ℕ} (ht : t ∈ Ioc (n/4) n) (hh : t ∉ high n) :
    2*n*(cell u v t).card ≤ (group u).card*(group v).card := by
  have hl := cell_le h.total t
  by_cases hv : 1 < a t
  · have hp : 40800*(order n+2)^4*a t < n :=
      lt_of_not_ge fun he => hh (mem_filter.mpr ⟨ht,hv,he⟩)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 10200*(order n+2)^4)
    linarith only [Nat.mul_le_mul h.first h.second,
      Nat.mul_le_mul_left n hp.le,Nat.mul_le_mul_left (20400*n*(order n+2)^4) hl]
  · have hh' : (cell u v t).card ≤ 2 := by omega
    linarith only [h.product,Nat.mul_le_mul_left n hh',Nat.zero_le n]

end A239428.Frequent

namespace A239428.Frequent
open OMA.S_oeis_a239428 Finset Batch Explicit
open Triple (order)
open scoped Classical
variable {n m u v G : ℕ}

theorem density (hn : 0 < n) (h : Enough n u v) :
    n ≤ 102*(order n+2)^2*(high n).card := by
  let T := Ioc (n/4) n
  let B := T \ high n
  let s := (group u).card
  let r := (group v).card
  let c := fun t => (cell u v t).card
  have h₁ : ∑ t ∈ high n, c t ≤ (high n).card*r := by
    simpa using sum_le_sum (s:=high n) (fun t _ => cell_bound u v t)
  have h₂ : 2*n*(∑ t ∈ B, c t) ≤ n*(s*r) := by
    have he (t) (ht : t ∈ B) : 2*n*c t ≤ s*r :=
      loss h (mem_sdiff.mp ht).1 (mem_sdiff.mp ht).2
    have hh : B.card ≤ n := (card_le_card (show B ⊆ T from sdiff_subset)).trans
      (by simp [T])
    rw [mul_sum]
    exact (sum_le_sum he).trans (by rw [sum_const,smul_eq_mul];exact Nat.mul_le_mul_right _ hh)
  have he : (∑ t ∈ B, c t)+(∑ t ∈ high n, c t)=s*r :=
    (sum_sdiff (show high n ⊆ T from filter_subset ..)).trans (cell_total h.total).symm
  have hp : 0 < r := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by omega) h.product)
  have hs : s ≤ 2*(high n).card := by
    apply le_of_mul_le_mul_right _ hp
    have ht : 2*(∑ t ∈ B, c t) ≤ s*r := le_of_mul_le_mul_left (by
      linarith only [h₂]) hn
    linarith only [ht,h₁,he]
  exact h.first.trans ((Nat.mul_le_mul_left _ hs).trans_eq (by ring))

theorem density_large (hn : 2^25 ≤ n) :
    n ≤ 102*(order n+2)^2*(high n).card := by
  rcases lt_or_ge n (2^36) with h|h
  · exact density (by omega) (intermediate hn h)
  · exact density (by omega) (balanced h)

end A239428.Frequent

namespace A239428.Frequent
open OMA.S_oeis_a239428 Finset Batch Explicit
open Triple (order)
open scoped Classical
variable {n m u v G : ℕ}

theorem density_small (hn : 53 ≤ n) (hu : n < 2^25) :
    n ≤ 102*(order n+2)^2*(high n).card := by
  let T := Icc (max 53 (n/4+1)) (min n 8389969)
  have ht : n ≤ 40800*(order n+2)^4 := by
    rcases lt_or_ge n 40800 with h|h
    · exact h.le.trans (Nat.le_mul_of_pos_right _ (by positivity))
    · have hh : 8 ≤ order n := Nat.le_log_of_pow_le (by decide) (by omega)
      exact le_trans (by omega : n ≤ 40800*10^4)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hs : T ⊆ high n := by
    intro t h
    have he := mem_Icc.mp h
    have ha := through_pow23 (by omega : 53 ≤ t) (by omega)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,ha,
      ht.trans (Nat.le_mul_of_pos_right _ (by omega))⟩
  apply le_trans _ (Nat.mul_le_mul_left _ (card_le_card hs))
  rw [show T.card = min n 8389969+1-max 53 (n/4+1) from Nat.card_Icc ..]
  rcases le_or_gt n 8389969 with h|h
  · apply le_trans _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity)))
    omega
  · have hh : 23 ≤ order n := Nat.le_log_of_pow_le (by decide) (by omega)
    apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega : 25 ≤ order n+2) 2)))
    omega

theorem global_density (hn : 53 ≤ n) :
    n ≤ 102*(order n+2)^2*(high n).card := by
  rcases lt_or_ge n (2^25) with h|h
  · exact density_small hn h
  · exact density_large h

theorem in_quarter (hn : 53 ≤ n) :
    ∃ t, n/4 < t ∧ t ≤ n ∧ 1 < a t ∧ n ≤ 40800*(order n+2)^4*a t := by
  have h : 0 < (high n).card :=
    Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by omega) (global_density hn))
  obtain ⟨t,ht⟩ := card_pos.mp h
  exact ⟨t,(mem_Ioc.mp (mem_filter.mp ht).1).1,(mem_Ioc.mp (mem_filter.mp ht).1).2,
    (mem_filter.mp ht).2⟩

end A239428.Frequent

namespace A239428.Point
open OMA.S_oeis_a239428 Finset Lag Scale Explicit
open Triple (order)
open scoped Classical
variable {n : ℕ}

def Previous (n : ℕ) := ∀ m, 53 ≤ m → m < n → 1 < a m

structure Tests (n : ℕ) : Prop where
  ratio : ∃ i ≤ order n, Explicit.jump n i ∧
    ∃ z ∈ shell n i, 3*(ordered (z+2^i)).card ≤ 2*(ordered z).card ∧ 0 < (ordered z).card
  margin : ∃ i ≤ order n, 9*F n i+bonus (order n)*2^i < 4*F n (i+1) ∧
    ∃ z ∈ shell n i, 5*(ordered (z+2^i)).card + bonus (order n) < 4*(ordered z).card
  scale : abrupt n
  triangle : 127 ≤ order n →
    ∃ h ≤ n, 0 < h ∧ Triangle.surge n h ∧
      5*(Triangle.S h n)^2 + 2*((n:ℤ)+1)*h^2 < 4*((n:ℤ)+1)*Triangle.U h n ∧
      ∃ d ∈ ({h,2*h} : Finset ℕ),
        5*Triangle.T h n + 4*(h:ℤ)^2 < 3*Triangle.T h (n-d)
  past : Runs.Shape n (Runs.residual n)
  bends : ∀ D : Finset ℕ, (∀ d ∈ D, 0 < d) → ∑ t ∈ D, |Runs.bend (Runs.residual n) t| ≤ 6
  size : ∀ D, (pool n D).card ≤ 2
  aligned : ∀ d, 1 ≤ d → d+53 ≤ n →
    2*(opposite n d).card ≤ (same n d).card+1 ∧
    (4 < (ordered (n-d)).card + (ordered (n+d)).card →
      2*(opposite n d).card < (same n d).card)

theorem constraints (hn : 8389969 < n) (hp : Previous n) (ha : a n ≤ 1) : Tests n := by
  obtain ⟨i,hi,hj⟩ := necessary hn ha
  obtain ⟨k,hk,hl⟩ := sharp hn ha
  refine ⟨⟨i,hi,hj,strict_drop hj⟩,⟨k,hk,hl,sharp_drop hl⟩,
    ⟨ratio211_jump (by omega) ha,fun h => triple_jump h ha⟩,fun h => Triangle.wide_jump h ha,
    Runs.shape ha,fun D _ => Runs.rare_bends ha D,
    fun D => (card_le_card (pool_sub n D)).trans (ordered_small ha),?_⟩
  intro d hd hu
  have hh := lag_diff (by omega : d ≤ n)
  have hx := ordered_large (hp (n-d) (by omega) (by omega))
  have hy := ordered_small ha
  omega

theorem one_extra (hn : 8389969 < n) (hp : Previous n) (ha : a n ≤ 1) :
    Basis.defect n = 1 := by
  have hh := (Basis.zero_extra (by omega : 53 ≤ n-4)).mpr (hp _ (by omega) (by omega))
  have hx := Basis.add_extra (x:=4) (by decide) hh
  rw [Nat.sub_add_cancel (by omega)] at hx
  have hu := Basis.defect_le hx
  have ht : Basis.defect n ≠ 0 := fun h => ha.not_gt ((Basis.defect_zero (by omega)).mp h)
  omega

end A239428.Point

namespace A239428.Point
open OMA.S_oeis_a239428 Finset Lag Scale Explicit
open Triple (order)
open scoped Classical
variable {n : ℕ}

def Free (n x : ℕ) :=
  ∃ y z : ℕ, x+y+z=n ∧
    (intervalCount x).Prime ∧ (intervalCount y).Prime ∧ (intervalCount z).Prime ∧
    ¬(intervalCount (x+y)).Prime ∧ ¬(intervalCount (x+z)).Prime ∧
    ¬(intervalCount (y+z)).Prime

theorem free_of_avoids {x y : ℕ} (hx : (intervalCount x).Prime) (hu : x ≤ n)
    (hy : y ∈ ordered (n-x)) (h₁ : x ∉ ordered n)
    (h₂ : y ∉ ordered n) (h₃ : n-x-y ∉ ordered n) : Free n x := by
  obtain ⟨hy,hz⟩ := mem_ordered.mp hy
  have := pos_of_good hz
  refine ⟨y,n-x-y,by omega,hx,hy,hz,?_,?_,?_⟩
  · intro h
    exact h₃ (mem_ordered.mpr ⟨hz,by rwa [show n-(n-x-y)=x+y by omega]⟩)
  · intro h
    exact h₂ (mem_ordered.mpr ⟨hy,by rwa [show n-y=x+(n-x-y) by omega]⟩)
  · intro h
    exact h₁ (mem_ordered.mpr ⟨hx,by rwa [show n-x=y+(n-x-y) by omega]⟩)

theorem avoid_one {x : ℕ} (hp : Previous n) (hx : (intervalCount x).Prime)
    (hb : 53 ≤ n-x) (h₁ : x ∉ ordered n) (hf : ¬Free n x)
    (u : ℕ) : ∃ y ∈ ordered (n-x), y ∈ ordered n ∧ y ≠ u := by
  have hh := ordered_large (hp (n-x) hb (by have := pos_of_good hx; omega))
  by_contra! h
  apply hh.not_ge
  apply le_trans (card_le_card (t:={u,n-x-u}) _) card_le_two
  intro y hy
  have hz := pos_of_good (mem_ordered.mp hy).2
  have ht : n-x-y ∈ ordered (n-x) := by
    obtain ⟨ha,hb⟩ := mem_ordered.mp hy
    exact mem_ordered.mpr ⟨hb,by rwa [show n-x-(n-x-y)=y by omega]⟩
  rw [mem_insert,mem_singleton]
  by_contra! he
  exact hf (free_of_avoids hx (by omega) hy h₁
    (fun hm => he.1 (h _ hy hm)) (fun hm => he.2 (by have := h _ ht hm; omega)))

end A239428.Point

namespace A239428.Point
open OMA.S_oeis_a239428 Finset Lag Scale Explicit
open Triple (order)
open scoped Classical
variable {n : ℕ}

variable {x u v : ℕ}

theorem forced (hp : Previous n) (hx : (intervalCount x).Prime)
    (hb : 53 ≤ n-x) (h₁ : x ∉ ordered n) (hf : ¬Free n x)
    (he : ordered n = {u,v}) : v ∈ ordered (n-x) := by
  obtain ⟨y,hy,hm,hn⟩ := avoid_one hp hx hb h₁ hf u
  rw [he,mem_insert,mem_singleton] at hm
  rwa [← hm.resolve_left hn]

theorem exchange (hp : Previous n) (he : ordered n = {u,v}) (hu : u+v=n)
    (hl : u < v) (hx : (intervalCount x).Prime) (hb : 53 ≤ n-x)
    (h₁ : x ∉ ordered n) (h₂ : 53 ≤ u+x) (hd : x ≠ v-u)
    (h₃ : ¬(intervalCount (x-(v-u))).Prime) : Free n x ∨ Free n (v-x) := by
  have hx' := pos_of_good hx
  by_contra! h
  have ht := (mem_ordered.mp (forced hp hx hb h₁ h.1 he)).2
  have hz := (mem_ordered.mp (forced hp hx hb h₁ h.1 (by rw [he,pair_comm] :
    ordered n = {v,u}))).2
  have := pos_of_good ht
  have em : n-x-u = v-x := by omega
  rw [em] at hz
  have hf : v-x ∉ ordered n := by rw [he,mem_insert,mem_singleton];omega
  have hr := (mem_ordered.mp (forced hp hz (by omega) hf h.2 he)).2
  exact h₃ (by rwa [show x-(v-u)=n-(v-x)-v by omega])

theorem four_min (hx : (intervalCount x).Prime) : 4 ≤ x := by
  by_contra! h
  interval_cases x <;> revert hx <;> decide

theorem tiny (hp : Previous n) (he : ordered n = {u,v}) (hu : u+v=n)
    (hl : u < v) (hb : 53 ≤ u) :
    ∃ x ∈ ({4,6} : Finset ℕ), Free n x ∨ Free n (v-x) := by
  by_cases hd : v-u = 4
  · refine ⟨6,by simp,exchange hp he hu hl (by decide) (by omega)
      (by rw [he,mem_insert,mem_singleton];omega) (by omega) (by omega)
      (fun h => by have := four_min h;omega)⟩
  · refine ⟨4,by simp,exchange hp he hu hl (by decide) (by omega)
      (by rw [he,mem_insert,mem_singleton];omega) (by omega) (by omega)
      (fun h => by have := four_min h;omega)⟩

end A239428.Point

namespace A239428.Point
open OMA.S_oeis_a239428 Finset Lag Scale Explicit
open Triple (order)
open scoped Classical
variable {n : ℕ}

def Fork (n : ℕ) :=
  (∃ x ∈ ({4,6,53} : Finset ℕ), Free n x) ∨
    ∃ v ∈ ordered n, ∃ x ∈ ({4,6} : Finset ℕ), Free n (v-x)

theorem fork (hn : 8389969 < n) (hp : Previous n) (ha : a n ≤ 1) : Fork n := by
  rcases lt_or_ge 1 (ordered n).card with h|h
  · obtain ⟨a,ha',b,hb',hne⟩ := one_lt_card.mp h
    have hh : ∃ u v, u ∈ ordered n ∧ v ∈ ordered n ∧ u < v := by
      rcases lt_or_gt_of_ne hne with h|h
      · exact ⟨a,b,ha',hb',h⟩
      · exact ⟨b,a,hb',ha',h⟩
    obtain ⟨u,v,hu,hv,hl⟩ := hh
    have he := (collapse ha hu hv).resolve_left hl.ne
    have ho := Runs.pair_set ha he (mem_ordered.mp hu).1 (mem_ordered.mp hv).1
    rcases lt_or_ge u 53 with h|h
    · left
      refine ⟨53,by simp,?_⟩
      by_contra hf
      have hm : 53 ∉ ordered n := by rw [ho,mem_insert,mem_singleton];omega
      have ht := forced (x:=53) hp (by decide +kernel) (by omega) hm hf ho
      have := pos_of_good (mem_ordered.mp ht).2
      omega
    obtain ⟨x,hx,hx'⟩ := tiny hp ho he hl h
    rcases hx' with h|h
    · exact Or.inl ⟨x,by simp at hx ⊢;tauto,h⟩
    · exact Or.inr ⟨v,hv,x,hx,h⟩
  · have ht : ∃ x ∈ ({4,6} : Finset ℕ), x ∉ ordered n := by
      by_contra! he
      have hh := card_le_one.mp h 4 (he 4 (by simp)) 6 (he 6 (by simp))
      omega
    obtain ⟨x,hx,h₁⟩ := ht
    refine Or.inl ⟨x,by simp at hx ⊢;tauto,?_⟩
    by_contra hf
    simp only [mem_insert,mem_singleton] at hx
    have h₂ : (intervalCount x).Prime := by rcases hx with rfl|rfl <;> decide
    obtain ⟨y,_,hy,_⟩ := avoid_one hp h₂ (by omega) h₁ hf 0
    obtain ⟨z,_,hz,hne⟩ := avoid_one hp h₂ (by omega) h₁ hf y
    exact hne (card_le_one.mp h z hz y hy)

theorem criterion
    (h : ∀ n > 8389969, Previous n → Tests n → Fork n → 1 < a n) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
  apply reduction.mpr
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases le_or_gt n 8389969 with hl|hl
    · exact Batch.through_pow23 hn hl
    have hp : Previous n := fun m hm hu => ih m hu hm
    by_contra! ha
    exact ha.not_gt (h n hl hp (constraints hl hp ha) (fork hl hp ha))

end A239428.Point

namespace A239428.Point
open OMA.S_oeis_a239428 Finset Lag Scale Explicit
open Triple (order count)
open scoped Classical
variable {n : ℕ}

variable {j D i : ℕ}

def losses (n i D : ℕ) := (shell n i).filter fun z =>
  (ordered (z+2^i)).card+D < (ordered z).card

theorem additive (ha : a n ≤ 1) (ht : (2+j*D)*2^j < F n j) :
    ∃ i < j, 2*F n i+2*D*2^i < F n (i+1) := by
  by_contra! h
  apply ht.not_ge
  induction j with
  | zero =>
    simpa [F] using ordered_small ha
  | succ j ih =>
    have hh : F n j ≤ (2+j*D)*2^j := by
      by_contra! h'
      exact h'.not_ge (ih h' (fun i hi => h i (by omega)))
    rw [pow_succ]
    linarith only [hh,h j (by omega)]

theorem loss_sum (n i D : ℕ) :
    F n (i+1) ≤ 2*F n i + D*2^i + n*(losses n i D).card := by
  have hs : F n (i+1) = (∑ z ∈ shell n i, (ordered z).card) + F n i := by
    have hh := Scale.split n i
    unfold count at hh
    exact_mod_cast hh
  have ht : (∑ z ∈ shell n i, (ordered (z+2^i)).card) ≤ F n i := by
    have hh := shift_le n i
    unfold count at hh
    exact_mod_cast hh
  have hh (z) (hz : z ∈ shell n i) :
      (ordered z).card ≤ (ordered (z+2^i)).card + D +
        if (ordered (z+2^i)).card+D < (ordered z).card then n else 0 := by
    split
    · have hm : (ordered z).card ≤ z := (card_filter_le ..).trans_eq (card_range z)
      have := (mem_shell.mp hz).1
      exact hm.trans ((Nat.le_add_right _ _).trans this |>.trans (Nat.le_add_left _ _))
    · omega
  have he := sum_le_sum hh
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at he
  unfold losses
  have hu := Nat.mul_le_mul_right D (shell_size n i)
  rw [mul_comm D,mul_comm n]
  omega

end A239428.Point

namespace A239428.Point
open OMA.S_oeis_a239428 Finset Lag Scale Explicit
open Triple (order)
open scoped Classical
variable {n : ℕ}

variable {m D : ℕ}

def Numerous (n D : ℕ) :=
  ∃ i ≤ order n, D*2^i < n*(losses n i D).card ∧
    ∃ z ∈ shell n i, (ordered (z+2^i)).card+D < (ordered z).card

theorem numerous (ha : a n ≤ 1)
    (ht : (2+(order n+1)*D)*2^(order n+1) < F n (order n+1)) : Numerous n D := by
  obtain ⟨i,hi,hh⟩ := additive ha ht
  have he : D*2^i < n*(losses n i D).card := by
    linarith only [hh,loss_sum n i D]
  have hp : 0 < (losses n i D).card := Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt he)
  obtain ⟨z,hz⟩ := card_pos.mp hp
  exact ⟨i,by omega,he,z,mem_filter.mp hz⟩

theorem twelve (hm : 23 ≤ m) :
    (2+(m+1)*12)*2^(m+1)*2^(m-1) ≤ 9*5^(m-1) := by
  induction m, hm using Nat.le_induction with
  | base => decide +kernel
  | succ m hm ih =>
    rw [show m+1-1=m-1+1 by omega,pow_succ 5,pow_succ 2 (m+1),pow_succ 2 (m-1)]
    have hh : 4*(2+(m+1+1)*12) ≤ 5*(2+(m+1)*12) := by omega
    linarith only [ih,Nat.mul_le_mul_right (2^(m+1)*2^(m-1)) hh]

def allowed (n D : ℕ) := (2+(order n+1)*D)*2^(order n+1) < F n (order n+1)

theorem allow_twelve (hn : 8389969 < n) : allowed n 12 := by
  have hm : 23 ≤ order n := Nat.le_log_of_pow_le (by decide) (by omega)
  have ht := strong_top (m:=order n) hn (Nat.pow_log_le_self _ (by omega))
    (Nat.lt_pow_succ_log_self (by decide) _)
  exact lt_of_mul_lt_mul_right ((twelve hm).trans_lt ht) (Nat.zero_le _)

theorem losses_twelve (hn : 8389969 < n) (ha : a n ≤ 1) : Numerous n 12 :=
  numerous ha (allow_twelve hn)

end A239428.Point

namespace A239428.Point
open OMA.S_oeis_a239428 Finset Lag Scale Explicit
open Triple (order)
open scoped Classical
variable {n : ℕ}

variable {m j D : ℕ}

def quota (n : ℕ) := max 12 (n/(8192*(order n+1)^5))

theorem additive_large (hm : 32 ≤ order n) :
    (2^(order n+1))^2 < 4096*(order n+1)^4*F n (order n+1) := by
  have hn : n ≠ 0 := by
    intro h
    simp [order,h] at hm
  have h := half_mass hm (Nat.pow_log_le_self 2 hn)
  calc
    _ < (64*(order n+1)^2*(good 0 (n/2)).card)^2 := by gcongr
    _ = 4096*(order n+1)^4*(good 0 (n/2)).card^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (top_sum (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n))

theorem absorb (hj : 1 ≤ j) (hd : 2 ≤ D) (hu : D*(8192*j^5) ≤ n) :
    4096*j^4*(2+j*D) ≤ n := by
  have h : 2 ≤ j*D := by exact hd.trans (Nat.le_mul_of_pos_left _ hj)
  linarith only [Nat.mul_le_mul_left (4096*j^4) h,hu]

theorem allow_quota (hn : 8389969 < n) : allowed n (quota n) := by
  let j := order n+1
  let d := n/(8192*j^5)
  change allowed n (max 12 d)
  rcases le_or_gt d 12 with hd|hd
  · rw [max_eq_left hd]
    exact allow_twelve hn
  rw [max_eq_right hd.le]
  have hu : n < 2^j := Nat.lt_pow_succ_log_self (by decide) _
  have ht : 4096*j^4*(2+j*d) ≤ n := absorb (by unfold j;omega) (by omega)
    (Nat.div_mul_le_self ..)
  have hm : 32 ≤ order n := by
    have hm : 23 ≤ order n := Nat.le_log_of_pow_le (by decide) (by omega)
    by_contra! hl
    have he := Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ 32 by unfold j;omega)
    have hs := Nat.pow_le_pow_left (show 24 ≤ j by unfold j;omega) 5
    have hr : 1 ≤ d := by omega
    have hh := (Nat.le_mul_of_pos_left (8192*j^5) hr).trans (Nat.div_mul_le_self ..)
    omega
  unfold allowed
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (4096*j^4))
  calc
    _ = 4096*j^4*(2+j*d)*2^j := by change 4096*j^4*((2+j*d)*2^j)=_;ring
    _ ≤ (2^j)^2 := by rw [sq];exact Nat.mul_le_mul_right _ (ht.trans hu.le)
    _ < _ := additive_large hm

theorem many (hn : 8389969 < n) (ha : a n ≤ 1) : Numerous n (quota n) :=
  numerous ha (allow_quota hn)

end A239428.Point

namespace A239428.Point
open OMA.S_oeis_a239428 Finset Lag Scale Explicit Edge Triangle
open Triple (order)
open scoped Classical
variable {n i D h : ℕ}

def H (h x : ℕ) : ℤ := moving h (x-h) - moving h x
def energy (h n : ℕ) : ℤ := ∑ x ∈ range (n+1), (H h x)^2

theorem windows (h x : ℕ) : moving (2*h) x = moving h x + moving h (x-h) := by
  simp only [moving,two_mul,sum_range_add,delay,Nat.sub_sub]

theorem pad (n h : ℕ) : conv (moving h) Q n =
    ∑ z ∈ Icc (n+1-h) n, ((ordered z).card:ℤ) := by
  rw [moving_left]
  simp_rw [Triangle.delayed (show Q 0 = 0 by decide),count_conv]
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ,ih]
    rcases le_or_gt h n with hh|hh
    · have he : Icc (n+1-(h+1)) n = insert (n-h) (Icc (n+1-h) n) := by
        ext z
        simp only [mem_Icc,mem_insert]
        omega
      rw [he,sum_insert (by simp only [mem_Icc];omega),add_comm]
    · rw [show n+1-(h+1)=n+1-h by omega,show n-h=0 by omega]
      simp [ordered]

theorem haar_conv (n i : ℕ) : conv (H (2^i)) Q n = (F n (i+1):ℤ) - 2*F n i := by
  have he (h) : H h = (moving (2*h) - moving h) - moving h := by
    funext x
    simp only [H,Pi.sub_apply,windows]
    ring
  rw [he,conv_sub,conv_sub,pad,pad]
  simp only [F,pow_succ',Nat.cast_sum]
  ring

end A239428.Point

namespace A239428.Point
open OMA.S_oeis_a239428 Finset Lag Scale Explicit Triangle
open Edge (Q conv)
open Triple (order)
open scoped Classical
variable {n i D h : ℕ}

theorem reflected (n h : ℕ) :
    (∑ x ∈ range (n+1), moving h (x-h)^2) ≤ U h n := by
  let f := fun x => moving h (x-h)^2
  have hh : (∑ x ∈ range h, f x) = 0 := by
    apply sum_eq_zero
    intro x hx
    have he : moving h 0 = 0 := by simp [moving,delay,show Q 0=0 by decide]
    simp only [f,Nat.sub_eq_zero_of_le (mem_range.mp hx).le,he,zero_pow (by decide : 2 ≠ 0)]
  have ht := sum_le_sum_of_subset_of_nonneg (f:=f)
    (range_mono (show n+1 ≤ h+(n+1) by omega)) (fun _ _ _ => sq_nonneg _)
  rw [sum_range_add f h,hh,zero_add] at ht
  simpa only [f,U,Nat.add_sub_cancel_left] using ht

theorem budget (n h : ℕ) : U (2*h) n + energy h n ≤ 4*U h n := by
  have he : U (2*h) n + energy h n =
      2*U h n + 2*(∑ x ∈ range (n+1), moving h (x-h)^2) := by
    unfold U energy
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    rw [windows,H]
    ring
  linarith only [he,reflected n h]

theorem cauchy (n i : ℕ) :
    ((F n (i+1):ℤ)-2*F n i)^2 ≤ energy (2^i) n * U 1 n := by
  have hh : (∑ x ∈ range (n+1), Q (n-x)^2) = U 1 n := by
    simpa [U,moving,delay] using sum_range_reflect (fun x => Q x ^ 2) (n+1)
  rw [← haar_conv,conv,← hh]
  exact sum_mul_sq_le_sq_mul_sq (range (n+1)) (H (2^i)) (fun x => Q (n-x))

end A239428.Point

namespace A239428.Point
open OMA.S_oeis_a239428 Finset Lag Scale Explicit Triangle
open Triple (order)
open scoped Classical
variable {n i D h : ℕ}

def excess (n i : ℕ) : ℤ := (F n (i+1):ℤ) - 2*F n i

theorem consume (n i : ℕ) :
    (excess n i)^2 + U (2^(i+1)) n * U 1 n ≤ 4 * (U (2^i) n * U 1 n) := by
  have hp : 0 ≤ U 1 n := by unfold U;positivity
  have ht := mul_le_mul_of_nonneg_right (budget n (2^i)) hp
  rw [pow_succ' (2:ℕ)]
  unfold excess
  linarith only [ht,cauchy n i]

structure Surge (n i D : ℕ) : Prop where
  jump : 2*F n i+2*D*2^i < F n (i+1)
  count : D*2^i < n*(losses n i D).card
  loss : (2*(D:ℤ)*2^i)^2 < energy (2^i) n * U 1 n
  cost : (2*(D:ℤ)*2^i)^2 + U (2^(i+1)) n * U 1 n < 4 * (U (2^i) n * U 1 n)

theorem of_jump (hh : 2*F n i+2*D*2^i < F n (i+1)) : Surge n i D := by
  have ht : 2*(F n i:ℤ)+2*D*2^i < (F n (i+1):ℤ) := by exact_mod_cast hh
  have he : (2*(D:ℤ)*2^i)^2 < (excess n i)^2 :=
    pow_lt_pow_left₀ (by unfold excess;linarith) (by positivity) (by decide)
  refine ⟨hh,?_,he.trans_le (cauchy n i),?_⟩
  · linarith only [hh,loss_sum n i D]
  · linarith only [he,consume n i]

theorem spike (ha : a n ≤ 1) (hd : allowed n D) :
    ∃ i ≤ order n, Surge n i D := by
  obtain ⟨i,hi,hh⟩ := additive ha hd
  exact ⟨i,by omega,of_jump hh⟩

end A239428.Point

namespace A239428.Point
open OMA.S_oeis_a239428 Finset Lag Scale Explicit Triangle
open Triple (order)
open scoped Classical
variable {n i D h : ℕ}

noncomputable def changeAt (n i : ℕ) := (excess n i:ℝ) / 2^(i+1)
noncomputable def stock (n i : ℕ) := (U (2^i) n:ℝ) * U 1 n / 4^i

theorem decrease (n i : ℕ) : changeAt n i ^ 2 + stock n (i+1) ≤ stock n i := by
  have he : (excess n i:ℝ)^2 + (U (2^(i+1)) n:ℝ) * U 1 n ≤
      4 * ((U (2^i) n:ℝ) * U 1 n) := by exact_mod_cast consume n i
  unfold changeAt stock
  rw [div_pow,← pow_mul,mul_comm (i+1) 2,pow_mul,show (2:ℝ)^2=4 by norm_num,
    ← add_div,pow_succ (4:ℝ)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ (4:ℝ)^i by positivity)]

theorem square_sum (n j : ℕ) :
    (∑ i ∈ range j, changeAt n i ^ 2) + stock n j ≤ (U 1 n:ℝ)^2 := by
  induction j with
  | zero => simp [stock,sq]
  | succ j ih =>
    rw [sum_range_succ]
    linarith only [ih,decrease n j]

theorem total_change (n j : ℕ) :
    (∑ i ∈ range j, changeAt n i) + (ordered n).card = (F n j:ℝ)/2^j := by
  induction j with
  | zero => simp [F]
  | succ j ih =>
    rw [sum_range_succ,add_right_comm,ih,changeAt,excess]
    push_cast
    rw [pow_succ]
    field_simp
    ring

end A239428.Point

namespace A239428.Point
open OMA.S_oeis_a239428 Finset Lag Scale Explicit Triangle
open Triple (order)
open scoped Classical
variable {n i D h : ℕ}

noncomputable def active (n j D : ℕ) : Finset ℕ :=
  (range j).filter fun i => (D:ℝ) < changeAt n i

theorem active_iff {j : ℕ} : i ∈ active n j D ↔ i < j ∧ 2*F n i+2*D*2^i < F n (i+1) := by
  rw [active,mem_filter,mem_range,changeAt,lt_div_iff₀ (by positivity),excess]
  push_cast
  rw [pow_succ (2:ℝ)]
  have ht : (2:ℝ)*F n i+2*D*2^i < F n (i+1) ↔ 2*F n i+2*D*2^i < F n (i+1) := by
    norm_cast
  rw [← ht]
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨h,by linarith⟩
  · rintro ⟨h,h'⟩
    exact ⟨h,by linarith⟩

noncomputable def required (n j D : ℕ) : ℝ := (F n j:ℝ)/2^j - 2 - (j:ℝ)*D

theorem collect (ha : a n ≤ 1) (j D : ℕ) :
    required n j D ≤ ∑ i ∈ active n j D, changeAt n i := by
  have hh : active n j D ⊆ range j := filter_subset ..
  have ht : ∑ i ∈ range j \ active n j D, changeAt n i ≤ (j:ℝ)*D := by
    have h₁ : (range j \ active n j D).card ≤ j :=
      (card_le_card sdiff_subset).trans_eq (card_range _)
    have h₂ (i) (hi : i ∈ range j \ active n j D) : changeAt n i ≤ ↑D := by
      obtain ⟨h,h'⟩ := mem_sdiff.mp hi
      exact le_of_not_gt (fun he => h' (mem_filter.mpr ⟨h,he⟩))
    apply (sum_le_sum h₂).trans
    rw [sum_const,nsmul_eq_mul]
    gcongr
  have ho : ((ordered n).card:ℝ) ≤ 2 := by exact_mod_cast ordered_small ha
  unfold required
  linarith only [sum_sdiff hh (f:=changeAt n),total_change n j,ht,ho]

end A239428.Point

namespace A239428.Point
open OMA.S_oeis_a239428 Finset Lag Scale Explicit Triangle
open Triple (order)
open scoped Classical
variable {n i D h : ℕ}

noncomputable def costAt (n i : ℕ) := stock n i - stock n (i+1)

theorem requisite (hd : allowed n D) : 0 < required n (order n+1) D := by
  have ht : (2+((order n:ℝ)+1)*D)*2^(order n+1) < (F n (order n+1):ℝ) := by
    unfold allowed at hd
    exact_mod_cast hd
  have hh := (lt_div_iff₀ (by positivity : 0 < (2:ℝ)^(order n+1))).mpr ht
  unfold required
  push_cast
  linarith

theorem total_cost (ha : a n ≤ 1) (hd : allowed n D) :
    (required n (order n+1) D)^2 ≤
      ((active n (order n+1) D).card:ℝ) * ∑ i ∈ active n (order n+1) D, costAt n i := by
  have he (i) : changeAt n i ^ 2 ≤ costAt n i := le_sub_iff_add_le.mpr (decrease n i)
  apply (pow_le_pow_left₀ (requisite hd).le (collect ha _ _) 2).trans
  apply (sq_sum_le_card_mul_sum_sq (s:=active n (order n+1) D) (f:=changeAt n)).trans
  exact mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => he i)) (by positivity)

theorem charging (ha : a n ≤ 1) (hd : allowed n D) :
    (active n (order n+1) D).Nonempty ∧
    (∀ i ∈ active n (order n+1) D, Surge n i D) ∧
    (required n (order n+1) D)^2 ≤
      ((active n (order n+1) D).card:ℝ) * ∑ i ∈ active n (order n+1) D, costAt n i := by
  obtain ⟨i,hi,h⟩ := spike ha hd
  exact ⟨⟨i,active_iff.mpr ⟨by omega,h.jump⟩⟩,
    fun _ hi => of_jump (active_iff.mp hi).2,total_cost ha hd⟩

end A239428.Point

namespace A239428.Point
open OMA.S_oeis_a239428 Finset Lag Scale Explicit Triangle
open Triple (order)
open scoped Classical
variable {n i D h : ℕ}

structure Charges (n : ℕ) : Prop where
  quota_drop : Numerous n (quota n)
  simultaneous : ∀ D, allowed n D →
    (active n (order n+1) D).Nonempty ∧
    (∀ i ∈ active n (order n+1) D, Surge n i D) ∧
    (required n (order n+1) D)^2 ≤
      ((active n (order n+1) D).card:ℝ) * ∑ i ∈ active n (order n+1) D, costAt n i

theorem charges (hn : 8389969 < n) (ha : a n ≤ 1) : Charges n :=
  ⟨many hn ha,fun _ => charging ha⟩

theorem remaining
    (h : ∀ n > 8389969, Previous n → Tests n → Fork n → Charges n → 1 < a n) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
  apply criterion
  intro n hn hp ht hf
  by_contra! ha
  exact ha.not_gt (h n hn hp ht hf (charges hn ha))

end A239428.Point

namespace A239428.Point
open OMA.S_oeis_a239428 Finset Lag Scale Explicit Triangle
open Triple (order)
open scoped Classical
variable {n i D h : ℕ}

noncomputable def variation (n j : ℕ) := ∑ i ∈ range j, max (changeAt n i) 0

theorem must_vary (ha : a n ≤ 1) (j : ℕ) :
    (F n j:ℝ)/2^j ≤ 2+variation n j := by
  have he : ∑ i ∈ range j, changeAt n i ≤ variation n j :=
    sum_le_sum fun _ _ => le_max_left ..
  have ho : ((ordered n).card:ℝ) ≤ 2 := by exact_mod_cast ordered_small ha
  linarith only [total_change n j,he,ho]

theorem near_total (hn : 8389969 < n) (ha : a n ≤ 1) :
    99*((F n (order n+1):ℝ)/2^(order n+1)) < 100*variation n (order n+1) := by
  have ht := requisite (allow_twelve hn)
  unfold required at ht
  push_cast at ht
  have hm : 23 ≤ order n := Nat.le_log_of_pow_le (by decide) (by omega)
  have hm' : (23:ℝ) ≤ order n := by exact_mod_cast hm
  linarith only [ht,hm',must_vary ha (order n+1)]

theorem via_variation (h : ∀ n > 8389969, Previous n → Tests n → Fork n → Charges n →
    100*variation n (order n+1) ≤ 99*((F n (order n+1):ℝ)/2^(order n+1))) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
  apply remaining
  intro n hn hp ht hf hc
  by_contra! ha
  exact (near_total hn ha).not_ge (h n hn hp ht hf hc)

end A239428.Point
