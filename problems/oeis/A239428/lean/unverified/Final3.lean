import Prefix3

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
