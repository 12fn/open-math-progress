open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def postNum (i : ℕ) := a (i+1) / g i
def heightAfter (i : ℕ) := denom i + 10 * postNum i
def heightBefore (i : ℕ) := heightAfter i + 10
def detGap (i j : ℕ) := postNum i * denom j - denom i * (postNum j + 1)

theorem denom_eq (i : ℕ) : X i = denom i * g i :=
  (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm

theorem g_positive (i : ℕ) : 0 < g i :=
  Nat.gcd_pos_of_pos_right _ (by unfold X;omega)

theorem denom_strict (i : ℕ) : 0 < denom i := by
  have he := denom_eq i
  by_contra! h
  rw [show denom i=0 by omega,zero_mul] at he
  unfold X at he;omega

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem reset_weight : g b = X b := by rw [g,h.start,Nat.gcd_zero_left]

theorem start_coordinates : denom b = 1 ∧ postNum b = 1 ∧ heightAfter b = 11 := by
  have hp : 0 < X b := by unfold X;omega
  simp [heightAfter,denom,postNum,h.reset_weight,reset h.pos h.start,Nat.div_self hp]

theorem post_eq {i : ℕ} (hi : b ≤ i) (hn : i < n) : a (i+1) = postNum i * g i := by
  apply (Nat.div_mul_cancel _).symm
  rcases eq_or_lt_of_le hi with rfl|hi
  · rw [reset h.pos h.start,h.reset_weight]
  · exact (Nat.dvd_add_iff_left (dvd_refl (g i))).mpr
      ((h.advance hi hn).symm ▸ (Nat.gcd_dvd_left (a i) (X i) : g i ∣ a i))

theorem pre_eq {i : ℕ} (hi : b < i) (hn : i < n) : a i = (postNum i+1) * g i := by
  rw [Nat.succ_mul,← h.post_eq hi.le hn,h.advance hi hn]

theorem candidate_pre {i : ℕ} (hi : b < i) (hn : i < n) : C i = heightBefore i * g i := by
  rw [C,h.pre_eq hi hn,denom_eq i,heightBefore,heightAfter]; ring

theorem candidate_post {i : ℕ} (hi : b ≤ i) (hn : i < n) :
    C (i+1) = heightAfter i * g i + 10 := by
  rw [C,h.post_eq hi hn,heightAfter,show X (i+1) = X i + 10 by unfold X;omega,denom_eq i]
  ring

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def prevJump (b n t : ℕ) := previousAt (events b n) b t

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem previous_candidate {t : ℕ} (ht : b < t) (hn : t ≤ n) :
    (prevJump b n t = b ∨ prevJump b n t ∈ events b n) ∧
    C (prevJump b n t+1) = C t := by
  unfold prevJump
  induction t,ht using Nat.le_induction with
  | base => rw [previousAt_base _ le_rfl];exact ⟨.inl rfl,rfl⟩
  | succ t ht ih =>
    rw [previousAt.eq_2]
    split
    · rename_i he
      exact ⟨.inr he.2.1,rfl⟩
    · rename_i he
      have hg : g t=1 := by
        have := g_positive t
        by_contra! hne
        have hh : 1 < g t := by omega
        exact he ⟨ht,mem_events.mpr ⟨⟨ht,hn⟩,hh⟩,hh⟩
      specialize ih (by omega)
      have hc := h.shift_single ht hn
      rw [hg] at hc
      exact ⟨ih.1,ih.2.trans (by omega)⟩

theorem gap_equations {i j : ℕ} (hi : b ≤ i) (hij : i < j) (hn : j < n) :
    0 < detGap i j ∧
    heightAfter i * (j-i) + denom i * drift (i+1) j = denom i + detGap i j*g j ∧
    heightBefore j * (j-i) + denom j * drift (i+1) j = denom j + detGap i j*g i := by
  have hb : b < j := by omega
  have he := h.shift_candidate (by omega : b < i+1) hij hn.le
  have hv : postNum i*g i + 1 = (postNum j+1)*g j+(j-i)+drift (i+1) j := by
    rw [←h.post_eq hi (hij.trans hn),←h.pre_eq hb hn]
    unfold C X at he;omega
  have hx : denom i*g i+10*(j-i)=denom j*g j := by
    rw [←denom_eq,←denom_eq];unfold X;omega
  rw [heightBefore,heightAfter,heightAfter,show denom j+10*postNum j+10=denom j+10*(postNum j+1) by omega]
  exact chord_link (Nat.succ_pos _) (Nat.sub_pos_of_lt hij) hx hv

theorem neighbor_equations {j : ℕ} (hj : j ∈ events b n) :
    let i := prevJump b n j
    0 < detGap i j ∧
    heightAfter i * gapTime b n j = denom i + detGap i j*g j ∧
    heightBefore j * gapTime b n j = denom j + detGap i j*g i := by
  obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp hj
  obtain ⟨hi,hij⟩ := previousAt_bound (events b n) hl
  have hv := h.gap_equations hi hij hn
  have hc := (h.previous_candidate hl hn.le).2
  have he := h.shift_candidate (by omega : b < previousAt (events b n) b j+1) hij hn.le
  unfold prevJump at hc
  have hz : drift (previousAt (events b n) b j + 1) j = 0 := by omega
  rw [hz,mul_zero,add_zero,mul_zero,add_zero] at hv
  exact hv


theorem first_ratio {j : ℕ} (hj : j ∈ events b n) (hb : prevJump b n j = b) :
    g j < 11 * gapTime b n j := by
  have hv := h.neighbor_equations hj
  dsimp only at hv
  rw [hb,h.start_coordinates.1,h.start_coordinates.2.2] at hv
  have := Nat.le_mul_of_pos_left (g j) hv.1
  omega

theorem high_det {j A : ℕ} (hj : j ∈ events b n) (ha : A*gapTime b n j ≤ g j) :
    detGap (prevJump b n j) j * A < heightAfter (prevJump b n j) := by
  have hv := (h.neighbor_equations hj).2.1
  have hh := Nat.mul_le_mul_left (detGap (prevJump b n j) j) ha
  have := denom_strict (prevJump b n j)
  apply Nat.lt_of_mul_lt_mul_right (a:=gapTime b n j)
  rw [mul_assoc,hv]
  omega

end Cycle

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem denom_clean (i : ℕ) : (denom i).Coprime 10 :=
  (x_coprime i).of_dvd_left ⟨_,denom_eq i⟩

theorem height_clean (i : ℕ) : (heightAfter i).Coprime 10 := by
  rw [heightAfter,Nat.coprime_add_mul_left_left]
  exact denom_clean i

theorem height_before_clean (i : ℕ) : (heightBefore i).Coprime 10 := by
  rw [heightBefore,Nat.coprime_add_self_left]
  exact height_clean i

theorem pre_coprime {i s : ℕ} (hv : a i=s*g i) : (denom i).Coprime s := by
  have hg : Nat.gcd (s*g i) (denom i*g i) = g i := by
    rw [←hv,←denom_eq];rfl
  rw [Nat.gcd_mul_right] at hg
  exact Nat.Coprime.symm (Nat.eq_of_mul_eq_mul_right (g_positive i) (hg.trans (one_mul _).symm))


def postFactor (i : ℕ) := Nat.gcd (denom i) (postNum i)

theorem height_factor (i : ℕ) : Nat.gcd (denom i) (heightAfter i) = postFactor i := by
  rw [heightAfter,add_comm (denom i),Nat.gcd_add_self_right,Nat.gcd_comm,
    (denom_clean i).symm.gcd_mul_left_cancel,Nat.gcd_comm]
  rfl

theorem det_common {u v d r a : ℕ} (he : u*a=v+d*r) (hr : r.Coprime u) :
    Nat.gcd d u = Nat.gcd v u := by
  have hh : Nat.gcd d u = Nat.gcd (d*r) u := (hr.gcd_mul_right_cancel _).symm
  rw [hh]
  have hd := Nat.gcd_dvd_right (d*r) u
  have hv := Nat.gcd_dvd_right v u
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd _ hd
    exact (Nat.dvd_add_iff_left (Nat.gcd_dvd_left (d*r) u)).mpr
      (he ▸ dvd_mul_of_dvd_left hd a)
  · apply Nat.dvd_gcd _ hv
    exact (Nat.dvd_add_iff_right (Nat.gcd_dvd_left v u)).mpr
      (he ▸ dvd_mul_of_dvd_left hv a)

theorem common_ten {a b m n : ℕ} (ha : a.Coprime 10)
    (he : a*m+10=b*n) : a.Coprime b := by
  have hh := Nat.gcd_dvd_left a b
  have hg := Nat.gcd_dvd_right a b
  have hd : Nat.gcd a b ∣ 10 :=
    (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hh m)).mpr (he.symm ▸ dvd_mul_of_dvd_left hg n)
  exact (ha.of_dvd_left hh).eq_one_of_dvd hd


namespace Cycle
variable {b n j : ℕ} (h : Cycle b n)
include h

theorem neighbor_product (hj : j ∈ events b n) :
    let i := prevJump b n j
    heightAfter i * g i + 10 = heightBefore j * g j := by
  obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp hj
  obtain ⟨hi,hij⟩ := previousAt_bound (events b n) hl
  dsimp only [prevJump]
  rw [← h.candidate_post hi (hij.trans hn),← h.candidate_pre hl hn]
  exact (h.previous_candidate hl hn.le).2

theorem neighbor_factors (hj : j ∈ events b n) :
    let i := prevJump b n j
    (heightAfter i).Coprime (heightBefore j) ∧
      (g j).Coprime (heightAfter i) ∧ (g i).Coprime (heightBefore j) := by
  have hh := h.neighbor_product hj
  dsimp only at hh ⊢
  have hg (t : ℕ) : (g t).Coprime 10 := (x_coprime t).of_dvd_left (Nat.gcd_dvd_right _ _)
  refine ⟨common_ten (height_clean _) hh,?_,?_⟩
  · rw [mul_comm (heightBefore j)] at hh
    exact (common_ten (height_clean _) hh).symm
  · rw [mul_comm (heightAfter _)] at hh
    exact common_ten (hg _) hh

theorem height_before_reduced (hj : j ∈ events b n) :
    (denom j).Coprime (heightBefore j) := by
  obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp hj
  rw [heightBefore,heightAfter,add_assoc,show 10*postNum j +10=10*(postNum j+1) by omega,
    add_comm (denom j),Nat.coprime_add_self_right]
  exact (denom_clean j).mul_right (pre_coprime (h.pre_eq hl hn))

theorem det_heights (hj : j ∈ events b n) :
    let i := prevJump b n j
    (detGap i j).gcd (heightAfter i) = postFactor i ∧
       (detGap i j).Coprime (heightBefore j) := by
  obtain ⟨_,h1,h2⟩ := h.neighbor_equations hj
  obtain ⟨_,h3,h4⟩ := h.neighbor_factors hj
  dsimp only
  exact ⟨(det_common h1 h3).trans (height_factor _),
    (det_common h2 h4).trans (h.height_before_reduced hj).gcd_eq_one⟩

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem numerator_div {i j p : ℕ} (hi : p ∣ denom i) (hj : p ∣ denom j) :
    p ∣ detGap i j :=
  Nat.dvd_sub (dvd_mul_of_dvd_right hj _) (dvd_mul_of_dvd_left hi _)

theorem time_div {i j p : ℕ} (hij : i ≤ j) (hi : p ∣ denom i) (hj : p ∣ denom j) :
    p ∣ j-i := by
  have hp := hi.trans (show denom i ∣ X i from ⟨_,denom_eq _⟩)
  have hq := hj.trans (show denom j ∣ X j from ⟨_,denom_eq _⟩)
  exact x_time_mod hij ((denom_clean i).of_dvd_left hi)
    ((Nat.modEq_zero_iff_dvd.mpr hp).trans (Nat.modEq_zero_iff_dvd.mpr hq).symm)

namespace Cycle
variable {b n j : ℕ} (h : Cycle b n)
include h

theorem det_time (hj : j ∈ events b n) :
    let i := prevJump b n j
    (detGap i j).gcd (gapTime b n j) = (denom i).gcd (denom j) := by
  dsimp only
  obtain ⟨_,h1,h2⟩ := h.neighbor_equations hj
  apply Nat.dvd_antisymm
  · have ha := Nat.gcd_dvd_left (detGap (prevJump b n j) j) (gapTime b n j)
    have hb := Nat.gcd_dvd_right (detGap (prevJump b n j) j) (gapTime b n j)
    apply Nat.dvd_gcd
    · exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left ha _)).mpr
        (h1 ▸ dvd_mul_of_dvd_right hb _)
    · exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left ha _)).mpr
        (h2 ▸ dvd_mul_of_dvd_right hb _)
  · have ha := Nat.gcd_dvd_left (denom (prevJump b n j)) (denom j)
    have hb := Nat.gcd_dvd_right (denom (prevJump b n j)) (denom j)
    exact Nat.dvd_gcd (numerator_div ha hb)
      (time_div (previousAt_bound (events b n) (mem_events.mp hj).1.1).2.le ha hb)

theorem det_ten (hj : j ∈ events b n) :
    let i := prevJump b n j
    (detGap i j).gcd 10 = (gapTime b n j-1).gcd 10 := by
  dsimp only
  let i := prevJump b n j
  have hv := (h.neighbor_equations hj).2.1
  change heightAfter i * _ = denom i + detGap i j*g j at hv
  have he : detGap i j*g j = denom i*(gapTime b n j-1)+10*(postNum i*gapTime b n j) := by
    have hh := Nat.sub_add_cancel (gapPos hj)
    unfold heightAfter at hv
    linarith only [hv,congrArg (denom i * ·) hh]
  have hg : (g j).Coprime 10 := (x_coprime j).of_dvd_left (Nat.gcd_dvd_right _ _)
  change (detGap i j).gcd 10 = _
  rw [←hg.gcd_mul_right_cancel,he,Nat.gcd_add_mul_left_left,
    (denom_clean i).gcd_mul_left_cancel]

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def spanMass (S : Finset ℕ) (b j : ℕ) :=
  let i := previousAt S b j
  j-i + drift (i+1) j

def gapDet (S : Finset ℕ) (b j : ℕ) := detGap (previousAt S b j) j
def gapHeight (S : Finset ℕ) (b j : ℕ) := heightAfter (previousAt S b j)

theorem span_pos {S : Finset ℕ} {b j : ℕ} (hj : b < j) : 0 < spanMass S b j :=
  lt_of_lt_of_le (Nat.sub_pos_of_lt (previousAt_bound S hj).2) (Nat.le_add_right _ _)

theorem span_reset {S : Finset ℕ} {b j : ℕ} (hj : b < j) (hh : selectAt S j) :
    spanMass S b (j+1) = 1 := by
  simp only [spanMass,previousAt.eq_2,if_pos (And.intro hj hh)]
  simp [drift]

theorem span_idle {S : Finset ℕ} {b j : ℕ} (hj : b < j) (hh : ¬selectAt S j) :
    spanMass S b (j+1) = spanMass S b j + g j := by
  have h1 : ¬(b < j ∧ selectAt S j) := fun h => hh h.2
  have h2 : previousAt S b j+1 ≤ j := (previousAt_bound S hj).2
  have h3 := g_positive j
  simp only [spanMass,previousAt.eq_2,if_neg h1,drift]
  rw [sum_Ico_succ_top h2]
  omega

theorem span_accum (S : Finset ℕ) {b t : ℕ} (ht : b < t) :
    (∑ j ∈ Ico (b+1) t, if selectAt S j then spanMass S b j else 0) +
      spanMass S b t ≤ t-b+kept S b t := by
  induction t,ht using Nat.le_induction with
  | base =>
    simp [spanMass,previousAt_base S (show b.succ ≤ b+1 from le_rfl),drift,kept]
  | succ t ht ih =>
    rw [sum_Ico_succ_top (show b+1 ≤ t from ht),next_kept S ht]
    by_cases h : selectAt S t
    · rw [if_pos h,span_reset ht h]
      omega
    · rw [if_neg h,span_idle ht h]
      unfold selectAt at h
      by_cases hg : 1 < g t
      · have hn : t ∉ S := fun he => h ⟨he,hg⟩
        rw [if_pos ⟨hg,hn⟩];omega
      · rw [if_neg (fun hv => hg hv.1)];omega

theorem span_sum {S : Finset ℕ} {b n : ℕ} (hb : b < n) (hs : S ⊆ events b n) :
    ∑ j ∈ S, spanMass S b j ≤ T b n + kept S b n := by
  have he : (Ico (b+1) n).filter (selectAt S) = S := by
    ext i
    rw [mem_filter,mem_Ico,selectAt]
    exact ⟨fun h => h.2.1,fun h => ⟨(mem_events.mp (hs h)).1,h,(mem_events.mp (hs h)).2⟩⟩
  have hu := span_accum S hb
  rw [←sum_filter,he] at hu
  have := span_pos (S:=S) hb
  unfold T;omega
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def spanCharge (S : Finset ℕ) (b : ℕ) := ∏ j ∈ S, gapHeight S b j
def spanDen (S : Finset ℕ) (b : ℕ) := ∏ j ∈ S, gapDet S b j
def spanProd (S : Finset ℕ) (b : ℕ) := ∏ j ∈ S, spanMass S b j

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem selected_det (S : Finset ℕ) {j : ℕ} (hj : j ∈ events b n) :
    0 < gapDet S b j ∧ gapDet S b j*g j < gapHeight S b j * spanMass S b j := by
  obtain ⟨⟨hl,hr⟩,_⟩ := mem_events.mp hj
  obtain ⟨hi,hij⟩ := previousAt_bound S hl
  obtain ⟨h1,h2,_⟩ := h.gap_equations hi hij hr
  refine ⟨h1,?_⟩
  dsimp only [gapDet,gapHeight,spanMass]
  have hd : denom (previousAt S b j) ≤ heightAfter (previousAt S b j) := Nat.le_add_right _ _
  rw [mul_add]
  have hh := Nat.mul_le_mul_right (drift (previousAt S b j + 1) j) hd
  have := denom_strict (previousAt S b j)
  omega

theorem spanDen_pos {S : Finset ℕ} (hs : S ⊆ events b n) :
    0 < spanDen S b := prod_pos fun _ hj => (h.selected_det _ (hs hj)).1

theorem span_product {S : Finset ℕ} (hs : S ⊆ events b n) :
    spanDen S b * (∏ j ∈ S, g j) ≤ spanCharge S b * spanProd S b := by
  have hv := prod_le_prod' (s:=S) (fun j hj => (h.selected_det S (hs hj)).2.le)
  rw [prod_mul_distrib,prod_mul_distrib] at hv
  exact hv

theorem span_product_strict {S : Finset ℕ} (hs : S ⊆ events b n) (he : S.Nonempty) :
    spanDen S b * (∏ j ∈ S, g j) < spanCharge S b * spanProd S b := by
  unfold spanDen spanCharge spanProd
  rw [←prod_mul_distrib,←prod_mul_distrib]
  exact prod_lt_prod_of_nonempty
    (fun i hi => Nat.mul_pos (h.selected_det S (hs hi)).1 (g_positive i))
    (fun i hi => (h.selected_det S (hs hi)).2) he

end Cycle

def splitBound (b n : ℕ) :=
  let m := logScale b
  let D := rareD b m
  let E := highRatio b n (4*m)
  (D+1)^K b n * (spanCharge E b * spanProd E b) ≤
    spanDen E b * (D^K b n * ((X b)^4 * restrictedWait b n m))

theorem Cycle.rare_of_split {b n : ℕ} (h : Cycle b n) (hs : splitBound b n) : rareBound b n := by
  let m := logScale b
  let E := highRatio b n (4*m)
  have he : E ⊆ events b n := filter_subset _ _
  apply Nat.le_of_mul_le_mul_left _ (h.spanDen_pos he)
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ (h.span_product he)).trans hs

theorem of_split_bound (hf : ∀ b n, NarrowCycle b n → ¬adjustedBound b n → splitBound b n) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime :=
  of_rare fun b n h hn => h.chain.rare_of_split (hf b n h hn)

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

structure CrossesAt (b n p q j : ℕ) : Prop where
  jump : j ∈ events b n
  before : p * X (prevJump b n j) ≤ q * a (prevJump b n j + 1)
  after : q * a (j+1) < p * X j

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem previous_value {t : ℕ} (ht : b < t) (hn : t ≤ n) :
    a (prevJump b n t+1) + 1 = a t + gapTime b n t := by
  have he := (h.previous_candidate ht hn).2
  have := previousAt_bound (events b n) ht
  unfold C X prevJump at he
  unfold gapTime prevJump
  omega

theorem final_post (hc : ¬(X n).Prime) :
    a (prevJump b n n+1) < B b := by
  have hn : 1 < X n := by unfold X;omega
  have hp := (Nat.minFac_prime hn.ne').one_lt
  have he : C n = X n := by rw [C,h.stop,mul_zero,add_zero]
  have hq : (X n).minFac ≤ B b :=
    Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by omega) hc).trans
      (he ▸ h.candidate_cap h.lt le_rfl : X n ≤ 11*X b+10))
  have hv := h.gap_window h.lt le_rfl _ hp (by rw [he];exact Nat.minFac_dvd _)
  have := h.previous_value h.lt le_rfl
  rw [h.stop] at this
  omega


theorem cross_exists (hc : ¬(X n).Prime) {p q : ℕ} (hp : p ≤ q)
    (hq : q * B b < p * X b) : ∃ j, CrossesAt b n p q j := by
  let S := (events b n).filter (fun j => q * a (j+1) < p * X j)
  have hb : p * X b ≤ q * a (b+1) := by
    rw [reset h.pos h.start]
    exact Nat.mul_le_mul_right _ hp
  have hne : S.Nonempty := by
    let t := prevJump b n n
    have he : b ≤ t := (previousAt_bound (events b n) h.lt).1
    have hlt : q * a (t+1) < p * X t :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (h.final_post hc).le)
        (lt_of_lt_of_le hq (Nat.mul_le_mul_left p (by unfold X;omega)))
    refine ⟨t,mem_filter.mpr ⟨?_,hlt⟩⟩
    rcases (h.previous_candidate h.lt le_rfl).1 with htb|ht
    · change t = b at htb
      rw [htb] at hlt
      exact (not_lt_of_ge hb hlt).elim
    · exact ht
  let j := S.min' hne
  obtain ⟨hj,hlt⟩ := mem_filter.mp (S.min'_mem hne)
  refine ⟨j,hj,?_,hlt⟩
  obtain ⟨⟨hl,hr⟩,_⟩ := mem_events.mp hj
  rcases (h.previous_candidate hl hr.le).1 with htb|ht
  · rw [htb]; exact hb
  · by_contra! hh
    have he : prevJump b n j ∈ S := mem_filter.mpr ⟨ht,hh⟩
    exact (not_le_of_gt (previousAt_bound (events b n) hl).2) (S.min'_le _ he)


theorem crossing_data {p q j : ℕ} (hj : CrossesAt b n p q j) :
    q * postNum j < p * denom j ∧
    p * denom j * g j + q ≤ q * (postNum j + 1) * g j + (q+10*p) * gapTime b n j := by
  obtain ⟨⟨hl,hr⟩,_⟩ := mem_events.mp hj.jump
  constructor
  · have ha := hj.after
    rw [h.post_eq hl.le hr,denom_eq j,← mul_assoc,← mul_assoc] at ha
    exact Nat.lt_of_mul_lt_mul_right ha
  · have hx : X j = X (prevJump b n j) + 10 * gapTime b n j := by
      have := previousAt_bound (events b n) hl
      unfold X prevJump gapTime; omega
    rw [mul_assoc,←denom_eq,mul_assoc q,←h.pre_eq hl hr]
    have hv := h.previous_value hl hr.le
    linarith only [hj.before,congrArg (q * ·) hv,congrArg (p * ·) hx]

theorem wait_minFac {j : ℕ} (hj : j ∈ events b n) : gapTime b n j ≤ (g j).minFac := by
  obtain ⟨⟨hl,hr⟩,hg⟩ := mem_events.mp hj
  have hw := h.gap_window hl hr.le _ (Nat.minFac_prime hg.ne').one_lt
    ((Nat.minFac_dvd _).trans (jump_coords.mp (dvd_refl (g j))).2)
  omega


theorem prime_or_small {j A : ℕ} (hj : j ∈ events b n)
    (ha : g j < A * gapTime b n j) : (g j).Prime ∨ g j < A^2 := by
  by_cases hp : (g j).Prime
  · exact .inl hp
  have hg := (mem_events.mp hj).2
  have hs := Nat.minFac_sq_le_self (by omega : 0 < g j) hp
  have hu := h.wait_minFac hj
  have hv := Nat.mul_self_le_mul_self hu
  have hd : gapTime b n j < A := by
    by_contra! hle
    have := Nat.mul_le_mul_right (gapTime b n j) hle
    rw [sq] at hs
    omega
  exact .inr (ha.trans_le (by rw [sq];exact Nat.mul_le_mul_left _ hd.le))

theorem crossing_run {p q j : ℕ} (hj : CrossesAt b n p q j) (hq : 0 < q)
    (hr : q * (postNum j+1) < p * denom j) :
    let u := p * denom j - q * (postNum j+1)
    u * g j + q ≤ (q+10*p) * gapTime b n j ∧ u < q+10*p ∧
    g j < (q+10*p) * gapTime b n j ∧ ((g j).Prime ∨ g j < (q+10*p)^2) := by
  intro u
  have hu : 0 < u := Nat.sub_pos_of_lt hr
  have he : u * g j + q ≤ (q+10*p) * gapTime b n j := by
    have := (h.crossing_data hj).2
    have := Nat.mul_le_mul_right (g j) hr.le
    unfold u;rw [Nat.sub_mul]
    omega
  have ha : g j < (q+10*p) * gapTime b n j := by
    have := Nat.le_mul_of_pos_left (g j) hu
    omega
  refine ⟨he,?_,ha,h.prime_or_small hj.jump ha⟩
  have := Nat.mul_le_mul_left (q+10*p) (h.gap_control hj.jump).1
  exact Nat.lt_of_mul_lt_mul_right (by omega : u * g j < (q+10*p) * g j)

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem denom_mod_two (i : ℕ) : denom i % 2 = 1 := by
  have he := denom_eq i
  by_contra! h
  have hm : 2 ∣ denom i := by omega
  have : 2 ∣ X i := he ▸ dvd_mul_of_dvd_left hm _
  unfold X at this
  omega

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem half_cross (hc : ¬(X n).Prime) : ∃ j, CrossesAt b n 1 2 j := by
  have hx : X N₂ ≤ X b := by have := h.starts_after hc; unfold X; omega
  have hs := sieve_sqrt_bound ((show 13*3^2 ≤ X N₂ by decide +kernel).trans hx)
  apply h.cross_exists hc (by decide)
  have : 0 < X b := by unfold X;omega
  omega

theorem half_cases {j : ℕ} (hj : CrossesAt b n 1 2 j) :
    denom j = 2 * postNum j + 1 ∨
    ∃ u ∈ ({1,3,5,7,9,11} : Finset ℕ), denom j = 2*(postNum j + 1) + u ∧
      u * g j + 2 ≤ 12 * gapTime b n j ∧
      g j < 12 * gapTime b n j ∧ ((g j).Prime ∨ g j < 144) := by
  have hd := (h.crossing_data hj).1
  have hm := denom_mod_two j
  by_cases hr : 2 * (postNum j+1) < 1 * denom j
  · obtain ⟨he,hu,hg,hp⟩ := h.crossing_run hj (by decide) hr
    refine .inr ⟨1*denom j - 2*(postNum j+1),?_,by omega,he,hg,hp⟩
    simp only [mem_insert,mem_singleton]
    omega
  · exact .inl (by omega)


theorem height_wait {j p : ℕ} (hj : j ∈ events b n) (hp : 1 < p)
    (hd : p ∣ heightBefore j) : gapTime b n j ≤ p := by
  obtain ⟨⟨hl,hr⟩,_⟩ := mem_events.mp hj
  have hv := h.gap_window hl hr.le _ hp
    (by rw [h.candidate_pre hl hr]; exact dvd_mul_of_dvd_left hd _)
  omega

theorem half_thirds {j u : ℕ} (hj : CrossesAt b n 1 2 j)
    (hd : denom j = 2*(postNum j+1)+u) (hu : 3 ∣ u)
    (he : u * g j + 2 ≤ 12 * gapTime b n j) :
    gapTime b n j ≤ 3 ∧ u * g j ≤ 34 := by
  have hw : gapTime b n j ≤ 3 := h.height_wait hj.jump (by decide)
    (by unfold heightBefore heightAfter; omega)
  omega

theorem half_direct {j : ℕ} (hj : CrossesAt b n 1 2 j)
    (hd : denom j = 2 * postNum j + 1) :
    2 * a j = X j + g j ∧ 2 * a (j+1) + g j = X j := by
  obtain ⟨⟨hl,hr⟩,_⟩ := mem_events.mp hj.jump
  rw [h.pre_eq hl hr,h.post_eq hl.le hr,denom_eq j,hd]
  constructor <;> ring

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def mirror (r t d : ℕ) := r + 12*t - 2 + 2*d

theorem size_X (i : ℕ) : g i ∣ X i := Nat.gcd_dvd_right _ _
theorem size_value (i : ℕ) : g i ∣ a i := Nat.gcd_dvd_left _ _
theorem size_clean (i : ℕ) : (g i).Coprime 10 := (x_coprime i).of_dvd_left (size_X _)

theorem size_time {i k : ℕ} (hik : i ≤ k) : (g i).gcd (g k) ∣ k-i := by
  have hi := (Nat.gcd_dvd_left (g i) (g k)).trans (size_X i)
  have hk := (Nat.gcd_dvd_right (g i) (g k)).trans (size_X k)
  exact x_time_mod hik ((x_coprime i).of_dvd_left hi)
    ((Nat.modEq_zero_iff_dvd.mpr hi).trans (Nat.modEq_zero_iff_dvd.mpr hk).symm)

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem mirror_left {i j : ℕ} (hi : b ≤ i) (hl : i < j) (hn : j ≤ n)
    (hd : 2 * a j = X j + g j) :
    g i ∣ mirror (g j) (j-i) (drift (i+1) j) := by
  have he := h.shift_candidate (by omega : b < i+1) hl hn
  have ha : X i + mirror (g j) (j-i) (drift (i+1) j) = 2 * a (i+1) := by
    unfold C X at he
    unfold X at hd
    unfold mirror X
    omega
  apply (Nat.dvd_add_iff_right (size_X i)).mpr
  rw [ha,h.post_eq hi (by omega)]
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _


theorem mirror_right {j k : ℕ} (hl : b < j) (hr : j < k) (hk : k ≤ n)
    (hd : 2 * a j = X j + g j) :
    g k = Nat.gcd (mirror (g j) (k-j) (drift (j+1) k)) (X k) := by
  have he := h.shift_candidate (by omega : b < j+1) hr hk
  have hv := h.advance hl (hr.trans_le hk)
  have ha : mirror (g j) (k-j) (drift (j+1) k) + 2 * a k = X k := by
    unfold C X at he
    unfold X at hd
    unfold mirror X
    omega
  have hp : Nat.Coprime 2 (X k) :=
    (x_coprime k).symm.of_dvd_left (by decide)
  rw [g,←hp.gcd_mul_left_cancel,←ha,Nat.gcd_add_self_right,Nat.add_comm (mirror _ _ _) (2 * a k),
    Nat.gcd_add_self_right,Nat.gcd_comm]

theorem mirror_pair {i j k : ℕ} (hi : b ≤ i) (hl : i < j) (hr : j < k) (hk : k ≤ n)
    (hd : 2 * a j = X j + g j) (he : j-i=k-j)
    (hs : drift (i+1) j = drift (j+1) k) :
    g i * g k ∣ (k-j) * mirror (g j) (k-j) (drift (j+1) k) := by
  have hm := h.mirror_left hi hl (by omega) hd
  rw [he,hs] at hm
  have hv : g k ∣ mirror (g j) (k-j) (drift (j+1) k) := by
    rw [h.mirror_right (by omega) hr hk hd];exact Nat.gcd_dvd_left _ _
  rw [←Nat.gcd_mul_lcm]
  apply Nat.mul_dvd_mul _ (Nat.lcm_dvd hm hv)
  have hc := (size_clean i).of_dvd_left (Nat.gcd_dvd_left (g i) (g k))
  apply (hc.of_dvd_right (by decide : 2 ∣ 10)).dvd_of_dvd_mul_left
  rw [show 2*(k-j)=k-i by omega]
  exact size_time (by omega)


theorem mirror_immediate {i : ℕ} (hi : b ≤ i) (hk : i+2 ≤ n)
    (hd : 2 * a (i+1) = X (i+1) + g (i+1)) :
    g i * g (i+2) ∣ g (i+1) + 10 := by
  have h1 : drift (i+1) (i+1) = 0 := by simp [drift]
  have h2 : drift (i+1+1) (i+2) = 0 := by simp [drift]
  have hm := h.mirror_pair hi (Nat.lt_succ_self _) (Nat.lt_succ_self _) hk hd
    (by omega) (h1.trans h2.symm)
  rw [h2,show i+2-(i+1)=1 by omega,one_mul,mirror,
    show g (i+1)+12*1-2+2*0=g (i+1)+10 by omega] at hm
  exact hm

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem value_parity {t : ℕ} (ht : 1 ≤ t) : a t % 2 = t % 2 := by
  induction t,ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    by_cases ha : a t = 0
    · rw [reset ht ha];unfold X;omega
    · have hh := step ht (Nat.pos_of_ne_zero ha)
      change a (t+1)+g t=a t at hh
      have hg : ¬ 2 ∣ g t := fun he => absurd ((size_clean t).of_dvd_left he) (by decide)
      omega

theorem center_mod {j : ℕ} (hj : 1 ≤ j) (hd : 2 * a j = X j + g j) :
    g j % 4 = 3 := by
  have := value_parity hj
  unfold X at hd;omega

theorem mirror_common {i j k : ℕ} (hl : i < j) (he : j-i=k-j) :
    (g i).gcd (g k) ∣ k-j := by
  have hc := (size_clean i).of_dvd_left (Nat.gcd_dvd_left (g i) (g k))
  apply (hc.of_dvd_right (by decide : 2 ∣ 10)).dvd_of_dvd_mul_left
  rw [show 2*(k-j)=k-i by omega]
  exact size_time (by omega)

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem prev_drift {k : ℕ} (hb : b < k) (hn : k ≤ n) :
    drift (prevJump b n k+1) k = 0 := by
  have ht : b ≤ prevJump b n k ∧ prevJump b n k < k :=
    previousAt_bound (events b n) hb
  have hv := h.shift_candidate (by omega : b < prevJump b n k+1) ht.2 hn
  have := (h.previous_candidate hb hn).2
  omega


theorem balanced_common {i j k : ℕ} (hl : i < j) (hk : k ∈ events b n)
    (hp : prevJump b n k = j) (he : j-i=k-j) (hc : ¬ (g i).Coprime (g k)) :
    (g i).gcd (g k) = k-j ∧ (k-j).Prime ∧ k-j ∣ X j := by
  have hm := mirror_common hl he
  have ht : gapTime b n k = k-j := by rw [gapTime,←hp];rfl
  have hg := h.wait_minFac hk
  rw [ht] at hg
  have hd := Nat.gcd_dvd_right (g i) (g k)
  have hq : 2 ≤ (g i).gcd (g k) := by
    rw [Nat.coprime_iff_gcd_eq_one] at hc
    have := Nat.gcd_pos_of_pos_right (g i) (g_positive k)
    omega
  have hu := Nat.minFac_le_of_dvd hq hd
  have := Nat.le_of_dvd (by omega) hm
  have h1 : (g i).gcd (g k) = k-j := by omega
  refine ⟨h1,?_,?_⟩
  · rw [show k-j=(g k).minFac by omega]
    exact Nat.minFac_prime (mem_events.mp hk).2.ne'
  · rw [h1] at hd
    have hx := hd.trans (size_X k)
    rw [show X k = X j + 10*(k-j) by unfold X;omega] at hx
    exact (Nat.dvd_add_iff_left (dvd_mul_left _ _)).mpr hx


theorem balanced_fork {i j k : ℕ} (hj : j ∈ events b n) (hk : k ∈ events b n)
    (hi : prevJump b n j = i) (hp : prevJump b n k = j)
    (he : j-i=k-j) (hd : 2 * a j = X j + g j) :
    g i * g k ∣ g j + 12*(k-j) - 2 ∨
      (k-j).Prime ∧ k-j ∣ g j - 2 ∧ k-j ∣ denom j := by
  obtain ⟨⟨hl,hr⟩,hg⟩ := mem_events.mp hj
  obtain ⟨⟨ht,hu⟩,_⟩ := mem_events.mp hk
  have hs : b ≤ i ∧ i < j := hi ▸ (show b ≤ prevJump b n j ∧ prevJump b n j < j
    from previousAt_bound _ hl)
  have hv : j < k := hp ▸ (show prevJump b n k < k from (previousAt_bound _ ht).2)
  have hd₁ := h.prev_drift hl hr.le
  have hd₂ := h.prev_drift ht hu.le
  rw [hi] at hd₁
  rw [hp] at hd₂
  have hm := h.mirror_left hs.1 hs.2 hr.le hd
  have hw := h.mirror_right hl hv hu.le hd
  rw [he,hd₁,mirror,mul_zero,add_zero] at hm
  rw [hd₂,mirror,mul_zero,add_zero] at hw
  by_cases hc : (g i).Coprime (g k)
  · exact .inl (hc.mul_dvd_of_dvd_of_dvd hm (hw ▸ Nat.gcd_dvd_left _ _))
  obtain ⟨ha,hq,hx⟩ := h.balanced_common hs.2 hk hp he hc
  have ht' : k-j ∣ g i := ha ▸ Nat.gcd_dvd_left (g i) (g k)
  have hr' := ht'.trans hm
  rw [show g j+12*(k-j)-2=g j-2+12*(k-j) by omega] at hr'
  have hz := (Nat.dvd_add_iff_left (dvd_mul_left _ _)).mpr hr'
  refine .inr ⟨hq,hz,?_⟩
  rw [denom_eq] at hx
  rcases hq.dvd_mul.mp hx with hl'|hh
  · exact hl'
  · have : k-j ∣ 2 := by
      rw [show 2=g j-(g j-2) by omega]
      exact Nat.dvd_sub hh hz
    have hh' := (size_clean j).of_dvd_left hh
    have : k-j=2 := by
      have := Nat.le_of_dvd (by decide : 0 < 2) this
      have := hq.two_le
      omega
    rw [this] at hh'
    exact absurd hh' (by decide)

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

structure AtLimit (b n i j : ℕ) : Prop where
  jump : j ∈ events b n
  prev : prevJump b n j = i
  wait : gapTime b n j = g j

namespace AtLimit
variable {b n i j : ℕ} (hij : AtLimit b n i j)
include hij

theorem time : b ≤ i ∧ i < j ∧ j < n ∧ j-i = g j := by
  obtain ⟨⟨hl,hr⟩,hg⟩ := mem_events.mp hij.jump
  have hp := previousAt_bound (events b n) hl
  have hw := hij.wait
  unfold gapTime at hw
  have he := hij.prev
  unfold prevJump at he
  omega

theorem abscissa : X j = X i + 10 * g j := by
  have := hij.time;unfold X;omega

theorem size_prime (h : Cycle b n) : (g j).Prime := by
  have hl := h.wait_minFac hij.jump
  rw [hij.wait] at hl
  have hg := (mem_events.mp hij.jump).2
  have he := le_antisymm (Nat.minFac_le (g_positive j)) hl
  exact he ▸ Nat.minFac_prime hg.ne'

theorem clean (h : Cycle b n) : (g i).Coprime (g j) := by
  have he := h.neighbor_product hij.jump
  dsimp only at he
  rw [hij.prev,mul_comm (heightAfter _),mul_comm (heightBefore _)] at he
  exact common_ten (size_clean i) he

theorem shifted_value (h : Cycle b n) : g j ∣ a (i+1) + 1 := by
  obtain ⟨hl,hr,hj,_⟩ := hij.time
  have he := h.previous_value (by omega : b < j) hj.le
  rw [hij.prev,hij.wait] at he
  exact he ▸ Nat.dvd_add (size_value _) (dvd_refl _)


theorem size_denom (h : Cycle b n) : g j ∣ denom i := by
  have he := size_X j
  rw [hij.abscissa] at he
  have hx := (Nat.dvd_add_iff_left (dvd_mul_left _ _)).mpr he
  rw [denom_eq] at hx
  exact (hij.clean h).symm.dvd_of_dvd_mul_right hx

theorem factor (h : Cycle b n) :
    ∃ u, 0 < u ∧ u.Coprime 10 ∧ X i = u * (g i * g j) ∧ denom j = u * g i + 10 := by
  obtain ⟨u,hu⟩ := hij.size_denom h
  have hm := denom_strict i
  rw [hu] at hm
  have hc := (denom_clean i).of_dvd_left (show u ∣ denom i from ⟨g j,hu.trans (mul_comm _ _)⟩)
  have hx : X i = u * (g i * g j) := by rw [denom_eq,hu];ring
  refine ⟨u,Nat.pos_of_mul_pos_left hm,hc,hx,?_⟩
  apply Nat.eq_of_mul_eq_mul_right (g_positive j)
  rw [←denom_eq,hij.abscissa,hx]; ring

theorem large (h : Cycle b n) (hh : X i < 3 * (g i * g j)) : X i = g i * g j := by
  obtain ⟨u,hu,hc,he,_⟩ := hij.factor h
  rw [he] at hh
  have hb := Nat.lt_of_mul_lt_mul_right hh
  have : u=1 := by
    by_contra! hn
    rw [show u=2 by omega] at hc
    exact absurd hc (by decide)
  rw [he,this,one_mul]

theorem equal_factor {k u : ℕ} (hx : X i=u*(g i*g j))
    (hy : X j=u*(g j*g k)) : u = 1 ∧ g k = g i+10 := by
  have he : u*g i + 10 = u*g k := by
    apply Nat.eq_of_mul_eq_mul_right (g_positive j)
    calc
      _ = X j := by rw [hij.abscissa,hx];ring
      _ = _ := by rw [hy];ring
  have hd : u ∣ 10 := (Nat.dvd_add_iff_right (dvd_mul_right u (g i))).mpr
    (he ▸ dvd_mul_right u (g k))
  have hx' : u ∣ X i := ⟨_,hx⟩
  have hu := ((x_coprime i).of_dvd_left hx').eq_one_of_dvd hd
  rw [hu,one_mul,one_mul] at he
  exact ⟨hu,he.symm⟩


theorem step_two (h : Cycle b n) {k : ℕ} (hjk : AtLimit b n j k)
    (ha : X i < 3*(g i*g j)) (hb : X j < 3*(g j*g k)) :
    g k = g i + 10 :=
  (hij.equal_factor (u:=1) (by rw [one_mul,hij.large h ha])
    (by rw [one_mul,hjk.large h hb])).2

theorem five (h : Cycle b n) {k l m : ℕ} (hjk : AtLimit b n j k)
    (hkl : AtLimit b n k l) (hlm : AtLimit b n l m) (ha : ¬ 3 ∣ g i) :
    3*(g i*g j) ≤ X i ∨ 3*(g j*g k) ≤ X j ∨ 3*(g k*g l) ≤ X k ∨ 3*(g l*g m) ≤ X l := by
  by_contra! hh
  obtain ⟨ha₁,ha₂,ha₃,ha₄⟩ := hh
  have he := hij.step_two h hjk ha₁ ha₂
  have hf := hkl.step_two h hlm ha₃ ha₄
  have h3 : Nat.Prime 3 := by decide
  have hu : ¬ 3 ∣ g k := fun ht =>
    absurd ((Nat.prime_dvd_prime_iff_eq h3 (hjk.size_prime h)).mp ht) (by omega)
  have hv : ¬ 3 ∣ g m := fun ht =>
    absurd ((Nat.prime_dvd_prime_iff_eq h3 (hlm.size_prime h)).mp ht) (by omega)
  omega

end AtLimit
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word

def Grid (L E M : ℕ) (y : ℕ → ℕ) (s : ℕ) : Prop :=
  L*y s ≤ M*s+E ∧ M*s ≤ L*y s+E

variable {c L E M r m : ℕ} {y : ℕ → ℕ} {u l : List ℕ}

theorem round_sum (h : Word c u) (ha : ∀ s ∈ u, Grid L E M y s) :
    L * (u.map y).sum ≤ M * distance u + u.length * E + M * u.length ∧
    M * distance u + M * u.length ≤ L * (u.map y).sum + u.length * E := by
  induction h with
  | nil => simp
  | @link c r u hr hc hd hp ht ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun s hs => ha s (List.mem_cons_of_mem _ hs))
    obtain ⟨h₃,h₄⟩ := ha r (by simp)
    rw [List.length_cons,distance_cons,List.map_cons,List.sum_cons,
      Nat.mul_add,Nat.succ_mul,Nat.mul_add M,Nat.mul_succ,
      Nat.mul_sub]
    have := Nat.le_mul_of_pos_right M (show 0 < r by omega)
    omega

theorem round_exact (h : Word c u) (ha : ∀ s ∈ u, Grid L E M y s)
    (hr : Grid L E M y r) (he : distance u = m*r)
    (hb : (u.length+m)*E+M*u.length < L) : (u.map y).sum = m*y r := by
  obtain ⟨h₁,h₂⟩ := h.round_sum ha
  rw [he,mul_left_comm M m] at h₁ h₂
  have h₃ := Nat.mul_le_mul_left m hr.1
  have h₄ := Nat.mul_le_mul_left m hr.2
  rw [mul_add,mul_left_comm m L] at h₃ h₄
  rw [add_mul] at hb
  by_contra hn
  rcases lt_or_gt_of_ne hn with hu|hu
  · have hv := Nat.mul_le_mul_left L (Nat.succ_le_of_lt hu)
    rw [Nat.mul_succ] at hv
    omega
  · have hv := Nat.mul_le_mul_left L (Nat.succ_le_of_lt hu)
    rw [Nat.mul_succ] at hv
    omega


theorem slope_sum (h : Word c u) (hy : ∀ s ∈ u, y r*s ≤ y s*r) :
    y r * (distance u + u.length) ≤ (u.map y).sum*r := by
  induction h with
  | nil => simp
  | @link c t u ht hc hd hp hh ih =>
    have hv := ih (fun s hs => hy s (List.mem_cons_of_mem _ hs))
    have hu := hy t (by simp)
    rw [distance_cons,List.length_cons,List.map_cons,List.sum_cons,
      show t-1+distance u+(u.length+1)=t+(distance u+u.length) by omega,
      mul_add,add_mul]
    exact Nat.add_le_add hu hv

theorem grid_cost (h : Word c u) (hu : u ≠ []) (ha : ∀ s ∈ u, Grid L E M y s)
    (hr : Grid L E M y r) (hp : 0 < y r) (hy : ∀ s ∈ u, y r*s ≤ y s*r)
    (he : distance u = m*r) : L ≤ (u.length+m)*E+M*u.length := by
  by_contra! hb
  have hs := h.slope_sum hy
  have hn : 0 < u.length := List.length_pos_iff.mpr hu
  rw [h.round_exact ha hr he hb,he,mul_add,mul_left_comm (y r) m,mul_assoc m] at hs
  have := Nat.mul_pos hp hn
  omega

theorem between (h : Word c (r::(u++r::l))) : r ∣ distance (r::u) := by
  have ht : Word c ((r::u)++(r::l)) := h
  obtain ⟨ha,hb⟩ := ht.split
  have h₁ : Word c [r] := (show Word c ([r]++u) from ha).split.1
  have h₂ : Word (c+10*distance (r::u)) [r] :=
    (show Word (c+10*distance (r::u)) ([r]++l) from hb).split.1
  exact h₁.divides h₂ r (by simp)


theorem distance_cap {A : ℕ} (hu : ∀ s ∈ u, s ≤ A) : distance u ≤ u.length * A := by
  induction u with
  | nil => simp
  | cons t u ih =>
    have := ih (fun s hs => hu _ (List.mem_cons_of_mem _ hs))
    have := hu t (by simp)
    rw [distance_cons,List.length_cons,Nat.succ_mul];omega

theorem grid_spacing {A N : ℕ} (h : Word c (r::(u++r::l)))
    (ha : ∀ s ∈ r::u, Grid L E M y s) (hp : 0 < y r)
    (hy : ∀ s ∈ r::u, y r*s ≤ y s*r)
    (hu : ∀ s ∈ r::u, s ≤ A*r) (hn : (r::u).length ≤ N) :
    L ≤ (N+N*A)*E+M*N := by
  obtain ⟨m,he⟩ := h.between
  rw [mul_comm] at he
  have ht : Word c (r::u) := (show Word c ((r::u)++r::l) from h).split.1
  have hc := ht.grid_cost (by simp) ha (ha r (by simp)) hp hy he
  have hs := distance_cap hu
  rw [he,←mul_assoc] at hs
  have hr : 0 < r := by cases ht;omega
  have hm := Nat.le_of_mul_le_mul_right hs hr
  exact hc.trans (Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.add_le_add hn (hm.trans (Nat.mul_le_mul_right A hn)))) (Nat.mul_le_mul_left M hn))

end ZeroSpacing.Word

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word

variable {A N L E M c r : ℕ} {y : ℕ → ℕ} {u l : List ℕ} {S : Finset ℕ}

structure GridCover (S : Finset ℕ) (A N L E M : ℕ) (y : ℕ → ℕ) : Prop where
  approx : ∀ r ∈ S, Grid L E M y r
  positive : ∀ r ∈ S, 0 < r ∧ 0 < y r
  ratio : ∀ r ∈ S, ∀ t ∈ S, t ≤ A*r
  margin : (N+N*A)*E+M*N < L

namespace GridCover
variable (w : GridCover S A N L E M y)
include w

theorem restrict (r : ℕ) : GridCover (S.erase r) A N L E M y := by
  have he : S.erase r ⊆ S := erase_subset _ _
  exact ⟨fun s hs => w.approx s (he hs),fun s hs => w.positive s (he hs),
    fun s hs t ht => w.ratio s (he hs) t (he ht),w.margin⟩

theorem min_letter (hne : S.Nonempty) : ∃ r ∈ S, ∀ s ∈ S, y r * s ≤ y s * r := by
  obtain ⟨r,hr,hs⟩ := S.exists_min_image (fun t => (y t : ℚ) / t) hne
  refine ⟨r,hr,fun s ht => ?_⟩
  have hu := (div_le_div_iff₀ (by exact_mod_cast (w.positive r hr).1 : (0:ℚ) < r)
    (by exact_mod_cast (w.positive s ht).1 : (0:ℚ) < s)).mp (hs s ht)
  exact_mod_cast hu

theorem tail_free (h : Word c (r::u)) (ha : ∀ s ∈ r::u, s ∈ S) (hn : (r::u).length ≤ N)
    (hy : ∀ s ∈ S, y r*s ≤ y s*r) : r ∉ u := by
  intro ht
  obtain ⟨p,q,rfl⟩ := List.append_of_mem ht
  have hp : ∀ s ∈ r::p, s ∈ S := by
    intro s hs
    apply ha s
    simp only [List.mem_cons,List.mem_append] at *
    tauto
  have hr := hp r (by simp)
  exact (not_le_of_gt w.margin) (h.grid_spacing
    (fun s hs => w.approx _ (hp s hs)) (w.positive _ hr).2
    (fun s hs => hy _ (hp s hs)) (fun s hs => w.ratio _ hr _ (hp s hs))
    (by simp only [List.length_cons,List.length_append] at *; omega))


theorem short_word (h : Word c l) (ha : ∀ s ∈ l, s ∈ S) (hn : l.length ≤ N)
    {d : ℕ} (hd : S.card = d) : l.length < 2^d := by
  induction d generalizing c l S with
  | zero =>
    have he := Finset.card_eq_zero.mp hd
    have hl : l = [] := by
      by_contra hu
      obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ hu
      have := ha r hr
      simp [he] at this
    simp [hl]
  | succ d ih =>
    obtain ⟨r,hr,hy⟩ := w.min_letter (card_pos.mp (by omega))
    have hu : (S.erase r).card = d := by rw [card_erase_of_mem hr,hd];omega
    have ww := w.restrict r
    have he (p : List ℕ) (hp : ∀ s ∈ p, s ∈ S) (hf : r ∉ p) :
        ∀ s ∈ p, s ∈ S.erase r :=
      fun s hs => mem_erase.mpr ⟨fun e => hf (e ▸ hs),hp s hs⟩
    rw [pow_succ]
    by_cases hb : r ∈ l
    · obtain ⟨p,q,rfl⟩ := List.append_of_mem hb
      have h₁ : ∀ s ∈ p, s ∈ S := fun s hs => ha s (List.mem_append_left _ hs)
      have h₂ : ∀ s ∈ r::q, s ∈ S := fun s hs => ha s (List.mem_append_right _ hs)
      have hx : r ∉ p := by
        intro hm
        obtain ⟨a,b,rfl⟩ := List.append_of_mem hm
        rw [List.append_assoc,List.cons_append] at h ha hn
        have hb := h.split.2
        have ha' : ∀ s ∈ r::(b++r::q), s ∈ S := fun s hs => ha s (List.mem_append_right _ hs)
        exact w.tail_free hb ha' (by rw [List.length_append] at hn;omega) hy
          (by simp)
      obtain ⟨hl,hr⟩ := h.split
      rw [List.length_append] at hn ⊢
      have hq := w.tail_free hr h₂ (by omega) hy
      cases hr with
      | link _ _ _ _ ht =>
        have hp' := ih ww hl (he _ h₁ hx) (by omega) hu
        have hq' := ih ww ht (he _ (fun s hs => h₂ s (List.mem_cons_of_mem r hs)) hq)
          (by simp only [List.length_cons] at hn;omega) hu
        rw [List.length_cons];omega
    · have := ih ww h (he _ ha hb) hn hu
      omega


theorem length_bound (h : Word c l) (ha : ∀ s ∈ l, s ∈ S) (hn : 2^S.card ≤ N) :
    l.length < 2^S.card := by
  have ht := (h.cut N).1
  have hl := w.short_word ht (fun s hs => ha s (List.take_subset N _ hs))
    (by simp [List.length_take]) rfl
  rw [List.length_take] at hl
  omega

end GridCover
end ZeroSpacing.Word

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word


variable {L E B i j : ℕ}

theorem grid_bin (he : 0 < E) (s : ℕ)
    (hb : i*s % L / E = j*s % L / E) :
    Grid L E (j-i) (fun x => j*x/L - i*x/L) s := by
  have hu := Nat.div_add_mod (i*s%L) E
  have hv := Nat.div_add_mod (j*s%L) E
  rw [hb] at hu
  have ha := Nat.mod_lt (i*s%L) he
  have hc := Nat.mod_lt (j*s%L) he
  have := Nat.div_add_mod (i*s) L
  have := Nat.div_add_mod (j*s) L
  unfold Grid
  dsimp only
  rw [Nat.mul_sub,Nat.sub_mul]
  omega

theorem grid_dirichlet (S : Finset ℕ) (hb : 0 < B) (hE : E = B^S.card) :
    ∃ M y, 0 < M ∧ M ≤ E ∧ ∀ s ∈ S, Grid (B*E) E M y s := by
  have he : 0 < E := hE ▸ Nat.pow_pos hb
  let f : Fin (E+1) → (S → Fin B) := fun a t =>
    ⟨a.val*t.val%(B*E)/E,(Nat.div_lt_iff_lt_mul he).mpr (Nat.mod_lt _ (Nat.mul_pos hb he))⟩
  have hh : Fintype.card (S → Fin B) < Fintype.card (Fin (E+1)) := by
    rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,Fintype.card_fin,hE];omega
  obtain ⟨i,j,hn,hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hh
  have key (u v : Fin (E+1)) (hu : u < v) (hv : f u = f v) :
      ∃ M y, 0 < M ∧ M ≤ E ∧ ∀ s ∈ S, Grid (B*E) E M y s := by
    refine ⟨v.val-u.val,fun x => v.val*x/(B*E)-u.val*x/(B*E),Nat.sub_pos_of_lt hu,by omega,?_⟩
    intro s hs
    apply grid_bin he
    exact congrArg Fin.val (congrFun hv ⟨s,hs⟩)
  rcases lt_or_gt_of_ne hn with hu|hu
  · exact key i j hu hf
  · exact key j i hu hf.symm

def gridSize (d A : ℕ) : ℕ := ((2^d+2^d*A)+2^d+1)^d

theorem size_grid {A c : ℕ} {l : List ℕ} (h : Word c l)
    (S : Finset ℕ) (ha : ∀ s ∈ l, s ∈ S)
    (hm : ∀ r ∈ S, gridSize S.card A < r)
    (hr : ∀ r ∈ S, ∀ t ∈ S, t ≤ A*r) : l.length < 2^S.card := by
  let N := 2^S.card
  let B := (N+N*A)+N+1
  let E := B^S.card
  have hb : 0 < B := Nat.succ_pos _
  have he : 0 < E := Nat.pow_pos hb
  obtain ⟨M,y,hM,hE,hg⟩ := grid_dirichlet S hb (show E=B^S.card from rfl)
  have hp (r) (h₁ : r ∈ S) : 0 < r ∧ 0 < y r := by
    have hu : E < r := hm r h₁
    have hh := (hg r h₁).2
    have := Nat.le_mul_of_pos_left r hM
    by_contra! hv
    rw [show y r=0 by have := hv (by omega);omega,mul_zero] at hh;omega
  have hv : (N+N*A)*E+M*N < B*E := by
    unfold B
    rw [Nat.succ_mul,add_mul (N+N*A) N]
    have := Nat.mul_le_mul_right N hE
    rw [mul_comm E] at this
    omega
  have hw : GridCover S A N (B*E) E M y := ⟨hg,hp,hr,hv⟩
  exact hw.length_bound h ha le_rfl

end ZeroSpacing.Word

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def nonOne (i : ℕ) : Prop := g i % 3 ≠ 1
def paysThird (i : ℕ) : Prop := 3 ∣ C i ∧ nonOne i ∧ g i ≠ 3

instance (i : ℕ) : Decidable (nonOne i) := by unfold nonOne;infer_instance
instance (i : ℕ) : Decidable (paysThird i) := by unfold paysThird;infer_instance

theorem nonOne_large {i : ℕ} (hi : nonOne i) : 1 < g i := by
  have := g_positive i
  unfold nonOne at hi;omega

theorem nonOne_nine {i : ℕ} (hi : nonOne i) (he : g i ≠ 3) : 9 ≤ g i := by
  have hc := size_clean i
  have := g_positive i
  have ht : ¬2 ∣ g i := fun hd => absurd (hc.of_dvd_left hd) (by decide)
  have hu : ¬5 ∣ g i := fun hd => absurd (hc.of_dvd_left hd) (by decide)
  unfold nonOne at hi;omega

namespace Cycle
variable {b n i : ℕ} (h : Cycle b n)
include h

theorem residue_step (hl : b < i) (hr : i < n) :
    (if nonOne i then 1 else 0) + C (i+1) % 3 ≤ C i % 3 +
      2*(if g i=3 then 1 else 0) + 3*(if paysThird i then 1 else 0) := by
  have hh := h.shift_single hl hr
  have ht := g_positive i
  have hu : 3 ∣ g i → 3 ∣ C i :=
    fun hi => hi.trans (jump_coords.mp (dvd_refl (g i))).2
  split_ifs <;> unfold paysThird nonOne at * <;> omega


theorem third_cost (hl : b < i) (hr : i ≤ n) (hp : paysThird i) :
    3 * gapTime b n i ≤ g i := by
  have hw := h.gap_window hl hr 3 (by decide) hp.1
  have := nonOne_nine hp.2.1 hp.2.2
  omega

theorem interval_residues {t : ℕ} (hl : b < i) (hit : i ≤ t) (ht : t ≤ n) :
    ((Ico i t).filter nonOne).card + C t % 3 ≤ C i % 3 +
      2*((Ico i t).filter fun j => g j=3).card + 3*((Ico i t).filter paysThird).card := by
  induction t,hit using Nat.le_induction with
  | base => simp
  | succ t hit' ih =>
    specialize ih (by omega)
    have he := h.residue_step (by omega : b < t) (by omega)
    have hi' (p : ℕ → Prop) [DecidablePred p] :
        ((Ico i (t+1)).filter p).card = ((Ico i t).filter p).card + (if p t then 1 else 0) := by
      rw [Nat.Ico_succ_right_eq_insert_Ico hit',filter_insert]
      split <;> simp
    rw [hi',hi',hi']
    omega

theorem residue_run {t : ℕ} (hl : b < i) (hit : i ≤ t) (ht : t ≤ n)
    (hw : ∀ j ∈ Ico i t, 1 < g j → 3 < gapTime b n j) :
    ((Ico i t).filter nonOne).card + C t % 3 ≤ C i % 3 := by
  have hn (j) (hj : j ∈ Ico i t) (he : 1 < g j) (hc : 3 ∣ C j) : False := by
    obtain ⟨hx,hy⟩ := mem_Ico.mp hj
    have hg := h.gap_window (by omega : b < j) (by omega) 3 (by decide) hc
    have := hw j hj he
    omega
  have ha : ((Ico i t).filter fun j => g j=3) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j hh
    obtain ⟨hj,hg⟩ := mem_filter.mp hh
    exact hn j hj (by omega) (hg ▸ (jump_coords.mp (dvd_refl (g j))).2)
  have hb : ((Ico i t).filter paysThird) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j hh
    obtain ⟨hj,hg⟩ := mem_filter.mp hh
    exact hn j hj (nonOne_large hg.2.1) hg.1
  simpa only [ha,hb,card_empty,mul_zero,add_zero] using h.interval_residues hl hit ht


theorem third_pow (hr : RatioFour b n) :
    3^((Ico (b+1) n).filter paysThird).card ≤ X b ^ 4 := by
  have he : (Ico (b+1) n).filter paysThird = (events b n).filter paysThird := by
    ext j
    simp only [mem_filter,mem_events,mem_Ico]
    exact ⟨fun ⟨hh,hp⟩ => ⟨⟨hh,nonOne_large hp.2.1⟩,hp⟩,fun hh => ⟨hh.1.1,hh.2⟩⟩
  rw [he]
  simpa only [one_pow,mul_one] using h.filtered_ratio hr paysThird (A:=3) (D:=1)
    (fun j hj hp => by
      obtain ⟨⟨hl,hu⟩,_⟩ := mem_events.mp hj
      rw [one_mul]
      exact h.third_cost hl hu.le hp)

theorem third_card (hr : RatioFour b n) :
    ((Ico (b+1) n).filter nonOne).card ≤
      2*((Ico (b+1) n).filter fun j => g j=3).card + 3*Nat.log 3 (X b ^ 4) + 2 := by
  have hh := (Nat.le_log_iff_pow_le (by decide : 1 < 3)
    (by have : 0 < X b := by unfold X;omega
        positivity)).mpr (h.third_pow hr)
  have := h.interval_residues (by omega : b < b+1) h.lt le_rfl
  omega

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Profile

def scale (t : ℕ) : ℚ := (20/21 : ℚ)^(t-24)
def price (t : ℕ) : ℚ := t * scale t
def cap (t : ℕ) : ℚ := t/830 - 1/23 + 1/(t:ℚ)
def ceiling (t : ℕ) : ℚ :=
  scale t * (((t:ℚ)^2+20*(t+21))/830 - t/23 +
    1 - 40/66 + 20*(t+20)/66^2)

theorem scale_pos (t : ℕ) : 0 < scale t := by unfold scale;positivity

theorem scale_next {t : ℕ} (ht : 24 ≤ t) : scale (t+1) = scale t * (20/21) := by
  unfold scale
  rw [show t+1-24=t-24+1 by omega,pow_succ]

theorem price_drop {t : ℕ} (ht : 46 ≤ t) :
    price t - price (t+1) = scale t * ((t:ℚ)-20)/21 := by
  rw [price,price,scale_next (by omega),Nat.cast_add,Nat.cast_one]
  ring

theorem price_anti {t : ℕ} (ht : 46 ≤ t) : price (t+1) ≤ price t := by
  apply sub_nonneg.mp
  rw [price_drop ht]
  have hh : (20:ℚ) ≤ t := by exact_mod_cast (by omega : 20 ≤ t)
  exact div_nonneg (mul_nonneg (scale_pos t).le (sub_nonneg.mpr hh)) (by norm_num)

theorem cap_pos {t : ℕ} (ht : 46 ≤ t) : 0 ≤ cap t := by
  have hh : (46:ℚ) ≤ t := by exact_mod_cast ht
  have : (0:ℚ) ≤ 1/(t:ℚ) := by positivity
  unfold cap;linarith

theorem ceiling_start : ceiling 46 < 98 / 100 := by
  norm_num [ceiling,scale]


set_option maxHeartbeats 500000 in
theorem ceiling_next {t : ℕ} (ht : 46 ≤ t) :
    (price t - price (t+1))*cap t + ceiling (t+1) ≤ ceiling t := by
  have hh : 0 < (t:ℚ) := by exact_mod_cast (by omega : 0 < t)
  rw [price_drop ht,ceiling,ceiling,cap,scale_next (by omega),Nat.cast_add,Nat.cast_one]
  apply sub_nonneg.mp
  have hv := scale_pos t
  convert (show 0 ≤ scale t * 20 * ((t:ℚ)-66)^2/(21*66^2*t) by positivity) using 1
  field_simp
  ring

theorem ceiling_end {t : ℕ} (ht : 46 ≤ t) : price t * cap t ≤ ceiling t := by
  have hh : (46:ℚ) ≤ t := by exact_mod_cast ht
  have hv : 0 < (t:ℚ) := by linarith
  rw [price,cap,ceiling,mul_comm (t : ℚ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (scale_pos t).le
  rw [mul_add,mul_one_div_cancel hv.ne']
  linarith

end ZeroSpacing.Profile

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Profile

variable {S : Finset ℕ} {x : ℕ → ℕ} {H t : ℕ}

def deposit (S : Finset ℕ) (x : ℕ → ℕ) (t : ℕ) :=
  ∑ i ∈ S, price (max t (x i)) * (1 / (x i:ℚ))

def dues (S : Finset ℕ) (x : ℕ → ℕ) (t : ℕ) :=
  ∑ i ∈ S with x i ≤ t, (1 / (x i:ℚ))

theorem deposit_step (S : Finset ℕ) (x : ℕ → ℕ) (t : ℕ) :
    deposit S x t - deposit S x (t+1) = (price t - price (t+1))*dues S x t := by
  rw [deposit,deposit,←sum_sub_distrib,dues,sum_filter,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hh : x i ≤ t
  · rw [if_pos hh,max_eq_left hh,max_eq_left (by omega : x i ≤ t+1),sub_mul]
  · rw [if_neg hh,max_eq_right (by omega : t ≤ x i),max_eq_right (by omega : t+1 ≤ x i)]
    ring

theorem deposit_end (hu : ∀ i ∈ S, x i ≤ H) :
    deposit S x H = price H * dues S x H := by
  rw [deposit,dues,sum_filter,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [max_eq_left (hu i hi),if_pos (hu i hi)]

theorem deposit_le (hu : ∀ i ∈ S, x i ≤ H)
    (hb : ∀ t, 46 ≤ t → t ≤ H → dues S x t ≤ cap t)
    (hl : 46 ≤ t) (ht : t ≤ H) : deposit S x t ≤ ceiling t := by
  induction ht using Nat.decreasingInduction with
  | self =>
    rw [deposit_end hu]
    exact (mul_le_mul_of_nonneg_left (hb H hl le_rfl)
      (mul_nonneg (by positivity) (scale_pos H).le)).trans (ceiling_end hl)
  | of_succ t ht ih =>
    have hh := mul_le_mul_of_nonneg_left (hb t hl ht.le) (sub_nonneg.mpr (price_anti hl))
    linarith only [hh,deposit_step S x t,ceiling_next hl,ih (by omega)]


theorem scaled_sum {P : ℕ} (hp : 0 < P) (ht : 46 ≤ H)
    (hl : ∀ i ∈ S, 46 ≤ x i) (hu : ∀ i ∈ S, x i ≤ H)
    (hg : ∀ i ∈ S, (g i : ℚ) ≤ P * scale (x i))
    (hb : ∀ t, 46 ≤ t → t ≤ H → dues S x t ≤ cap t) :
    100 * (∑ i ∈ S, g i) < 98 * P := by
  have hx : ∑ i ∈ S, (g i : ℚ) ≤ (P:ℚ)*deposit S x 46 := by
    rw [deposit,mul_sum]
    apply sum_le_sum
    intro i hi
    rw [max_eq_right (hl i hi),price,mul_comm (x i:ℚ),mul_assoc (scale _)]
    have hv : 0 < (x i:ℚ) := by exact_mod_cast (show 0 < x i by have := hl i hi;omega)
    rw [mul_one_div_cancel hv.ne',mul_one]
    exact hg i hi
  have hh := (deposit_le hu hb le_rfl ht).trans_lt ceiling_start
  have hv := hx.trans_lt (mul_lt_mul_of_pos_left hh (by exact_mod_cast hp))
  exact_mod_cast (show (100:ℚ)*(∑ i ∈ S,(g i:ℚ)) < 98*P by linarith)

end ZeroSpacing.Profile

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Profile

variable {A t x y u v : ℕ}

theorem first_rank (ht : 46 ≤ t) (hx : 46 ≤ x) (hu : x ≤ t)
    (he : A ≤ u * 23 * x) :
    (A:ℚ) * (1/(x:ℚ) + 1/23 - 1/(t:ℚ)) ≤ t * (u:ℚ) := by
  have ht' : (46:ℚ) ≤ t := by exact_mod_cast ht
  have hx' : (46:ℚ) ≤ x := by exact_mod_cast hx
  have hu' : (x:ℚ) ≤ t := by exact_mod_cast hu
  have he' : (A:ℚ) ≤ (u:ℚ)*23*x := by exact_mod_cast he
  have h₁ : 0 < (x:ℚ) := by linarith
  have h₂ : 0 < (t:ℚ) := by linarith
  have hv : 0 ≤ 1/(x:ℚ) + 1/23 - 1/(t:ℚ) := by
    have := one_div_le_one_div_of_le h₁ hu'
    linarith
  apply (mul_le_mul_of_nonneg_right he' hv).trans
  have hh := mul_nonneg (show (0:ℚ) ≤ u by positivity)
    (mul_nonneg (show (0:ℚ) ≤ (t:ℚ) - 23 by linarith) (sub_nonneg.mpr hu'))
  field_simp
  linarith only [hh]

theorem append_rank (hy : 46 ≤ y) (hx : x ≤ t) (hu : u ≤ v)
    (he : A ≤ (v-u) * x * y) :
    (A:ℚ) * (1/(y:ℚ)) ≤ t * ((v:ℚ)-u) := by
  have he' : (A:ℚ) ≤ ((v:ℚ)-u)*x*y := by exact_mod_cast he
  have hh : (x:ℚ) ≤ t := by exact_mod_cast hx
  have ht : (u:ℚ) ≤ v := by exact_mod_cast hu
  have hp : 0 < (y:ℚ) := by exact_mod_cast (by omega : 0 < y)
  rw [←mul_div_assoc,mul_one]
  apply (div_le_iff₀ hp).mpr
  apply he'.trans
  rw [mul_comm ((v:ℚ)-u)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr ht)) hp.le



theorem rank_sum {S : Finset ℕ} (rank x : ℕ → ℕ) (ht : 46 ≤ t)
    (hs : S.Nonempty)
    (hx : ∀ i ∈ S, 46 ≤ x i ∧ x i ≤ t)
    (hf : ∀ i ∈ S, A ≤ rank i * 23 * x i)
    (hp : ∀ i ∈ S, ∀ j ∈ S, i < j → rank i ≤ rank j ∧
      A ≤ (rank j - rank i)*x i*x j) :
    ∃ j ∈ S, (A:ℚ) * ((∑ i ∈ S, 1/(x i:ℚ)) + 1/23 - 1/t) ≤ (t:ℚ)*rank j := by
  induction S using Finset.induction_on_max with
  | empty => simp at hs
  | insert j S hj ih =>
    have hh : j ∈ insert j S := mem_insert_self _ _
    have hi : S ⊆ insert j S := subset_insert _ _
    have hn : j ∉ S := fun h => (hj j h).false
    refine ⟨j,hh,?_⟩
    rw [sum_insert hn]
    rcases S.eq_empty_or_nonempty with he | hu
    · rw [he,sum_empty,add_zero]
      exact first_rank ht (hx j hh).1 (hx j hh).2 (hf j hh)
    obtain ⟨i,hi',hv⟩ := ih hu (fun i ha => hx i (hi ha)) (fun i ha => hf i (hi ha))
      (fun i ha k hk => hp i (hi ha) k (hi hk))
    have he := hp i (hi hi') j hh (hj i hi')
    have hd := append_rank (hx j hh).1 (hx i (hi hi')).2 he.1 he.2
    linarith only [hv,hd]

theorem rank_dues {S : Finset ℕ} (rank x : ℕ → ℕ) (ht : 46 ≤ t)
    {K : ℕ} (hk : 0 < K)
    (hx : ∀ i ∈ S, 46 ≤ x i)
    (hu : ∀ i ∈ S, rank i ≤ K)
    (hf : ∀ i ∈ S, 830*K ≤ rank i * 23 * x i)
    (hp : ∀ i ∈ S, ∀ j ∈ S, i < j → rank i ≤ rank j ∧
      830*K ≤ (rank j - rank i)*x i*x j) : dues S x t ≤ cap t := by
  let F := S.filter (fun i => x i ≤ t)
  have hF : F ⊆ S := filter_subset _ _
  rw [dues]
  rcases F.eq_empty_or_nonempty with he|hn
  · rw [show S.filter (fun i => x i ≤ t) = ∅ from he,sum_empty]
    exact cap_pos ht
  obtain ⟨j,hj,hv⟩ := rank_sum rank x ht hn
    (fun i hi => ⟨hx i (hF hi),(mem_filter.mp hi).2⟩)
    (fun i hi => hf i (hF hi))
    (fun i hi j hj => hp i (hF hi) j (hF hj))
  have hh := hv.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hu j (hF hj) :
    (rank j:ℚ) ≤ K) (by positivity))
  push_cast at hh
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < K by exact_mod_cast hk)
  unfold cap
  change (K:ℚ) * (∑ i ∈ F, 1/(x i:ℚ)) ≤ _
  linarith only [hh]

end ZeroSpacing.Profile

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Profile

structure Sparse (E : Finset ℕ) (b n N : ℕ) : Prop where
  cost : 2 * 21^N * expense E b n ≤ 20^N * X b
  long : 1200 ≤ N
  few : 4350 * E.card ≤ N^2

theorem rank_arith {N x y k K : ℕ} (hx : x ≤ N/5) (hy : y ≤ N/5)
    (hk : 4350*K ≤ N^2) (hd : N^2 ≤ (x+y)^2+5*k*x*y) :
    830*K ≤ (k+1)*x*y := by
  have hh : 25*(x+y)^2 ≤ N^2 + 125*x*y := by
    rcases le_total x y with he|he
    · have hv := Nat.pow_le_pow_left (by omega : 5*y ≤ N) 2
      nlinarith only [hv,Nat.mul_le_mul_left x he,Nat.zero_le (x*y)]
    · have hv := Nat.pow_le_pow_left (by omega : 5*x ≤ N) 2
      nlinarith only [hv,Nat.mul_le_mul_right y he,Nat.zero_le (x*y)]
  linarith only [hd,hk,hh,Nat.zero_le K]

variable {b n N : ℕ} {E : Finset ℕ} (h : Cycle b n) (w : Sparse E b n N)
include h w

theorem rank_initial {i x : ℕ} (hi : i ∈ bucket E (b+1) n) (hl : 46 ≤ x)
    (hu : x ≤ N/5) (he : Fine.eligible E b x i) :
    830 * E.card ≤ ignored E (i+1) * 23 * x := by
  obtain ⟨⟨hb,hn⟩,hf⟩ := mem_bucket.mp hi
  have ht := w.long
  have hs := h.fine_inner_square w.cost (by omega) le_rfl (by omega)
    le_rfl (show b < i from hb) hn (Or.inl rfl) he
  have hh := rank_arith (by omega) hu w.few hs
  apply hh.trans
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  rw [next_ignored,if_pos hf,betweenCount]
  omega


theorem rank_pair {i j x y : ℕ} (hi : i ∈ bucket E (b+1) n) (hj : j ∈ bucket E (b+1) n)
    (hij : i < j) (hx : 46 ≤ x) (hy : 46 ≤ y) (hu : x ≤ N/5) (hv : y ≤ N/5)
    (he : Fine.eligible E b x i) (hf : Fine.eligible E b y j) :
    830 * E.card ≤ (ignored E (j+1) - ignored E (i+1)) * x * y := by
  obtain ⟨⟨hb,_⟩,_⟩ := mem_bucket.mp hi
  obtain ⟨⟨_,hn⟩,hj'⟩ := mem_bucket.mp hj
  have ht := w.long
  have hs := h.fine_inner_square w.cost (by omega) (by omega) (by omega)
    (by omega) hij hn (Or.inr he) hf
  have hh := rank_arith hu hv w.few hs
  apply hh.trans
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  have := mono_ignored E (show i+1 ≤ j from hij)
  rw [next_ignored E j,if_pos hj',betweenCount];omega

theorem core_bound {S : Finset ℕ} {x : ℕ → ℕ} (hs : S ⊆ bucket E (b+1) n)
    (hl : ∀ i ∈ S, 46 ≤ x i) (hu : ∀ i ∈ S, x i ≤ N/5)
    (he : ∀ i ∈ S, Fine.eligible E b (x i) i)
    (hg : ∀ i ∈ S, (g i : ℚ) ≤ X b * scale (x i)) :
    100 * (∑ i ∈ S, g i) < 98 * X b := by
  have hb : 0 < X b := by unfold X;omega
  have := w.long
  rcases S.eq_empty_or_nonempty with hn|hn
  · rw [hn,sum_empty];omega
  apply scaled_sum hb (by omega : 46 ≤ N/5) hl hu hg
  intro t ht _
  have hk : 0 < E.card := by
    obtain ⟨i,hi⟩ := hn
    exact card_pos.mpr ⟨i,(mem_bucket.mp (hs hi)).2⟩
  exact rank_dues (fun i => ignored E (i+1)) x ht hk hl
    (fun _ _ => card_filter_le _ _)
    (fun i hi => rank_initial h w (hs hi) (hl i hi) (hu i hi) (he i hi))
    (fun i hi j hj hij => ⟨mono_ignored E (by omega),
      rank_pair h w (hs hi) (hs hj) hij (hl i hi) (hl j hj) (hu i hi) (hu j hj)
        (he i hi) (he j hj)⟩)

end ZeroSpacing.Profile

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Profile

variable {b n N i : ℕ} {E : Finset ℕ}

theorem eligible_scaled {x : ℕ} (hi : i ∈ E) (hx : 46 ≤ x)
    (he : (X b:ℚ)*scale (x+1) ≤ (g i:ℚ)) : Fine.eligible E b x i := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 23 ≤ x)
  rw [scale,show 23+u+1-24=u by omega,div_pow,←mul_div_assoc] at he
  have hh := (div_le_iff₀ (by positivity)).mp he
  have hu : X b * 20^u ≤ g i * 21^u := by exact_mod_cast hh
  refine ⟨hi,?_⟩
  rw [pow_add,pow_add]
  linarith only [Nat.mul_le_mul_left (20^23*21^23) hu]

theorem low_label (h : Cycle b n) (w : Sparse E b n N) (hi : i ∈ bucket E (b+1) n) :
    (g i:ℚ) ≤ X b * scale 46 := by
  obtain ⟨⟨hl,hr⟩,_⟩ := mem_bucket.mp hi
  have hv := (h.size hl hr.le).1
  have hh := Nat.gcd_le_left (X i) (Nat.pos_of_ne_zero (h.mid i hl hr))
  change g i ≤ a i at hh
  have h₁ : denom i ≠ 1 := by
    have he := denom_eq i
    intro hu;rw [hu,one_mul] at he;omega
  have h₃ : 3 ≤ denom i := by have := denom_mod_two i;omega
  have hq := Nat.mul_le_mul_right (g i) h₃
  rw [←denom_eq] at hq
  have ht : X i ≤ X b + expense E b n := by unfold X expense;omega
  have hd := Fine.ratio_small w.cost (by have := w.long;omega)
  have hx : 3000 * g i ≤ 1001 * X b := by omega
  have hz : (3000:ℚ) * g i ≤ 1001 * X b := by exact_mod_cast hx
  have hy : (1001:ℚ)/3000 ≤ scale 46 := by norm_num [scale]
  linarith only [hz,mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℚ) (X b))]


theorem label_exists {H : ℕ} (hi : i ∈ E) (hl : (g i:ℚ) ≤ X b * scale 46)
    (hh : 46 ≤ H) (hv : (X b:ℚ)*scale (H+1) ≤ g i) :
    ∃ x, 46 ≤ x ∧ x ≤ H ∧ Fine.eligible E b x i ∧ (g i:ℚ) ≤ X b * scale x := by
  induction H,hh using Nat.le_induction with
  | base => exact ⟨46,le_rfl,le_rfl,eligible_scaled hi le_rfl hv,hl⟩
  | succ H hH ih =>
    rcases le_total ((X b:ℚ)*scale (H+1)) (g i) with he|he
    · obtain ⟨x,h₁,h₂,h₃,h₄⟩ := ih he
      exact ⟨x,h₁,by omega,h₃,h₄⟩
    · exact ⟨H+1,by omega,le_rfl,eligible_scaled hi (by omega) hv,he⟩

def substantial (b N i : ℕ) := (X b:ℚ)*scale (N/5+1) ≤ g i
instance (b N i : ℕ) : Decidable (substantial b N i) := by unfold substantial;infer_instance

theorem large_sum (h : Cycle b n) (w : Sparse E b n N) :
    100 * (∑ i ∈ bucket E (b+1) n with substantial b N i, g i) < 98 * X b := by
  let S := (bucket E (b+1) n).filter (substantial b N)
  have hp : ∀ i ∈ S, ∃ x, 46 ≤ x ∧ x ≤ N/5 ∧ Fine.eligible E b x i ∧
      (g i:ℚ) ≤ X b * scale x := by
    intro i hi
    obtain ⟨he,hg⟩ := mem_filter.mp hi
    exact label_exists (mem_bucket.mp he).2 (low_label h w he) (by have := w.long;omega) hg
  choose! x hx using hp
  exact core_bound h w (S:=S) (x:=x) (filter_subset _ _)
    (fun i hi => (hx i hi).1)
    (fun i hi => (hx i hi).2.1)
    (fun i hi => (hx i hi).2.2.1)
    (fun i hi => (hx i hi).2.2.2)

end ZeroSpacing.Profile

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Profile

theorem tail_step {H : ℕ} (h : 240 ≤ H) :
    2500 * ((H:ℚ)+2)^2 * scale (H+2) ≤ 2500 * ((H:ℚ)+1)^2 * scale (H+1) := by
  have hp : (240:ℚ) ≤ H := by exact_mod_cast h
  have hh : 20*((H:ℚ)+2)^2 ≤ 21*((H:ℚ)+1)^2 := by nlinarith
  rw [scale_next (by omega : 24 ≤ H+1)]
  linarith only [mul_le_mul_of_nonneg_right hh (scale_pos (H+1)).le]

theorem tail_scale {H : ℕ} (hh : 240 ≤ H) :
    2500 * ((H:ℚ)+1)^2 * scale (H+1) < 4350 := by
  induction H,hh using Nat.le_induction with
  | base => norm_num [scale]
  | succ H ht ih =>
    rw [Nat.cast_succ,add_assoc,show (1:ℚ)+1=2 by norm_num]
    exact (tail_step ht).trans_lt ih

variable {b n N : ℕ} {E : Finset ℕ} (w : Sparse E b n N)
include w

theorem tail_card :
    100 * (E.card:ℚ) * scale (N/5+1) < 1 := by
  have hs : 4350 * E.card ≤ 25 * (N/5+1)^2 := by
    apply w.few.trans
    have := Nat.pow_le_pow_left (by omega : N ≤ 5*(N/5+1)) 2
    rw [mul_pow] at this
    exact this
  have he : 4350 * (E.card:ℚ) ≤ 25 * ((↑(N/5):ℚ)+1)^2 := by exact_mod_cast hs
  have hh := tail_scale (by have := w.long;omega : 240 ≤ N/5)
  linarith only [hh,mul_le_mul_of_nonneg_right he (scale_pos (N/5+1)).le]


theorem small_sum :
    100 * (∑ i ∈ bucket E (b+1) n with ¬substantial b N i, g i) < X b := by
  let F := (bucket E (b+1) n).filter fun i => ¬substantial b N i
  have hf : F ⊆ E := fun i hi => (mem_bucket.mp (mem_filter.mp hi).1).2
  have hg : ∑ i ∈ F, (g i:ℚ) ≤ (E.card:ℚ) * (X b * scale (N/5+1)) := by
    calc
      _ ≤ ∑ _i ∈ F, (X b:ℚ) * scale (N/5+1) :=
        sum_le_sum fun i hi => (lt_of_not_ge (mem_filter.mp hi).2).le
      _ = (F.card:ℚ) * (X b * scale (N/5+1)) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hf)
        (mul_nonneg (by positivity) (scale_pos _).le)
  have hp : 0 < (X b:ℚ) := by unfold X;positivity
  have hx := mul_lt_mul_of_pos_left (tail_card w) hp
  have hh : 100 * (∑ i ∈ F, (g i:ℚ)) < X b := by linarith only [hg,hx]
  exact_mod_cast hh

theorem impossible (h : Cycle b n) : False := by
  have hh := large_sum h w
  have hu := small_sum w
  have hx := h.bucket_total E
  have hd := Fine.ratio_small w.cost (by have := w.long;omega)
  rw [←sum_filter_add_sum_filter_not _ (substantial b N) g] at hx
  omega

end ZeroSpacing.Profile

namespace ZeroSpacing.Cycle

theorem weighted_count {b n N : ℕ} (h : Cycle b n) {E : Finset ℕ}
    (hc : 2 * 21^N * expense E b n ≤ 20^N * X b)
    (hl : 1200 ≤ N) : N^2 < 4350 * E.card := by
  by_contra! hh
  exact Profile.impossible ⟨hc,hl,hh⟩ h

end ZeroSpacing.Cycle

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem profile_number {E : Finset ℕ} {N c : ℕ} (hc : ¬(X n).Prime)
    (hd : expense E b n ≤ c*B b) (hN : 1200 ≤ N)
    (hv : 12*(2*21^N*c)^2 ≤ (20^N)^2*X N₂) : N^2 < 4350*E.card := by
  have hu : X N₂ ≤ X b := by have := h.starts_after hc; unfold X; omega
  have hs : B b ^ 2 ≤ 12*X b := by
    have := h.pos
    rw [sq]
    apply (Nat.sqrt_le _).trans
    unfold X
    omega
  apply h.weighted_count _ hN
  suffices (2*21^N*expense E b n)^2 ≤ (20^N*X b)^2 by
    by_contra! hlt
    exact not_lt_of_ge this (Nat.pow_lt_pow_left hlt (by decide))
  calc
    _ ≤ (2*21^N*(c*B b))^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hd) _
    _ = (2*21^N*c)^2*B b^2 := by rw [← mul_assoc,mul_pow]
    _ ≤ (2*21^N*c)^2*(12*X b) := Nat.mul_le_mul_left _ hs
    _ = 12*(2*21^N*c)^2*X b := by ring
    _ ≤ ((20^N)^2*X b)*X b := Nat.mul_le_mul_right _ (hv.trans (Nat.mul_le_mul_left _ hu))
    _ = _ := by ring

theorem profile_heavy {N k : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ k) (hN : 1200 ≤ N)
    (hv : 12*(2*21^N*(12*k+12))^2 ≤ (20^N)^2*X N₂) :
    N^2 < 4350*G b n := by
  rw [← root_card h.lt]
  apply h.profile_number hc _ hN hv
  have h1 : 20 ≤ B b := by
    have := h.starts_after hc
    apply Nat.le_sqrt.mpr
    unfold N₂ at this
    unfold X
    omega
  have h2 : n-(b+1) ≤ (K b n+1)*B b := h.time_bound hc
  have h3 := root_kept h.lt (le_refl n)
  unfold expense
  linarith only [h1,h2,h3,Nat.mul_le_mul_right (B b) hk]

theorem profile_width {N k : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ k) (hN : 1200 ≤ N)
    (hv : 12*(2*21^N*((k+12)*(k+1)))^2 ≤ (20^N)^2*X N₂) :
    N^2 < 4350*(exceptional b n).card := by
  apply h.profile_number hc _ hN hv
  have h1 : 20 ≤ B b := by
    have := h.starts_after hc
    apply Nat.le_sqrt.mpr
    unfold N₂ at this
    unfold X
    omega
  have h2 : T b n ≤ (k+1)*B b :=
    (h.time_bound hc).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hk _))
  have h3 := (kept_threshold h.lt (le_refl n)).trans (Nat.mul_le_mul hk h2)
  unfold T at h2
  unfold expense
  linarith only [h1,h2,h3,Nat.le_mul_of_pos_left (B b) (show 0 < k+1 by omega)]


theorem jumps429 (hc : ¬(X n).Prime) : 429 ≤ K b n := by
  by_contra! hk
  have := h.profile_heavy hc (show K b n ≤ 428 by omega) (by decide : 1200 ≤ 1365)
    (by decide +kernel)
  have := (counts_le h.lt).1
  omega

theorem above418 (hc : ¬(X n).Prime) (hk : K b n ≤ 1000) : 418 ≤ G b n := by
  have := h.profile_heavy hc hk (by decide : 1200 ≤ 1348) (by decide +kernel)
  omega

theorem above335 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^6) : 335 ≤ G b n := by
  have := h.profile_heavy hc hk (by decide : 1200 ≤ 1207) (by decide +kernel)
  omega

theorem incomparable364 (hc : ¬(X n).Prime) (hk : K b n ≤ 1000) :
    364 ≤ (exceptional b n).card := by
  have := h.profile_width hc hk (by decide : 1200 ≤ 1257) (by decide +kernel)
  omega

end ZeroSpacing.Cycle

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def giant (b n : ℕ) := (events b n).filter (fun i => 25 * B b < g i)

theorem giant_subset (b n : ℕ) : giant b n ⊆ events b n := filter_subset _ _
theorem giant_count (b n : ℕ) (hl : b < n) : (giant b n).card ≤ K b n :=
  (card_le_card (giant_subset b n)).trans_eq (card_events hl)

theorem event_interval (b n : ℕ) : events b n ⊆ Ico (b+1) n :=
  fun _ hi => mem_Ico.mpr (mem_events.mp hi).1

theorem waits_full {b n : ℕ} (hl : b < n) :
    (∑ i ∈ events b n, gapTime b n i) + gapTime b n n + b = n := by
  have ht := gap_telescopes (n:=n) hl
  rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (event_interval _ _)] at ht
  have := previousAt_bound (events b n) hl
  rw [gapTime.eq_def b n n];omega

theorem kept_complement (b n : ℕ) (E : Finset ℕ) :
    kept E b n = ∑ i ∈ events b n \ E, g i := by
  unfold kept
  rw [←sum_filter]
  congr 1
  ext i
  simp only [mem_filter,mem_Ico,mem_sdiff,mem_events,← Nat.succ_le_iff]
  tauto

theorem giant_kept {b n : ℕ} (hl : b < n) :
    kept (giant b n) b n + (giant b n).card*(25*B b) ≤ K b n*(25*B b) := by
  rw [kept_complement]
  have ht : (∑ i ∈ events b n \ giant b n, g i) ≤
      ∑ _i ∈ events b n \ giant b n, 25*B b := by
    apply sum_le_sum
    intro i hi
    obtain ⟨hh,hf⟩ := mem_sdiff.mp hi
    exact le_of_not_gt fun hv => hf (mem_filter.mpr ⟨hh,hv⟩)
  apply (Nat.add_le_add_right ht _).trans
  rw [sum_const,smul_eq_mul,←add_mul,card_sdiff_add_card_eq_card (giant_subset _ _),card_events hl]


namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem many_units_scale (hc : ¬(X n).Prime) : 100 ≤ B b := by
  have := h.starts_after hc
  apply Nat.le_sqrt.mpr
  unfold X
  unfold N₂ at this
  omega

theorem wait_product {i : ℕ} (hi : i ∈ events b n) : gapTime b n i * g i < (B b+1)^2 := by
  obtain ⟨⟨hb,hn⟩,_⟩ := mem_events.mp hi
  exact (h.gap_control hi).2.trans_lt ((h.candidate_cap hb hn.le).trans_lt
      (by rw [sq];exact Nat.lt_succ_sqrt _))

theorem wait_scaled (hc : ¬(X n).Prime) {i : ℕ} (hi : i ∈ events b n) :
    24 * gapTime b n i + (if 25 * B b < g i then 23 * B b else 0) ≤ 24 * B b := by
  have hv := h.wait_product hi
  have ht := h.many_units_scale hc
  split
  · rename_i he
    have hx := (Nat.mul_le_mul_left (gapTime b n i) he.le).trans_lt hv
    have hy : 24 * gapTime b n i ≤ B b := by
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 25 * B b)
      nlinarith only [hx,ht,Nat.mul_le_mul_left (B b) ht]
    omega
  · have hh : gapTime b n i ^ 2 < (B b+1)^2 := by
      rw [sq];exact (Nat.mul_le_mul_left _ (h.gap_control hi).1).trans_lt hv
    have : gapTime b n i < B b+1 := lt_of_not_ge fun he => hh.not_ge (Nat.pow_le_pow_left he _)
    omega

theorem time_feedback (hc : ¬(X n).Prime) :
    24*T b n + 23*(giant b n).card*B b ≤ (24+24*K b n)*B b := by
  have hh := sum_le_sum (s:=events b n) (fun i hi => h.wait_scaled hc hi)
  rw [sum_add_distrib,←mul_sum,←sum_filter,sum_const,smul_eq_mul,sum_const,smul_eq_mul,
    card_events h.lt] at hh
  have hv := h.final_post hc
  have ha := h.previous_value h.lt le_rfl
  rw [h.stop] at ha
  have ht := waits_full h.lt
  have hx : T b n ≤ (∑ i ∈ events b n, gapTime b n i) + B b := by unfold T;omega
  unfold giant
  linarith only [hh,hx]


theorem expense_feedback (hc : ¬(X n).Prime) :
    24*expense (giant b n) b n + 853*(giant b n).card*B b ≤ (288+864*K b n)*B b := by
  have ht := h.time_feedback hc
  have hv := giant_kept h.lt
  have hh := h.many_units_scale hc
  unfold T at ht
  unfold expense
  linarith only [ht,hv,hh]

theorem feedback {k j c N : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ k)
    (hj : j ≤ (giant b n).card) (hs : 288+864*k ≤ 24*c + 853*j)
    (hN : 1200 ≤ N) (hv : 12*(2*21^N*c)^2 ≤ (20^N)^2*X N₂) :
    N^2 < 4350*(giant b n).card := by
  apply h.profile_number hc _ hN hv
  have ht := h.expense_feedback hc
  have hh : 288+864*K b n ≤ 24*c+853*(giant b n).card := by omega
  linarith only [ht,Nat.mul_le_mul_right (B b) hh]

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Cycle

set_option maxHeartbeats 1500000 in
theorem jumps467 {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime) : 467 ≤ K b n := by
  by_contra! hu
  have hk : K b n ≤ 466 := by omega
  have h0 : 0 ≤ (giant b n).card := Nat.zero_le _

  have h414 : 414 ≤ (giant b n).card := by
    have := h.feedback hc hk h0 (by decide : 288+864*466 ≤ 24*16788+853*0)
      (by decide : 1200 ≤ 1341) (by decide +kernel)
    omega
  have h441 : 441 ≤ (giant b n).card := by
    have := h.feedback hc hk h414 (by decide : 288+864*466 ≤ 24*2074+853*414)
      (by decide : 1200 ≤ 1384) (by decide +kernel)
    omega
  have h449 : 449 ≤ (giant b n).card := by
    have := h.feedback hc hk h441 (by decide : 288+864*466 ≤ 24*1115+853*441)
      (by decide : 1200 ≤ 1397) (by decide +kernel)
    omega
  have h453 : 453 ≤ (giant b n).card := by
    have := h.feedback hc hk h449 (by decide : 288+864*466 ≤ 24*830+853*449)
      (by decide : 1200 ≤ 1403) (by decide +kernel)
    omega
  have h456 : 456 ≤ (giant b n).card := by
    have := h.feedback hc hk h453 (by decide : 288+864*466 ≤ 24*688+853*453)
      (by decide : 1200 ≤ 1407) (by decide +kernel)
    omega
  have h458 : 458 ≤ (giant b n).card := by
    have := h.feedback hc hk h456 (by decide : 288+864*466 ≤ 24*581+853*456)
      (by decide : 1200 ≤ 1410) (by decide +kernel)
    omega
  have h459 : 459 ≤ (giant b n).card := by
    have := h.feedback hc hk h458 (by decide : 288+864*466 ≤ 24*510+853*458)
      (by decide : 1200 ≤ 1413) (by decide +kernel)
    omega
  have h460 : 460 ≤ (giant b n).card := by
    have := h.feedback hc hk h459 (by decide : 288+864*466 ≤ 24*475+853*459)
      (by decide : 1200 ≤ 1414) (by decide +kernel)
    omega
  have h461 : 461 ≤ (giant b n).card := by
    have := h.feedback hc hk h460 (by decide : 288+864*466 ≤ 24*439+853*460)
      (by decide : 1200 ≤ 1416) (by decide +kernel)
    omega
  have h463 : 463 ≤ (giant b n).card := by
    have := h.feedback hc hk h461 (by decide : 288+864*466 ≤ 24*404+853*461)
      (by decide : 1200 ≤ 1418) (by decide +kernel)
    omega
  have h465 : 465 ≤ (giant b n).card := by
    have := h.feedback hc hk h463 (by decide : 288+864*466 ≤ 24*333+853*463)
      (by decide : 1200 ≤ 1422) (by decide +kernel)
    omega
  have h469 : 469 ≤ (giant b n).card := by
    have := h.feedback hc hk h465 (by decide : 288+864*466 ≤ 24*262+853*465)
      (by decide : 1200 ≤ 1427) (by decide +kernel)
    omega
  have := giant_count b n h.lt
  omega

end ZeroSpacing.Cycle

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def fastTotal (b n s h : ℕ) := ∑ i ∈ range h, 2*(fast b n (s+i)).card
def exponentSum (b n s h : ℕ) := 2*(s-1)*(fast b n s).card + fastTotal b n s h

theorem fast_decr (b n s : ℕ) : fast b n (s+1) ⊆ fast b n s := by
  intro i hi
  obtain ⟨hv,hg⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hv,lt_of_le_of_lt (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ _))) hg⟩

theorem fastTotal_step (b n s t : ℕ) :
    fastTotal b n s (t+1) = 2*(fast b n s).card + fastTotal b n (s+1) t := by
  rw [fastTotal,fastTotal,sum_range_succ',Nat.add_zero,add_comm]
  simp only [Nat.add_right_comm s _ 1,←Nat.add_assoc]

theorem exponent_one {s : ℕ} (hs : 1 ≤ s) (b n : ℕ) :
    exponentSum b n s 1 = 2*s*(fast b n s).card := by
  rw [exponentSum,fastTotal_step,fastTotal,range_zero,sum_empty,add_zero,
    ← add_mul,show 2*(s-1)+2=2*s by omega]

theorem exponent_step {s : ℕ} (hs : 1 ≤ s) (b n t : ℕ) :
    exponentSum b n s (t+1) =
      2*s*(fast b n s \ fast b n (s+1)).card + exponentSum b n (s+1) t := by
  rw [exponentSum,exponentSum,fastTotal_step,Nat.add_sub_cancel,←add_assoc,←add_mul,
    show 2*(s-1)+2=2*s by omega,←add_assoc,←mul_add,card_sdiff_add_card_eq_card (fast_decr _ _ _)]


namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem fast_subprod {s : ℕ} {S : Finset ℕ} (hs : S ⊆ fast b n s) :
    2^(2*s*S.card) * (∏ i ∈ S, gapTime b n i) ≤ ∏ i ∈ S, g i := by
  have hu := prod_le_prod' (s:=S) (fun i hi => (h.fast_jump (hs hi)).le)
  rw [prod_mul_distrib,prod_const,←pow_mul] at hu
  exact hu

theorem fast_total_prod {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    2^exponentSum b n s t * (∏ i ∈ fast b n s, gapTime b n i) ≤ ∏ i ∈ fast b n s, g i := by
  induction t,ht using Nat.le_induction generalizing s with
  | base =>
    rw [exponent_one hs]
    exact h.fast_subprod (Subset.refl _)
  | succ t ht ih =>
    have hh := h.fast_subprod (sdiff_subset (s := fast b n s) (t := fast b n (s+1)))
    have hu := Nat.mul_le_mul hh (ih (s:=s+1) (by omega))
    rw [mul_mul_mul_comm,←pow_add,prod_sdiff (fast_decr b n s),prod_sdiff (fast_decr b n s),
      ←exponent_step hs] at hu
    exact hu

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def cubicMass (v : ℕ) := v*(v+1)*(v+2)

theorem cubic_step (v : ℕ) : cubicMass (v+2) = cubicMass v + 6*(v+2)^2 := by
  unfold cubicMass;ring

theorem cubic_mono : Monotone cubicMass := by
  intro i j hij
  exact Nat.mul_le_mul (Nat.mul_le_mul hij (by omega)) (by omega)

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem fast_square {k u s : ℕ} (hc : ¬(X n).Prime) (hk : K b n+1 ≤ 2^k)
    (hl : u+24+2*k+2*s ≤ Nat.log 2 (X b)) (hu : 20 ≤ u) :
    u^2 < 100 * (fast b n s).card := by
  have h₁ := h.fast_log hc hk s
  have h₂ : u < 10*(fast b n s).card.sqrt := by omega
  have hv := Nat.pow_lt_pow_left h₂ (by decide : 2 ≠ 0)
  rw [mul_pow] at hv
  exact hv.trans_le (Nat.mul_le_mul_left _ (Nat.le_sqrt'.mp le_rfl))

theorem fast_cubic {k u s t : ℕ} (hc : ¬(X n).Prime) (hk : K b n+1 ≤ 2^k)
    (hl : u+24+2*k+2*s ≤ Nat.log 2 (X b)) (ht : u ≤ t) :
    cubicMass u ≤ 300 * fastTotal b n s t + cubicMass 19 := by
  induction t generalizing u s with
  | zero =>
    exact le_trans (cubic_mono (by omega : u ≤ 19)) (Nat.le_add_left _ _)
  | succ t ih =>
    by_cases hu : 20 ≤ u
    · have he := h.fast_square hc hk hl hu
      obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ u)
      have hv := ih (u:=v) (s:=s+1) (by omega) (by omega)
      rw [cubic_step,fastTotal_step]
      omega
    · exact le_trans (cubic_mono (by omega : u ≤ 19)) (Nat.le_add_left _ _)

theorem exponent_lower {k u s t : ℕ} (hc : ¬(X n).Prime) (hk : K b n+1 ≤ 2^k)
    (hl : u+24+2*k+2*s ≤ Nat.log 2 (X b)) (ht : u ≤ t) (hu : 20 ≤ u) (hs : 2 ≤ s) :
    cubicMass u + 6*(s-1)*u^2 < 300 * exponentSum b n s t + cubicMass 19 := by
  have hh := h.fast_cubic hc hk hl ht
  have he := Nat.mul_lt_mul_of_pos_left (h.fast_square hc hk hl hu)
    (show 0 < 6*(s-1) by omega)
  unfold exponentSum
  linarith only [hh,he]

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def strongVol (b n s : ℕ) := ∏ i ∈ fast b n s, g i
def strongGap (b n s : ℕ) := ∏ i ∈ fast b n s, gapTime b n i

theorem strongGap_pos (b n s : ℕ) : 0 < strongGap b n s :=
  prod_pos fun _ hi => gapPos (mem_filter.mp hi).1

theorem Cycle.strong_le {b n : ℕ} (h : Cycle b n) (s : ℕ) :
    strongGap b n s ≤ strongVol b n s :=
  prod_le_prod' fun _ hi => (h.gap_control (mem_filter.mp hi).1).1

theorem Cycle.strong_product {b n k u s a : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime)
    (hk : K b n+1 ≤ 2^k) (hl : u+24+2*k+2*s ≤ Nat.log 2 (X b))
    (hu : 20 ≤ u) (hs : 2 ≤ s)
    (ha : 300*(a*(Nat.log 2 (X b)+1)) + cubicMass 19 ≤ cubicMass u + 6*(s-1)*u^2) :
    X b ^ a * strongGap b n s < strongVol b n s := by
  have he := h.exponent_lower hc hk hl (le_refl u) hu hs
  have hp : X b ^ a < 2^exponentSum b n s u := by
    by_cases hz : a=0
    · have : 0 < exponentSum b n s u := by omega
      rw [hz,pow_zero]
      exact Nat.one_lt_two_pow this.ne'
    have hh := Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (X b)) hz
    rw [Nat.succ_eq_add_one,←pow_mul,mul_comm _ a] at hh
    exact hh.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  exact (Nat.mul_lt_mul_of_pos_right hp (strongGap_pos b n s)).trans_le
    (h.fast_total_prod (by omega) (by omega))

def strongCut (b : ℕ) := 14 + (Nat.log 2 (X b)-222)/12
def strongD (b : ℕ) := 2^(51 + (Nat.log 2 (X b)-222)/4)

theorem cubic_enough {u s L : ℕ} (hu : 48 ≤ u) (hs : 14 ≤ s)
    (hl : L ≤ 6*(u-48)+227) :
    300*(4*(L+1))+cubicMass 19 ≤ cubicMass u + 6*(s-1)*u^2 := by
  have hh := Nat.mul_le_mul_right (u^2) (show 13 ≤ s-1 by omega)
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hu
  rw [show 48+v-48=v by omega] at hl
  unfold cubicMass
  linarith only [hh,hl,Nat.zero_le v,Nat.zero_le (v^2),Nat.zero_le (v^3)]


theorem strong_multiplier {L : ℕ} (hl : 222 ≤ L) :
    2^(51+(L-222)/4) * (4*(L+1)) ≤ 2^(61+(L-222)/3) := by
  have hh : 4*(L+1) ≤ 2^(10+(L-222)/12) := by
    have hv := Nat.lt_two_pow_self (n:=(L-222)/12)
    rw [pow_add]
    omega
  apply (Nat.mul_le_mul_left _ hh).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem Cycle.strong_split {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime) :
    strongD b * (4*(Nat.log 2 (X b)+1)) ≤ K b n ∨
    X b ^ 4 * strongGap b n (strongCut b) < strongVol b n (strongCut b) := by
  have hl := h.log_lower hc
  by_cases hk : K b n + 1 ≤ 2^(61+(Nat.log 2 (X b)-222)/3)
  · right
    unfold strongCut
    apply h.strong_product (u:=48+(Nat.log 2 (X b)-222)/6) hc hk
      (by omega) (by omega) (by omega)
    apply cubic_enough <;> omega
  · exact .inl ((strong_multiplier hl).trans (Nat.le_of_lt_succ (not_le.mp hk)))

def strongBound (b n : ℕ) :=
  (strongD b+1)^K b n * strongVol b n (strongCut b) ≤
    strongD b ^ K b n * ((X b)^4 * strongGap b n (strongCut b))

theorem Cycle.no_strong {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime) :
    ¬strongBound b n := by
  have hp : 0 < strongD b := by unfold strongD;positivity
  have hg := strongGap_pos b n (strongCut b)
  unfold strongBound
  apply not_le.mpr
  rcases h.strong_split hc with hk|hk
  · have hu := ratio_block hp _ hk
    have ht : X b^4 < 2^(4*(Nat.log 2 (X b)+1)) := by
      rw [mul_comm 4,pow_mul]
      exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) _) (by decide)
    rw [←mul_assoc,mul_comm (strongD b ^ _)]
    exact (Nat.mul_lt_mul_of_pos_right
      ((Nat.mul_lt_mul_of_pos_right ht (by positivity : 0 < strongD b ^ K b n)).trans_le hu)
      hg).trans_le (Nat.mul_le_mul_left _ (h.strong_le _))
  · exact (Nat.mul_lt_mul_of_pos_left hk (by positivity : 0 < strongD b ^ K b n)).trans_le
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _))

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem diagonal_any {S : Finset ℕ} {f : ℕ → ℕ} {m T : ℕ}
    (hs : S.card=m) (hg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.gcd (f i) (f j) ≤ T) :
    (∏ i ∈ S, ∏ j ∈ S, Nat.gcd (f i) (f j)) ≤ T^((m-1)*m) * ∏ i ∈ S, f i := by
  have hj (i : ℕ) (hi : i ∈ S) : (∏ j ∈ S, Nat.gcd (f i) (f j)) ≤ T^(m-1)*f i := by
    rw [← prod_erase_mul S _ hi, Nat.gcd_self]
    apply Nat.mul_le_mul_right
    have hx := prod_le_prod' (s:=S.erase i) (fun j hj =>
      hg i hi j (mem_erase.mp hj).2 (Ne.symm (mem_erase.mp hj).1))
    rwa [prod_const,card_erase_of_mem hi,hs] at hx
  have hv := prod_le_prod' hj
  rwa [prod_mul_distrib,prod_const,hs,← pow_mul] at hv

theorem pack_many {S : Finset ℕ} {f : ℕ → ℕ} {M e m T U : ℕ}
    (hm : M ≠ 0) (hs : S.card=m)
    (hf : ∀ i ∈ S, f i ∣ M) (hu : ∀ i ∈ S, U ≤ f i)
    (hg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.gcd (f i) (f j) ≤ T) :
    U^(m*(2*e)) ≤ M^(e*(e+1))*T^((m-1)*m) := by
  let P := ∏ i ∈ S, f i
  have hp : 0 < P := prod_pos (fun i hi => Nat.pos_of_dvd_of_pos (hf i hi) (Nat.pos_of_ne_zero hm))
  have hprod : P^(2*e+1) ≤ M^(e*(e+1))*(T^((m-1)*m)*P) := by
    have h1 : 0 < ∏ i ∈ S, ∏ j ∈ S, Nat.gcd (f i) (f j) := by
      apply prod_pos
      intro i hi
      apply prod_pos
      intro j _
      exact Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos (hf i hi) (Nat.pos_of_ne_zero hm))
    exact (Nat.le_of_dvd (Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero hm) _) h1)
      (common_product e hm hf)).trans (Nat.mul_le_mul_left _ (diagonal_any hs hg))
  have h1 : P^(2*e) ≤ M^(e*(e+1))*T^((m-1)*m) := by
    apply Nat.le_of_mul_le_mul_right _ hp
    rwa [mul_assoc,← pow_succ]
  have h2 : U^m ≤ P := by
    have := prod_le_prod' hu
    rwa [prod_const,hs] at this
  rw [pow_mul]
  exact (Nat.pow_le_pow_left h2 _).trans h1

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

variable {b n s D m e U A : ℕ}

theorem span_gcd (hs : spans b n (fun _ => D)) (hd : 1 ≤ D)
    {i j : ℕ} (hi : i ∈ events b n) (hj : j ∈ events b n) (hne : i ≠ j) :
    Nat.gcd (g i) (g j) ≤ D := by
  let r := Nat.gcd (g i) (g j)
  by_cases hr : r=1
  · exact hr.le.trans hd
  have hp := Nat.minFac_prime hr
  have ha := Nat.gcd_dvd_left (g i) (g j)
  have hb := Nat.gcd_dvd_right (g i) (g j)
  have h₁ := (Nat.minFac_dvd r).trans ha
  have h₂ := (Nat.minFac_dvd r).trans hb
  have hu : r.minFac ∈ bases b n :=
    mem_biUnion.mpr ⟨i,hi,Nat.mem_primeFactors.mpr ⟨hp,h₁,(g_positive i).ne'⟩⟩
  rcases lt_or_gt_of_ne hne with h|h
  · have : j ≤ i + D := hs _ hu i hi j hj h₁ h₂
    have := spacing_dvd ha hb h
    omega
  · have : i ≤ j + D := hs _ hu j hj i hi h₂ h₁
    have := spacing_dvd hb ha h
    omega

theorem period_limit (hd : 1 ≤ D) (hb : (bases b n).card ≤ s) :
    periodMass (bases b n) (fun _ => D) ≤ D^s := by
  apply le_trans (b:=∏ _p ∈ bases b n, D)
  · exact prod_le_prod' fun p _ => Nat.pow_log_le_self p (by omega : D ≠ 0)
  · rw [prod_const];exact Nat.pow_le_pow_right hd hb

theorem span_power (hs : spans b n (fun _ => D)) (hd : 1 ≤ D)
    (hb : (bases b n).card ≤ s) {S : Finset ℕ} (hm : S.card=m)
    (hf : ∀ i ∈ S, i ∈ events b n ∧ i ∉ singled b n (fun _ => D))
    (hu : ∀ i ∈ S, U ≤ g i) (e : ℕ) :
    U^(m*(2*e)) ≤ D^(s*(e*(e+1))+(m-1)*m) := by
  have hh := pack_many (e:=e) (M:=periodMass (bases b n) (fun _ => D))
    period_pos.ne' hm (fun i hi => retained_dvd (hf i hi).1 (hf i hi).2) hu
    (fun i hi j hj => span_gcd hs hd (hf i hi).1 (hf j hj).1)
  apply hh.trans
  rw [pow_add,pow_mul D s]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (period_limit hd hb) _)


def aboveSize (b n A : ℕ) := (events b n).filter (fun i => A < g i)

theorem span_bound (hs : spans b n (fun _ => D)) (hd : 1 ≤ D)
    (hb : (bases b n).card ≤ s) (hm : 0 < m) (he : 0 < e)
    (ha : D^(s*(e*(e+1))+(m-1)*m) ≤ A^(m*(2*e))) :
    (aboveSize b n A).card < s+m := by
  let F := aboveSize b n A
  let V := singled b n (fun _ => D)
  have hv : V.card ≤ s := (singled_card hs).trans hb
  have hq : F.card ≤ (F \ V).card + V.card := card_le_card_sdiff_add_card
  change F.card < _
  by_contra! hh
  obtain ⟨S,hS,hc⟩ := exists_subset_card_eq (by omega : m ≤ (F \ V).card)
  have hu (i) (hi : i ∈ S) : i ∈ events b n ∧ A < g i ∧ i ∉ V := by
    obtain ⟨hf,hv⟩ := mem_sdiff.mp (hS hi)
    exact ⟨(mem_filter.mp hf).1,(mem_filter.mp hf).2,hv⟩
  have ht := span_power (U:=A+1) hs hd hb hc
    (fun i hi => ⟨(hu i hi).1,(hu i hi).2.2⟩) (fun i hi => (hu i hi).2.1) e
  exact not_lt_of_ge (ht.trans ha) (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by positivity))

theorem above_kept (h : b < n) : kept (aboveSize b n A) b n ≤ K b n * A := by
  apply kept_cap h
  intro i hi hn
  exact le_of_not_gt fun hu => hn (mem_filter.mpr ⟨hi,hu⟩)

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem short_power_check :
    100000001^(32*(6*(6+1))+(35-1)*35) ≤ (2^161)^(35*(2*6)) := by decide +kernel

theorem short_support_math {P d B : ℕ} (hp : X N₂ ≤ P) (hb : 2^100*B ≤ P)
    (hd : d ≤ 20 + 11*(10^6+1)*B + 10^6*2^161) :
    2*21^569*d ≤ 20^569*P := by
  have h₀ : 2^100 ≤ X N₂ := by decide +kernel
  have h₁ : 4*(2^42*(20+11*(10^6+1)*B)) ≤ P := by omega
  have h₂ : 2*21^569 ≤ 2^42*20^569 := by decide +kernel
  have h₃ : 4*(2*21^569*(10^6*2^161)) ≤ 3*20^569*X N₂ := by decide +kernel
  have hs {a b p t v r d : ℕ} (hd : d ≤ t+r) (hh : 4*(v*t) ≤ p)
      (ha : a ≤ v*b) (hv : 4*(a*r) ≤ 3*b*p) : a*d ≤ b*p := by
    linarith only [Nat.mul_le_mul_left a hd,Nat.mul_le_mul_left b hh,
      Nat.mul_le_mul_right t ha,hv]
  exact hs hd h₁ h₂ (h₃.trans (Nat.mul_le_mul_left _ hp))

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem support33 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^6)
    (hr : ∀ i ∈ events b n, ∃ q, 1 < q ∧ q ≤ 100 ∧ q ∣ g i) :
    33 ≤ (bases b n).card := by
  by_contra! hh
  have hs : spans b n (fun _ => 100000001) := by
    intro p hp i hi j hj h₁ h₂
    have ht : j ≤ i+(1+K b n*100) := h.time_spans hr p hp i hi j hj h₁ h₂
    dsimp;omega
  have hm := span_bound hs (by decide) (show (bases b n).card ≤ 32 by omega)
    (by decide : 0 < 35) (by decide : 0 < 6) short_power_check
  have hp : X N₂ ≤ X b := by have := h.starts_after hc;unfold X;omega
  have hb := sieve_sqrt_bound ((show 13*(2^100)^2 ≤ X N₂ by decide +kernel).trans hp)
  have ht : n-(b+1) ≤ (10^6+1)*B b :=
    (h.time_bound hc).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hk _))
  have hu := (above_kept (A:=2^161) h.lt).trans (Nat.mul_le_mul_right _ hk)
  have hd : expense (aboveSize b n (2^161)) b n ≤ 20+11*(10^6+1)*B b+10^6*2^161 := by
    unfold expense;linarith only [ht,hu]
  have := h.fine_square_cost (short_support_math hp hb hd) (by decide)
  omega

end Cycle
end ZeroSpacing


open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

variable {b n D w : ℕ}

theorem occurrences_span (hs : spans b n (fun _ => D)) {p : ℕ} (hp : p ∈ bases b n) :
    ((events b n).filter fun i => p ∣ g i).card ≤ D+1 := by
  let S := (events b n).filter fun i => p ∣ g i
  change S.card ≤ D+1
  rcases S.eq_empty_or_nonempty with he|hn
  · rw [he,card_empty];omega
  let j := S.min' hn
  obtain ⟨hj,hg⟩ := mem_filter.mp (S.min'_mem hn)
  have hh : S ⊆ Icc j (j+D) := by
    intro i hi
    obtain ⟨ha,hb⟩ := mem_filter.mp hi
    exact mem_Icc.mpr ⟨S.min'_le i hi,hs _ hp _ hj i ha hg hb⟩
  exact (card_le_card hh).trans (by rw [Nat.card_Icc];omega)

theorem count_by_span (hl : b < n) (hs : spans b n (fun _ => D)) :
    K b n ≤ (bases b n).card*(D+1) := by
  let f := fun p => (events b n).filter fun i => p ∣ g i
  have hh : events b n ⊆ (bases b n).biUnion f := by
    intro i hi
    have hp := Nat.minFac_prime (mem_events.mp hi).2.ne'
    have hd := Nat.minFac_dvd (g i)
    have hu : (g i).minFac ∈ bases b n :=
      mem_biUnion.mpr ⟨i,hi,Nat.mem_primeFactors.mpr ⟨hp,hd,(g_positive i).ne'⟩⟩
    exact mem_biUnion.mpr ⟨_,hu,mem_filter.mpr ⟨hi,hd⟩⟩
  rw [←card_events hl]
  have hv := sum_le_sum (s:=bases b n) (fun p hp => occurrences_span hs hp)
  rw [sum_const,smul_eq_mul] at hv
  exact (card_le_card hh).trans (card_biUnion_le.trans hv)

theorem exponent_cover :
    w^2*(w*(w+1))+(w^2-1)*w^2 ≤ (w+1)*(w^2*(2*w)) := by
  apply (Nat.add_le_add_left (Nat.mul_le_mul_right (w^2) (Nat.sub_le _ _)) _).trans
  linarith only [Nat.zero_le (w^3)]


theorem span_size (hs : spans b n (fun _ => D)) (hd : 1 ≤ D)
    (hw : 1 ≤ w) (hb : (bases b n).card ≤ w^2) :
    (aboveSize b n (D^(w+1))).card < w^2+w^2 := by
  apply span_bound hs hd hb (by positivity : 0 < w^2) hw
  rw [←pow_mul]
  exact Nat.pow_le_pow_right hd exponent_cover

theorem count_pow_span (hl : b < n) (hs : spans b n (fun _ => D)) (hd : 1 ≤ D)
    (hb : (bases b n).card ≤ w^2) : K b n ≤ 2^(2*w+1)*D := by
  have hp : w^2 ≤ 2^(2*w) := by
    rw [mul_comm,pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  rw [pow_succ,mul_assoc]
  exact (count_by_span hl hs).trans (Nat.mul_le_mul (hb.trans hp) (by omega))

namespace Cycle
variable (h : Cycle b n)
include h

theorem span_drop (hs : spans b n (fun _ => D)) (hd : 1 ≤ D)
    (hw : 1 ≤ w) (hb : (bases b n).card ≤ w^2) :
    X b < 2^(10*w+6) * (20+11*T b n+K b n*D^(w+1)) := by
  let F := aboveSize b n (D^(w+1))
  have hf : F.card.sqrt ≤ 2*w := by
    have ht : F.card ≤ (2*w)^2 := by
      have := span_size hs hd hw hb
      unfold F
      nlinarith only [this,Nat.zero_le (w^2)]
    exact (Nat.sqrt_le_sqrt ht).trans_eq (Nat.sqrt_eq' _)
  apply (h.precise_drop F).trans_le
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
    (Nat.add_le_add_left (above_kept h.lt) _)

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem span_remove {b D w : ℕ} (hd : 1 ≤ D) (hb : B b ^ 2 ≤ 12 * X b)
    (he : X b < 2^(12*w+12)*D*(B b+D^(w+1))) :
    X b < 2^(24*w+30) * D^(w+2) := by
  rcases le_total (B b) (D^(w+1)) with hu|hu
  · calc
      _ < 2^(12*w+12)*D*(D^(w+1)+D^(w+1)) :=
        he.trans_le (Nat.mul_le_mul_left _ (by omega))
      _ = 2^(12*w+13)*D^(w+2) := by
        rw [pow_succ 2 (12*w+12),pow_succ D (w+1)];ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have hs : X b < 2^(12*w+13)*D*B b := by
    apply he.trans_le
    rw [pow_succ 2 (12*w+12)]
    linarith only [Nat.mul_le_mul_left (2^(12*w+12)*D) hu]
  apply Nat.lt_of_mul_lt_mul_right (a:=X b)
  calc
    X b * X b = X b ^ 2 := (sq _).symm
    _ < (2^(12*w+13)*D*B b)^2 := Nat.pow_lt_pow_left hs (by decide)
    _ = 2^((12*w+13)*2)*D^2*B b^2 := by rw [mul_pow,mul_pow,←pow_mul]
    _ ≤ 2^((12*w+13)*2)*D^(w+2)*(2^4*X b) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd (by omega)))
        (hb.trans (Nat.mul_le_mul_right _ (by decide)))
    _ = 2^(24*w+30)*D^(w+2)*X b := by
      rw [show 24*w+30=(12*w+13)*2+4 by ring,pow_add 2 _ 4];ring


namespace Cycle
variable {b n D w : ℕ} (h : Cycle b n)
include h

theorem span_ceiling (hc : ¬(X n).Prime) (hs : spans b n (fun _ => D))
    (hd : 1 ≤ D) (hw : 1 ≤ w) (hb : (bases b n).card ≤ w^2) :
    X b < 2^(24*w+30)*D^(w+2) := by
  have hB : B b ^ 2 ≤ 12 * X b := by
    have := h.pos
    rw [sq];apply (Nat.sqrt_le _).trans
    unfold X;omega
  apply span_remove hd hB
  apply (h.span_drop hs hd hw hb).trans_le
  let R := 2^(2*w+1)*D
  have hk : K b n ≤ R := count_pow_span h.lt hs hd hb
  have ht : T b n ≤ (R+R)*B b := by
    have := h.jumps467 hc
    exact (h.time_bound hc).trans (Nat.mul_le_mul_right _ (by omega))
  have hu : 20 ≤ R*B b := by
    have := h.jumps467 hc
    exact (show 20 ≤ B b by have := h.many_units_scale hc;omega).trans
      (Nat.le_mul_of_pos_left _ (by omega))
  have hh : 20+11*T b n+K b n*D^(w+1) ≤ 32 * R * (B b+D^(w+1)) := by
    linarith only [ht,hu,Nat.mul_le_mul_right (D^(w+1)) hk,Nat.zero_le (R*D^(w+1))]
  apply (Nat.mul_le_mul_left (2^(10*w+6)) hh).trans
  unfold R
  rw [show 12*w+12=(10*w+6)+(2*w+1)+5 by omega,pow_add 2 ((10*w+6)+(2*w+1)) 5,pow_add 2 (10*w+6)]
  exact le_of_eq (by ring)

theorem prime_recurrence (hc : ¬(X n).Prime)
    (hd : 1 ≤ D) (hw : 1 ≤ w) (hb : (bases b n).card ≤ w^2)
    (hl : 2^(24*w+30)*D^(w+2) ≤ X b) :
    ∃ p ∈ bases b n, ∃ i ∈ events b n, ∃ j ∈ events b n,
      p ∣ g i ∧ p ∣ g j ∧ i+D < j := by
  by_contra! hn
  exact hl.not_gt (h.span_ceiling hc hn hd hw hb)

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def regularTimes (b n D : ℕ) := events b n \ singled b n (fun _ => D)

def radix (R p : ℕ) := Nat.log p R + 1
def blockDigit (R p x : ℕ) := x.factorization p / radix R p

variable {b n i p D R H s : ℕ}

theorem regular_power (hi : i ∈ regularTimes b n D) (hp : p ∈ bases b n) (hd : 1 ≤ D) :
    p ^ (g i).factorization p ≤ D := by
  obtain ⟨he,hs⟩ := mem_sdiff.mp hi
  have hv : (g i).factorization p ≤ Nat.log p D := by
    by_contra! hh
    have hu : p^(Nat.log p D+1) ∣ g i :=
      (pow_dvd_pow p hh).trans (Nat.ordProj_dvd _ _)
    exact hs (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨he,hu⟩⟩)
  exact (Nat.pow_le_pow_right (bases_prime hp).1.pos hv).trans (Nat.pow_log_le_self p (by omega))

theorem base_small (hi : i ∈ regularTimes b n D) (hp : p ∈ bases b n) (hd : 1 ≤ D)
    (hh : 0 < H) (hr : D ≤ R^H) : (g i).factorization p < H * radix R p := by
  have ha := regular_power hi hp hd
  have hv := Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (bases_prime hp).1.one_lt R) hh.ne'
  rw [←pow_mul,mul_comm _ H] at hv
  exact (Nat.pow_lt_pow_iff_right (bases_prime hp).1.one_lt).mp (ha.trans_lt (hr.trans_lt hv))


theorem digit_order {a c : ℕ} (he : a / radix R p = c / radix R p) :
    a ≤ min a c + Nat.log p R := by
  have hv := Nat.div_add_mod a (radix R p)
  have hh := Nat.div_add_mod c (radix R p)
  rw [he] at hv
  have ht := Nat.mod_lt a (show 0 < radix R p from Nat.succ_pos _)
  have hq : radix R p = Nat.log p R + 1 := rfl
  omega

theorem digit_dvd {j : ℕ} (hi : i ∈ events b n)
    (he : ∀ p ∈ bases b n, blockDigit R p (g i) = blockDigit R p (g j)) :
    g i ∣ Nat.gcd (g i) (g j) * periodMass (bases b n) (fun _ => R) := by
  have hg := (Nat.gcd_pos_of_pos_left (g j) (g_positive i)).ne'
  have hh : periodMass (bases b n) (fun _ => R) ≠ 0 := period_pos.ne'
  apply (Nat.factorization_le_iff_dvd (g_positive i).ne' (mul_ne_zero hg hh)).mp
  apply Finsupp.le_def.mpr
  intro p
  rw [Nat.factorization_mul hg hh,Nat.factorization_gcd (g_positive i).ne' (g_positive j).ne',
    Finsupp.add_apply,Finsupp.inf_apply]
  by_cases hp : p ∈ bases b n
  · apply (digit_order (R:=R) (p:=p) (a:=(g i).factorization p)
      (c:=(g j).factorization p) (he p hp)).trans
    apply Nat.add_le_add_left
    have hd : p^(Nat.log p R) ∣ periodMass (bases b n) (fun _ => R) :=
      dvd_prod_of_mem (fun t => t^(Nat.log t R)) hp
    have hu := (Nat.factorization_le_iff_dvd
      (pow_ne_zero _ (bases_prime hp).1.ne_zero) hh).mpr hd
    simpa only [Nat.factorization_pow_self (bases_prime hp).1] using Finsupp.le_def.mp hu p
  · have ht : (g i).factorization p = 0 := by
      by_cases hv : p.Prime
      · apply Nat.factorization_eq_zero_of_not_dvd
        exact fun hd => hp (mem_biUnion.mpr ⟨i,hi,Nat.mem_primeFactors.mpr
          ⟨hv,hd,(g_positive i).ne'⟩⟩)
      · exact Nat.factorization_eq_zero_of_not_prime _ hv
    rw [ht];omega

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem vector_card {S F : Finset ℕ} {m s : ℕ} (hm : 1 ≤ m)
    (hf : F.card ≤ s) (v : ℕ → ℕ → ℕ)
    (hb : ∀ i ∈ S, ∀ p ∈ F, v i p < m)
    (hu : ∀ i ∈ S, ∀ j ∈ S, (∀ p ∈ F, v i p = v j p) → i=j) :
    S.card ≤ m^s := by
  let c : S → (F → Fin m) := fun i p => ⟨v i.val p.val,hb _ i.property _ p.property⟩
  have hi : Function.Injective c := by
    intro i j h
    apply Subtype.ext
    apply hu _ i.property _ j.property
    exact fun p hp => congrArg Fin.val (congrFun h ⟨p,hp⟩)
  have hh := Fintype.card_le_of_injective c hi
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe] at hh
  exact hh.trans (Nat.pow_le_pow_right hm hf)

variable {b n D R H s i : ℕ}

theorem digit_large_count (hs : spans b n (fun _ => D)) (hd : 1 ≤ D)
    (hh : 1 ≤ H) (hr : D ≤ R^H) (hb : (bases b n).card ≤ s) :
    ((regularTimes b n D).filter (fun i => D*R^s < g i)).card ≤ H^s := by
  have hp : 0 < R := Nat.pos_of_ne_zero fun hv => by
    rw [hv,zero_pow (by omega : H ≠ 0)] at hr;omega
  apply vector_card hh hb (fun i p => blockDigit R p (g i))
  · intro i hi p h
    exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
      (base_small (mem_filter.mp hi).1 h hd hh hr)
  · intro i hi j hj he
    obtain ⟨hi,hg⟩ := mem_filter.mp hi
    have h₁ := (mem_sdiff.mp hi).1
    have h₂ := (mem_sdiff.mp (mem_filter.mp hj).1).1
    by_contra hn
    have ha := span_gcd hs hd h₁ h₂ hn
    have hv := digit_dvd (R:=R) (j:=j) h₁ he
    have hh := Nat.gcd_pos_of_pos_left (g j) (g_positive i)
    exact not_le_of_gt hg ((Nat.le_of_dvd (Nat.mul_pos hh period_pos) hv).trans
      (Nat.mul_le_mul ha (period_limit hp hb)))


theorem same_factors {j : ℕ} (hi : i ∈ events b n) (hj : j ∈ events b n)
    (he : ∀ p ∈ bases b n, (g i).factorization p = (g j).factorization p) :
    g i = g j := by
  have hh : ∀ p ∈ bases b n, blockDigit 1 p (g i) = blockDigit 1 p (g j) := by
    intro p hp;unfold blockDigit;rw [he p hp]
  have ha := digit_dvd (R:=1) (j:=j) hi hh
  have hc := digit_dvd (R:=1) (j:=i) hj (fun p hp => (hh p hp).symm)
  have hu : periodMass (bases b n) (fun _ => 1) = 1 := by
    simp [periodMass]
  rw [hu,mul_one] at ha hc
  exact Nat.dvd_antisymm (ha.trans (Nat.gcd_dvd_right _ _)) (hc.trans (Nat.gcd_dvd_right _ _))

theorem size_kinds (hd : 1 ≤ D) (hh : 1 ≤ H) (hr : D ≤ R^H)
    (hb : (bases b n).card ≤ s) :
    ((regularTimes b n D).image g).card ≤ (H*R)^s := by
  have hp : 0 < R := Nat.pos_of_ne_zero fun hv => by
    rw [hv,zero_pow (by omega : H ≠ 0)] at hr;omega
  apply vector_card (Nat.mul_pos hh hp) hb (fun i p => i.factorization p)
  · intro u hu p h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    have hv : radix R p ≤ R := Nat.log_lt_self p hp.ne'
    exact (base_small hi h hd hh hr).trans_le (Nat.mul_le_mul_left _ hv)
  · intro u hu v hv he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    exact same_factors (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 he

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

variable {b n D R H s p U : ℕ} {S : Finset ℕ}

theorem common_span (hs : spans b n (fun _ => D)) {i j : ℕ}
    (hi : i ∈ events b n) (hj : j ∈ events b n) (hp : 1 < p)
    (h₁ : p ∣ g i) (h₂ : p ∣ g j) : j ≤ i+D := by
  have hd := (Nat.minFac_dvd p).trans h₁
  have hv : p.minFac ∈ bases b n :=
    mem_biUnion.mpr ⟨i,hi,Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime hp.ne',hd,(g_positive i).ne'⟩⟩
  exact hs _ hv _ hi _ hj hd ((Nat.minFac_dvd p).trans h₂)

theorem weighted_span (hs : spans b n (fun _ => D)) (he : S ⊆ events b n)
    (hp : 1 < p) (hf : ∀ i ∈ S, p ∣ g i)
    (f : ℕ → ℕ) (hu : ∀ i ∈ S, f i ≤ p ∧ f i ≤ U) :
    ∑ i ∈ S, f i ≤ D+U := by
  have hh : ∑ i ∈ S, f i ≤ ∑ _i ∈ S, min p U :=
    sum_le_sum fun i hi => le_min (hu i hi).1 (hu i hi).2
  apply hh.trans
  rw [sum_const,smul_eq_mul]
  by_cases ht : S.card = 0
  · rw [ht,zero_mul];omega
  obtain ⟨i,hi,j,hj,_,hg⟩ := spread (R:=p) id (S:=S)
    (show S.card-1 < S.card by omega)
    (fun i hi j hj => spacing_dvd (hf i hi) (hf j hj))
  simp only [id_eq] at hg
  have := common_span hs (he hi) (he hj) hp (hf i hi) (hf j hj)
  have hm := Nat.mul_le_mul_left (S.card-1) (min_le_left p U)
  rw [show S.card=S.card-1+1 by omega,Nat.succ_mul]
  omega

theorem small_size_span (hs : spans b n (fun _ => D))
    (he : S ⊆ events b n) (hu : ∀ i ∈ S, g i ≤ U) :
    ∑ i ∈ S, g i ≤ (S.image g).card*(D+U) := by
  rw [←sum_fiberwise_of_maps_to (s:=S) (t:=S.image g) (g:=g)
    (fun i hi => mem_image_of_mem _ hi) g]
  refine le_trans (b:=∑ _p ∈ S.image g, (D+U)) ?_ ?_
  · apply sum_le_sum
    intro r hr
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
    exact weighted_span hs ((filter_subset _ _).trans he) (mem_events.mp (he hj)).2
      (fun i hi => dvd_of_eq (mem_filter.mp hi).2.symm) _
      (fun i hi => ⟨(mem_filter.mp hi).2.le,hu i (mem_filter.mp hi).1⟩)
  · rw [sum_const,smul_eq_mul]


def digitExceptions (b n D R s : ℕ) := singled b n (fun _ => D) ∪
  ((regularTimes b n D).filter (fun i => D*R^s < g i))

theorem digit_counts (hs : spans b n (fun _ => D)) (hd : 1 ≤ D)
    (hh : 1 ≤ H) (hr : D ≤ R^H) (hb : (bases b n).card ≤ s) :
    (digitExceptions b n D R s).card ≤ s+H^s ∧
    kept (digitExceptions b n D R s) b n ≤ (H*R)^s*(D+D*R^s) := by
  constructor
  · exact (card_union_le _ _).trans (Nat.add_le_add ((singled_card hs).trans hb)
      (digit_large_count hs hd hh hr hb))
  rw [kept_complement]
  let V := events b n \ digitExceptions b n D R s
  have hv : V ⊆ regularTimes b n D := by
    intro i hi
    obtain ⟨he,hf⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨he,fun hi' => hf (mem_union_left _ hi')⟩
  have hu (i) (hi : i ∈ V) : g i ≤ D*R^s := by
    by_contra! hg
    exact (mem_sdiff.mp hi).2 (mem_union_right _ (mem_filter.mpr ⟨hv hi,hg⟩))
  have ha := (card_le_card (image_mono (f:=g) hv)).trans (size_kinds hd hh hr hb)
  exact (small_size_span hs sdiff_subset hu).trans (Nat.mul_le_mul_right _ ha)

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Cycle

variable {b n D R H s i : ℕ} (h : Cycle b n)
include h

theorem wait_root (hi : i ∈ events b n) : gapTime b n i ≤ B b := by
  by_contra! hh
  have ht := Nat.mul_le_mul hh (Nat.le_trans hh (h.gap_control hi).1)
  exact (h.wait_product hi).not_ge (by rw [sq];exact ht)

theorem span_wait (hs : spans b n (fun _ => D)) :
    ∑ i ∈ events b n, gapTime b n i ≤ (bases b n).card*(D+B b) := by
  let f := fun i => (g i).minFac
  have hh (i) (hi : i ∈ events b n) : f i ∈ bases b n := by
    have hp := Nat.minFac_prime (mem_events.mp hi).2.ne'
    exact mem_biUnion.mpr ⟨i,hi,Nat.mem_primeFactors.mpr
      ⟨hp,Nat.minFac_dvd _,(g_positive i).ne'⟩⟩
  rw [←sum_fiberwise_of_maps_to (s:=events b n) (t:=bases b n) (g:=f) hh (gapTime b n)]
  refine le_trans (b:=∑ _p ∈ bases b n, (D+B b)) ?_ (by rw [sum_const,smul_eq_mul])
  apply sum_le_sum
  intro p hp
  apply weighted_span hs (filter_subset _ _) (bases_prime hp).1.one_lt
  · intro i hi
    rw [←(mem_filter.mp hi).2]
    exact Nat.minFac_dvd _
  · intro i hi
    obtain ⟨he,hf⟩ := mem_filter.mp hi
    rw [←hf]
    exact ⟨h.wait_minFac he,h.wait_root he⟩

theorem time_by_span (hc : ¬(X n).Prime) (hs : spans b n (fun _ => D))
    (hb : (bases b n).card ≤ s) : T b n ≤ s*(D+B b)+B b := by
  have hu := (h.span_wait hs).trans (Nat.mul_le_mul_right _ hb)
  have hh := h.final_post hc
  have hv := h.previous_value h.lt le_rfl
  rw [h.stop] at hv
  have ht := waits_full h.lt
  unfold T
  omega

theorem digit_drop (hc : ¬(X n).Prime) (hs : spans b n (fun _ => D)) (hd : 1 ≤ D)
    (hh : 1 ≤ H) (hr : D ≤ R^H) (hb : (bases b n).card ≤ s) :
    X b < 2^(5*(max (s+H^s).sqrt 2+1)+1) *
      (20+11*(s*(D+B b)+B b)+(H*R)^s*(D+D*R^s)) := by
  obtain ⟨hu,hv⟩ := digit_counts hs hd hh hr hb
  apply (h.precise_drop (digitExceptions b n D R s)).trans_le
  have hh := Nat.sqrt_le_sqrt hu
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
    (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 11 (h.time_by_span hc hs hb)) _) hv)

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def spanFactor (s H : ℕ) := 2^(5*(max (s+H^s).sqrt 2+1)+1) * (32*(s+1)+2*H^s)

variable {D R H s m b n : ℕ}

theorem span_factor_pos (s H : ℕ) : 0 < spanFactor s H := by unfold spanFactor;positivity

theorem span_main_term (B s H : ℕ) (hd : 1 ≤ D) (hr : 1 ≤ R) :
    20+11*(s*(D+B)+B)+(H*R)^s*(D+D*R^s) ≤
       (32*(s+1)+2*H^s)*(D*R^(2*s)+B) := by
  have h2 : 1 ≤ R^(2*s) := Nat.one_le_pow _ _ hr
  have hv := Nat.le_mul_of_pos_right D h2
  have ht : D*R^s ≤ D*R^(2*s) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hr (by omega))
  have hh : (H*R)^s*(D+D*R^s) ≤ 2*H^s*(D*R^(2*s)) := by
    rw [two_mul s,pow_add] at ht ⊢
    rw [mul_pow]
    linarith only [Nat.mul_le_mul_left (H^s) ht]
  linarith only [hd,hv,Nat.mul_le_mul_left s hv,hh,Nat.zero_le (H^s*B),
    Nat.zero_le B,Nat.zero_le (s*B),Nat.zero_le (s*D)]

theorem no_root {A W : ℕ} (ha : 1 ≤ A) (hw : 1 ≤ W) (hb : B b ^ 2 ≤ 12*X b)
    (he : X b < A * (W + B b)) : X b < 48*A^2*W := by
  rcases le_total (B b) W with h|h
  · have hx : 2*A ≤ 48*A^2 := by nlinarith
    linarith only [he,Nat.mul_le_mul_left A h,Nat.mul_le_mul_right W hx]
  have hh : X b < 2*A*B b := by linarith only [he,Nat.mul_le_mul_left A h]
  have ht := Nat.pow_lt_pow_left hh (by decide : 2 ≠ 0)
  apply Nat.lt_of_mul_lt_mul_right (a:=X b)
  linarith only [ht,Nat.mul_le_mul_left (4*A^2) hb,
    Nat.le_mul_of_pos_right (48*A^2*X b) hw]


theorem choose_cap (hd : 1 ≤ D) (hh : 1 ≤ H) :
    ∃ R : ℕ, 1 ≤ R ∧ D ≤ R^H ∧ R^H ≤ 2^H * D := by
  have hv : ∃ r : ℕ, D ≤ r^H := ⟨D,Nat.le_self_pow (by omega) _⟩
  let R := Nat.find hv
  have hr : D ≤ R^H := Nat.find_spec hv
  have hs : 1 ≤ R := by
    by_contra! ha
    rw [show R=0 by omega,zero_pow (by omega : H≠0)] at hr;omega
  refine ⟨R,hs,hr,?_⟩
  by_cases hu : R=1
  · rw [hu,one_pow]
    exact Nat.mul_pos (by positivity) hd
  have he : (R-1)^H < D := not_le.mp (Nat.find_min hv (show R-1<R by omega))
  apply (Nat.pow_le_pow_left (show R ≤ 2*(R-1) by omega) H).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ he.le

namespace Cycle
variable (h : Cycle b n)
include h

theorem exponent_limit (hc : ¬(X n).Prime) (hs : spans b n (fun _ => D)) (hd : 1 ≤ D)
    (hh : 1 ≤ H) (hr : D ≤ R^H) (hb : (bases b n).card ≤ s) :
    X b < 48*(spanFactor s H)^2*(D*R^(2*s)) := by
  have hu : 1 ≤ R := by
    by_contra! ht
    rw [show R=0 by omega,zero_pow (by omega : H≠0)] at hr;omega
  apply no_root (span_factor_pos s H) (Nat.mul_pos hd (by positivity))
  · have := h.pos
    rw [sq];apply (Nat.sqrt_le _).trans
    unfold X;omega
  apply (h.digit_drop hc hs hd hh hr hb).trans_le
  rw [spanFactor,mul_assoc]
  exact Nat.mul_le_mul_left _ (span_main_term _ _ _ hd hu)


theorem support_span (hc : ¬(X n).Prime) (hs : spans b n (fun _ => D))
    (hd : 1 ≤ D) (hb : (bases b n).card ≤ s) (hm : 1 ≤ m) :
    let H := (2*s+1)*m
    (X b)^m < (48*(spanFactor s H)^2)^m*2^H*D^(m+1) := by
  intro H
  have hh : 1 ≤ H := Nat.mul_pos (by omega : 0 < 2*s+1) hm
  obtain ⟨R,hp,hr,ht⟩ := choose_cap hd hh
  have hv := h.exponent_limit hc hs hd hh hr hb
  have hg : R^(2*s*m) ≤ 2^H * D :=
    (Nat.pow_le_pow_right hp (Nat.mul_le_mul_right _ (Nat.le_succ _))).trans ht
  apply (Nat.pow_lt_pow_left hv (by omega : m ≠ 0)).trans_le
  rw [mul_pow,mul_pow D,←pow_mul R]
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left (D^m) hg)).trans
  rw [pow_succ D]
  exact le_of_eq (by ring)

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c r s t w : ℕ} {l : List ℕ}

theorem first_odd (h : Word c (r::l)) : ¬2 ∣ r := by
  cases h with
  | link _ _ _ hp _ =>
    intro hd
    exact (by decide : ¬ Nat.Coprime 2 10) (hp.of_dvd_left hd)

theorem congruent_two (h : Word c (r::s::t::l)) (hr : w ∣ r) (ht : w ∣ t) :
    w ∣ s-2 := by
  cases h with
  | link hx hc hd hp hw =>
    cases hw with
    | link hs _ _ _ hv =>
      cases hv with
      | link _ _ hdiv _ _ =>
        have h1 := Nat.dvd_sub (ht.trans hdiv) (hr.trans hd)
        have h2 := Nat.dvd_sub h1 (dvd_mul_of_dvd_right hr 10)
        rw [show c+10*(r-1)+10*(s-1)-10-(c-10)-10*r=10*(s-2) by omega] at h2
        exact (hp.of_dvd_left hr).dvd_of_dvd_mul_left h2

theorem clock_three (ht : timely w (r::s::t::l) = true) :
    Nat.gcd r t ≤ r.minFac + s.minFac := by
  have hh : ∀ a b, cap a b ≤ b.minFac := by
    intro a b
    unfold cap
    dsimp only
    split <;> omega
  rw [timely,Bool.and_eq_true,enough,Bool.and_eq_true,enough,Bool.and_eq_true,
    decide_eq_true_eq,decide_eq_true_eq] at ht
  exact ht.1.2.1.trans (Nat.add_le_add (hh _ _) (hh _ _))


theorem skip_gap {x y z : ℕ} (hx : 1 < x) (hy : x < y) (hz : y < z)
    (ho : ¬2 ∣ x) (hyo : ¬2 ∣ y) (hzo : ¬2 ∣ z)
    (hd : x ∣ z) (he : x ∣ y-2) : x+y < z := by
  have hh := (show Nat.Prime 2 by decide).coprime_iff_not_dvd.mpr ho
  have hm := hh.mul_dvd_of_dvd_of_dvd (show 2 ∣ z-(y-2) by omega) (Nat.dvd_sub hd he)
  have := Nat.le_of_dvd (show 0 < z-(y-2) by omega) hm
  omega

theorem small_dvd {x y : ℕ} (hx : 1 < x) (hy : x ≤ y) (hc : x ∣ y ∨ y ∣ x) : x ∣ y := by
  rcases hc with h|h
  · exact h
  rw [le_antisymm hy (Nat.le_of_dvd (by omega) h)]

theorem clock_next (ht : timely w (r::l) = true) : timely r l = true := by
  rw [timely,Bool.and_eq_true] at ht
  exact ht.2

end ZeroSpacing.Word

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word

theorem one_side {x y r s t : ℕ}
    (hx : 1 < x) (hy : 1 < y) 
    (ho : ¬2 ∣ x) (hyo : ¬2 ∣ y) (hro : ¬2 ∣ r)
    (hv : min x r < y) (hu : min y s < r) (hh : min r t < s)
    (hxr : x ∣ r ∨ r ∣ x) (hys : y ∣ s ∨ s ∣ y)
    (hd : x ∣ r → x ∣ y-2) (hrt : r ∣ t)
    (h : r ≤ t) (hc : x ∣ r → x ∣ t → Nat.gcd r t ≤ x + s.minFac) :
    False := by
  have hx' := small_dvd hx (by omega) hxr
  have hy' := small_dvd hy (by omega) hys
  have hg := skip_gap hx (by omega : x < y) (by omega : y < r) ho hyo hro hx' (hd hx')
  specialize hc hx' (hx'.trans hrt)
  rw [Nat.gcd_eq_left hrt] at hc
  have := Nat.minFac_le_of_dvd hy hy'
  omega


variable {c x y r s t u v w : ℕ} {l : List ℕ}

theorem no_seven (h : Word c (x::y::r::s::t::u::v::l))
    (ht : timely w (x::y::r::s::t::u::v::l) = true)
    (hc : comparable (x::y::r::s::t::u::v::l)) : False := by
  simp only [comparable] at hc
  obtain ⟨ha,hb,hd,he,hf,_⟩ := hc
  have h1 := h.next
  have h2 := h1.next
  have h3 := h2.next
  have h4 := h3.next
  have h5 := h4.next
  have h6 := h5.next
  have hh := clock_three (clock_next (clock_next ht))
  rcases le_total r t with hrt|htr
  · exact one_side h.first h1.first h.first_odd h1.first_odd h2.first_odd
      (h.valley ha) (h1.valley hb) (h2.valley hd) ha hb
      (h.congruent_two (dvd_refl _)) (small_dvd h2.first hrt hd) hrt
      (fun hxr _ => hh.trans (Nat.add_le_add_right (Nat.minFac_le_of_dvd h.first hxr) _))
  · rw [Nat.gcd_comm] at hh
    exact one_side h6.first h5.first h6.first_odd h5.first_odd h4.first_odd
      (by rw [min_comm]; exact h4.valley hf) (by rw [min_comm]; exact h3.valley he)
      (by rw [min_comm]; exact h2.valley hd) hf.symm he.symm
      (fun hd => h4.congruent_two hd (dvd_refl _)) (small_dvd h4.first htr hd.symm) htr
      (fun _ hvr => hh.trans (Nat.add_le_add_right (Nat.minFac_le_of_dvd h6.first hvr) _))

theorem six (h : Word c l) (ht : timely w l = true) (hc : comparable l) : l.length ≤ 6 := by
  match l with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] => simp
  | _::_::_::_::_::_::_::_ => exact (h.no_seven ht hc).elim

end ZeroSpacing.Word

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def usesPrimes (S : Finset ℕ) (x : ℕ) := ∀ p, Nat.Prime p → p ∣ x → p ∈ S

namespace Word
variable {c r s t : ℕ} {l : List ℕ} {S : Finset ℕ}

theorem erase_middle (h : r.Coprime s) (hr : usesPrimes S r) :
    usesPrimes (S.erase s.minFac) r := by
  intro p hp hd
  refine mem_erase.mpr ⟨?_,hr p hp hd⟩
  rintro rfl
  have := h.of_dvd_left hd
  exact hp.coprime_iff_not_dvd.mp this (Nat.minFac_dvd _)

theorem small_alphabet (h : Word c (r::s::t::l)) (hS : S.card ≤ 2)
    (hr : usesPrimes S r) (hs : usesPrimes S s) (ht : usesPrimes S t) :
    r ∣ t ∨ t ∣ r := by
  have h₁ := h.first
  have h₂ := h.next.first
  have h₃ := h.next.next.first
  have hm := erase_middle h.coprime hr
  have hn := erase_middle h.next.coprime.symm ht
  have hh := hs _ (Nat.minFac_prime h₂.ne') (Nat.minFac_dvd _)
  have hc : (S.erase s.minFac).card ≤ 1 := by rw [card_erase_of_mem hh];omega
  have hu {x : ℕ} (hx : 1 < x) (hw : usesPrimes (S.erase s.minFac) x) :
      x = r.minFac ^ x.primeFactorsList.length :=
    Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (fun hp hd =>
      card_le_one.mp hc _ (hw _ hp hd) _ (hm _ (Nat.minFac_prime h₁.ne') (Nat.minFac_dvd _)))
  have aux {i j p : ℕ} (h : r = p ^ i) (he : t = p ^ j) : r ∣ t ∨ t ∣ r := by
    rw [h,he]
    exact (le_total _ _).imp (pow_dvd_pow _) (pow_dvd_pow _)
  exact aux (hu h₁ hm) (hu h₃ hn)

theorem two_comparable (h : Word c l) (hs : S.card ≤ 2)
    (ha : ∀ r ∈ l, usesPrimes S r) : comparable l := by
  induction l generalizing c with
  | nil => trivial
  | cons r l ih =>
    cases l with
    | nil => trivial
    | cons s l =>
      cases l with
      | nil => trivial
      | cons t l =>
        rw [comparable]
        exact ⟨h.small_alphabet hs (ha _ (by simp)) (ha s (by simp)) (ha t (by simp)),
          ih h.next (fun x hx => ha _ (List.mem_cons_of_mem _ hx))⟩
end Word

theorem Cycle.two_primes {b n : ℕ} (h : Cycle b n) {S : Finset ℕ}
    (hs : S.card ≤ 2) : shortRuns b n (usesPrimes S) 7 := by
  intro u t hu hut ht hf
  obtain ⟨l,hl,he⟩ := h.record hu hut ht
  have hw := h.record_word hl hu ht
  have hc : Word.comparable l := by
    apply hw.two_comparable hs
    intro r hr
    obtain ⟨i,hui,hit,hg,rfl⟩ := hl.mem hr
    exact hf _ hui hit hg
  have := hw.six (h.passes_timing hl hu ht (one_dvd _)) hc
  omega

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Trio
variable {S : Finset ℕ} {p r x y c t z v : ℕ} {l w u : List ℕ}

abbrev L : ℕ := 2^21
abbrev H : ℕ := 2^25
abbrev U : ℕ := 2^75

structure Frame (S : Finset ℕ) (r : ℕ) : Prop where
  top : r.Prime
  big : 2^153 ≤ r
  few : S.card ≤ 2
  good : ∀ p ∈ S, Nat.Prime p ∧ p < r

def moduli (S : Finset ℕ) (t : ℕ) := S.image fun p => p^(Nat.log p t+1)
def low (S : Finset ℕ) (t x : ℕ) := ∀ d ∈ moduli S t, ¬d ∣ x

namespace Frame
variable (f : Frame S r)
include f

theorem power_info {d : ℕ} (hd : d ∈ moduli S t) :
    t < d ∧ Nat.Coprime r d := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
  obtain ⟨h₁,h₂⟩ := f.good p hp
  exact ⟨Nat.lt_pow_succ_log_self h₁.one_lt _,
    (f.top.coprime_iff_not_dvd.mpr (fun h => h₂.not_ge (Nat.le_of_dvd h₁.pos h))).pow_right _⟩

theorem limited_dvd (hx : 1 < x) (hs : usesPrimes S x) (hl : low S t x) :
    x ∣ periodMass S (fun _ => t) := by
  have hp : 0 < periodMass S (fun _ => t) := by
    exact prod_pos (fun p hp => pow_pos (f.good p hp).1.pos _)
  apply (Nat.factorization_le_iff_dvd (by omega) hp.ne').mp
  apply Finsupp.le_def.mpr
  intro p
  by_cases h : p ∈ S
  · have hd : p^(Nat.log p t) ∣ periodMass S (fun _ => t) :=
      dvd_prod_of_mem (fun q => q^(Nat.log q t)) h
    have hv := (Nat.factorization_le_iff_dvd (pow_ne_zero _ (f.good p h).1.ne_zero) hp.ne').mpr hd
    refine le_trans ?_ (Finsupp.le_def.mp hv p)
    rw [Nat.factorization_pow_self (f.good p h).1]
    by_contra! hh
    exact hl _ (mem_image_of_mem _ h) ((pow_dvd_pow p hh).trans (Nat.ordProj_dvd x p))
  by_cases h' : p.Prime
  · rw [Nat.factorization_eq_zero_of_not_dvd (fun hd => h (hs _ h' hd))];omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ h'];omega


theorem mass_info (ht : 0 < t) :
    0 < periodMass S (fun _ => t) ∧ periodMass S (fun _ => t) ≤ t^2 := by
  refine ⟨prod_pos (fun p hp => pow_pos (f.good p hp).1.pos _),?_⟩
  apply le_trans (b:=∏ _p ∈ S, t)
  · exact prod_le_prod' fun p _ => Nat.pow_log_le_self p ht.ne'
  · rw [prod_const];exact Nat.pow_le_pow_right ht f.few

theorem low_bound (hx : 1 < x) (hs : usesPrimes S x) (hl : low S U x) : x ≤ U^2 :=
  (Nat.le_of_dvd (f.mass_info (show 0 < U by decide)).1 (f.limited_dvd hx hs hl)).trans
    (f.mass_info (show 0 < U by decide)).2

theorem other (hs : usesPrimes S x) : ¬r ∣ x := by
  intro hd
  exact lt_irrefl r (f.good _ (hs r f.top hd)).2

end Frame

def smallSteps (S : Finset ℕ) := insert 0 ((S ×ˢ range 76).image (fun a => a.1^a.2 - 1))
def offsets (S : Finset ℕ) :=
  (smallSteps S ×ˢ smallSteps S).image (fun a => a.1 + a.2)
def codes (S : Finset ℕ) := (moduli S U ×ˢ offsets S) ×ˢ (univ : Finset Bool)

theorem Frame.code_count (f : Frame S r) : (codes S).card ≤ 4*153^2 := by
  have hm : (moduli S U).card ≤ 2 := card_image_le.trans f.few
  have hh : (smallSteps S).card ≤ 153 := by
    apply (card_insert_le _ _).trans
    apply (Nat.add_le_add_right card_image_le 1).trans
    rw [card_product,card_range]
    have := f.few
    omega
  have hd : (offsets S).card ≤ 153^2 := by
    apply card_image_le.trans
    rw [card_product,sq];exact Nat.mul_le_mul hh hh
  unfold codes
  rw [card_product,card_product,card_univ,Fintype.card_bool]
  exact (Nat.mul_le_mul_right 2 (Nat.mul_le_mul hm hd)).trans (by decide)

end ZeroSpacing.Trio

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Trio
variable {S : Finset ℕ} {p r x y c t z v : ℕ} {l w u : List ℕ}

abbrev Code := (ℕ × ℕ) × Bool

def stamp (r : ℕ) (k : Code) (x : ℕ) : Prop :=
  k.1.1 ∣ x ∧ (if k.2 then x+10 ≡ 10*k.1.2 [MOD r] else x+10*k.1.2 ≡ 10 [MOD r])

theorem Frame.separation (f : Frame S r) {k : Code} (hk : k ∈ codes S)
    (hx : stamp r k x) (hy : stamp r k y) (hxy : x < y) : U*r < y-x := by
  obtain ⟨⟨a,d⟩,b⟩ := k
  have hm := (mem_product.mp (mem_product.mp hk).1).1
  have he : x ≡ y [MOD r] := by
    unfold stamp at hx hy
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at hx hy
    · exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (hx.2.trans hy.2.symm)
    · exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (hx.2.trans hy.2.symm)
  have hr := (Nat.modEq_iff_dvd' hxy.le).mp he
  obtain ⟨ha,hc⟩ := f.power_info hm
  rw [mul_comm]
  exact (Nat.mul_lt_mul_of_pos_left ha f.top.pos).trans_le
    (Nat.le_of_dvd (Nat.sub_pos_of_lt hxy)
      (hc.mul_dvd_of_dvd_of_dvd hr (Nat.dvd_sub hy.1 hx.1)))

theorem distance_cat (l w : List ℕ) : distance (l++w) = distance l+distance w := by
  simp [distance]

theorem timely_after (ht : timely t (l++w) = true) : ∃ t', timely t' w = true := by
  induction l generalizing t with
  | nil => exact ⟨_,ht⟩
  | cons x l ih => exact ih (Word.clock_next (r:=x) ht)


def letters (S : Finset ℕ) (r : ℕ) (l : List ℕ) :=
  ∀ x ∈ l, usesPrimes (insert r S) x

def stampRule (S : Finset ℕ) (r : ℕ) :=
  ∀ {c t : ℕ} {l : List ℕ}, Word c l → timely t l = true → letters S r l → 14 ≤ l.length →
    ∃ k ∈ codes S, ∃ x, c ≤ x ∧ x < c+10*distance (l.take 14) ∧ stamp r k x

theorem Frame.stamp_length (f : Frame S r) (hs : stampRule S r)
    (h : Word c l) (ht : timely t l = true) (ha : letters S r l)
    (hd : 10*distance l ≤ U*r) (E : Finset Code)
    (he : ∀ k ∈ codes S, ∀ x, c ≤ x → x < c+10*distance l → stamp r k x → k ∈ E) :
    l.length < 14*(E.card+1) := by
  induction hn : E.card using Nat.strong_induction_on generalizing E l c t with
  | h n ih =>
    by_cases hh : 14 ≤ l.length
    · obtain ⟨k,hk,x,hx,hx',hv⟩ := hs h ht ha hh
      have hd' : distance (l.take 14) + distance (l.drop 14) = distance l := by
        rw [←distance_cat,List.take_append_drop]
      have hm := he k hk x hx (by omega) hv
      have hcard := card_erase_add_one hm
      obtain ⟨t',ht'⟩ := timely_after (l:=l.take 14) (w:=l.drop 14) (t:=t)
        (by rwa [List.take_append_drop])
      have hh' := ih _ (by omega : (E.erase k).card < n) (h.cut 14).2 ht'
        (fun y hy => ha _ (List.drop_subset _ _ hy)) (by omega) (E.erase k) (by
          intro k' hk' y hy hy' hv'
          refine mem_erase.mpr ⟨?_,he k' hk' y (by omega) (by omega) hv'⟩
          rintro rfl
          have := f.separation hk hv hv' (by omega)
          omega) rfl
      rw [List.length_drop] at hh'
      omega
    · omega

end ZeroSpacing.Trio

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Trio
variable {S : Finset ℕ} {p r x y c t z v : ℕ} {l w u : List ℕ}

theorem enough_part (he : enough r x y (l++w) = true) : enough r x y l = true := by
  induction l generalizing x y with
  | nil => rfl
  | cons z l ih =>
    rw [List.cons_append,enough,Bool.and_eq_true] at he
    rw [enough,Bool.and_eq_true]
    exact ⟨he.1,ih he.2⟩

theorem timely_part (ht : timely t (l++w) = true) : timely t l = true := by
  induction l generalizing t with
  | nil => rfl
  | cons z l ih =>
    rw [List.cons_append,timely,Bool.and_eq_true] at ht
    rw [timely,Bool.and_eq_true]
    exact ⟨enough_part ht.1,ih ht.2⟩

theorem first_cut {P : ℕ → Prop} (h : ∃ x ∈ l, P x) :
    ∃ u x w, l=u++x::w ∧ P x ∧ ∀ y ∈ u, ¬P y := by
  induction l with
  | nil => simp at h
  | cons z l ih =>
    by_cases hz : P z
    · exact ⟨[],z,l,rfl,hz,by simp⟩
    obtain ⟨u,x,w,rfl,hx,hu⟩ := ih (by simpa [hz] using h)
    exact ⟨z::u,x,w,rfl,hx,by simpa using And.intro hz hu⟩

theorem near_cut {P : ℕ → Prop} (h : ∃ x ∈ l, P x) (hl : l.length ≤ 6) :
    ∃ u x w, l=u++x::w ∧ P x ∧
      (u.length ≤ 2 ∧ (∀ y ∈ u, ¬P y) ∨ w.length ≤ 2 ∧ (∀ y ∈ w, ¬P y)) := by
  obtain ⟨a,z,b,he,hz,_⟩ := first_cut h
  have h1 := congrArg List.length he
  simp only [List.length_append,List.length_cons] at h1
  by_cases hb : b.length ≤ 2
  · obtain ⟨w,x,u,hf,hx,hw⟩ := first_cut (P:=P) (l:=l.reverse) (by simpa)
    have hg := congrArg List.reverse hf
    simp at hg
    refine ⟨u.reverse,x,w.reverse,by simpa [List.append_assoc] using hg,hx,
      Or.inr ⟨?_,by simpa using hw⟩⟩
    rw [List.length_reverse]
    by_contra! hn
    have hm : z ∈ w := by
      have he' : b.reverse ++ z::a.reverse = w++x::u := by simpa [he] using hf
      have hh := congrArg (List.take (b.length+1)) he'
      have : z ∈ (b.reverse ++ z::a.reverse).take (b.length+1) := by
        rw [List.take_append]; simp
      rw [hh,List.take_append_of_le_length (by omega)] at this
      exact List.take_subset _ _ this
    exact hw _ hm hz
  · obtain ⟨u,x,w,hf,hx,hu⟩ := first_cut h
    refine ⟨u,x,w,hf,hx,Or.inl ⟨?_,hu⟩⟩
    by_contra! hn
    have hsub : z ∈ u := by
      rw [hf] at he
      have hh := congrArg (List.take (a.length+1)) he
      have : z ∈ (a ++ z::b).take (a.length+1) := by rw [List.take_append]; simp
      rw [←hh,List.take_append_of_le_length (by omega)] at this
      exact List.take_subset _ _ this
    exact hu _ hsub hz


theorem no_r {x : ℕ} (hf : usesPrimes (insert r S) x) (hn : ¬r ∣ x) : usesPrimes S x := by
  intro p hp hd
  rcases mem_insert.mp (hf p hp hd) with rfl|ha
  · exact (hn hd).elim
  exact ha

theorem Frame.find_r (f : Frame S r) (h : Word c l) (ht : timely t l = true)
    (ha : letters S r l) (hl : 7 ≤ l.length) :
    ∃ u x w, l=u++x::w ∧ r ∣ x ∧ u.length ≤ 6 ∧ ∀ y ∈ u, usesPrimes S y := by
  have hq : ∃ x ∈ l, r ∣ x := by
    by_contra! hh
    have hv := h.six ht (h.two_comparable f.few (fun y hy => no_r (ha _ hy) (hh _ hy)))
    omega
  obtain ⟨u,x,w,rfl,hx,hu⟩ := first_cut hq
  have hb : ∀ y ∈ u, usesPrimes S y := fun y hy =>
    no_r (ha y (List.mem_append_left _ hy)) (hu _ hy)
  exact ⟨_,_,_,rfl,hx,h.split.1.six (timely_part ht) (h.split.1.two_comparable f.few hb),hb⟩

end ZeroSpacing.Trio

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Trio
variable {S : Finset ℕ} {p r x y c t z v : ℕ} {l w u : List ℕ}


theorem nearby (h : Word c l) (hl : 2 ≤ l.length) (hx : x ∈ l) :
    1 < x ∧ ∃ y ∈ l, 1 < y ∧ x.Coprime y := by
  induction l generalizing c with
  | nil => simp at hx
  | cons z l ih =>
    cases l with
    | nil => simp at hl
    | cons y l =>
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨h.first,y,by simp,h.next.first,h.coprime⟩
      by_cases hh : x = y
      · subst y
        exact ⟨h.next.first,z,by simp,h.first,h.coprime.symm⟩
      have ht : 2 ≤ (y::l).length := by cases l <;> simp_all
      obtain ⟨hp,u,hu,hg,hc⟩ := ih h.next ht hx
      exact ⟨hp,u,List.mem_cons_of_mem _ hu,hg,hc⟩

theorem Frame.pure (f : Frame S r) (hx : 1 < x) (hy : 1 < y)
    (hs : usesPrimes S x) (ht : usesPrimes S y) (hc : x.Coprime y) :
    ∃ p ∈ S, ∃ i, x=p^i := by
  have hh := ht _ (Nat.minFac_prime hy.ne') (Nat.minFac_dvd _)
  have hv : (S.erase y.minFac).card ≤ 1 := by
    rw [card_erase_of_mem hh];have := f.few;omega
  have hm := Word.erase_middle hc hs
  have hn := hm _ (Nat.minFac_prime hx.ne') (Nat.minFac_dvd _)
  exact ⟨_,(mem_erase.mp hn).2,_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    (fun hp hd => card_le_one.mp hv _ (hm _ hp hd) _ hn)⟩

theorem Frame.small_step (f : Frame S r) (h : Word c l) (hl : 2 ≤ l.length)
    (hs : ∀ z ∈ l, usesPrimes S z) (hx : x ∈ l) (ha : low S U x) :
    x-1 ∈ smallSteps S := by
  obtain ⟨hu,y,hy,hy',hc⟩ := nearby h hl hx
  obtain ⟨p,hp,i,rfl⟩ := f.pure hu hy' (hs _ hx) (hs _ hy) hc
  have hh : i ≤ Nat.log p U := by
    by_contra! ht
    exact ha _ (mem_image_of_mem _ hp) (pow_dvd_pow _ ht)
  have hi : i < 76 := by
    by_contra! hge
    have hh' := (Nat.pow_le_pow_right (f.good _ hp).1.pos hh).trans
      (Nat.pow_log_le_self p (show U ≠ 0 by decide))
    exact (by decide : ¬ 2^76 ≤ U) ((Nat.pow_le_pow_left (f.good _ hp).1.two_le _).trans
      ((Nat.pow_le_pow_right (f.good _ hp).1.pos hge).trans hh'))
  exact mem_insert_of_mem (mem_image.mpr ⟨(p,i),mem_product.mpr ⟨hp,mem_range.mpr hi⟩,rfl⟩)


theorem Frame.offset (f : Frame S r) (h : Word c l) (hs : ∀ z ∈ l, usesPrimes S z)
    (hu : u ⊆ l) (hl : u.length < l.length) (hv : u.length ≤ 2)
    (ha : ∀ x ∈ u, low S U x) : distance u ∈ offsets S := by
  have h0 : 0 ∈ smallSteps S := mem_insert_self _ _
  cases u with
  | nil => exact mem_image.mpr ⟨(0,0),mem_product.mpr ⟨h0,h0⟩,rfl⟩
  | cons x u =>
    have ht : 2 ≤ l.length := by rw [List.length_cons] at hl;omega
    have hh (z) (hz : z ∈ x::u) := f.small_step h ht hs (hu hz) (ha _ hz)
    cases u with
    | nil =>
      exact mem_image.mpr ⟨(x-1,0),mem_product.mpr ⟨hh x (by simp),h0⟩,by simp⟩
    | cons y u =>
      cases u with
      | nil => exact mem_image.mpr ⟨(x-1,y-1),
          mem_product.mpr ⟨hh x (by simp),hh y (by simp)⟩,by simp⟩
      | cons z u => simp at hv

theorem Frame.large_letter (f : Frame S r) (h : Word c l) (hl : l.length ≤ 6)
    (hs : ∀ z ∈ l, usesPrimes S z) (hc : r ∣ c) (hd : r ∣ c+10*distance l-10)
    (ht : 10 ≤ c) (hp : r.Coprime 10) :
    ∃ x ∈ l, ¬low S U x := by
  have hv : r < distance l := by
    by_cases h0 : distance l = 0
    · rw [h0,mul_zero,add_zero] at hd
      have h1 := Nat.dvd_sub hc hd
      rw [show c-(c-10)=10 by omega] at h1
      exact (f.top.ne_one (hp.eq_one_of_dvd h1)).elim
    have h1 := Nat.dvd_sub hd hc
    rw [show c+10*distance l-10-c=10*(distance l-1) by omega] at h1
    exact lt_of_le_of_lt (Nat.le_of_dvd (by have := h.not_one;omega : 0 < distance l-1)
      (hp.dvd_of_dvd_mul_left h1)) (by omega)
  by_contra! hh
  have hu : ∀ x ∈ l, 1 < x := by
    intro x hx
    obtain ⟨a,b,he⟩ := List.append_of_mem hx
    rw [he] at h
    exact h.split.2.first
  have hm := Word.distance_size (l:=l) (fun x hx => f.low_bound (hu _ hx) (hs _ hx) (hh _ hx))
  have ht' : 2^153 ≤ 6*U^2 := f.big.trans
    (hv.le.trans (hm.trans (Nat.mul_le_mul_right _ hl)))
  exact absurd ht' (by decide)

end ZeroSpacing.Trio

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Trio
variable {S : Finset ℕ} {p r x y c t z v : ℕ} {l w u : List ℕ}


theorem incoming (h : Word c (x::l)) :
    10 ≤ c ∧ x ∣ c-10 ∧ x.Coprime 10 ∧ x ∣ c+10*(x-1) := by
  cases h with
  | link hx hc hd hp _ =>
    refine ⟨hc,hd,hp,?_⟩
    rw [show c+10*(x-1)=(c-10)+10*x by omega]
    exact dvd_add hd (dvd_mul_left _ _)

theorem Frame.mark (f : Frame S r) (h : Word c l) (hl : l.length ≤ 6)
    (hs : ∀ z ∈ l, usesPrimes S z) (hc : r ∣ c) (hd : r ∣ c+10*distance l-10)
    (ht : 10 ≤ c) (hp : r.Coprime 10) :
    ∃ k ∈ codes S, ∃ x, c-10 ≤ x ∧ x ≤ c+10*distance l ∧ stamp r k x := by
  obtain ⟨u,z,w,rfl,hz,hh⟩ := near_cut (f.large_letter h hl hs hc hd ht hp) hl
  unfold low at hz
  push Not at hz
  obtain ⟨q,hq,hqz⟩ := hz
  have hv := incoming h.split.2
  rw [distance_cat,distance_cons] at hd ⊢
  rcases hh with ⟨hu,ha⟩ | ⟨hw,hb⟩
  · have he := f.offset h hs (List.subset_append_left u _) (by simp) hu (by simpa using ha)
    refine ⟨((q,distance u),true),mem_product.mpr ⟨mem_product.mpr ⟨hq,he⟩,mem_univ _⟩,
      c+10*distance u-10,by omega,by omega,hqz.trans hv.2.1,?_⟩
    change c+10*distance u-10+10 ≡ 10*distance u [MOD r]
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' (by omega),show c+10*distance u-10+10-10*distance u=c by omega]
    exact hc
  · have he := f.offset (u:=w) h hs (by intro a ha;simp [ha]) (by simp;omega) hw (by simpa using hb)
    refine ⟨((q,distance w),false),mem_product.mpr ⟨mem_product.mpr ⟨hq,he⟩,mem_univ _⟩,
      c+10*distance u+10*(z-1),by omega,by omega,hqz.trans hv.2.2.2,?_⟩
    change c+10*distance u+10*(z-1)+10*distance w ≡ 10 [MOD r]
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' (by omega)]
    rwa [show c+10*distance u+10*(z-1)+10*distance w-10 =
      c+10*(distance u+(z-1+distance w))-10 by omega]


theorem Frame.fourteen (f : Frame S r) (h : Word c l) (ht : timely t l = true)
    (ha : letters S r l) (hl : 14 ≤ l.length) :
    ∃ k ∈ codes S, ∃ x, c ≤ x ∧ x < c+10*distance l ∧ stamp r k x := by
  obtain ⟨a,x,b,rfl,hx,ha',_⟩ := f.find_r h ht ha (by omega)
  have hw := h.split.2
  obtain ⟨t',ht'⟩ := timely_after ht
  have hv : 7 ≤ b.length := by simp only [List.length_append,List.length_cons] at hl;omega
  obtain ⟨w,y,d,rfl,hy,hw',hs⟩ := f.find_r hw.next (Word.clock_next ht')
    (fun z hz => ha z (by simp [hz])) hv
  have hu := hw.next.split
  obtain ⟨hc,_,hp,hq⟩ := incoming hw
  have hd := hy.trans (incoming hu.2).2.1
  have h1 := hw.first
  have h2 := hu.2.first
  obtain ⟨k,hk,v,hv,hv',he⟩ := f.mark hu.1 hw' hs (hx.trans hq) hd
    (by omega) (hp.of_dvd_left hx)
  simp only [distance_cat,distance_cons]
  exact ⟨k,hk,v,by omega,by omega,he⟩

theorem Frame.rule (f : Frame S r) : stampRule S r := by
  intro c t l h ht ha hl
  exact f.fourteen (h.cut 14).1 (timely_part (w:=l.drop 14) (t:=t)
    (by rwa [List.take_append_drop])) (fun x hx => ha _ (List.take_subset _ _ hx)) (by simp [hl])

theorem Frame.capped (f : Frame S r) (h : Word c l) (ht : timely t l = true)
    (ha : letters S r l) (hb : ∀ x ∈ l, x ≤ H^2*r) : l.length < L := by
  by_contra! hh
  have he : (l.take L).length = L := by simp [hh]
  have hd : 10*distance (l.take L) ≤ U*r := by
    have hu := Word.distance_size (l:=l.take L) (fun x hx => hb x (List.take_subset _ _ hx))
    rw [he] at hu
    exact (Nat.mul_le_mul_left _ hu).trans (by unfold L H U;omega)
  have hs := f.stamp_length f.rule (h.cut L).1 (timely_part (w:=l.drop L) (t:=t)
    (by rwa [List.take_append_drop])) (fun x hx => ha _ (List.take_subset _ _ hx)) hd
    (codes S) (fun _ hk _ _ _ _ => hk)
  have := f.code_count
  unfold L at *
  omega

end ZeroSpacing.Trio

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Trio
variable {S : Finset ℕ} {p r x y c t z v : ℕ} {l w u : List ℕ}

def within (S : Finset ℕ) (r x : ℕ) : Prop :=
  usesPrimes (insert r S) x ∧ (r ∣ x → x ≤ H^2*r) ∧ low S (H*r) x

theorem Frame.high_near (f : Frame S r) (hx : 1 < x) (hy : 1 < y)
    (hu : within S r x) (hv : within S r y) (hh : H^2*r < x)
    (hc : Nat.Coprime x y) : r ∣ y := by
  have hn : ¬r ∣ x := by intro hd;have := hu.2.1 hd;unfold H at *;omega
  by_contra hny
  obtain ⟨p,hp,i,he⟩ := f.pure hx hy (no_r hu.1 hn) (no_r hv.1 hny) hc
  have hh' : i ≤ Nat.log p (H*r) := by
    by_contra! hd
    exact hu.2.2 _ (mem_image_of_mem _ hp) (by rw [he];exact pow_dvd_pow _ hd)
  have ht : 0 < H*r := Nat.mul_pos (by decide) f.top.pos
  have hv' : x ≤ H*r := by
    rw [he]
    exact (Nat.pow_le_pow_right (f.good _ hp).1.pos hh').trans (Nat.pow_log_le_self _ ht.ne')
  unfold H at *
  omega

theorem Frame.large_aux (f : Frame S r) (hx : H^2*r < x)
    (hu : within S r x) (hd : r ∣ x-2) :
    ∃ i, 0 < i ∧ i < r ∧ periodMass S (fun _ => H*r) = x*i ∧
      2*i ≡ periodMass S (fun _ => H*r) [MOD r] := by
  have ht := f.big
  have hn : ¬r ∣ x := by intro hv;have := hu.2.1 hv;unfold H at *;omega
  have hh : 2 < x := by unfold H at hx;omega
  obtain ⟨i,he⟩ := f.limited_dvd (by omega) (no_r hu.1 hn) hu.2.2
  obtain ⟨h1,h2⟩ := f.mass_info (show 0 < H*r by unfold H;omega)
  change periodMass S (fun _ => H*r) = x*i at he
  rw [he] at h1 h2 ⊢
  refine ⟨i,Nat.pos_of_mul_pos_left h1,?_,rfl,?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a:=x)
    apply h2.trans_lt
    rw [mul_pow,sq r,←mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hx f.top.pos
  exact Nat.ModEq.mul_right i ((Nat.modEq_iff_dvd' hh.le).mpr hd)


theorem Frame.large_unique (f : Frame S r) (hx : H^2*r < x) (hy : H^2*r < y)
    (hu : within S r x) (hv : within S r y) (hd : r ∣ x-2) (he : r ∣ y-2) : x = y := by
  obtain ⟨i,hi,hi',h₁,h₁'⟩ := f.large_aux hx hu hd
  obtain ⟨j,_,hj',h₂,h₂'⟩ := f.large_aux hy hv he
  have ht := f.big
  have hp := f.top.coprime_iff_not_dvd.mpr
    (show ¬r ∣ 2 by intro h;have := Nat.le_of_dvd (by decide : 0 < 2) h;omega)
  have hh := Nat.ModEq.cancel_left_of_coprime hp.gcd_eq_one (h₁'.trans h₂'.symm)
  obtain rfl := hh.eq_of_lt_of_lt hi' hj'
  exact Nat.eq_of_mul_eq_mul_right hi (h₁.symm.trans h₂)

theorem Frame.high_center (f : Frame S r) (h : Word c (y::x::z::l))
    (ha : ∀ a ∈ y::x::z::l, within S r a) (hx : H^2*r < x) :
    r ∣ x-2 ∧ r ∣ c+10*(y-1) := by
  have hu := f.high_near h.next.first h.first (ha x (by simp)) (ha y (by simp)) hx h.coprime.symm
  have hv := f.high_near h.next.first h.next.next.first (ha x (by simp))
    (ha z (by simp)) hx h.next.coprime
  exact ⟨h.congruent_two hu hv,hu.trans (incoming h).2.2.2⟩

theorem unsnoc (hu : u ≠ []) : ∃ a y, u = a ++ [y] := by
  obtain ⟨y,a,he⟩ := List.exists_cons_of_ne_nil (show u.reverse ≠ [] by simpa)
  exact ⟨a.reverse,y,by simpa using congrArg List.reverse he⟩

def centerOk (S : Finset ℕ) (r c : ℕ) (l : List ℕ) : Prop :=
  (∀ x ∈ l, within S r x) ∧ ∀ u x v, l=u++x::v → H^2*r < x →
    r ∣ x-2 ∧ r ∣ c+10*distance u

theorem Frame.center (f : Frame S r) (h : Word c (y::(l++[z])))
    (ha : ∀ a ∈ y::(l++[z]), within S r a) : centerOk S r (c+10*(y-1)) l := by
  refine ⟨fun x hx => ha x (by simp [hx]),?_⟩
  rintro u x v rfl hx
  obtain ⟨a,b,he⟩ := unsnoc (show y::u ≠ [] by simp)
  obtain ⟨d,w,hf⟩ := List.exists_cons_of_ne_nil (show v++[z] ≠ [] by simp)
  have hg : y::((u++x::v)++[z]) = a++b::x::d::w := by
    rw [←hf,show a++b::x::(v++[z]) = (a++[b])++x::(v++[z]) by simp,←he]
    simp
  rw [hg] at h ha
  have hv := f.high_center h.split.2 (fun j hj => ha j (List.mem_append_right _ hj)) hx
  have hh := congrArg distance he
  simp only [distance_cons,distance_cat,distance_nil] at hh
  exact ⟨hv.1,by rw [show c+10*(y-1)+10*distance u=c+10*distance a+10*(b-1) by omega]; exact hv.2⟩

end ZeroSpacing.Trio

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Trio
variable {S : Finset ℕ} {p r x y c t z v : ℕ} {l w u : List ℕ}

theorem centerOk.after (ha : centerOk S r c (u++w)) : centerOk S r (c+10*distance u) w := by
  refine ⟨fun x hx => ha.1 x (List.mem_append_right _ hx),?_⟩
  rintro a x b rfl hx
  have hh := ha.2 (u++a) x b (by simp) hx
  rwa [distance_cat,mul_add,←add_assoc] at hh

theorem Frame.recurrence (f : Frame S r) (h : Word c (x::(w++y::l)))
    (ha : centerOk S r c (x::(w++y::l))) (hx : H^2*r < x) (hy : H^2*r < y)
    (hc : ∀ a ∈ w, a ≤ H^2*r) (hw : w.length < L) : False := by
  have h₁ := ha.2 [] x _ rfl hx
  have h₂ := ha.2 (x::w) y l rfl hy
  have hu := ha.1 x (by simp)
  obtain rfl := f.large_unique hx hy hu (ha.1 y (by simp)) h₁.1 h₂.1
  simp only [distance_cons,distance_nil,mul_zero,add_zero] at h₁ h₂
  have hh := incoming h
  have hd := (incoming h.next.split.2).2.1
  have hr := Nat.dvd_sub h₂.2 h₁.2
  have hz := Nat.dvd_sub hd hh.2.1
  rw [show c+10*(x-1)+10*distance w-10-(c-10)=10*(x-1+distance w) by omega] at hz
  rw [Nat.add_sub_cancel_left] at hr
  have ho := f.top.coprime_iff_not_dvd.mpr
    (show ¬ r ∣ x by intro hv;have := hu.2.1 hv;unfold H at *;omega)
  have ht := h.first
  have hv := Nat.le_of_dvd (show 0 < 10*(x-1+distance w) by omega)
    (ho.mul_dvd_of_dvd_of_dvd hr hz)
  have hle : distance w ≤ (L-1)*x :=
    (Word.distance_size hc).trans (Nat.mul_le_mul (by omega) hx.le)
  have hl : (10*L)*x ≤ r*x :=
    Nat.mul_le_mul_right _ (le_trans (by decide : 10*L ≤ 2^153) f.big)
  unfold L at hle hl
  omega


theorem Frame.center_length (f : Frame S r) (h : Word c l) (ht : timely t l = true)
    (ha : centerOk S r c l) : l.length < 2*L := by
  by_cases hb : ∃ x ∈ l, H^2*r < x
  · obtain ⟨u,x,w,rfl,hx,hu⟩ := first_cut hb
    have h₁ := f.capped h.split.1 (timely_part ht)
      (fun y hy => (ha.1 _ (List.mem_append_left _ hy)).1) (fun y hy => not_lt.mp (hu y hy))
    obtain ⟨t',ht'⟩ := timely_after ht
    have hh := h.split.2
    have hv := ha.after
    have ht'' := Word.clock_next ht'
    have hm : letters S r w := fun y hy => (hv.1 y (List.mem_cons_of_mem _ hy)).1
    have hu' : ∀ a ∈ w, a ≤ H^2*r := by
      by_contra! he
      obtain ⟨a,y,b,rfl,hy,hw⟩ := first_cut he
      have hc : ∀ z ∈ a, z ≤ H^2*r := fun z hz => not_lt.mp (hw z hz)
      exact f.recurrence hh hv hx hy hc (f.capped hh.next.split.1 (timely_part ht'')
        (fun z hz => hm z (List.mem_append_left _ hz)) hc)
    have h₂ := f.capped hh.next ht'' hm hu'
    rw [List.length_append,List.length_cons]
    omega
  · push Not at hb
    have := f.capped h ht (fun x hx => (ha.1 x hx).1) hb
    omega

theorem Frame.within_length (f : Frame S r) (h : Word c l) (ht : timely t l = true)
    (ha : ∀ x ∈ l, within S r x) : l.length < 3*L := by
  cases l with
  | nil => decide
  | cons y l =>
    by_cases hl : l = []
    · rw [hl,List.length_singleton];decide
    obtain ⟨u,z,rfl⟩ := unsnoc hl
    have hh := f.center_length h.next.split.1 (timely_part (Word.clock_next ht)) (f.center h ha)
    simp only [List.length_cons,List.length_append,List.length_nil]
    unfold L at *
    omega

theorem Frame.within_runs {b n : ℕ} (f : Frame S r) (h : Cycle b n) :
    shortRuns b n (within S r) (3*L) := by
  intro u t hu hut ht hf
  obtain ⟨l,hl,he⟩ := h.record hu hut ht
  have hh := f.within_length (h.record_word hl hu ht) (h.passes_timing hl hu ht (one_dvd _))
    (by
      intro x hx
      obtain ⟨i,hi,hit,hg,rfl⟩ := hl.mem hx
      exact hf _ hi hit hg)
  omega

end ZeroSpacing.Trio

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Trio
variable {S : Finset ℕ} {p r x y c t z v : ℕ} {l w u : List ℕ}


def removed (S : Finset ℕ) (r : ℕ) :=
  insert (r*r) ((moduli S (H*r)) ∪ (moduli S H).image (r*·))

variable (f : Frame S r)
include f

theorem removed_count : (removed S r).card ≤ 5 := by
  have hh : ∀ t, (moduli S t).card ≤ 2 := fun _ => card_image_le.trans f.few
  apply (card_insert_le _ _).trans
  apply (Nat.add_le_add_right (card_union_le _ _) _).trans
  exact Nat.add_le_add_right (Nat.add_le_add (hh _) (card_image_le.trans (hh _))) _

theorem removed_size (hx : x ∈ removed S r) :
    (3*L)*(removed S r).card*r < x := by
  have hh : (3*L)*(removed S r).card*r < H*r := by
    apply Nat.mul_lt_mul_of_pos_right _ f.top.pos
    exact (Nat.mul_le_mul_left _ (removed_count f)).trans_lt (by decide)
  apply hh.trans_le
  rcases mem_insert.mp hx with rfl|hv
  · exact Nat.mul_le_mul_right _ (le_trans (by decide : H ≤ 2^153) f.big)
  rcases mem_union.mp hv with hm|hm
  · exact (f.power_info hm).1.le
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
  rw [mul_comm H]
  exact Nat.mul_le_mul_left _ (f.power_info hp).1.le

theorem remain (hx : usesPrimes (insert r S) x) (he : ∀ d ∈ removed S r, ¬d ∣ x) :
    within S r x := by
  refine ⟨hx,?_,fun d hd => he d (mem_insert_of_mem (mem_union_left _ hd))⟩
  rintro ⟨u,rfl⟩
  have hu : low S H u := fun d hd h =>
    he _ (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hd))) (mul_dvd_mul_left _ h)
  have hn : ¬r ∣ u := fun h => he _ (mem_insert_self _ _) (mul_dvd_mul_left _ h)
  rw [mul_comm r u]
  apply Nat.mul_le_mul_right
  by_cases h : 1 < u
  · have hf : usesPrimes S u :=
      no_r (fun p hp hd => hx p hp (hd.trans (dvd_mul_left _ _))) hn
    have ht := f.mass_info (t:=H) (by decide)
    exact (Nat.le_of_dvd ht.1 (f.limited_dvd h hf hu)).trans ht.2
  unfold H;omega

theorem three_runs {b n : ℕ} (h : Cycle b n) :
    shortRuns b n (usesPrimes (insert r S)) (18*L) := by
  intro u t hu hut ht hf
  have hh : shortRuns b n (usesPrimes (insert r S)) (3*L*((removed S r).card+1)) := by
    apply h.extend_many (d:=r) (f.within_runs h) _ _ (fun _ hx => removed_size f hx)
    · intro x hx
      by_cases hv : ∃ d ∈ removed S r, d ∣ x
      · exact Or.inr hv
      push Not at hv
      exact Or.inl (remain f hx hv)
    · intro x hx he
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hx.ne'
      refine ⟨_,hp.one_lt,?_,hd⟩
      rcases mem_insert.mp (he _ hp hd) with rfl|ha
      · exact le_rfl
      exact (f.good _ ha).2.le
  apply lt_of_lt_of_le (hh u t hu hut ht hf)
  exact Nat.add_le_add_left ((Nat.mul_le_mul_left (3*L) (Nat.add_le_add_right (removed_count f) 1)).trans (by decide)) _

end ZeroSpacing.Trio

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n D R H s i j : ℕ} {S F : Finset ℕ}

theorem small_period (hf : F ⊆ bases b n) (hr : 1 ≤ R) (hs : F.card ≤ s) :
    0 < periodMass F (fun _ => R) ∧ periodMass F (fun _ => R) ≤ R^s := by
  refine ⟨prod_pos (fun _ hp => pow_pos (bases_prime (hf hp)).1.pos _),?_⟩
  apply le_trans (b:=∏ _p ∈ F, R)
  · exact prod_le_prod' fun p _ => Nat.pow_log_le_self p (by omega : R ≠ 0)
  rw [prod_const];exact Nat.pow_le_pow_right hr hs

theorem digit_dvd_part (hf : F ⊆ bases b n) (hr : 1 ≤ R)
    (he : ∀ p ∈ F, blockDigit R p (g i) = blockDigit R p (g j))
    (hl : ∀ p ∉ F, (g i).factorization p ≤ (g j).factorization p) :
    g i ∣ Nat.gcd (g i) (g j) * periodMass F (fun _ => R) := by
  have hg := (Nat.gcd_pos_of_pos_left (g j) (g_positive i)).ne'
  have hh := (small_period hf hr le_rfl).1.ne'
  apply (Nat.factorization_le_iff_dvd (g_positive i).ne' (mul_ne_zero hg hh)).mp
  apply Finsupp.le_def.mpr
  intro p
  rw [Nat.factorization_mul hg hh,Nat.factorization_gcd (g_positive i).ne' (g_positive j).ne',
    Finsupp.add_apply,Finsupp.inf_apply]
  by_cases hp : p ∈ F
  · apply (digit_order (R:=R) (p:=p) (a:=(g i).factorization p)
      (c:=(g j).factorization p) (he p hp)).trans
    apply Nat.add_le_add_left
    have hd : p^(Nat.log p R) ∣ periodMass F (fun _ => R) :=
      dvd_prod_of_mem (fun t => t^(Nat.log t R)) hp
    have hu := (Nat.factorization_le_iff_dvd
      (pow_ne_zero _ (bases_prime (hf hp)).1.ne_zero) hh).mpr hd
    simpa only [Nat.factorization_pow_self (bases_prime (hf hp)).1] using Finsupp.le_def.mp hu p
  · rw [min_eq_left (hl _ hp)];omega

theorem order_outside {p : ℕ} (ha : usesPrimes (insert p F) (g i))
    (hp : (g i).factorization p ≤ (g j).factorization p) :
    ∀ q ∉ F, (g i).factorization q ≤ (g j).factorization q := by
  intro q hq
  by_cases h : q=p
  · rwa [h]
  by_cases hv : q.Prime
  · have hh : ¬ q ∣ g i := fun hd => h ((mem_insert.mp (ha _ hv hd)).resolve_right hq)
    rw [Nat.factorization_eq_zero_of_not_dvd hh]; omega
  rw [Nat.factorization_eq_zero_of_not_prime _ hv];omega


theorem fewer_count (hs : spans b n (fun _ => D)) (hd : 1 ≤ D)
    (hh : 1 ≤ H) (hr : D ≤ R^H) (hf : F ⊆ bases b n) (hb : F.card ≤ s+1)
    (hS : ∀ i ∈ S, i ∈ regularTimes b n D ∧ usesPrimes F (g i) ∧ D*R^s < g i) :
    S.card ≤ H^s := by
  have hp : 1 ≤ R := by
    by_contra! h
    rw [show R=0 by omega,zero_pow (by omega : H ≠ 0)] at hr
    omega
  obtain ⟨p,hp'⟩ : ∃ p, (F.erase p).card ≤ s := by
    by_cases he : F.Nonempty
    · obtain ⟨p,hp'⟩ := he
      exact ⟨p,by rw [card_erase_of_mem hp'];omega⟩
    exact ⟨0,by simp [not_nonempty_iff_eq_empty.mp he]⟩
  have hu := (erase_subset p F).trans hf
  have hk {a : ℕ} (ha : a ∈ S) : a ∈ events b n := (mem_sdiff.mp (hS a ha).1).1
  have key {a b' : ℕ} (ha : a ∈ S) (hb' : b' ∈ S) (hne : a ≠ b')
      (he : ∀ q ∈ F.erase p, blockDigit R q (g a) = blockDigit R q (g b'))
      (hl : (g a).factorization p ≤ (g b').factorization p) : False := by
    have hv : usesPrimes (insert p (F.erase p)) (g a) := by
      intro q hq hd
      have h' := (hS a ha).2.1 q hq hd
      by_cases he' : q=p
      · simp [he']
      exact mem_insert_of_mem (mem_erase.mpr ⟨he',h'⟩)
    have hd' := digit_dvd_part hu hp he (order_outside hv hl)
    have hh' := small_period hu hp hp'
    have ha' := span_gcd hs hd (hk ha) (hk hb') hne
    exact not_le_of_gt (hS a ha).2.2 ((Nat.le_of_dvd
      (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (g_positive a)) hh'.1) hd').trans
      (Nat.mul_le_mul ha' hh'.2))
  apply vector_card hh hp' (fun i p => blockDigit R p (g i))
  · intro i hi q hq
    exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
      (base_small (hS i hi).1 (hu hq) hd hh hr)
  intro i hi j hj he
  by_contra hne
  rcases le_total ((g i).factorization p) ((g j).factorization p) with h|h
  · exact key hi hj hne he h
  · exact key hj hi (Ne.symm hne) (fun q hq => (he q hq).symm) h

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

variable {b n D R H s i j : ℕ}

theorem uses_bases (hi : i ∈ events b n) : usesPrimes (bases b n) (g i) :=
  fun _ hp hd => mem_biUnion.mpr ⟨i,hi,Nat.mem_primeFactors.mpr
    ⟨hp,hd,(g_positive i).ne'⟩⟩

namespace Cycle
variable (h : Cycle b n)
include h

theorem omit_large (hi : i ∈ events b n) (hl : 11*B b ≤ g i) :
    ∃ p ∈ bases b n, usesPrimes ((bases b n).erase p) (g i) := by
  obtain ⟨⟨hb,hn⟩,_⟩ := mem_events.mp hi
  obtain ⟨hp,he⟩ := h.previous_candidate hb hn.le
  rcases hp with hp|hp
  · have := h.first_ratio hi hp
    have := h.wait_root hi
    omega
  have hh := (mem_events.mp hp).2
  exact ⟨_,uses_bases hp _ (Nat.minFac_prime hh.ne') (Nat.minFac_dvd _),
    Word.erase_middle (h.neighbors_coprime hp he) (uses_bases hi)⟩

theorem fewer_nonfirst (hs : spans b n (fun _ => D)) (hd : 1 ≤ D)
    (hh : 1 ≤ H) (hr : D ≤ R^H) (hb : (bases b n).card ≤ s+2) (hu : 11*B b ≤ D*R^s) :
    (aboveSize b n (D*R^s)).card ≤ (s+2)*(H^s+1) := by
  let A := aboveSize b n (D*R^s)
  let V := singled b n (fun _ => D)
  let F := bases b n
  classical
  let W := fun p => (A \ V).filter fun i => usesPrimes (F.erase p) (g i)
  have hv : V.card ≤ s+2 := (singled_card hs).trans hb
  have hq : A.card ≤ (A \ V).card + V.card := card_le_card_sdiff_add_card
  have he : A \ V ⊆ F.biUnion W := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_filter.mp (mem_sdiff.mp hi).1
    obtain ⟨p,hp,hd⟩ := h.omit_large h₁ (hu.trans h₂.le)
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hi,hd⟩⟩
  have hw (p) (hp : p ∈ F) : (W p).card ≤ H^s := by
    apply fewer_count hs hd hh hr (erase_subset p F)
    · rw [card_erase_of_mem hp]; unfold F;omega
    intro i hi
    obtain ⟨ht,hi⟩ := mem_filter.mp hi
    obtain ⟨ha,hn⟩ := mem_sdiff.mp ht
    exact ⟨mem_sdiff.mpr ⟨(mem_filter.mp ha).1,hn⟩,hi,(mem_filter.mp ha).2⟩
  have hm := (card_le_card he).trans (card_biUnion_le.trans (sum_le_sum hw))
  rw [sum_const,smul_eq_mul] at hm
  rw [Nat.mul_add,mul_one]
  exact hq.trans (Nat.add_le_add (hm.trans (Nat.mul_le_mul_right _ hb)) hv)

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem cutoff_nine {B : ℕ} (hb : 2^112 ≤ B) :
    2^30*B ≤ (B/2^96)^9 := by
  have hr : 2^16 ≤ B/2^96 := by omega
  have hh : 2^127 ≤ (B/2^96)^8 :=
    (by decide : 2^127 ≤ ((2:ℕ)^16)^8).trans (Nat.pow_le_pow_left hr _)
  rw [pow_succ]
  exact le_trans (by omega) (Nat.mul_le_mul_right _ hh)

theorem cost_nine {P B : ℕ} (hb : 2^112 ≤ B) (hp : B*B ≤ 12*P) :
    2^31*(20+11*(2^30*B)+2^30*(2^30*B*(B/2^96))) ≤ P := by
  have h1 := Nat.mul_le_mul_left B (show 2^96*(B/2^96) ≤ B by omega)
  have h2 := Nat.mul_le_mul_left B hb
  linarith only [h1,h2,hp,hb]

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem few_failure {D R H s : ℕ} (ht : T b n ≤ D) (hd : 1 ≤ D)
    (hh : 1 ≤ H) (hr : D ≤ R^H) (hb : (bases b n).card ≤ s+2) (hu : 11*B b ≤ D*R^s) :
    X b < 2^(5*(max ((s+2)*(H^s+1)).sqrt 2+1)+1)*(20+11*D+K b n*(D*R^s)) := by
  unfold T at ht
  have hs : spans b n (fun _ => D) := by
    intro _ _ i hi j hj _ _
    have := (mem_events.mp hi).1
    have := (mem_events.mp hj).1
    dsimp only;omega
  have hm := h.fewer_nonfirst hs hd hh hr hb hu
  have hv := h.precise_drop (aboveSize b n (D*R^s))
  apply hv.trans_le
  apply Nat.mul_le_mul
  · have := Nat.sqrt_le_sqrt hm
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold expense
  exact Nat.add_le_add (by omega) (above_kept h.lt)

theorem root112 (hc : ¬(X n).Prime) : 2^112 ≤ B b := by
  have hp : X N₂ ≤ X b := by have := h.starts_after hc;unfold X;omega
  exact le_trans (by decide +kernel : 2^112 ≤ B N₂) (Nat.sqrt_le_sqrt (by omega))

theorem support_four (hc : ¬(X n).Prime) (hk : K b n+1 ≤ 2^30) :
    4 ≤ (bases b n).card := by
  by_contra! hv
  have hb := h.root112 hc
  have ht : T b n ≤ 2^30*B b :=
    (h.time_bound hc).trans (Nat.mul_le_mul_right _ hk)
  have hu : 11*B b ≤ 2^30*B b*(B b/2^96)^1 := by
    rw [pow_one]
    exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  have hh := h.few_failure ht (by omega) (by decide) (cutoff_nine hb)
    (show (bases b n).card ≤ 1+2 by omega) hu
  have hs : B b*B b ≤ 12*X b := (Nat.sqrt_le _).trans (by have := h.pos;unfold X;omega)
  simp only [pow_one] at hh
  have h31 : 5*(max (Nat.sqrt ((1+2)*(9+1))) 2+1)+1 = 31 := by decide +kernel
  rw [h31] at hh
  exact hh.not_ge (le_trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (show K b n ≤ 2^30 by omega)) _))
      (cost_nine hb hs))

end Cycle
end ZeroSpacing




open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Cycle

variable {b n : ℕ} (h : Cycle b n)
include h

theorem all_bases {L : ℕ} (hs : shortRuns b n (usesPrimes (bases b n)) L) :
    K b n < L := by
  have hh := hs (b+1) n (by omega) h.lt le_rfl (fun i hi hi' hg =>
    uses_bases (mem_events.mpr ⟨⟨hi,hi'⟩,hg⟩))
  have := jmono (show b+1 ≤ n from h.lt)
  unfold K
  omega

theorem support_three (hc : ¬(X n).Prime) : 3 ≤ (bases b n).card := by
  by_contra! hl
  have := h.all_bases (h.two_primes (S:=bases b n) (by omega))
  have := h.jumps467 hc
  omega

theorem three_small (hc : ¬(X n).Prime) (hs : (bases b n).card ≤ 3) :
    2^30 ≤ K b n ∧ ∀ p ∈ bases b n, p < 2^153 := by
  have hk : 2^30 ≤ K b n := by
    by_contra! hk
    have := h.support_four hc (by omega)
    omega
  refine ⟨hk,?_⟩
  intro p hp
  by_contra! hh
  let r := (bases b n).max' ⟨p,hp⟩
  have hr : r ∈ bases b n := max'_mem _ _
  have hi : Trio.Frame ((bases b n).erase r) r := by
    refine ⟨(bases_prime hr).1,hh.trans (le_max' _ p hp),?_,?_⟩
    · rw [card_erase_of_mem hr];omega
    intro q hq
    obtain ⟨hne,hq⟩ := mem_erase.mp hq
    exact ⟨(bases_prime hq).1,lt_of_le_of_ne (le_max' _ _ hq) hne⟩
  have hv := Trio.three_runs hi h
  rw [insert_erase hr] at hv
  have ht := h.all_bases hv
  exact hk.not_gt (ht.trans_le (by decide))

end ZeroSpacing.Cycle

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {A W b n d k j v : ℕ}

def softProduct (b n W : ℕ) := ∏ i ∈ events b n, (W+g i)
def softLimit (b n W A : ℕ) := softProduct b n W ≤ 2^A * W^(events b n).card
def cappedMass (b n W : ℕ) := ∑ i ∈ events b n, min (g i) W

theorem soft_bernoulli (W d k : ℕ) :
    (W+k*d)*W^k ≤ (W+d)^k*W := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ]
    have hh := Nat.mul_le_mul_right (W+d) ih
    rw [Nat.succ_mul]
    linarith only [hh,Nat.zero_le (k*d*d*W^k)]

theorem soft_double (hw : 0 < W) (h : W ≤ k*d) : 2*W^k ≤ (W+d)^k := by
  apply Nat.le_of_mul_le_mul_right _ hw
  apply le_trans _ (soft_bernoulli W d k)
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ (by omega)

theorem soft_min (hw : 0 < W) (d : ℕ) :
    2^min d W * W^(2*W) ≤ (W+d)^(2*W) := by
  by_cases hd : d=0
  · simp [hd]
  let m := min d W
  have hm : 0 < m := by unfold m;omega
  let k := W/m+1
  have hk : W ≤ k*m := by
    unfold k
    rw [Nat.succ_mul,mul_comm (W/m)]
    have := Nat.mod_lt W hm
    have := Nat.div_add_mod W m
    omega
  have hk' : k*m ≤ 2*W := by
    unfold k
    rw [Nat.succ_mul,mul_comm (W/m)]
    have := Nat.mul_div_le W m
    have : m ≤ W := min_le_right _ _
    omega
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hk'
  rw [hz,pow_add,pow_add,←mul_assoc,pow_mul,pow_mul,←mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left ((soft_double hw hk).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_left (min_le_left d W) _) _)) _)
    (Nat.pow_le_pow_left (by omega) _)


theorem softLimit.mass (hs : softLimit b n W A) (hw : 0 < W) :
    cappedMass b n W ≤ 2*(A*W) := by
  have hh := prod_le_prod' (s:=events b n) (fun i _ => soft_min hw (g i))
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_const,prod_pow] at hh
  have he := hh.trans (Nat.pow_le_pow_left hs (2*W))
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,mul_comm (2*W),mul_left_comm A 2 W] at he
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_mul_le_mul_right he (by positivity))

theorem softLimit.weight (hs : softLimit b n W A) (hw : 0 < W)
    (f : ℕ → ℕ) (hf : ∀ i ∈ events b n, 2^(f i)*W ≤ W+g i) :
    ∑ i ∈ events b n, f i ≤ A := by
  have hv := prod_le_prod' hf
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_const] at hv
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_mul_le_mul_right (hv.trans hs) (by positivity))

theorem capped_below (b n W j : ℕ) :
    kept (aboveSize b n (W*2^j)) b n ≤ 2^j*cappedMass b n W := by
  rw [kept_complement,cappedMass,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset (sdiff_subset (t:=aboveSize b n (W*2^j))))
  apply sum_le_sum
  intro i hi
  obtain ⟨he,hn⟩ := mem_sdiff.mp hi
  rw [mul_min_of_nonneg _ _ (Nat.zero_le _)]
  exact le_min (Nat.le_mul_of_pos_left _ (by positivity))
    (by rw [mul_comm];exact le_of_not_gt (fun h => hn (mem_filter.mpr ⟨he,h⟩)))

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {A W b n d k j v : ℕ}

def massLayers (b n W v : ℕ) := ∑ j ∈ range v, (aboveSize b n (W*2^(j+1))).card

theorem layer_cost (d W v : ℕ) :
    2^((range v).filter (fun j => W*2^(j+1) < d)).card * W ≤ W+d := by
  induction v with
  | zero => simp
  | succ v ih =>
    by_cases hv : W*2^(v+1) < d
    · have hc : ((range (v+1)).filter (fun j => W*2^(j+1) < d)).card ≤ v+1 :=
        (card_filter_le _ _).trans (card_range _).le
      apply (Nat.mul_le_mul_right W (Nat.pow_le_pow_right (by decide : 0 < 2) hc)).trans
      rw [mul_comm];omega
    rw [range_add_one,filter_insert,if_neg hv]
    exact ih

theorem softLimit.layers (hs : softLimit b n W A) (hw : 0 < W) (v : ℕ) :
    massLayers b n W v ≤ A := by
  have hv := hs.weight hw _ (fun i _ => layer_cost (g i) W v)
  unfold massLayers aboveSize
  simp only [card_filter] at hv ⊢
  rwa [sum_comm]

theorem Cycle.soft_time (h : Cycle b n) (hc : ¬(X n).Prime) (hb : B b ≤ W) :
    T b n ≤ cappedMass b n W + W := by
  have hh := sum_le_sum (s:=events b n) (fun i hi =>
    le_min (h.gap_control hi).1 ((h.wait_root hi).trans hb))
  have hf := h.final_post hc
  have hv := h.previous_value h.lt le_rfl
  rw [h.stop] at hv
  have := waits_full h.lt
  unfold T cappedMass
  omega

theorem Cycle.soft_expense (h : Cycle b n) (hc : ¬(X n).Prime) (hb : B b ≤ W)
    (hs : softLimit b n W A) (ha : 1 ≤ A) (j : ℕ) :
    expense (aboveSize b n (W*2^j)) b n ≤ 64*(A*W)*2^j := by
  have hw : 0 < W := (by have := h.root112 hc;omega)
  have h1 := h.soft_time hc hb
  unfold T at h1
  have h2 := hs.mass hw
  have h3 := capped_below b n W j
  have h4 := Nat.mul_le_mul_left (2^j) h2
  have h5 := Nat.le_mul_of_pos_left W ha
  have h6 := Nat.le_mul_of_pos_right (A*W) (by positivity : 0 < 2^j)
  unfold expense
  linarith only [hw,h1,h2,h3,h4,h5,h6]

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {A W b n d k j v : ℕ}


def sqTotal (v : ℕ) := v*(v+1)*(2*v+1)

theorem sqTotal_step (v : ℕ) : sqTotal (v+1) = sqTotal v + 6*(v+1)^2 := by
  unfold sqTotal;ring

theorem sqTotal_mono : Monotone sqTotal := by
  intro a b hab
  exact Nat.mul_le_mul (Nat.mul_le_mul hab (by omega)) (by omega)

theorem layer_sum_bound (f : ℕ → ℕ) (hf : ∀ j, j+10 ≤ v → (v-j)^2 ≤ 25*f j) :
    sqTotal v ≤ 1710 + 150*∑ j ∈ range v, f j := by
  have aux (t : ℕ) :
      sqTotal v ≤ sqTotal (max (v-t) 9) + 150*∑ j ∈ range t, f j := by
    induction t with
    | zero =>
      rw [sum_range_zero,mul_zero,add_zero]
      exact sqTotal_mono (by omega)
    | succ t ih =>
      rw [sum_range_succ]
      by_cases ht : t+10 ≤ v
      · have hh := sqTotal_step (v-(t+1))
        rw [show v-(t+1)+1=v-t by omega] at hh
        rw [max_eq_left (by omega)] at ih ⊢
        have := hf _ ht
        omega
      · rw [max_eq_right (by omega)] at ih ⊢
        omega
  simpa only [Nat.sub_self,max_eq_right (Nat.zero_le 9),show sqTotal 9=1710 by decide] using aux v

theorem soft_size_math {m : ℕ} (_ha : 1 ≤ A) (_hw : 0 < W)
    (hd : 2^(v+13)*(A*W) <
      2^(5*(max m.sqrt 2 + 1)+1) * (64*(A*W)*2^(j+1))) (hj : j+10 ≤ v) :
    (v-j)^2 ≤ 25*m := by
  have hh : 2^(v+13) < 2^(5*(max m.sqrt 2+1)+1+6+(j+1)) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=A*W)
    rw [pow_add _ _ (j+1),pow_add 2 (5*(max m.sqrt 2+1)+1) 6]
    refine hd.trans_eq ?_
    rw [show (2:ℕ)^6=64 by decide]
    ac_rfl
  have h := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hh
  have hm : v-j ≤ 5*m.sqrt := by omega
  apply (Nat.pow_le_pow_left hm 2).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.le_sqrt'.mp le_rfl)

theorem Cycle.soft_impossible (h : Cycle b n) (hc : ¬(X n).Prime) (hb : B b ≤ W)
    (ha : 1 ≤ A) (hd : 2^(v+13)*(A*W) ≤ X b) (hv : 1710+150*A < sqTotal v) :
    ¬softLimit b n W A := by
  intro hs
  have hw : 0 < W := by have := h.root112 hc;omega
  have hh : sqTotal v ≤ 1710+150*massLayers b n W v := by
    apply layer_sum_bound
    intro j hj
    exact soft_size_math ha hw (hd.trans_lt ((h.precise_drop _).trans_le
      (Nat.mul_le_mul_left _ (h.soft_expense hc hb hs ha (j+1))))) hj
  have := hs.layers hw v
  omega

end ZeroSpacing


open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {A W b n d k j v : ℕ}

def softTarget (L : ℕ) := 4*(L+1)

theorem soft_exists (L : ℕ) : ∃ v, 1710+150*softTarget L < sqTotal v := by
  exact ⟨1710+150*softTarget L+1,by
    apply lt_of_lt_of_le (Nat.lt_succ_self _)
    unfold sqTotal
    apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)⟩

def softIndex (L : ℕ) := Nat.find (soft_exists L)
def softBits (L : ℕ) := Nat.log 2 (softTarget L)+1
def softExp (L : ℕ) := L-(softIndex L+13+softBits L)
def softScale (b : ℕ) := 2^(softExp (Nat.log 2 (X b)))

theorem softIndex_bound {L : ℕ} (hl : 222 ≤ L) :
    softIndex L ≤ 42+(L-222)/16 := by
  apply Nat.find_min'
  let t := (L-222)/16
  have h : L ≤ 237 + 16*t := by unfold t;omega
  change 1710+150*softTarget L < sqTotal (42+t)
  unfold softTarget sqTotal
  linarith only [h,Nat.zero_le t,Nat.zero_le (t^2),Nat.zero_le (t^3)]

theorem softBits_bound {L : ℕ} (hl : 222 ≤ L) :
    softBits L ≤ 10+(L-222)/16 := by
  have hh : softTarget L < 2^(10+(L-222)/16) := by
    rw [pow_add]
    have := Nat.lt_two_pow_self (n:=(L-222)/16)
    unfold softTarget;omega
  unfold softBits
  exact Nat.log_lt_of_lt_pow (by unfold softTarget;omega) hh

theorem softExp_bound {L : ℕ} (hl : 222 ≤ L) :
    L+5 ≤ 2*softExp L ∧ 157 ≤ softExp L ∧
    softIndex L+13+softBits L+softExp L = L := by
  have := softIndex_bound hl
  have := softBits_bound hl
  unfold softExp
  omega

theorem scale_cap (b : ℕ) (hl : 222 ≤ Nat.log 2 (X b)) :
    2^(softIndex (Nat.log 2 (X b))+13) *
      (softTarget (Nat.log 2 (X b))*softScale b) ≤ X b := by
  let L := Nat.log 2 (X b)
  have hh : softTarget L < 2^softBits L := Nat.lt_pow_succ_log_self (by decide) _
  refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hh.le)) ?_
  unfold softScale
  rw [←pow_add,←pow_add,←add_assoc]
  change 2^(softIndex L+13+softBits L+softExp L) ≤ X b
  rw [(softExp_bound hl).2.2]
  exact Nat.pow_log_le_self 2 (by unfold X;omega)


theorem scale_root (b : ℕ) (hl : 222 ≤ Nat.log 2 (X b)) : B b ≤ softScale b := by
  have hb : B b * B b ≤ 12*X b := by
    apply (Nat.sqrt_le _).trans
    have hp : 2^222 ≤ X b := (Nat.pow_le_pow_right (by decide : 0 < 2) hl).trans (Nat.pow_log_le_self 2 (by unfold X;omega))
    omega
  have hx := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (X b)
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) (softExp_bound hl).1
  rw [pow_add 2 _ 5,mul_comm 2 (softExp _),pow_mul] at he
  rw [pow_succ] at hx
  by_contra! hn
  have ht := Nat.pow_lt_pow_left hn (by decide : 2 ≠ 0)
  unfold softScale at ht
  rw [sq (B b)] at ht
  omega

def softBound (b n : ℕ) :=
  softProduct b n (softScale b) ≤ X b ^ 4 * softScale b ^ K b n

theorem Cycle.no_soft (h : Cycle b n) (hc : ¬(X n).Prime) : ¬softBound b n := by
  have hl := h.log_lower hc
  apply mt _ (h.soft_impossible hc (scale_root _ hl) (by unfold softTarget;omega)
    (scale_cap b hl) (Nat.find_spec (soft_exists _)))
  intro hs
  unfold softLimit
  rw [card_events h.lt]
  apply le_trans hs
  apply Nat.mul_le_mul_right
  rw [softTarget,mul_comm 4,pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le _

theorem of_soft (hf : ∀ b n, NarrowCycle b n → softBound b n) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  apply of_narrow
  intro b n hr _
  exact of_not_not fun hn => hr.chain.no_soft hn (hf b n hr)

end ZeroSpacing


open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n D R H m : ℕ}


theorem size_kinds_all (hs : spans b n (fun _ => D)) (hd : 1 ≤ D)
    (hh : 1 ≤ H) (hr : D ≤ 2^H) (hb : (bases b n).card ≤ 3) :
    (sizes b n).card ≤ (H*2)^3+3 := by
  let V := singled b n (fun _ => D)
  have h₁ : ((regularTimes b n D).image g).card ≤ (H*2)^3 := size_kinds hd hh hr hb
  have h₂ : (V.image g).card ≤ 3 := card_image_le.trans ((singled_card hs).trans hb)
  have ht : sizes b n ⊆ (regularTimes b n D).image g ∪ V.image g := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    by_cases hv : i ∈ V
    · exact mem_union_right _ (mem_image_of_mem _ hv)
    exact mem_union_left _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hi,hv⟩))
  exact (card_le_card ht).trans ((card_union_le _ _).trans (Nat.add_le_add h₁ h₂))

theorem Cycle.tail_three (h : Cycle b n) (hs : spans b n (fun _ => D)) (hd : 1 ≤ D)
    (hh : 1 ≤ H) (hr : D ≤ 2^H) (hb : (bases b n).card ≤ 3) (hu : 11*B b ≤ D) (R : ℕ) :
    kept (aboveSize b n (D*R)) b n ≤
      ((H*2)^3+3)*(3*D) + 3*(H+1)*(D*R) := by
  rw [kept_complement]
  let E := events b n \ aboveSize b n (D*R)
  let F := aboveSize b n (D*2)
  have hm : F.card ≤ 3*(H+1) := by
    simpa only [pow_one] using h.fewer_nonfirst hs hd hh hr
      (show (bases b n).card ≤ 1+2 by omega) (by rw [pow_one];omega)
  have hn : (E ∩ F).card ≤ 3*(H+1) := (card_le_card inter_subset_right).trans hm
  have hl : ∑ i ∈ E ∩ F, g i ≤ 3*(H+1)*(D*R) := by
    apply le_trans (b:=∑ _i ∈ E ∩ F, D*R)
    · apply sum_le_sum
      intro i hi
      obtain ⟨he,hf⟩ := mem_sdiff.mp (mem_inter.mp hi).1
      exact le_of_not_gt fun hh => hf (mem_filter.mpr ⟨he,hh⟩)
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hn
  have ha : E \ F ⊆ events b n := sdiff_subset.trans sdiff_subset
  have hv := small_size_span (U:=3*D-D) hs ha (by
    intro i hi
    have hh : g i ≤ D*2 :=
      le_of_not_gt fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨ha hi,h⟩)
    omega)
  have hg := (card_le_card (image_mono (f:=g) ha)).trans (size_kinds_all hs hd hh hr hb)
  change ∑ i ∈ E, g i ≤ _
  rw [←sum_inter_add_sum_sdiff E F g,add_comm]
  exact Nat.add_le_add (hv.trans (Nat.mul_le_mul hg (by omega))) hl


def trioWidth (m : ℕ) := 10*(17+m)
def trioRoot (m : ℕ) := 2^(17+m)

theorem trio_cubic (m : ℕ) :
    31 + 3*((trioWidth m * 2)^3+3) ≤ 1024*trioRoot m := by
  unfold trioWidth trioRoot
  induction m with
  | zero => decide
  | succ m ih =>
    rw [←add_assoc,pow_succ 2 (17+m)]
    linarith only [ih,Nat.zero_le m,Nat.zero_le (m^2),Nat.zero_le (m^3)]

theorem trio_expense (hd : 1 ≤ D) (ht : T b n ≤ D)
    (hh : kept (aboveSize b n (D*trioRoot m)) b n ≤
      ((trioWidth m*2)^3+3)*(3*D) + 3*(trioWidth m+1)*(D*trioRoot m)) :
    expense (aboveSize b n (D*trioRoot m)) b n ≤ 2^11*((m+1)*D)*trioRoot m := by
  have hm : 3*(trioWidth m+1) ≤ 1024*(m+1) := by unfold trioWidth;omega
  unfold expense
  unfold T at ht
  linarith only [hd,ht,hh,Nat.mul_le_mul_right D (trio_cubic m),
    Nat.mul_le_mul_right (D*trioRoot m) hm, Nat.zero_le (m*D*trioRoot m)]

theorem Cycle.three_drift (h : Cycle b n) (hb : (bases b n).card ≤ 3)
    (hd : 1 ≤ D) (hu : 11*B b ≤ D) (ht : T b n ≤ D) (hr : D ≤ (trioRoot m)^10) :
    X b < 2^42*((m+1)*D)*trioRoot m := by
  have hs : spans b n (fun _ => D) := by
    intro _ _ i hi j hj _ _
    have := (mem_events.mp hi).1
    have := (mem_events.mp hj).1
    unfold T at ht
    dsimp only;omega
  have hv := h.tail_three hs hd (show 1 ≤ trioWidth m by unfold trioWidth;omega)
    (by unfold trioWidth;rw [mul_comm, pow_mul];exact hr) hb hu (trioRoot m)
  have hc : (aboveSize b n (D*trioRoot m)).card ≤ 33 := by
    simpa only [pow_one] using h.fewer_nonfirst hs hd (by decide : 1 ≤ 10) hr
      (show (bases b n).card ≤ 1+2 by omega)
      (by rw [pow_one];exact hu.trans (Nat.le_mul_of_pos_right _ (by unfold trioRoot;positivity)))
  have hh := Nat.sqrt_le_sqrt hc
  rw [show Nat.sqrt 33=5 by decide +kernel] at hh
  apply (h.precise_drop _).trans_le
  calc
    _ ≤ 2^31*(2^11*((m+1)*D)*trioRoot m) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (trio_expense hd ht hv)
    _ = _ := by ring

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n D R H m : ℕ}


def tenth (b : ℕ) := (Nat.log 2 (X b)-222)/10

theorem tenth_pow (b m : ℕ) (hl : 222 ≤ Nat.log 2 (X b)) (hm : tenth b=m) :
    2^(222+10*m) ≤ X b ∧ X b < 2^(232+10*m) := by
  unfold tenth at hm
  exact ⟨le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega :
    222+10*m ≤ Nat.log 2 (X b))) (Nat.pow_log_le_self _ (by unfold X;omega)),
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (X b)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem tenth_root (b m : ℕ) (hl : 222 ≤ Nat.log 2 (X b)) (hm : tenth b=m) :
    2^(112+5*m) ≤ B b ∧ B b ≤ 2^(118+5*m) := by
  obtain ⟨h₁,h₂⟩ := tenth_pow b m hl hm
  constructor
  · apply Nat.le_sqrt'.mpr
    rw [←pow_mul,show (112+5*m)*2=222+10*m+2 by omega,pow_add _ _ 2];omega
  · by_contra! hh
    have hb : B b*B b ≤ 11*X b+10 := Nat.sqrt_le _
    have ht := (Nat.mul_lt_mul_of_lt_of_lt hh hh).trans_le hb
    rw [←sq,←pow_mul,show (118+5*m)*2=232+10*m+4 by omega,pow_add _ _ 4] at ht
    have : 0 < X b := by unfold X;omega
    omega

theorem tenth_control (hk : (m+1)*(D+1) ≤ 2^(49+4*m)) (h₁ : 2^(112+5*m) ≤ R)
    (h₂ : R ≤ 2^(118+5*m)) :
    (D+1)*R ≤ (trioRoot m)^10 ∧
    16*(2^42*((m+1)*((D+1)*R))*trioRoot m) ≤ R*R := by
  constructor
  · apply (Nat.mul_le_mul (le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos m)) hk) h₂).trans
    unfold trioRoot
    rw [←pow_add,←pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega)
  have hh : 16*2^42*(2^(49+4*m))*trioRoot m = 2^(112+5*m) := by
    unfold trioRoot
    rw [show 16*2^42=2^46 by decide,←pow_add,←pow_add]
    congr 1;omega
  calc
    _ = (16*2^42*((m+1)*(D+1))*trioRoot m)*R := by ring
    _ ≤ R*R := Nat.mul_le_mul_right _
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)).trans (hh.le.trans h₁))


theorem tenth_far (hk : (m+1)*(D+1) ≤ 2^(8+9*m)) (h₂ : R ≤ 2^(118+5*m)) :
    let d := 11*R + 2^153*(D+1)
    d ≤ (trioRoot m)^10 ∧ 2^42*((m+1)*d)*trioRoot m ≤ 2^(222+10*m) := by
  intro d
  have h1 : (m+1)*(11*R) ≤ 2^(161+9*m) := by
    have ha : m+1 ≤ 2^m := Nat.lt_two_pow_self
    apply (Nat.mul_le_mul ha (Nat.mul_le_mul (by decide : 11 ≤ 2^4) h₂)).trans
    rw [←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : (m+1)*(2^153*(D+1)) ≤ 2^(161+9*m) := by
    rw [mul_left_comm]
    apply (Nat.mul_le_mul_left _ hk).trans
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hd : (m+1)*d ≤ 2^(162+9*m) := by
    unfold d
    rw [mul_add,show 162+9*m=161+9*m+1 by omega,pow_succ 2 (161+9*m)];omega
  constructor
  · apply (le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos m)) hd).trans
    unfold trioRoot
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)).trans
  unfold trioRoot
  rw [←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n D R H m : ℕ}

namespace Cycle
variable (h : Cycle b n)
include h

theorem speed_support (hc : ¬(X n).Prime) (hf : ∀ p ∈ bases b n, p < R) :
    T b n ≤ B b + R*K b n := by
  have hm : ∑ i ∈ events b n, gapTime b n i ≤ ∑ _i ∈ events b n, R := by
    apply sum_le_sum
    intro i hi
    exact (h.wait_minFac hi).trans (hf _ (uses_bases hi _
      (Nat.minFac_prime (mem_events.mp hi).2.ne') (Nat.minFac_dvd _))).le
  rw [sum_const,smul_eq_mul,card_events h.lt,mul_comm] at hm
  have hh := h.final_post hc
  have hv := h.previous_value h.lt le_rfl
  rw [h.stop] at hv
  have := waits_full h.lt
  unfold T
  omega

theorem three_counts (hc : ¬(X n).Prime) (hs : (bases b n).card ≤ 3)
    (hm : tenth b=m) :
    2^(max (49+4*m) (8+9*m)) < (m+1)*(K b n+1) := by
  obtain ⟨h₁,h₂⟩ := tenth_root _ _ (h.log_lower hc) hm
  have hb := h.root112 hc
  have hn : 2^(49+4*m) < (m+1)*(K b n+1) := by
    by_contra! hk
    obtain ⟨hr,hu⟩ := tenth_control hk h₁ h₂
    have hg := h.jumps467 hc
    have hv := Nat.mul_le_mul_right (B b) (show 11 ≤ K b n+1 by omega)
    have hd := h.three_drift hs (by omega) hv (h.time_bound hc) hr
    have ht : B b*B b ≤ 11*X b+10 := Nat.sqrt_le _
    have hh := h.pos
    unfold X at ht hd hh
    omega
  have hf : 2^(8+9*m) < (m+1)*(K b n+1) := by
    by_contra! hk
    obtain ⟨hr,hu⟩ := tenth_far hk h₂
    have ht := h.speed_support hc (h.three_small hc hs).2
    have hd : T b n ≤ 11*B b+2^153*(K b n+1) := by rw [mul_add];omega
    have hv := h.three_drift hs (by omega) (by omega) hd hr
    exact hv.not_ge (hu.trans (tenth_pow b m (h.log_lower hc) hm).1)
  rcases le_total (49+4*m) (8+9*m) with h'|h'
  · rwa [max_eq_right h']
  rwa [max_eq_left h']

theorem three_huge (hc : ¬(X n).Prime) (hs : (bases b n).card ≤ 3) :
    2^49 ≤ K b n := by
  have hh := h.three_counts hc hs rfl
  have hm := Nat.lt_two_pow_self (n:=tenth b)
  by_contra! hn
  have hu : (tenth b+1)*(K b n+1) ≤ 2^(max (49+4*tenth b) (8+9*tenth b)) := by
    apply (Nat.mul_le_mul (show tenth b+1 ≤ 2^tenth b from hm) (show K b n+1 ≤ 2^49 by omega)).trans
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact hh.not_ge hu

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v : ℕ} {l : List ℕ}


def rateLevel (s t i : ℕ) := s*X i + t*(X i + 10*a (i+1))
def fixedRate (b n s t i : ℕ) := s*gapTime b n i = t*(g i-1)

namespace Cycle
variable (h : Cycle b n)
include h

theorem rate_dvd (hb : b ≤ i) (hn : i < n) : g i ∣ rateLevel s t i := by
  have hv : g i ∣ a (i+1) := ⟨postNum i,(h.post_eq hb hn).trans (mul_comm _ _)⟩
  exact dvd_add (dvd_mul_of_dvd_right (size_X _) _)
    (dvd_mul_of_dvd_right (dvd_add (size_X _) (dvd_mul_of_dvd_right hv _)) _)

theorem rate_move (hj : j ∈ events b n) (hr : fixedRate b n s t j) :
    rateLevel s t (prevJump b n j) = rateLevel s t j := by
  obtain ⟨⟨hl,hn⟩,hg⟩ := mem_events.mp hj
  have hu := (previousAt_bound (events b n) hl).2
  have he := (h.previous_candidate hl hn.le).2
  have hd := h.shift_single hl hn
  have hx : X j = X (prevJump b n j) + 10*gapTime b n j := by
    unfold X prevJump gapTime;omega
  have hy : X (prevJump b n j)+10*a (prevJump b n j+1) =
      X j + 10*a (j+1)+10*(g j-1) := by
    unfold C X at he hd
    unfold X;omega
  unfold rateLevel
  rw [hy]
  unfold fixedRate at hr
  linarith only [congrArg (s * ·) hx,hr]

theorem rate_start (s t : ℕ) : rateLevel s t b = (s+11*t)*X b := by
  rw [rateLevel,reset h.pos h.start]
  ring

theorem rate_run (hrec : Records u v l) (hu : b < u) (hv : v ≤ n)
    (hf : ∀ j, u ≤ j → j < v → 1 < g j → fixedRate b n s t j) :
    rateLevel s t (prevJump b n u) = rateLevel s t (prevJump b n v) ∧
    ∀ r ∈ l, r ∣ rateLevel s t (prevJump b n u) := by
  induction hrec with
  | start => simp
  | @idle j l hr hg ih =>
    have hh : ¬(b < j ∧ selectAt (events b n) j) := by unfold selectAt;omega
    have he : prevJump b n (j+1) = prevJump b n j := by
      rw [prevJump,previousAt.eq_2,if_neg hh];rfl
    rw [he];exact ih (by omega) (fun i hi hi' => hf i hi (by omega))
  | @hit j l hr hg ih =>
    have hj := mem_events.mpr (show (b < j ∧ j < n) ∧ 1 < g j from ⟨⟨hu.trans_le hr.le,hv⟩,hg⟩)
    have he : prevJump b n (j+1) = j := by
      rw [prevJump,previousAt.eq_2,if_pos ⟨hu.trans_le hr.le,hj,hg⟩]
    obtain ⟨hp,hq⟩ := ih (by omega) (fun i hi hi' => hf i hi (by omega))
    have hh := hp.trans (h.rate_move hj (hf j hr.le (by omega) hg))
    rw [he]
    refine ⟨hh,?_⟩
    intro r hrl
    rcases List.mem_cons.mp hrl with rfl|hrl
    · rw [hh];exact h.rate_dvd (by have := hr.le;omega) hv
    exact hq _ hrl

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v : ℕ} {l : List ℕ}


theorem rate_small {x : ℕ} (hx : 1 < x) (hd : s ∣ x-1) (ht : s < t)
    (he : t*(x-1) ≤ s*x) : x=s+1 := by
  have := Nat.le_of_dvd (show 0 < x-1 by omega) hd
  have h := (Nat.mul_le_mul_right (x-1) ht).trans he
  rw [Nat.succ_mul,Nat.mul_sub,mul_one] at h
  omega

theorem rate_pair_order {x y : ℕ} (hx : 1 < x) (hy : x < y)
    (hu : s ∣ x-1) (hv : s ∣ y-1) :
    (s+1)*(2*s+1) ≤ x*y := by
  have := Nat.le_of_dvd (show 0 < x-1 by omega) hu
  have := Nat.le_of_dvd (show 0 < y-1-(x-1) by omega) (Nat.dvd_sub hv hu)
  exact Nat.mul_le_mul (by omega) (by omega)

theorem rate_shape {x : ℕ} (hx : 1 < x) (hp : Nat.Coprime x 10) :
    x = 3 ∨ 7 ≤ x := by
  have h1 : ¬2 ∣ x := fun hd => (by decide : ¬Nat.Coprime 2 10) (hp.of_dvd_left hd)
  have h2 : ¬5 ∣ x := fun hd => (by decide : ¬Nat.Coprime 5 10) (hp.of_dvd_left hd)
  omega

theorem rate_pair_arith {x y : ℕ} (hx : 1 < x) (hy : 1 < y)
    (hp : x.Coprime 10) (hq : y.Coprime 10) (hne : x ≠ y) (hs : 0 < s) (ht : 0 < t)
    (hc : s.Coprime t) (hu : s ∣ x-1) (hv : s ∣ y-1)
    (he : t*(x-1) ≤ s*x) (hf : t*(y-1) ≤ s*y) (hd : x*y ∣ s+11*t) : False := by
  have hl : t ≤ s := by
    by_contra! h
    exact hne ((rate_small hx hu h he).trans (rate_small hy hv h hf).symm)
  have hk := Nat.le_of_dvd (by omega : 0 < s+11*t) hd
  have hh : (s+1)*(2*s+1) ≤ x*y := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact rate_pair_order hx h hu hv
    rw [mul_comm x y];exact rate_pair_order hy h hv hu
  have h4 : s ≤ 4 := by
    by_contra! h
    nlinarith only [hk,hl,hh,show 5 ≤ s by omega]
  have h₁ := rate_shape hx hp
  have h₂ := rate_shape hy hq
  have h3 : x = 3 ∨ y = 3 := by
    by_contra! h
    have := Nat.mul_le_mul (show 7 ≤ x by omega) (show 7 ≤ y by omega)
    omega
  have h5 : 21 ≤ x*y := by
    rcases h3 with h|h
    · rw [h];omega
    rw [h];omega
  have h6 : s ≤ 2 := by
    rcases h3 with h|h
    · rw [h] at hu;exact Nat.le_of_dvd (by decide) hu
    rw [h] at hv;exact Nat.le_of_dvd (by decide) hv
  have h7 : t ≠ 2 := by
    intro h
    rw [show s=2 by omega,h] at hc
    exact absurd hc (by decide)
  omega


theorem Cycle.first_bend (h : Cycle b n) (hp : (X b).Prime)
    (hi : i ∈ events b n) (hj : j ∈ events b n)
    (h1 : prevJump b n i = b) (h2 : prevJump b n j = i)
    (hs : 0 < s) (ht : 0 < t) (hc : s.Coprime t)
    (hu : fixedRate b n s t i) (hv : fixedRate b n s t j) : False := by
  obtain ⟨⟨hl,hr⟩,gi⟩ := mem_events.mp hi
  obtain ⟨⟨hl',hr'⟩,gj⟩ := mem_events.mp hj
  have he := (h.previous_candidate hl' hr'.le).2
  rw [h2] at he
  have hco := h.neighbors_coprime hi he
  have hne : g i ≠ g j := by
    intro hh
    have := hco.gcd_eq_one
    rw [hh,Nat.gcd_self] at this
    omega
  apply rate_pair_arith gi gj (size_clean _) (size_clean _) hne hs ht hc
  · exact hc.dvd_of_dvd_mul_left (hu ▸ dvd_mul_right _ _)
  · exact hc.dvd_of_dvd_mul_left (hv ▸ dvd_mul_right _ _)
  · rw [← show s*gapTime b n i=t*(g i-1) from hu]
    exact Nat.mul_le_mul_left _ (h.gap_control hi).1
  · rw [← show s*gapTime b n j=t*(g j-1) from hv]
    exact Nat.mul_le_mul_left _ (h.gap_control hj).1
  have ha := h.rate_move hi hu
  have hb := h.rate_move hj hv
  rw [h1,h.rate_start] at ha
  rw [h2] at hb
  have hd : g i*g j ∣ (s+11*t)*X b := by
    rw [ha]
    exact hco.symm.mul_dvd_of_dvd_of_dvd (h.rate_dvd hl.le hr) (by rw [hb];exact h.rate_dvd hl'.le hr')
  have hij : i < j := h2 ▸ (show prevJump b n j < j from
    (previousAt_bound (events b n) hl').2)
  have := h.advance hl hr
  have := h.advance hl' hr'
  have := h.decrease (by omega : b < b+1) (show b+1 ≤ i from hl) hr.le
  have := h.decrease (by omega : b < i+1) (show i+1 ≤ j from hij) hr'.le
  have := reset h.pos h.start
  have hpi := hp.coprime_iff_not_dvd.mpr
    (show ¬ X b ∣ g i by intro h;have := Nat.le_of_dvd (by omega) h;omega)
  have hpj := hp.coprime_iff_not_dvd.mpr
    (show ¬ X b ∣ g j by intro h;have := Nat.le_of_dvd (by omega) h;omega)
  exact (hpi.mul_right hpj).symm.dvd_of_dvd_mul_right hd

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v : ℕ} {l : List ℕ}

theorem prime_cube_word {c M : ℕ} (h : Word c l) (hm : 0 < M)
    (ha : ∀ x ∈ l, Nat.Prime x ∧ M < x^3 ∧ x ∣ M) :
    l.length ≤ 3 := by
  have hs : ∀ x ∈ l.toFinset, Nat.Prime x ∧ M < x^3 ∧ x ∣ M := by simpa using ha
  have he : l.toFinset.card ≤ 2 := by
    by_contra! hh
    obtain ⟨S,hS,hc⟩ := exists_subset_card_eq (show 3 ≤ l.toFinset.card by omega)
    have hn : S.Nonempty := card_pos.mp (by omega)
    have hd : ∏ x ∈ S, x ∣ M := by
      apply Finset.prod_primes_dvd
      · exact fun x hx => (hs _ (hS hx)).1.prime
      exact fun x hx => (hs _ (hS hx)).2.2
    have hv : ∏ _x ∈ S, S.min' hn ≤ ∏ x ∈ S, x :=
      prod_le_prod' (fun x hx => min'_le S x hx)
    rw [prod_const,hc] at hv
    exact (hs _ (hS (min'_mem _ _))).2.1.not_ge (hv.trans (Nat.le_of_dvd hm hd))
  apply (h.size l.toFinset (by simp)).trans
  generalize l.toFinset.card = k at *
  interval_cases k <;> decide


theorem Cycle.rate_three (h : Cycle b n) (hu : b < u) (ht : u ≤ v) (hv : v ≤ n)
    (hs : 0 < s)
    (hf : ∀ j, u ≤ j → j < v → 1 < g j → fixedRate b n s t j ∧
      (g j).Prime ∧ rateLevel s t (prevJump b n u) < (g j)^3) :
    J v ≤ J u + 3 := by
  obtain ⟨l,hl,hw⟩ := h.full_record hu ht hv
  have hd := (h.rate_run hl hu hv (s:=s) (t:=t) (fun j hj hj' hg => (hf j hj hj' hg).1)).2
  have hp : 0 < rateLevel s t (prevJump b n u) := by
    apply Nat.add_pos_left
    exact Nat.mul_pos hs (by unfold X;omega)
  have hh := prime_cube_word hw hp (by
    intro x hx
    obtain ⟨j,hj,hj',hg,rfl⟩ := hl.mem hx
    obtain ⟨_,h₁,h₂⟩ := hf _ hj hj' hg
    exact ⟨h₁,h₂,hd _ hx⟩)
  rw [hl.size]
  omega

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v : ℕ} {l : List ℕ}


theorem form_det {x y : ℕ} (hl : u*t ≤ s*v) :
    Nat.gcd (s*x+t*y) (u*x+v*y) ∣ (s*v-u*t)*Nat.gcd x y := by
  let d := Nat.gcd (s*x+t*y) (u*x+v*y)
  have h1 : d ∣ s*x+t*y := Nat.gcd_dvd_left _ _
  have h2 : d ∣ u*x+v*y := Nat.gcd_dvd_right _ _
  have hx := Nat.dvd_sub (dvd_mul_of_dvd_left h1 v) (dvd_mul_of_dvd_left h2 t)
  have hy := Nat.dvd_sub (dvd_mul_of_dvd_left h2 s) (dvd_mul_of_dvd_left h1 u)
  have he := Nat.sub_add_cancel hl
  have h3 : (s*x+t*y)*v = (s*v-u*t)*x + (u*x+v*y)*t := by
    linarith only [congrArg (· * x) he]
  have h4 : (u*x+v*y)*s = (s*v-u*t)*y + (s*x+t*y)*u := by
    linarith only [congrArg (· * y) he]
  rw [h3,Nat.add_sub_cancel] at hx
  rw [h4,Nat.add_sub_cancel] at hy
  rw [← Nat.gcd_mul_left]
  exact Nat.dvd_gcd hx hy

namespace Cycle
variable (h : Cycle b n)
include h

theorem rate_factor (hi : b ≤ i) (hn : i < n) (s t : ℕ) :
    rateLevel s t i = (s*denom i+t*heightAfter i)*g i := by
  rw [rateLevel,denom_eq i,h.post_eq hi hn,heightAfter]
  ring

theorem rate_turn (hi : b ≤ i) (hn : i < n) (hl : u*t ≤ s*v) :
    Nat.gcd (rateLevel s t i) (rateLevel u v i) ∣
      (s*v-u*t)*postFactor i*g i := by
  rw [h.rate_factor hi hn,h.rate_factor hi hn,Nat.gcd_mul_right,←height_factor]
  exact mul_dvd_mul (form_det hl) (dvd_refl _)

theorem rate_post (hi : b ≤ i) (hn : i < n) (s t : ℕ) :
    Nat.gcd (rateLevel s t i) (C (i+1)-10) =
      Nat.gcd (s*denom i) (heightAfter i)*g i := by
  rw [h.rate_factor hi hn,h.candidate_post hi hn,Nat.add_sub_cancel,Nat.gcd_mul_right,
    Nat.gcd_add_mul_right_left]


theorem rate_pre (hi : b < i) (hn : i < n) (s t : ℕ) :
    Nat.gcd (rateLevel s t i+10*t*g i) (C i) = Nat.gcd s (heightBefore i)*g i := by
  have hc : (denom i).Coprime (heightBefore i) := by
    rw [heightBefore,heightAfter,add_assoc,show 10*postNum i+10=10*(postNum i+1) by omega,
      Nat.coprime_self_add_right]
    exact (denom_clean i).mul_right (pre_coprime (h.pre_eq hi hn))
  rw [h.rate_factor hi.le hn,h.candidate_pre hi hn,←add_mul,
    show s*denom i+t*heightAfter i+10*t=s*denom i+t*heightBefore i by unfold heightBefore;ring,
    Nat.gcd_mul_right,Nat.gcd_add_mul_right_left,hc.gcd_mul_right_cancel]

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v : ℕ} {l : List ℕ}

namespace Cycle
variable (h : Cycle b n)
include h

theorem rate_return {k q : ℕ} (hj : j ∈ events b n) (hk : k ∈ events b n)
    (hp : prevJump b n j = i) (hq : prevJump b n k = j)
    (h₁ : fixedRate b n s t j) (h₂ : fixedRate b n u v k)
    (hd : q ∣ g i) (he : q ∣ g k) (hl : u*t ≤ s*v) :
    q ∣ (s*v-u*t)*postFactor j := by
  obtain ⟨⟨hb,hn⟩,_⟩ := mem_events.mp hj
  have hi : b ≤ i ∧ i < j := hp ▸ (show b ≤ prevJump b n j ∧ prevJump b n j < j
    from previousAt_bound _ hb)
  have ha := h.rate_move hj h₁
  have hc := h.rate_move hk h₂
  rw [hp] at ha
  rw [hq] at hc
  have hh : q ∣ rateLevel s t j := ha ▸ hd.trans (h.rate_dvd hi.1 (hi.2.trans hn))
  have hv : q ∣ rateLevel u v j := hc.symm ▸ he.trans
    (h.rate_dvd (mem_events.mp hk).1.1.le (mem_events.mp hk).1.2)
  have hco : (g i).Coprime (g j) := by
    have he' := h.neighbor_product hj
    dsimp only at he'
    rw [hp,mul_comm (heightAfter _),mul_comm (heightBefore _)] at he'
    exact common_ten (size_clean i) he'
  exact (hco.of_dvd_left hd).dvd_of_dvd_mul_right
    ((Nat.dvd_gcd hh hv).trans (h.rate_turn hb.le hn hl))

theorem rate_return_prime {k p : ℕ} (hj : j ∈ events b n) (hk : k ∈ events b n)
    (hp : prevJump b n j = i) (hq : prevJump b n k = j)
    (h₁ : fixedRate b n s t j) (h₂ : fixedRate b n u v k)
    (hd : p ∣ g i) (he : p ∣ g k) (hl : u*t ≤ s*v)
    (hr : p.Prime) (hw : gapTime b n j < p) : p ∣ s*v-u*t := by
  apply (hr.dvd_mul.mp (h.rate_return hj hk hp hq h₁ h₂ hd he hl)).resolve_right
  intro hm
  have hv := hm.trans (Nat.gcd_dvd_left (denom j) (postNum j))
  have hxi := hd.trans (size_X i)
  have hxj := hv.trans (show denom j ∣ X j from ⟨_,denom_eq j⟩)
  have hi : i < j := hp ▸ (show prevJump b n j < j from
    (previousAt_bound (events b n) (mem_events.mp hj).1.1).2)
  have hu := x_time_mod hi.le ((x_coprime i).of_dvd_left hxi)
    ((Nat.modEq_zero_iff_dvd.mpr hxi).trans (Nat.modEq_zero_iff_dvd.mpr hxj).symm)
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hi) hu
  unfold gapTime at hw
  unfold prevJump at hp
  omega

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

structure TightCycle (b n : ℕ) : Prop extends NarrowCycle b n where
  fails_adjusted : ¬adjustedBound b n
  fails_rare : ¬rareBound b n
  fifty_fast : 2^38 ≤ K b n+1 ∨ 50 ≤ (highRatio b n 28).card
  length_min : 467 ≤ K b n
  large418 : K b n ≤ 1000 → 418 ≤ G b n
  large335 : K b n ≤ 10^6 → 335 ≤ G b n
  outside364 : K b n ≤ 1000 → 364 ≤ (exceptional b n).card
  three_bases : 3 ≤ (bases b n).card
  trio : (bases b n).card ≤ 3 →
    2^49 ≤ K b n ∧ (∀ p ∈ bases b n, p < 2^153) ∧
    2^(max (49+4*tenth b) (8+9*tenth b)) < (tenth b+1)*(K b n+1)
  support33 : K b n ≤ 10^6 → (∀ i ∈ events b n, ∃ q, 1 < q ∧ q ≤ 100 ∧ q ∣ g i) →
    33 ≤ (bases b n).card
  soft_all : ∀ W A v, B b ≤ W → 1 ≤ A → 2^(v+13)*(A*W) ≤ X b →
    1710+150*A < sqTotal v → ¬softLimit b n W A
  span_all : ∀ D s m, spans b n (fun _ => D) → 1 ≤ D → (bases b n).card ≤ s → 1 ≤ m →
    let H := (2*s+1)*m
    (X b)^m < (48*(spanFactor s H)^2)^m*2^H*D^(m+1)

theorem tight_obstruction (hb : ∃ n, 1 ≤ n ∧ a n = 0 ∧ ¬(X n).Prime) :
    ∃ b n, TightCycle b n ∧ ¬strongBound b n ∧ ¬softBound b n ∧ ¬(X n).Prime := by
  obtain ⟨b,n,hr,ha,hv,hk,hc⟩ := joint_obstruction hb
  have h := hr.chain
  refine ⟨b,n,?_,h.no_strong hc,h.no_soft hc,hc⟩
  exact ⟨hr,ha,hv,hk,h.jumps467 hc,h.above418 hc,h.above335 hc,h.incomparable364 hc,
    h.support_three hc,fun hs => ⟨h.three_huge hc hs,(h.three_small hc hs).2,h.three_counts hc hs rfl⟩,
    h.support33 hc,fun _ _ _ => h.soft_impossible hc,fun _ _ _ => h.support_span hc⟩

theorem of_strong (hf : ∀ b n, TightCycle b n → strongBound b n ∨ softBound b n) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  intro n hn hz
  by_contra hc
  obtain ⟨b,t,h,hr,hs,_⟩ := tight_obstruction ⟨n,hn,hz,hc⟩
  exact (hf b t h).elim hr hs

theorem of_tight (hf : ∀ b n, TightCycle b n → ¬strongBound b n → ¬softBound b n → (X n).Prime) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  intro n hn hz
  by_contra hc
  obtain ⟨b,t,h,hr,hs,ht⟩ := tight_obstruction ⟨n,hn,hz,hc⟩
  exact ht (hf b t h hr hs)

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v : ℕ} {l : List ℕ}

theorem Cycle.rate_quotient (h : Cycle b n) {d : ℕ} (hj : j ∈ events b n)
    (hd : gapTime b n j = t*d) (hr : g j = 1+s*d) :
    let i := prevJump b n j
    ∃ A, 0 < A ∧ A*g j = s*denom i + t*heightAfter i ∧
      A*g i = s*denom j + t*heightAfter j ∧ A*d = denom i + detGap i j ∧
      A ≡ t*heightAfter i [MOD s] := by
  let i := prevJump b n j
  obtain ⟨⟨hl,hn⟩,hg⟩ := mem_events.mp hj
  have hi : b ≤ i ∧ i < j := previousAt_bound _ hl
  have he := h.neighbor_product hj
  change heightAfter i * g i + 10 = heightBefore j * g j at he
  rw [mul_comm (heightAfter _),mul_comm (heightBefore _)] at he
  have hp := common_ten (size_clean i) he
  have hf : fixedRate b n s t j := by
    rw [fixedRate,hd,hr,Nat.add_sub_cancel_left];ring
  have hx := h.rate_move hj hf
  rw [h.rate_factor hi.1 (hi.2.trans hn),h.rate_factor hl.le hn] at hx
  have hv := hp.symm.dvd_of_dvd_mul_right (show g j ∣ (s*denom i+t*heightAfter i)*g i by
    rw [hx]; exact dvd_mul_left _ _)
  obtain ⟨A,hA⟩ := hv
  rw [mul_comm (g j) A] at hA
  have ha : A*g i = s*denom j+t*heightAfter j := by
    apply Nat.eq_of_mul_eq_mul_right (g_positive j)
    rw [mul_right_comm,←hA,hx]
  have hq := (h.neighbor_equations hj).2.1
  change heightAfter i*gapTime b n j=denom i+detGap i j*g j at hq
  rw [hd] at hq
  have hb : A*d = denom i+detGap i j := by
    apply Nat.eq_of_mul_eq_mul_right (g_positive j)
    rw [mul_right_comm,←hA]
    linarith only [hq,congrArg (denom i * ·) hr]
  have hh : 0 < A*d := by rw [hb];exact Nat.add_pos_left (denom_strict i) _
  refine ⟨A,Nat.pos_of_mul_pos_right hh,hA.symm,ha,hb,?_⟩
  have h1 : g j ≡ 1 [MOD s] := by rw [hr];simp [Nat.ModEq]
  have h2 := h1.mul_left A
  rw [mul_one,←hA] at h2
  exact h2.symm.trans (by simp [Nat.ModEq,i])

end ZeroSpacing


