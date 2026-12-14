import Single
namespace A270706
open Finset Real Filter
open scoped Topology
noncomputable section

lemma small_power_tail :
    ∀ᶠ t : ℕ in atTop, TailSmall (t^400) (1/(t:ℝ)^19) := by
  let f := fun q : ℕ => 1/(q:ℝ)^(21/20:ℝ)
  have hs : Summable f := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have ht : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (∑' q, f q)),
    eventually_gt_atTop 0] with t ht ht0
  intro s hq
  calc
    _ ≤ ∑ q ∈ s, (1/(t:ℝ)^20)*f q := by
      apply sum_le_sum
      intro q h
      have h1 : 0 < q := by have := hq q h; omega
      have h2 : ((t:ℝ)^400) ≤ q := by exact_mod_cast (hq q h).le
      have he : (t:ℝ)^20 ≤ (q:ℝ)^(1/20:ℝ) := by
        have hh := Real.rpow_le_rpow (by positivity) h2 (show 0 ≤ (1/20:ℝ) by norm_num)
        rw [←Real.rpow_natCast_mul (by positivity),show ((400:ℕ):ℝ)*(1/20:ℝ) = ↑(20:ℕ)
            by norm_num,Real.rpow_natCast] at hh
        exact hh
      unfold fall f
      rw [show (11/10:ℝ) = 1/20+21/20 by norm_num,Real.rpow_add (by positivity),
        div_mul_div_comm,one_mul]
      gcongr
    _ ≤ (1/(t:ℝ)^20)*t := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((hs.sum_le_tsum s (by intro q _;unfold f;positivity)).trans ht) (by positivity)
    _ = _ := by field_simp

lemma scaled_log (C : ℝ) (k : ℕ) :
    ∀ᶠ t : ℕ in atTop, (C * log t)^k ≤ t := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).const_mul (C^k)
  simp only [one_mul,add_zero,mul_zero,←mul_div_assoc,←mul_pow] at h
  have h' := h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h'.eventually_lt_const zero_lt_one,eventually_gt_atTop (0:ℕ)] with t ha ht
  exact (div_lt_one (by positivity : (0:ℝ) < t)).mp ha |>.le

lemma small_penalty :
    ∀ᶠ t : ℕ in atTop, penalty (t^400) ≤ t := by
  filter_upwards [scaled_log (38403*400) degree] with t h
  unfold penalty
  rw [Nat.cast_pow,Real.log_pow,←mul_assoc]
  exact h


lemma error_eval {t H D W X F : ℝ}
    (ht : 1 ≤ t) (hh : 0 < H) (hD : t^4*H ≤ D) (hD' : D ≤ t*(t^4*H))
    (hw : 0 ≤ W) (hw' : W ≤ t) (hx : 0 < X) (hf : 0 ≤ F) (hf' : F ≤ 3*X/t^19) :
    3*(48*W*H*(t^4*H*H)*X/D + 32768*W^2*D^2*F)*t^3 ≤ 300000*(t^4*H*H)*X := by
  have ht' : 0 < t := by linarith
  have hd0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  calc
    _ ≤ 3*(48*t*H*(t^4*H*H)*X/(t^4*H) +
        32768*t^2*(t*(t^4*H))^2*(3*X/t^19))*t^3 := by gcongr
    _ = (144+294912/t^8)*(t^4*H*H)*X := by field_simp; ring
    _ ≤ _ := by
      gcongr
      have hh1 := one_le_pow₀ (n := 8) ht
      linarith [div_le_self (by norm_num : (0:ℝ) ≤ 294912) hh1]

set_option exponentiation.threshold 512 in
lemma scale_window {a : ℕ} (ha : 2*(400*rangePower)+2 ≤ a) :
    ∀ᶠ t : ℕ in atTop, ∀ {D : ℕ}, t^4*(t^a)^5 ≤ D → D ≤ t*(t^4*(t^a)^5) →
      80*(((t^400)^rangePower:ℕ):ℝ)^2*penalty (t^400) ≤ (t^a:ℕ) ∧
      1+log D ≤ ((t^a:ℕ):ℝ)/(t:ℝ)^19 := by
  have ha' : 21 ≤ a := by
    have : 21 ≤ 2*(400*rangePower)+2 := by decide
    omega
  filter_upwards [small_penalty,scaled_log (5+5*(a:ℝ)) 1,
    eventually_ge_atTop 80] with t hw hlog ht
  intro D hD hD'
  have ht1 : 1 ≤ t := by omega
  have ht2 : (1:ℝ) ≤ t := by exact_mod_cast ht1
  have ht' : 0 < t := ht1
  constructor
  · push_cast
    rw [←pow_mul (t:ℝ) 400 rangePower,←pow_mul (t:ℝ) (400*rangePower) 2]
    calc
      _ ≤ (t:ℝ)*(t:ℝ)^(400*rangePower*2)*t := by
        have hp := penalty_pos (show 2 ≤ t^400 from le_trans (by omega : 2 ≤ t) (Nat.le_self_pow (by decide) _))
        gcongr
        exact_mod_cast ht
      _ = (t:ℝ)^(400*rangePower*2+2) := by rw [pow_add]; ring
      _ ≤ _ := pow_le_pow_right₀ ht2 (by omega)
  · have hd0 : 0 < D := lt_of_lt_of_le (by positivity) hD
    have hlogD := log_le_log (by positivity : (0:ℝ) < D)
      (show (D:ℝ) ≤ t*((t:ℝ)^4*(t^a)^5) by exact_mod_cast hD')
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_pow] at hlogD
    push_cast at hlogD
    rw [pow_one] at hlog
    have h1 : 1+log D ≤ (t:ℝ)^2 := by
      have ht80 : (80:ℝ) ≤ t := by exact_mod_cast ht
      nlinarith
    apply h1.trans
    rw [le_div_iff₀ (by positivity),←pow_add,Nat.cast_pow]
    exact pow_le_pow_right₀ ht2 ha'


def width (t X : ℕ) := t^4*X^5
def slab (t X : ℕ) := width t X * X^5

lemma slab_cut {Y N D H : ℕ} (hd : D = Nat.sqrt Y) (hh : N ≤ H*D)
    {n : ℕ} (h : Y < 8*n+1 ∧ 8*n+1 ≤ Y+N) :
    D ≤ cutoff n ∧ cutoff n ≤ D+H := by
  constructor
  · rw [hd]; exact Nat.sqrt_le_sqrt h.1.le
  · have h2 : Y < (D+1)*(D+1) := by rw [hd];exact Nat.lt_succ_sqrt _
    apply Nat.le_of_lt_succ
    rw [cutoff,Nat.sqrt_lt]
    nlinarith [h.2]

lemma slab_lemmas {t X : ℕ} (ht : 10 ≤ t) (hx : t ≤ X) :
    G (3*X) < width t X ∧ X ≤ width t X ∧
    t*width t X ≤ slab t X ∧ slab t X ≤ (width t X)^2 := by
  have hx0 : 0 < X := by omega
  have h1 : X ≤ X^5 := Nat.le_self_pow (by decide) _
  have h2 : X^5 ≤ width t X := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have h3 : 10^4 ≤ t^4 := Nat.pow_le_pow_left ht _
  have h4 : X^4 ≤ X^5 := Nat.pow_le_pow_right hx0 (by decide)
  have h5 := Nat.mul_le_mul h3 h4
  refine ⟨?_,h1.trans h2,?_,?_⟩
  · have hh : G (3*X) ≤ 4*(3*X)^3*(4*X) :=
      Nat.mul_le_mul_left _ (by omega)
    unfold width
    nlinarith [show 0 < X^4 by positivity]
  · unfold slab
    rw [mul_comm t]
    exact Nat.mul_le_mul_left _ (hx.trans h1)
  · rw [slab,sq]
    exact Nat.mul_le_mul_left _ h2


def OnScale (t X : ℕ) : Prop :=
  ∀ {E : Finset ℕ} {Y : ℕ}, (width t X)^2 ≤ Y → Y ≤ t*(width t X)^2 →
    Within E Y (slab t X) → (∀ n ∈ E, ¬DoubleRep n) →
    E.card*t^3 ≤ 300000*slab t X

set_option exponentiation.threshold 512 in
theorem slab_bound {a : ℕ} (ha : 2*(400*rangePower)+2 ≤ a) :
    ∀ᶠ t : ℕ in atTop, OnScale t (t^a) := by
  filter_upwards [small_power_tail,small_penalty,scale_window ha,eventually_ge_atTop 10]
    with t he hp hw ht
  let X := t^a
  have hx : t ≤ X := Nat.le_self_pow (by omega : a ≠ 0) _
  have hx0 : 0 < X := by omega
  have ht0 : 0 < t := by omega
  have ht1 : 1 ≤ t := ht0
  have hb : 2 ≤ t^400 := le_trans (by omega : 2 ≤ t) (Nat.le_self_pow (by decide) t)
  have hq : (t^400)^rangePower ≤ X := by
    rw [←pow_mul]
    exact Nat.pow_le_pow_right ht0 (by omega)
  have hw0 : 0 < width t X := by unfold width;positivity
  obtain ⟨hg,hxw,hdn,hnd⟩ := slab_lemmas ht hx
  intro E Y hlo hhi h hf
  let D := Nat.sqrt Y
  have hd : width t X ≤ D := Nat.le_sqrt'.mpr hlo
  have hd0 := hw0.trans_le hd
  have hd' : D ≤ t*width t X := by
    have hs : D^2 ≤ Y := by rw [sq];exact Nat.sqrt_le _
    have hh : Y ≤ (t*width t X)^2 := by
      rw [mul_pow]
      exact hhi.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _))
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) (hs.trans hh)
  have hNh : slab t X ≤ X^5*D := by
    rw [slab,mul_comm]
    exact Nat.mul_le_mul_left _ hd
  obtain ⟨hX,hlog⟩ := hw hd hd'
  have hi := interval_bound h hd0 (hd'.trans hdn)
    (hnd.trans (Nat.pow_le_pow_left hd _)) (fun n hn => slab_cut rfl hNh (h n hn))
    hf (hg.trans_le hd) hb (hq.trans (hxw.trans hd)) (hxw.trans hd)
    hX (by positivity : 0 ≤ 1/(t:ℝ)^19) he
  have hl : 0 ≤ log D := log_nonneg (by exact_mod_cast hd0)
  have hF : 1+log D + 2*X*(1/(t:ℝ)^19) ≤ 3*X/(t:ℝ)^19 := by
    change 1+log D ≤ (X:ℝ)/(t:ℝ)^19 at hlog
    simp only [div_eq_mul_inv] at hlog ⊢
    linarith
  have hr : 3*errorSize D (X^5) (slab t X) X (t^400) (1/(t:ℝ)^19)*(t:ℝ)^3 ≤
      300000*(slab t X:ℝ)*X := by
    unfold errorSize slab width
    push_cast
    exact error_eval (by exact_mod_cast ht1) (by positivity)
      (by exact_mod_cast hd) (by exact_mod_cast hd') (penalty_pos hb).le hp
      (by positivity) (by positivity) hF
  have hi' := (mul_le_mul_of_nonneg_right hi (show 0 ≤ (t:ℝ)^3 by positivity)).trans hr
  rw [mul_right_comm] at hi'
  have hx' : (0:ℝ) < X := by positivity
  exact_mod_cast le_of_mul_le_mul_right hi' hx'


theorem scale_count {t X : ℕ} (ht : 1 ≤ t) (hx : 0 < X) (h : OnScale t X)
    {E : Finset ℕ} (he : ∀ n ∈ E, 8*n+1 ≤ t*(width t X)^2)
    (hf : ∀ n ∈ E, ¬DoubleRep n) :
    E.card ≤ 300001*(width t X)^2 := by
  let M := (width t X)^2
  let N := slab t X
  have ht0 : 0 < t := ht
  have hn : 0 < N := by unfold N slab width; positivity
  have hm : M = t^4*N := by unfold M N slab width; ring
  have ht' : t*M = t^5*N := by rw [hm]; ring
  let Y := fun k => M+k*N
  let F := fun k => E.filter fun n => Y k < 8*n+1 ∧ 8*n+1 ≤ Y k+N
  have hs : E ⊆ range M ∪ (range (t^5)).biUnion F := by
    intro n h1
    have h2 : 8*n+1 ≤ t*M := he n h1
    by_cases hl : 8*n+1 ≤ M
    · exact mem_union_left _ (mem_range.mpr (by omega))
    let k := (8*n-M)/N
    have hk : k < t^5 := (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
    have hb : k*N ≤ 8*n-M := Nat.div_mul_le_self _ _
    have hc : 8*n-M < (k+1)*N := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self k)
    rw [add_mul,one_mul] at hc
    exact mem_union_right _ (mem_biUnion.mpr ⟨k,mem_range.mpr hk,
      mem_filter.mpr ⟨h1,by unfold Y;constructor <;>omega⟩⟩)
  have hu (k : ℕ) : (F k).card*t^3 ≤ 300000*N := by
    rcases (F k).eq_empty_or_nonempty with h0|⟨n,h1⟩
    · simp [h0]
    obtain ⟨hn,h2,_⟩ := mem_filter.mp h1
    exact h (Nat.le_add_right M (k*N)) (le_trans h2.le (he n hn))
      (fun _ hh => (mem_filter.mp hh).2) (fun n hh => hf n (mem_filter.mp hh).1)
  have hc : (∑ k ∈ range (t^5), (F k).card) ≤ 300000*M := by
    apply le_of_mul_le_mul_right _ (pow_pos ht0 3)
    rw [sum_mul]
    apply (sum_le_sum fun k _ => hu k).trans
    rw [sum_const,smul_eq_mul,card_range]
    have h1 : t^5 ≤ t^7 := Nat.pow_le_pow_right ht0 (by decide)
    rw [hm]
    rw [show 300000*(t^4*N)*t^3 = t^7*(300000*N) by ring]
    exact Nat.mul_le_mul_right _ h1
  have h1 := (card_le_card hs).trans (card_union_le _ _)
  rw [card_range] at h1
  have h2 := (show ((range (t^5)).biUnion F).card ≤ _ from card_biUnion_le).trans hc
  change E.card ≤ 300001*M
  omega


lemma upper_root {k t0 N : ℕ} (ht0 : 1 ≤ t0) (hn : 0 < N) :
    ∃ t : ℕ, t0 ≤ t ∧ 8*N+1 ≤ t^(k+1) ∧ t^(k+1) ≤ (t0^(k+1)+2^(k+1)*8)*N := by
  have hex : ∃ t : ℕ, t0 ≤ t ∧ 8*N+1 ≤ t^(k+1) :=
    ⟨t0+(8*N+1),by omega,le_trans (by omega : 8*N+1 ≤ t0+(8*N+1))
      (Nat.le_self_pow (Nat.succ_ne_zero _) _)⟩
  let t := Nat.find hex
  obtain ⟨h1,h2⟩ := (show t0 ≤ t ∧ 8*N+1 ≤ t^(k+1) from Nat.find_spec hex)
  refine ⟨t,h1,h2,?_⟩
  rcases h1.eq_or_lt with h|h
  · rw [←h]
    exact le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ hn)
  · have h3 : (t-1)^(k+1) ≤ 8*N := by
      have hh := Nat.find_min hex (show t-1 < t by omega)
      exact le_of_not_gt fun e => hh ⟨by omega,e⟩
    calc
      _ ≤ (2*(t-1))^(k+1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ 2^(k+1)*(8*N) := by rw [mul_pow]; gcongr
      _ ≤ _ := by rw [←mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

lemma width_sq (t a : ℕ) : (width t (t^a))^2 = t^(8+10*a) := by
  unfold width
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_add]
  congr 1
  ring

def PowerSaving (k : ℕ) : Prop :=
  ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ E : Finset ℕ, (∀ n ∈ E, n ≤ N) →
    (∀ n ∈ E, ¬DoubleRep n) → E.card^(k+1) ≤ C*N^k

theorem saving_at {a : ℕ} (ha : 2*(400*rangePower)+2 ≤ a) : PowerSaving (8+10*a) := by
  let k := 8+10*a
  obtain ⟨t0,ht⟩ := eventually_atTop.mp ((slab_bound ha).and (eventually_ge_atTop 1))
  let c := t0^(k+1)+2^(k+1)*8
  refine ⟨300001^(k+1)*c^k,?_⟩
  intro N hN E h1 h2
  obtain ⟨t,ht1,ht2,ht3⟩ := upper_root (k := k) (ht t0 le_rfl).2 hN
  obtain ⟨h,h0⟩ := ht t ht1
  have he : E.card ≤ 300001*t^k := by
    rw [show t^k = (width t (t^a))^2 from (width_sq ..).symm]
    apply scale_count h0 (pow_pos (show 0 < t from h0) a) h _ h2
    intro n hn
    rw [width_sq,mul_comm t,←pow_succ]
    exact le_trans (by gcongr;exact h1 n hn : 8*n+1 ≤ 8*N+1) ht2
  change E.card^(k+1) ≤ 300001^(k+1)*c^k*N^k
  apply (Nat.pow_le_pow_left he (k+1)).trans
  rw [mul_pow,←pow_mul,mul_comm k, pow_mul, mul_assoc,←mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht3 k)

theorem power_saving : ∃ k : ℕ, 0 < k ∧ PowerSaving k :=
  ⟨_,by omega,saving_at (a := 200000000000000) (by decide)⟩

end
end A270706
#print axioms A270706.power_saving
