import Cube
open Finset OMA.S_oeis_a268298
namespace A268298

lemma sum_opposing {α : Type*} (S : Finset α) (w : α → ℤ) (he : ∑ i ∈ S,w i = 0)
    {j : α} (hj : j ∈ S) :
    |w j| ≤ ∑ i ∈ S with w i*w j < 0, |w i| := by
  have h := sum_filter_add_sum_filter_not S (fun i => w i*w j < 0) w
  rw [he] at h
  have h1 := abs_sum_le_sum_abs w (S.filter fun i => w i*w j < 0)
  rw [eq_neg_of_add_eq_zero_left h,abs_neg] at h1
  have hj' : j ∈ S.filter fun i => ¬ w i*w j < 0 :=
    mem_filter.mpr ⟨hj,not_lt.mpr (mul_self_nonneg _)⟩
  rcases lt_trichotomy (w j) 0 with hneg|hz|hpos
  · have h2 := single_le_sum (f := fun i => -w i) (fun i hi => by
      have := (mem_filter.mp hi).2
      exact neg_nonneg.mpr (le_of_not_gt (fun h' => this (mul_neg_of_pos_of_neg h' hneg)))) hj'
    rw [sum_neg_distrib] at h2
    rw [abs_of_neg hneg]
    exact h2.trans ((neg_le_abs _).trans h1)
  · rw [hz,abs_zero]
    exact sum_nonneg fun _ _ => abs_nonneg _
  · have h2 := single_le_sum (f := w) (fun i hi => by
      have := (mem_filter.mp hi).2
      exact le_of_not_gt (fun h' => this (mul_neg_of_neg_of_pos h' hpos))) hj'
    rw [abs_of_pos hpos]
    exact h2.trans ((le_abs_self _).trans h1)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 5000 in
lemma small_eight_test : ∀ i : Fin 125,
    let D := i.val+3
    let b := (D+7)/8
    2*fastC (D*(5*D/2)/b) (b-1) ≤ fastC ((3*D+1)/2) (D-1) := by
  decide +kernel

lemma eight_all {D l : ℕ} (hd : 3 ≤ D) (hl : 3*D ≤ 2*l) (hu : 2*l ≤ 5*D) :
    2*mag (D*l) ((D+7)/8) ≤ mag (D*l) D := by
  by_cases h : 128 ≤ D
  · exact (eight_final h hl hu rfl).le
  have hh : 2*(D*(5*D/2)/((D+7)/8)).choose ((D+7)/8-1) ≤ ((3*D+1)/2).choose (D-1) := by
    simpa only [Nat.sub_add_cancel hd,Nat.choose_eq_descFactorial_div_factorial,fastC]
      using small_eight_test ⟨D-3,by omega⟩
  rw [mag_prod (by omega : 0 < D) rfl]
  apply le_trans _ (hh.trans (Nat.choose_le_choose _ (by omega)))
  exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _
    (Nat.div_le_div_right (Nat.mul_le_mul_left D (by omega : l ≤ 5*D/2))))

lemma abs_G_small {P t f g : ℕ} (ht : 2 < t) (hf : 0 < f) (hg : 0 < g)
    (he : P=t*g*f) (h : 9*(min (t*g) f)^2 ≤ P) :
    |G (t*g) f| ≤ (mag P (min (t*g) f) : ℤ) := by
  have hh := Nat.le_mul_of_pos_right t hg
  by_cases hf1 : f=1
  · rw [hf1,G_unit (by omega),abs_zero];positivity
  rw [G,if_neg hf1,if_neg (by omega : t*g ≠ 1),sub_zero,add_zero]
  exact (abs_B_min (by omega) hf he h).le

lemma abs_G_big {D l t f g : ℕ} (ht : 2 < t) (hf : 1 < f) (hg : 0 < g)
    (hd : 3 ≤ D) (hl : 3*D ≤ 2*l) (hp : t*g*f=D*l) (h : min (t*g) f=D) :
    |G (t*g) f| = (mag (D*l) D : ℤ) := by
  have hh := Nat.le_mul_of_pos_right t hg
  rw [G,if_neg hf.ne',if_neg (by omega : t*g ≠ 1),sub_zero,add_zero]
  have he : |B l D| = (mag (D*l) D : ℤ) := by
    rw [mag_prod (by omega : 0 < D) rfl,B,F,F,Nat.choose_eq_zero_of_lt (by omega : D < l-1),
      Nat.cast_zero,mul_zero,sub_zero,abs_mul]
    simp
  rcases min_choice (t*g) f with hx|hy
  · have h1 := hx.symm.trans h
    rw [h1] at hp ⊢
    rw [Nat.eq_of_mul_eq_mul_left (by omega : 0 < D) hp,
      show B D l = -B l D by unfold B;ring,abs_neg]
    exact he
  · have h1 := hy.symm.trans h
    rw [h1,mul_comm (t*g)] at hp
    rw [h1,Nat.eq_of_mul_eq_mul_left (by omega : 0 < D) hp]
    exact he

lemma abs_G_small8 {P t f g : ℕ} (ht : 2 < t) (hf : 0 < f) (hg : 0 < g)
    (he : P=t*g*f) (h : 8*(min (t*g) f)^2 ≤ P) :
    |G (t*g) f| ≤ (mag P (min (t*g) f) : ℤ) := by
  have hh := Nat.le_mul_of_pos_right t hg
  by_cases hf1 : f=1
  · rw [hf1,G_unit (by omega),abs_zero];positivity
  rw [G,if_neg hf1,if_neg (by omega : t*g ≠ 1),sub_zero,add_zero]
  have hP : P=min (t*g) f * max (t*g) f := by
    rw [he];rcases le_total (t*g) f with h|h
    · rw [min_eq_left h,max_eq_right h]
    rw [min_eq_right h,max_eq_left h,mul_comm]
  rw [hP] at h ⊢
  have hle : 8*min (t*g) f ≤ max (t*g) f :=
    (Nat.mul_le_mul_left_iff (by omega : 0 < min (t*g) f)).mp (by nlinarith)
  exact (last_abs (by omega) (by omega) (he.symm.trans hP) rfl).le

lemma opposing_exists8 {M k f g D l b : ℕ} (h3 : ¬3 ∣ M)
    (he : a (3^k*M)=1) (hf : 1 < f) (hg : 0 < g) (hfg : f*g=M)
    (hD : min (3^(k+1)*g) f = D) (hp : 3^(k+1)*M = D*l)
    (hd : 3 ≤ D) (hl : 3*D ≤ 2*l)
    (hb : 8*b^2 ≤ D*l) (hc : ∑ i ∈ Ico 1 (b+1), mag (D*l) i < mag (D*l) D) :
    ∃ x y : ℕ, 1 < x ∧ 0 < y ∧ x*y=M ∧
      G (3^(k+1)*y) x * G (3^(k+1)*g) f < 0 ∧ b < min (3^(k+1)*y) x := by
  let t := 3^(k+1)
  let S := M.divisorsAntidiagonal
  let w := fun z : ℕ × ℕ => G (t*z.2) z.1
  let Z := fun z : ℕ × ℕ => min (t*z.2) z.1
  let T := S.filter fun z => w z*w (f,g)<0
  have ht : 2 < t := by unfold t;rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  have hM : 0 < M := hfg ▸ Nat.mul_pos (by omega) hg
  have hr := residual (k := k) hM h3
  rw [he,sub_self] at hr
  have hw := sum_opposing S w hr.symm (j := (f,g)) (Nat.mem_divisorsAntidiagonal.mpr ⟨hfg,hM.ne'⟩)
  have ht3 : 3 ∣ t := dvd_pow_self _ (by omega)
  have hpos (z : ℕ × ℕ) (hz : z ∈ T) : 1 < z.1 ∧ 0 < z.2 ∧ z.1*z.2=M := by
    have hz' := (mem_filter.mp hz).1
    have h1 := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz')
    have h2 := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz')
    refine ⟨?_,h2,(Nat.mem_divisorsAntidiagonal.mp hz').1⟩
    by_contra! h
    have hneg := (mem_filter.mp hz).2
    simp [w,show z.1=1 by omega,G_unit (by nlinarith : 2 < t*z.2)] at hneg
  suffices h : ∃ z ∈ T, b < Z z by
    obtain ⟨z,hz,hh⟩ := h
    obtain ⟨h1,h2,h3'⟩ := hpos z hz
    exact ⟨z.1,z.2,h1,h2,h3',(mem_filter.mp hz).2,hh⟩
  by_contra! ht'
  have hs : T.image Z ⊆ Ico 1 (b+1) := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    obtain ⟨h1,h2,_⟩ := hpos z hz
    exact mem_Ico.mpr ⟨le_min (by nlinarith) (by omega),Nat.lt_succ_of_le (ht' z hz)⟩
  have hh := sum_le_sum_of_subset_of_nonneg (f := mag (D*l)) hs (fun _ _ _ => Nat.zero_le _)
  have hi : Set.InjOn Z ↑T := (min_inj (by omega) ht3 h3).mono (filter_subset _ _)
  rw [sum_image hi] at hh
  have hle : (∑ z ∈ T, |w z|) ≤ ∑ z ∈ T, (mag (D*l) (Z z) : ℤ) := by
    apply sum_le_sum
    intro z hz
    obtain ⟨h1,h2,hz'⟩ := hpos z hz
    apply abs_G_small8 ht (by omega) h2
    · rw [← hp,← hz'];dsimp [t];ring
    · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ht' z hz) 2)).trans hb
  have hj : |w (f,g)| = (mag (D*l) D : ℤ) :=
    abs_G_big ht hf hg hd hl (by rw [← hp,← hfg];dsimp [t];ring) hD
  rw [hj] at hw
  rw [← Nat.cast_sum] at hle
  exact (not_le_of_gt (hh.trans_lt hc)) (by exact_mod_cast hw.trans hle)

lemma opposing_exists {M k f g D l b : ℕ} (h3 : ¬3 ∣ M)
    (he : a (3^k*M)=1) (hf : 1 < f) (hg : 0 < g) (hfg : f*g=M)
    (hD : min (3^(k+1)*g) f = D) (hp : 3^(k+1)*M = D*l)
    (hd : 3 ≤ D) (hl : 3*D ≤ 2*l)
    (hb : 9*b^2 ≤ D*l) (hc : ∑ i ∈ Ico 1 (b+1), mag (D*l) i < mag (D*l) D) :
    ∃ x y : ℕ, 1 < x ∧ 0 < y ∧ x*y=M ∧
      G (3^(k+1)*y) x * G (3^(k+1)*g) f < 0 ∧ b < min (3^(k+1)*y) x :=
  opposing_exists8 h3 he hf hg hfg hD hp hd hl (by omega) hc

def cutoff (D l : ℕ) :=
  if 9*D ≤ l then D-1 else if 5*D ≤ 2*l then D/2 else (D+7)/8

lemma cutoff_estimate {D l : ℕ} (hd : 3 ≤ D) (hl : 3*D ≤ 2*l) :
    9*(cutoff D l)^2 ≤ D*l ∧
    ∑ i ∈ Ico 1 (cutoff D l+1), mag (D*l) i < mag (D*l) D := by
  rw [cutoff]
  split
  next h =>
    have h1 : 9*D^2 ≤ D*l := by nlinarith [Nat.mul_le_mul_right D h]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ D)]
    exact ⟨(Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left (Nat.sub_le D 1) 2)).trans h1,
      mag_total (by omega) h1⟩
  split
  next h =>
    have h1 : 9*(D/2)^2 ≤ D*l := by
      nlinarith [Nat.pow_le_pow_left (by omega : 2*(D/2) ≤ D) 2,Nat.mul_le_mul_left D h]
    refine ⟨h1,?_⟩
    have h2 := mag_total (by omega : 0 < D/2) h1
    have h3 := last_term (by omega) h
    rw [sum_Ico_succ_top (by omega : 1 ≤ D/2)]
    omega
  next h =>
    have h1 : 9*((D+7)/8)^2 ≤ D*l := by
      nlinarith [Nat.mul_le_mul (by omega : 3*((D+7)/8) ≤ D) (by omega : 3*((D+7)/8) ≤ l)]
    refine ⟨h1,?_⟩
    have h2 := mag_total (by omega : 0 < (D+7)/8) h1
    have h3 := eight_all hd hl (by omega)
    rw [sum_Ico_succ_top (by omega : 1 ≤ (D+7)/8)]
    omega

theorem opposition {M k f g D l : ℕ} (h3 : ¬3 ∣ M)
    (he : a (3^k*M)=1) (hf : 1 < f) (hg : 0 < g) (hfg : f*g=M)
    (hD : min (3^(k+1)*g) f = D) (hp : 3^(k+1)*M = D*l)
    (hd : 3 ≤ D) (hl : 3*D ≤ 2*l) :
    ∃ x y : ℕ, 1 < x ∧ 0 < y ∧ x*y=M ∧
      G (3^(k+1)*y) x * G (3^(k+1)*g) f < 0 ∧
      cutoff D l < min (3^(k+1)*y) x :=
  opposing_exists h3 he hf hg hfg hD hp hd hl (cutoff_estimate hd hl).1 (cutoff_estimate hd hl).2

lemma G_odd_pos {u v : ℕ} (ho : Odd u) (hv : Odd v) (hv' : 1 < v) (huv : v < u) :
    0 < G u v := by
  have hh : v+1 < u := by
    obtain ⟨x,hx⟩ := ho
    obtain ⟨y,hy⟩ := hv
    omega
  rw [G_F hv' hh,F_odd _ hv]
  exact_mod_cast Nat.choose_pos (by omega : v-1 ≤ u)
