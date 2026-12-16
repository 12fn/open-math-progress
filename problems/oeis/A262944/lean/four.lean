import Mathlib
namespace QuarticShift

namespace Waves

noncomputable section
open Finset
open scoped Classical

def Near (α ε : ℝ) := ∃ a : ℤ, |α - a| ≤ ε

lemma closeTwo {s : Finset ℕ} {ε : ℝ} (e : ℕ → ℝ)
    (hε : 0 < ε) (hL : 2 ≤ s.card) (he : ∀ h ∈ s, |e h| ≤ ε) :
    ∃ i ∈ s, ∃ j ∈ s, i < j ∧ |e j-e i| * s.card ≤ 5*ε := by
  let f (h : ℕ) := (e h + ε) * (s.card:ℝ) / (5*ε)
  have hL' : (2:ℝ) ≤ s.card := by exact_mod_cast hL
  have hz (h) (hh : h ∈ s) : 0 ≤ f h := by
    have h0 : 0 ≤ e h + ε := by linarith [(abs_le.mp (he h hh)).1]
    unfold f
    positivity
  have hm : Set.MapsTo (fun h => ⌊f h⌋₊) ↑s ↑(range (s.card-1)) := by
    intro h hh
    apply mem_range.mpr
    apply (Nat.floor_lt (hz _ hh)).mpr
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    apply (div_lt_iff₀ (by positivity : 0 < 5*ε)).mpr
    nlinarith [(abs_le.mp (he h hh)).2]
  obtain ⟨i,hi,j,hj,hne,hf⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by rw [card_range];omega : (range (s.card-1)).card < s.card) hm
  have h1 := Nat.floor_le (hz i hi)
  have h2 := Nat.floor_le (hz j hj)
  have h3 := Nat.lt_floor_add_one (f i)
  have h4 := Nat.lt_floor_add_one (f j)
  rw [hf] at h1 h3
  have hl : |f j - f i| ≤ 1 := by rw [abs_le];constructor <;> linarith
  rw [show f j - f i = (e j-e i)*(s.card:ℝ)/(5*ε) by dsimp [f];ring,
    abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) s.card),abs_of_pos (by positivity : 0 < 5*ε),
    div_le_iff₀ (by positivity),one_mul] at hl
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨i,hi,j,hj,h,hl⟩
  · exact ⟨j,hj,i,hi,h,by rwa [abs_sub_comm]⟩

lemma firstDenom {M : ℕ} {s : Finset ℕ} {α ε : ℝ} (hs : s ⊆ range M)
    (hε : 0 < ε) (hL : 2 ≤ s.card)
    (he : ∀ h ∈ s, Near (h*α) ε) :
    ∃ q : ℕ, 0 < q ∧ q ≤ M ∧ Near (q*α) (5*ε/s.card) := by
  choose! k hk using he
  obtain ⟨i,hi,j,hj,hij,h⟩ := closeTwo (fun i => i*α - k i) hε hL hk
  refine ⟨j-i,by omega,by have := mem_range.mp (hs hj);omega,k j-k i,?_⟩
  rw [Nat.cast_sub hij.le,Int.cast_sub,show ((j:ℝ)-i)*α-((k j:ℝ)-k i) =
    (j*α-k j)-(i*α-k i) by ring]
  exact (le_div_iff₀ (by exact_mod_cast (show 0<s.card by omega) : (0:ℝ) < s.card)).mpr h

lemma minimalGap {α T : ℝ} {q i j : ℕ} {a b c : ℤ}
    (ha : |q*α-a| ≤ T)
    (hmin : ∀ m : ℕ, 0 < m → m < q → ¬Near (m*α) T)
    (hij : i<j) (hd : j-i<q) (ht : (q:ℤ)*b-a*i = q*c-a*j) : False := by
  apply hmin (j-i) (by omega) hd
  refine ⟨c-b,?_⟩
  rw [Nat.cast_sub hij.le,Int.cast_sub]
  have ht' := congrArg (fun z : ℤ => (z:ℝ)) ht
  push_cast at ht'
  have he : (q:ℝ) * (((j:ℝ)-i)*α-((c:ℝ)-b)) = ((j:ℝ)-i)*(q*α-a) := by
    linear_combination ht'
  have hq' : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hij' : (0:ℝ) ≤ (j:ℝ)-i := sub_nonneg.mpr (by exact_mod_cast hij.le)
  have hd' : (j:ℝ)-i ≤ q := by rw [← Nat.cast_sub hij.le];exact_mod_cast hd.le
  apply le_of_mul_le_mul_left _ hq'
  rw [← abs_of_pos hq',← abs_mul,he,abs_mul,abs_of_nonneg hij',abs_of_pos hq']
  exact mul_le_mul hd' ha (abs_nonneg _) hq'.le

lemma integerCount (R : ℝ) (hr : 0 ≤ R) :
    ((Icc (-⌊R⌋) ⌊R⌋).card : ℝ) ≤ 2*R+1 := by
  have hf := Int.floor_nonneg.mpr hr
  have he : (((Icc (-⌊R⌋) ⌊R⌋).card:ℕ):ℤ) = ⌊R⌋+1 - -⌊R⌋ := by
    rw [Int.card_Icc,Int.toNat_of_nonneg (by omega)]
  have he' := congrArg (fun z : ℤ => (z:ℝ)) he
  push_cast at he'
  linarith [Int.floor_le R]

lemma concentration {M : ℕ} {s : Finset ℕ} {α ε : ℝ} (hs : s ⊆ range M)
    (hε : 0 < ε) (hL : 2 ≤ s.card) (hsize : 32*M*ε < s.card)
    (he : ∀ h ∈ s, Near (h*α) ε) :
    ∃ q : ℕ, 0 < q ∧ q*s.card ≤ 8*M ∧ Near (q*α) (5*ε/s.card) := by
  let T := 5*ε/s.card
  have hL' : (0:ℝ) < s.card := by exact_mod_cast (show 0 < s.card by omega)
  have H := firstDenom hs hε hL he
  let q := Nat.find H
  obtain ⟨hq,hqM,a,ha⟩ := Nat.find_spec H
  change 0 < q at hq
  change q ≤ M at hqM
  change |q*α-a| ≤ T at ha
  have hmin (m : ℕ) (hm : 0 < m) (hl : m<q) (ht : Near (m*α) T) : False :=
    Nat.find_min H hl ⟨hm,hl.le.trans hqM,ht⟩
  choose! k hk using he
  let t (h : ℕ) := (q:ℤ)*k h-a*h
  let R := q*ε+1
  have hT : M*T ≤ 1 := by
    rw [show M*T=(M*(5*ε))/s.card by unfold T;ring,div_le_iff₀ hL']
    nlinarith
  have ht (h) (hh : h ∈ s) : |(t h:ℝ)| ≤ R := by
    have hM : (h:ℝ) ≤ M := by exact_mod_cast (mem_range.mp (hs hh)).le
    rw [show (t h:ℝ) = h*(q*α-a) - q*(h*α-k h) by unfold t;push_cast;ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) h),
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q)]
    rw [show R = 1 + q*ε by dsimp [R];ring]
    exact add_le_add ((mul_le_mul hM ha (abs_nonneg _) (by positivity)).trans hT)
      (mul_le_mul_of_nonneg_left (hk h hh) (by positivity))
  have hc : s.card ≤ (Icc (-⌊R⌋) ⌊R⌋).card * (M/q+1) := by
    rw [← card_range (M/q+1),← card_product]
    apply card_le_card_of_injOn (fun h => (t h,h/q))
    · intro h hh
      have hw : |t h| ≤ ⌊R⌋ := Int.le_floor.mpr (by rw [Int.cast_abs]; exact ht h hh)
      refine mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp hw),mem_range.mpr ?_⟩
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (hs hh)).le)
    · intro i _ j _ h
      have ht' : t i = t j := congrArg Prod.fst h
      have hd : i/q=j/q := congrArg Prod.snd h
      have hi := Nat.lt_mul_div_succ i hq
      have hj := Nat.lt_mul_div_succ j hq
      have h1 := Nat.mul_div_le i q
      have h2 := Nat.mul_div_le j q
      rw [hd,mul_add,mul_one] at hi
      rw [hd] at h1
      rw [mul_add,mul_one] at hj
      rcases lt_trichotomy i j with h|h|h
      · exact (minimalGap ha hmin h (by omega) ht').elim
      · exact h
      · exact (minimalGap ha hmin h (by omega) ht'.symm).elim
  refine ⟨q,hq,?_,⟨a,ha⟩⟩
  have hc' : s.card*q ≤ (Icc (-⌊R⌋) ⌊R⌋).card * (2*M) := by
    apply (Nat.mul_le_mul_right q hc).trans
    rw [mul_assoc,mul_comm (M/q+1),mul_add,mul_one]
    exact Nat.mul_le_mul_left _ (by have := Nat.mul_div_le M q; omega)
  have hl : (s.card:ℝ)*q ≤ (2*R+1)*(2*M) :=
    (show (s.card:ℝ)*q ≤ ((Icc (-⌊R⌋) ⌊R⌋).card:ℝ)*(2*M) by exact_mod_cast hc').trans
      (mul_le_mul_of_nonneg_right (integerCount R (by unfold R;positivity)) (by positivity))
  have hz := mul_le_mul_of_nonneg_right hsize.le (Nat.cast_nonneg (α:=ℝ) q)
  unfold R at hl
  exact_mod_cast (show (q:ℝ)*s.card ≤ 8*M by linarith)

def phase (x : ℝ) : ℂ := Complex.exp (Complex.I * (↑(2*Real.pi*x):ℂ))
def wave (P : ℕ → ℝ) (N : ℕ) := ∑ h ∈ range N, phase (P h)
def delta (P : ℕ → ℝ) (h i : ℕ) := P (i+h)-P i

lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

lemma phase_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_I_mul_ofReal _

lemma phase_int (a : ℤ) : phase a = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I a using 2
  push_cast
  ring

lemma phase_neg (x : ℝ) : phase (-x) = starRingEnd ℂ (phase x) := by
  unfold phase
  rw [← Complex.exp_conj]
  simp [Complex.conj_I,map_ofNat]

lemma phase_sub (x y : ℝ) : phase (x-y) = phase x * starRingEnd ℂ (phase y) := by
  rw [sub_eq_add_neg,phase_add,phase_neg]

lemma waveBound (P : ℕ → ℝ) (N : ℕ) : ‖wave P N‖ ≤ N := by
  apply (norm_sum_le _ _).trans
  simp [phase_norm]

lemma phaseLower (x : ℝ) : 4*|x-round x| ≤ ‖phase x-1‖ := by
  let t := x - (round x:ℝ)
  have ht : |t| ≤ 1/2 := abs_sub_round _
  have he : phase t = phase x := by rw [show t = x-round x from rfl,phase_sub,phase_int,map_one,mul_one]
  rw [← he,phase,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
    show 2*Real.pi*t/2 = Real.pi*t by ring,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hp := Real.pi_pos
  have h := Real.mul_le_sin (mul_nonneg hp.le (abs_nonneg t))
    (by nlinarith : Real.pi*|t| ≤ Real.pi/2)
  rw [show 2/Real.pi * (Real.pi*|t|) = 2*|t| by field_simp] at h
  change 4*|t| ≤ _
  rcases le_total 0 t with ht0|ht0
  · rw [abs_of_nonneg ht0] at h ⊢
    linarith [le_abs_self (Real.sin (Real.pi*t))]
  · rw [abs_of_nonpos ht0,mul_neg Real.pi,Real.sin_neg] at h
    rw [abs_of_nonpos ht0]
    linarith [neg_le_abs (Real.sin (Real.pi*t))]

lemma linearBound {P : ℕ → ℝ} {α β : ℝ} (h : ∀ i, P i = α*i+β) (N : ℕ) :
    ‖wave P N‖*|α-round α| ≤ 1 := by
  have he (i : ℕ) : phase (P i) = (phase α)^i * phase β := by
    rw [h,phase_add]
    congr 1
    unfold phase
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  have hw : wave P N = (∑ i ∈ range N, (phase α)^i) * phase β := by
    simp only [wave,he,sum_mul]
  rw [hw,norm_mul,phase_norm,mul_one]
  have hh := congrArg (fun z : ℂ => ‖z‖) (geom_sum_mul (phase α) N)
  rw [norm_mul] at hh
  have ht := norm_sub_le ((phase α)^N) 1
  rw [norm_pow,phase_norm,one_pow,norm_one] at ht
  linarith [mul_le_mul_of_nonneg_left (phaseLower α)
    (norm_nonneg (∑ i ∈ range N, (phase α)^i))]

lemma triangleSum (P : ℕ → ℝ) (N : ℕ) :
    ‖wave P N‖^2 ≤ 2 * ∑ h ∈ range N, ‖wave (delta P h) (N-h)‖ := by
  let f (i j : ℕ) := (phase (P j-P i)).re
  let g (i j : ℕ) := if i≤j then f i j else 0
  have symm (i j : ℕ) : f i j = f j i := by
    dsimp [f]
    rw [← neg_sub,phase_neg,Complex.conj_re]
  have h1 : ‖wave P N‖^2 = ∑ i ∈ range N, ∑ j ∈ range N, f i j := by
    have ht := congrArg Complex.re (Complex.mul_conj' (wave P N))
    rw [← Complex.ofReal_pow,Complex.ofReal_re] at ht
    rw [← ht,mul_comm]
    simp only [wave,map_sum,sum_mul,mul_sum,f,phase_sub,Complex.re_sum]
    rw [sum_comm]
    simp only [mul_comm]
  have h2 : (∑ i ∈ range N, ∑ j ∈ range N, g i j) =
      ∑ h ∈ range N, (wave (delta P h) (N-h)).re := by
    have hs (i : ℕ) : (∑ j ∈ range N, g i j) =
        ∑ h ∈ range N, if h+i<N then f i (i+h) else 0 := by
      have he : (range N).filter (fun j => i≤j) = Ico i N := by ext; simp [and_comm]
      have he' : (range N).filter (fun h => h+i<N) = range (N-i) := by
        ext; simp only [mem_filter,mem_range];omega
      dsimp only [g]
      rw [← sum_filter,he,sum_Ico_eq_sum_range,← sum_filter,he']
    simp_rw [hs]
    rw [sum_comm]
    apply sum_congr rfl
    intro h _
    have he : (range N).filter (fun i => h+i<N) = range (N-h) := by
      ext; simp only [mem_filter,mem_range];omega
    rw [← sum_filter,he,wave,Complex.re_sum]
    rfl
  have h3 : (∑ i ∈ range N, ∑ j ∈ range N, f i j) ≤
      ∑ i ∈ range N, ∑ j ∈ range N, (g i j + g j i) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rcases lt_trichotomy i j with h|h|h
    · simp [g,h.le,not_le.mpr h]
    · subst j; simp [g,f,phase]
    · simp [g,h.le,not_le.mpr h,symm j i]
  simp only [sum_add_distrib] at h3
  rw [sum_comm (f := fun i j => g j i),h2] at h3
  rw [h1,two_mul]
  have hl := sum_le_sum (s:=range N) (fun h _ => Complex.re_le_norm (wave (delta P h) (N-h)))
  exact h3.trans (add_le_add hl hl)

def scale (M j : ℕ) : ℝ := (M:ℝ)/2^j
def level (F : ℕ → ℝ) (N M j : ℕ) :=
  (range N).filter fun h => scale M (j+1) ≤ F h

lemma scale_pos {M : ℕ} (hM : 0<M) (i : ℕ) : 0 < scale M i := by
  unfold scale
  positivity

lemma levelBound (F : ℕ → ℝ) {M N : ℕ} (hM : 0<M) (hf : ∀ h, F h ≤ M) (J : ℕ) :
    ∑ h ∈ range N, F h ≤ N * scale M J +
      ∑ j ∈ range J, (level F N M j).card * scale M j := by
  have h (h : ℕ) : ∀ i, F h ≤ scale M i + ∑ j ∈ range i,
      if scale M (j+1) ≤ F h then scale M j else 0 := by
    intro i
    induction i with
    | zero => simpa [scale] using hf h
    | succ i ih =>
      rw [sum_range_succ]
      split_ifs with hh
      · linarith [scale_pos hM (i+1)]
      · have hp : 0 ≤ ∑ j ∈ range i, if scale M (j+1) ≤ F h then scale M j else 0 :=
          sum_nonneg (fun j _ => by split <;> first | exact (scale_pos hM j).le | exact le_rfl)
        linarith
  apply (sum_le_sum (s:=range N) (fun i _ => h i J)).trans
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_comm]
  simp only [← sum_filter,sum_const,nsmul_eq_mul,level,le_refl]

lemma largeLevel {P : ℕ → ℝ} {N M K J : ℕ} (hN : N≤M) (hM : 0<M) (hk : 0<K)
    (hJ : 4*K^2 ≤ 2^J) (h : (M:ℝ) ≤ K*‖wave P N‖) :
    let F (i : ℕ) := ‖wave (delta P i) (N-i)‖
    ∃ i < J, M*2^i ≤ 4*J*K^2*(level F N M i).card := by
  let F (i : ℕ) := ‖wave (delta P i) (N-i)‖
  dsimp only
  have hpos : 0<J := by
    by_contra! hh
    have ha : 1≤K^2 := by exact Nat.one_le_pow _ _ hk
    rw [show J=0 by omega] at hJ
    norm_num at hJ
    omega
  have hf (i : ℕ) : F i ≤ M :=
    (waveBound _ _).trans (by exact_mod_cast ((Nat.sub_le N i).trans hN))
  have hv := levelBound (N:=N) F hM hf J
  have h0 := triangleSum P N
  change ‖wave P N‖^2 ≤ 2 * ∑ i ∈ range N, F i at h0
  have h2 : (M:ℝ)^2 ≤ 2*(K:ℝ)^2 * (∑ i ∈ range N, F i) := by
    have h1 := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow] at h1
    linarith [mul_le_mul_of_nonneg_left h0 (sq_nonneg (K:ℝ))]
  have hb : 4*(K:ℝ)^2*(N*scale M J) ≤ M^2 := by
    unfold scale
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
    have h3 : 4*(K:ℝ)^2 ≤ 2^J := by exact_mod_cast hJ
    calc
      _ ≤ (2:ℝ)^J * ((M:ℝ)*M) := by gcongr
      _ = _ := by ring
  by_contra! hh
  have ht : ∑ i ∈ range J, 4*(J:ℝ)*K^2*((level F N M i).card * scale M i)
      < ∑ _i ∈ range J, (M:ℝ)^2 := by
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hpos.ne')
    intro i hi
    have hi' : 4*(J:ℝ)*K^2*(level F N M i).card < M*2^i := by
      exact_mod_cast hh i (mem_range.mp hi)
    rw [← mul_assoc]
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right hi' (scale_pos hM i))
    unfold scale
    field_simp
  rw [← mul_sum,sum_const,card_range,nsmul_eq_mul] at ht
  have hsum : 4*(K:ℝ)^2*(∑ i ∈ range J, (level F N M i).card * scale M i) < M^2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α:=ℝ) J)
    linarith
  linarith [mul_le_mul_of_nonneg_left hv (sq_nonneg (K:ℝ))]

def Arc (α : ℝ) (M d D : ℕ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ q ≤ D ∧ Near (q*α) (D/(M:ℝ)^d)

lemma Near.mono {x t r : ℝ} (h : Near x t) (ht : t ≤ r) : Near x r := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,ha.trans ht⟩

lemma quadraticInverse {P : ℕ → ℝ} {N M K J : ℕ} {α β γ : ℝ}
    (hp : ∀ i, P i = α*i^2+β*i+γ) (hN : N≤M) (hk : 0<K)
    (hJ : 4*K^2 ≤ 2^J) (hM : 256*J*K^2<M) (h : (M:ℝ) ≤ K*‖wave P N‖) :
    Arc α M 2 (256*J*K^2) := by
  let F (i : ℕ) := ‖wave (delta P i) (N-i)‖
  obtain ⟨i,hi,hL⟩ := largeLevel hN (by omega) hk hJ h
  let s := level F N M i
  let B := 4*J*K^2
  change M*2^i ≤ B*s.card at hL
  have hb : 0<B := by
    have : 0<J := by omega
    unfold B
    positivity
  have hBM : 64*B<M := by unfold B;linarith
  have hl : 64*2^i<s.card := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le B)
    apply lt_of_lt_of_le _ hL
    rw [← mul_assoc,mul_comm B]
    exact Nat.mul_lt_mul_of_pos_right hBM (by positivity)
  have hm : 0<M := by omega
  let ε := (2:ℝ)^(i+1)/M
  have hs : s ⊆ range M := (filter_subset _ _).trans (range_mono hN)
  have he (j : ℕ) (hj : j ∈ s) : Near (j*(2*α)) ε := by
    have hv : scale M (i+1) ≤ F j := (mem_filter.mp hj).2
    have hd (a) : delta P j a = j*(2*α)*a + (α*j^2+β*j) := by
      rw [delta,hp,hp,Nat.cast_add];ring
    have hw := linearBound hd (N-j)
    refine ⟨round (j*(2*α)),?_⟩
    apply le_of_mul_le_mul_left _ (scale_pos hm (i+1))
    apply (mul_le_mul_of_nonneg_right hv (abs_nonneg _)).trans
    apply hw.trans
    unfold scale ε
    field_simp
    exact le_rfl
  have hsize : 32*M*ε < s.card := by
    rw [show 32*M*ε = (64:ℝ)*2^i by unfold ε; rw [pow_succ];field_simp;ring]
    exact_mod_cast hl
  obtain ⟨q,hq,hqs,hq'⟩ := concentration hs (by unfold ε;positivity)
    (by have : 1≤2^i := Nat.one_le_pow _ _ (by decide);omega) hsize he
  have hl1 : 0 < s.card := by omega
  have hqB : q ≤ 8*B := by
    apply Nat.le_of_mul_le_mul_right _ hl1
    rw [mul_assoc]
    apply hqs.trans
    apply Nat.mul_le_mul_left
    exact (Nat.le_mul_of_pos_right M (by positivity : 0<2^i)).trans hL
  refine ⟨q*2,by omega,by unfold B at hqB;linarith,?_⟩
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  apply hq'.mono
  have hL' : (M:ℝ)*2^i ≤ B*(s.card:ℝ) := by exact_mod_cast hL
  unfold ε
  rw [pow_succ]
  push_cast
  field_simp
  unfold B at hL'
  push_cast at hL'
  linarith [show (0:ℝ) ≤ J*K^2*s.card by positivity]

def boost (B D : ℕ) := 64*B*D^2

lemma commonDenom {D : ℕ} (hD : 0<D) (s : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ h ∈ s, 0<f h ∧ f h≤D) :
    ∃ q, 0<q ∧ q≤D ∧ s.card ≤ D*(s.filter (fun h => f h=q)).card := by
  let t := Icc 1 D
  let F (y) := (s.filter (fun h => f h=y)).card
  have ht : t.card=D := by rw [Nat.card_Icc];omega
  obtain ⟨q,hq,h⟩ := exists_max_image t F (nonempty_iff_ne_empty.mpr
    (by intro he;rw [he,card_empty] at ht;omega))
  refine ⟨q,(mem_Icc.mp hq).1,(mem_Icc.mp hq).2,?_⟩
  have hcard := card_eq_sum_card_fiberwise (s:=s) (t:=t) (f:=f)
    (fun a ha => mem_Icc.mpr (hf a ha))
  rw [hcard,← ht]
  exact sum_le_card_nsmul t F _ h

lemma liftArc {α : ℝ} {B D M d : ℕ} (hD : 0<D) (hd : 0<d)
    (hM : boost B D < M) {s : Finset ℕ} (hs : s ⊆ range M) (hc : M ≤ B*s.card)
    (ha : ∀ h ∈ s, Arc (h*α) M d D) : Arc α M (d+1) (boost B D) := by
  choose! f hf hf' hg using ha
  obtain ⟨q,hq,hq',hsize⟩ := commonDenom hD s f (fun h hh => ⟨hf h hh,hf' h hh⟩)
  let t := s.filter (fun h => f h=q)
  have ht : M ≤ B*D*t.card := by rw [mul_assoc];exact hc.trans (Nat.mul_le_mul_left _ hsize)
  have htc : 64*D < t.card := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (B*D))
    exact lt_of_eq_of_lt (by unfold boost;ring : B*D*(64*D)=boost B D) (hM.trans_le ht)
  have hM' : 0<M := by omega
  have he (h : ℕ) (hh : h ∈ t) : Near (h*(q*α)) (D/(M:ℝ)^d) := by
    obtain ⟨hh,he⟩ := mem_filter.mp hh
    rw [← he,mul_left_comm]
    exact hg h hh
  have hl : 32*(M:ℝ)*(D/(M:ℝ)^d) < t.card := by
    have hp : (M:ℝ) ≤ (M:ℝ)^d := by exact_mod_cast Nat.le_self_pow hd.ne' M
    calc
      _ ≤ 32*(M:ℝ)*(D/(M:ℝ)) := by gcongr
      _ = 32*(D:ℝ) := by field_simp
      _ < _ := by exact_mod_cast (show 32*D<t.card by omega)
  obtain ⟨u,hu,hu',hu''⟩ := concentration (s:=t) ((filter_subset _ _).trans hs : t ⊆ range M)
    (by positivity) (by omega) hl he
  refine ⟨u*q,by positivity,?_,?_⟩
  · have hle : u ≤ 8*(B*D) := by
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < t.card)
      rw [mul_assoc]
      exact hu'.trans (Nat.mul_le_mul_left _ ht)
    exact (Nat.mul_le_mul hle hq').trans (by unfold boost; nlinarith [Nat.zero_le (B*D^2)])
  · rw [Nat.cast_mul,mul_assoc]
    apply hu''.mono
    have ht' : (M:ℝ) ≤ B*D*(t.card:ℝ) := by exact_mod_cast ht
    have ht0 : 0<t.card := by omega
    unfold boost
    push_cast
    rw [pow_succ (M:ℝ) d]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α:=ℝ) D)]

lemma manyDiff {P : ℕ → ℝ} {N M K : ℕ} (hN : N≤M) (hm : 0<M)
    (h : (M:ℝ) ≤ K*‖wave P N‖) :
    ∃ s ⊆ range M, M ≤ 4*K^2*s.card ∧
      ∀ i ∈ s, (M:ℝ) ≤ (↑(4*K^2:ℕ):ℝ)*‖wave (delta P i) (N-i)‖ := by
  let B := 4*K^2
  let F (i : ℕ) := ‖wave (delta P i) (N-i)‖
  let s := (range N).filter (fun i => (M:ℝ) ≤ (B:ℝ)*F i)
  refine ⟨s,(filter_subset _ _).trans (range_mono hN),?_,fun _ hi => (mem_filter.mp hi).2⟩
  have hle : ∑ i ∈ range N, (B:ℝ)*F i ≤ ∑ i ∈ range N,
      ((M:ℝ)+if (M:ℝ) ≤ (B:ℝ)*F i then (B:ℝ)*M else 0) := by
    refine sum_le_sum fun i hi => ?_
    split_ifs with h'
    · have hf : F i ≤ M := (waveBound _ _).trans (by exact_mod_cast ((Nat.sub_le N i).trans hN))
      exact (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg B)).trans (le_add_of_nonneg_left (by positivity))
    · linarith
  rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,sum_const,card_range,nsmul_eq_mul,
    nsmul_eq_mul] at hle
  change (B:ℝ)* (∑ i ∈ range N, F i) ≤ (N:ℝ)*M+s.card*((B:ℝ)*M) at hle
  have h2 := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow] at h2
  have h3 := triangleSum P N
  change ‖wave P N‖^2 ≤ 2 * ∑ i ∈ range N, F i at h3
  have h4 : (M:ℝ) ≤ B*(s.card:ℝ) := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<M by positivity)
    have hB : (B:ℝ)=4*(K:ℝ)^2 := by unfold B;push_cast;rfl
    rw [hB] at hle ⊢
    linarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg (K:ℝ)),
      mul_le_mul_of_nonneg_right (show (N:ℝ) ≤ M by exact_mod_cast hN) (Nat.cast_nonneg (α:=ℝ) M)]
  exact_mod_cast h4

lemma boost_ge {B : ℕ} (hB : 0<B) (D : ℕ) : D ≤ boost B D := by
  unfold boost
  exact (Nat.le_self_pow (by decide : 2≠0) D).trans (Nat.le_mul_of_pos_left _ (by positivity))

def quarticScale (K J : ℕ) : ℕ :=
  let A := 4*K^2
  let B := 4*A^2
  boost A (boost B (256*J*B^2))

lemma quarticInverse {M K J : ℕ} {α : ℝ}
    (hk : 0<K) (hj : 0<J) (hJ : 4*(4*(4*K^2)^2)^2 ≤ 2^J)
    (hM : quarticScale K J < M)
    (h : (M:ℝ) ≤ K*‖wave (fun i => α*i^4) M‖) :
    Arc α M 4 (12*quarticScale K J) := by
  let A := 4*K^2
  let B := 4*A^2
  let D := 256*J*B^2
  let P (i : ℕ) := α*i^4
  have hA : 0<A := by unfold A;positivity
  have hB : 0<B := by unfold B;positivity
  have hD : 0<D := by unfold D;positivity
  have hD' := hD.trans_le (boost_ge hB _)
  have hM' := (boost_ge hA (boost B D)).trans_lt hM
  have hM'' := (boost_ge hB D).trans_lt hM'
  have h0 := hD.trans hM''
  have harc : Arc (12*α) M 4 (quarticScale K J) := by
    obtain ⟨s,hs,hc,ha⟩ := manyDiff (P:=P) le_rfl h0 h
    apply liftArc (B:=A) (d:=3) hD' (by decide) hM hs hc
    intro i hi
    obtain ⟨t,ht,hc',ha'⟩ := manyDiff (K:=A) (Nat.sub_le M i) h0 (ha i hi)
    apply liftArc (B:=B) (d:=2) hD (by decide) hM' ht hc'
    intro j hj'
    let β := 12*α*(i:ℝ)*j*(i+j:ℝ)
    let γ := α*((i+j:ℝ)^4-i^4-j^4)
    have he (k : ℕ) : delta (delta P i) j k =
        (j*(i*(12*α)))*k^2 + β*k+γ := by
      dsimp [delta,P,β,γ]
      push_cast
      ring
    exact quadraticInverse (K:=B) (J:=J) he
      ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) hB hJ hM'' (ha' j hj')
  obtain ⟨q,hq,hq',hh⟩ := harc
  refine ⟨q*12,by omega,by omega,?_⟩
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  exact hh.mono (by gcongr;omega)

def freq (W b : ℕ) : ℝ := (b:ℝ)/W

lemma arcPiece {W q D : ℕ} (hq : 0<q) (hD : q≤D) (hW : 8*D<W) :
    ((range W).filter (fun b => Near (q*freq W b) (8*(D:ℝ)/W))).card ≤ 38*D := by
  let s := (range W).filter (fun b => Near (q*freq W b) (8*(D:ℝ)/W))
  have hW0 : (0:ℝ)<W := by exact_mod_cast (show 0<W by omega)
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hs (b) (hb : b ∈ s) : ∃ a : ℤ, |q*freq W b - a| ≤ 8*(D:ℝ)/W :=
    (mem_filter.mp hb).2
  choose! a ha using hs
  let m (b) := ⌊(W:ℝ)*a b/q⌋
  let R := 8*(D:ℝ)/q + 1
  have h1 (b) (hb : b ∈ s) : a b ∈ Icc 0 (q:ℤ) := by
    have hx : 0 ≤ freq W b := by unfold freq;positivity
    have hy : freq W b < 1 := (div_lt_one hW0).mpr (by exact_mod_cast mem_range.mp (mem_filter.mp hb).1)
    have ht : 8*(D:ℝ)/W < 1 := (div_lt_one hW0).mpr (by exact_mod_cast hW)
    obtain ⟨hl,hu⟩ := abs_le.mp (ha b hb)
    have hh : -(1:ℝ) < a b := by linarith [mul_nonneg hq0.le hx]
    have hh' : (a b:ℝ) < q+1 := by linarith [mul_lt_mul_of_pos_left hy hq0]
    have : -(1:ℤ)<a b := by exact_mod_cast hh
    have : a b < (q:ℤ)+1 := by exact_mod_cast hh'
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have h2 (b) (hb : b ∈ s) : (b:ℤ)-m b ∈ Icc (-⌊R⌋) ⌊R⌋ := by
    have hh : |(b:ℝ)-W*a b/q| ≤ 8*(D:ℝ)/q := by
      rw [← mul_div_cancel_left₀ (b:ℝ) hq0.ne',← sub_div,abs_div,abs_of_pos hq0]
      have he : (q:ℝ)*b - W*a b = (q*freq W b - a b)*W := by unfold freq;field_simp
      rw [he,abs_mul,abs_of_pos hW0]
      exact div_le_div_of_nonneg_right ((le_div_iff₀ hW0).mp (ha b hb)) hq0.le
    apply mem_Icc.mpr
    apply abs_le.mp
    apply Int.le_floor.mpr
    simp only [Int.cast_abs,Int.cast_sub,Int.cast_natCast,m,R]
    rw [abs_le] at hh ⊢
    constructor <;> linarith [Int.floor_le ((W:ℝ)*a b/q),Int.lt_floor_add_one ((W:ℝ)*a b/q)]
  have hc : s.card ≤ (Icc 0 (q:ℤ)).card * (Icc (-⌊R⌋) ⌊R⌋).card := by
    rw [← card_product]
    apply card_le_card_of_injOn (fun b => (a b,(b:ℤ)-m b))
    · exact fun b hb => mem_product.mpr ⟨h1 b hb,h2 b hb⟩
    · intro b _ c _ he
      have he1 : a b=a c := congrArg Prod.fst he
      have he2 : (b:ℤ)-m b=(c:ℤ)-m c := congrArg Prod.snd he
      unfold m at he2
      rw [he1] at he2
      omega
  apply hc.trans
  rw [show (Icc 0 (q:ℤ)).card=q+1 by rw [Int.card_Icc];omega]
  have hr : 0 ≤ R := by unfold R; positivity
  have hc' : (↑(q+1:ℕ):ℝ)*((Icc (-⌊R⌋) ⌊R⌋).card:ℝ) ≤ 38*D := by
    calc
      _ ≤ 2*(q:ℝ)*(2*R+1) := mul_le_mul (by exact_mod_cast (show q+1≤2*q by omega))
        (integerCount R hr) (by positivity) (by positivity)
      _ = 32*D+6*(q:ℝ) := by unfold R;field_simp;ring
      _ ≤ _ := by linarith [show (q:ℝ) ≤ D by exact_mod_cast hD]
  exact_mod_cast hc'

lemma arcCount {W M d D : ℕ} (hW : W=8*M^d) :
    ((range W).filter (fun b => Arc (freq W b) M d D)).card ≤ 38*D^2 := by
  by_cases hsmall : W ≤ 8*D
  · exact (card_filter_le _ _).trans (by rw [card_range];nlinarith [Nat.le_self_pow (by decide : 2≠0) D])
  let S (q : ℕ) := (range W).filter (fun b => Near (q*freq W b) (8*(D:ℝ)/W))
  have hs : (range W).filter (fun b => Arc (freq W b) M d D) ⊆ (Icc 1 D).biUnion S := by
    intro b hb
    obtain ⟨hb,q,hq,hq',hh⟩ := mem_filter.mp hb
    apply mem_biUnion.mpr
    refine ⟨q,mem_Icc.mpr ⟨hq,hq'⟩,mem_filter.mpr ⟨hb,?_⟩⟩
    rwa [show 8*(D:ℝ)/W = D/(M:ℝ)^d by rw [hW];push_cast;exact mul_div_mul_left _ _ (by norm_num)]
  apply (card_le_card hs).trans
  apply card_biUnion_le.trans
  have h := sum_le_sum (s:=Icc 1 D) (f:=fun q => (S q).card) (g:=fun _ => 38*D)
    (fun q hq => arcPiece (mem_Icc.mp hq).1 (mem_Icc.mp hq).2 (lt_of_not_ge hsmall))
  apply h.trans
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel,nsmul_eq_mul]
  exact le_of_eq (by simp;ring)

def amp (P : ℕ → ℝ) (M : ℕ) : ℝ := ‖wave P M‖/M

lemma amp_mem (P : ℕ → ℝ) {M : ℕ} (hm : 0<M) : amp P M ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by unfold amp;positivity,(div_le_one (by positivity : (0:ℝ)<M)).mpr (waveBound P M)⟩

lemma amp_big {P : ℕ → ℝ} {M j : ℕ} (hm : 0<M) (h : 1/(2:ℝ)^j ≤ amp P M) :
    (M:ℝ) ≤ (↑(2^j:ℕ):ℝ)*‖wave P M‖ := by
  rw [amp,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm] at h
  push_cast; exact h

def rad (j : ℕ) := 2^(200*(j+1))

lemma scaleSmall (j : ℕ) : 12 * quarticScale (2^j) (14+8*j) ≤ rad j := by
  have hJ : 14+8*j ≤ 2^(14+8*j) := Nat.lt_two_pow_self.le
  unfold quarticScale boost rad
  dsimp
  apply le_trans (b:=16*(64*(4*(2^j)^2)*(64*(4*(4*(2^j)^2)^2)*
    (256*2^(14+8*j)*(4*(4*(2^j)^2)^2)^2)^2)^2)) (by gcongr;decide)
  rw [show 16 = 2^4 by decide,show 64 = 2^6 by decide,show 4 = 2^2 by decide,
    show 256 = 2^8 by decide]
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma qlevel (j : ℕ) : 4*(4*(4*(2^j)^2)^2)^2 ≤ (2:ℕ)^(14+8*j) := by
  rw [show 4 = 2^2 by decide]
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def Xamp (H W b : ℕ) := amp (fun i => freq W b * i^4) H
def Qamp (c l M W b : ℕ) := amp (fun i => c*freq W b*i^2 + l*freq W b*i) M

lemma Arc.increase {α : ℝ} {M d D E : ℕ} (h : Arc α M d D) (hle : D≤E) :
    Arc α M d E := by
  obtain ⟨q,hq,hu,hh⟩ := h
  exact ⟨q,hq,hu.trans hle,hh.mono (by gcongr)⟩

lemma quarticArc {H W b j : ℕ} (hH : rad j < H) (h : 1/(2:ℝ)^j ≤ Xamp H W b) :
    Arc (freq W b) H 4 (rad j) := by
  have hD := scaleSmall j
  have hM : quarticScale (2^j) (14+8*j) < H := by omega
  exact (quarticInverse (by positivity) (by omega) (qlevel j) hM
    (amp_big (by omega) h)).increase hD

lemma quarticCount {H W : ℕ} (hW : W=8*H^4) (j : ℕ) :
    ((range W).filter (fun b => 1/(2:ℝ)^j ≤ Xamp H W b)).card ≤ 2^(1000*(j+1)) := by
  by_cases hH : rad j < H
  · have hs : (range W).filter (fun b => 1/(2:ℝ)^j ≤ Xamp H W b) ⊆
        (range W).filter (fun b => Arc (freq W b) H 4 (rad j)) :=
      fun b hb => mem_filter.mpr ⟨(mem_filter.mp hb).1,quarticArc hH (mem_filter.mp hb).2⟩
    apply ((card_le_card hs).trans (arcCount hW)).trans
    apply le_trans (Nat.mul_le_mul_right _ (by decide : 38 ≤ 2^6))
    rw [rad,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · apply (card_filter_le _ _).trans
    rw [card_range,hW,show 8 = 2^3 by decide]
    apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_of_not_gt hH) 4))
    rw [rad,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

def qrad (j : ℕ) := 256*(2*(j+1))*(2^j)^2

lemma quadraticArc {c l M W b j : ℕ} (hc : 1≤c) (hc' : c≤2) (hM : qrad j < M)
    (h : 1/(2:ℝ)^j ≤ Qamp c l M W b) : Arc (freq W b) M 2 (2*qrad j) := by
  have hJ : 4*(2^j)^2 ≤ (2:ℕ)^(2*(j+1)) := by
    rw [show 4=2^2 by decide,← pow_mul,← pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
  have ha : Arc (c*freq W b) M 2 (qrad j) := by
    apply quadraticInverse (P:=fun i => c*freq W b*i^2 + l*freq W b*i)
      (β:=l*freq W b) (γ:=0) (fun _ => by ring) le_rfl (by positivity) hJ hM
    exact amp_big (by omega) h
  obtain ⟨q,hq,hu,hh⟩ := ha
  refine ⟨q*c,by positivity,(Nat.mul_le_mul hu hc').trans_eq (mul_comm _ _),?_⟩
  rw [Nat.cast_mul,mul_assoc]
  exact hh.mono (by gcongr;omega)

lemma quadraticCount {M W c : ℕ} (hW : W=8*M^2) (hc : 1≤c) (hc' : c≤2) (l j : ℕ) :
    ((range W).filter (fun b => 1/(2:ℝ)^j ≤ Qamp c l M W b)).card ≤
      2^26*(j+1)^2*(2^j)^4 := by
  have hb : ((range W).filter (fun b => 1/(2:ℝ)^j ≤ Qamp c l M W b)).card ≤
      38*(2*qrad j)^2 := by
    by_cases hM : qrad j < M
    · apply le_trans _ (arcCount hW)
      apply card_le_card
      intro b hb
      exact mem_filter.mpr ⟨(mem_filter.mp hb).1,quadraticArc hc hc' hM (mem_filter.mp hb).2⟩
    · apply (card_filter_le _ _).trans
      rw [card_range,hW]
      gcongr <;> omega
  apply hb.trans
  calc
    _ = 39845888*(j+1)^2*(2^j)^4 := by unfold qrad;ring
    _ ≤ _ := by gcongr;decide

lemma layerMajor (F : ℕ → ℝ) {s : Finset ℕ} (hF : ∀ b ∈ s, 0 ≤ F b ∧ F b ≤ 1)
    (J m : ℕ) : ∑ b ∈ s, (F b)^m ≤ s.card*(1/(2:ℝ)^J)^m +
      ∑ i ∈ range J, ((s.filter (fun b => 1/(2:ℝ)^(i+1) ≤ F b)).card:ℝ)*(1/(2:ℝ)^i)^m := by
  have h (b : ℕ) (hb : b ∈ s) : ∀ i, (F b)^m ≤ (1/(2:ℝ)^i)^m +
      ∑ j ∈ range i, if 1/(2:ℝ)^(j+1) ≤ F b then (1/(2:ℝ)^j)^m else 0 := by
    intro i
    induction i with
    | zero => simpa using pow_le_one₀ (hF b hb).1 (hF b hb).2 (n:=m)
    | succ i ih =>
      rw [sum_range_succ]
      split_ifs with hh
      · linarith [show 0 ≤ (1/(2:ℝ)^(i+1))^m by positivity]
      · have hp : 0 ≤ ∑ j ∈ range i, if 1/(2:ℝ)^(j+1) ≤ F b then (1/(2:ℝ)^j)^m else 0 :=
          sum_nonneg (fun j _ => by split <;> positivity)
        rw [add_zero]
        exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (hF b hb).1 (le_of_not_ge hh) _) hp
  apply (sum_le_sum (s:=s) (fun b hb => h b hb J)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm]
  simp only [← sum_filter,sum_const,nsmul_eq_mul,le_refl]

lemma fourthCancel {i J : ℕ} (hi : (i:ℝ)+1 ≤ J) :
    (↑(2^26*(i+1+1)^2*(2^(i+1))^4:ℕ):ℝ)*(1/(2:ℝ)^i)^4 ≤
      2^30*((J:ℝ)+1)^2 := by
  push_cast
  rw [pow_succ (2:ℝ) i]
  have h : (67108864:ℝ)*(i+1+1:ℝ)^2*(2^i*2)^4*(1/2^i)^4 =
      2^30*(i+1+1:ℝ)^2 := by field_simp; ring
  rw [h]
  have hx : (i:ℝ)+1+1 ≤ (J:ℝ)+1 := add_le_add hi le_rfl
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 2) (by positivity)

lemma fourConst (x : ℝ) (hx : 0≤x) :
    1+250*(x+1)*(2^30*(250*(x+1)+1)^2) ≤ 2^56*(x+1)^3 := by
  linarith [sq_nonneg x,pow_nonneg hx 3]

lemma massConst {x t : ℝ} (y z : ℝ) (h1 : 0≤x) (h : x≤t) :
    x^2*y^2*z^2 ≤ t^2*(y^4+z^4) := by
  rw [mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ h1 h _) (by
    linarith [sq_nonneg (y^2-z^2),sq_nonneg (y^2),sq_nonneg (z^2)]) (by positivity) (by positivity)

set_option maxRecDepth 4096 in
lemma fourthSmall {M W c : ℕ} (hM : 0<M) (hW : W=8*M^2) (hc : 1≤c) (hc' : c≤2)
    (l j : ℕ) {s : Finset ℕ} (hs : s ⊆ range W) (hs' : s.card ≤ 2^(1000*(j+1))) :
    ∑ b ∈ s, Qamp c l M W b ^ 4 ≤ (2:ℝ)^56 * (j+1:ℝ)^3 := by
  let J := 250*(j+1)
  apply (layerMajor (Qamp c l M W) (fun i _ => amp_mem _ hM) J 4).trans
  have h1 : (s.card:ℝ)*(1/(2:ℝ)^J)^4 ≤ 1 := by
    rw [div_pow,one_pow,← pow_mul,← mul_div_assoc,mul_one,div_le_one (by positivity)]
    rw [show J*4 = 1000*(j+1) by dsimp [J];omega]
    exact_mod_cast hs'
  have h2 (i : ℕ) (hi : i ∈ range J) :
      ((s.filter (fun b => 1/(2:ℝ)^(i+1) ≤ Qamp c l M W b)).card:ℝ)*(1/(2:ℝ)^i)^4 ≤
        2^30*((J:ℝ)+1)^2 := by
    have hi' : (i:ℝ)+1 ≤ J := by exact_mod_cast mem_range.mp hi
    have hx := (card_le_card (filter_subset_filter (fun b => 1/(2:ℝ)^(i+1) ≤ Qamp c l M W b) hs)).trans
      (quadraticCount hW hc hc' l (i+1))
    apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx) (by positivity))
    exact fourthCancel (J:=J) hi'
  apply (add_le_add h1 (sum_le_sum h2)).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  unfold J
  push_cast
  exact fourConst j (Nat.cast_nonneg _)

lemma polyScale (j : ℕ) : ((j:ℝ)+1+1)^3 ≤ 32*2^j := by
  by_cases h : j < 3
  · interval_cases j <;> norm_num
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  clear h
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [← add_assoc,pow_succ (2:ℝ) (3+k)]
    push_cast at ih ⊢
    linarith [show 0≤(k:ℝ)^3 by positivity,sq_nonneg (k:ℝ),Nat.cast_nonneg (α:=ℝ) k]

def mass (H W b : ℕ) := Xamp H W b ^ 2 * Qamp 1 0 (H^2) W b ^ 2 * Qamp 2 1 (H^2) W b ^ 2

lemma massNonneg (H W b : ℕ) : 0 ≤ mass H W b := by unfold mass; positivity

set_option maxRecDepth 4096 in
lemma massBand {H W j : ℕ} {s : Finset ℕ} (hH : 0<H) (hW : W=8*H^4)
    (hs : s ⊆ range W) (hx : ∀ b ∈ s, Xamp H W b ≤ 1/2^j)
    (hl : ∀ b ∈ s, 1/(2:ℝ)^(j+1) ≤ Xamp H W b) :
    ∑ b ∈ s, mass H W b ≤ 2^62/2^j := by
  have hc : s.card ≤ 2^(1000*(j+1+1)) := by
    apply le_trans _ (quarticCount hW (j+1))
    exact card_le_card (fun b hb => mem_filter.mpr ⟨hs hb,hl b hb⟩)
  have hm : 0<H^2 := by positivity
  have hW' : W=8*(H^2)^2 := by rw [← pow_mul];exact hW
  have hy := fourthSmall hm hW' (c:=1) (by decide) (by decide) 0 (j+1) hs hc
  have hz := fourthSmall hm hW' (c:=2) (by decide) (by decide) 1 (j+1) hs hc
  let Y := Qamp 1 0 (H^2) W
  let Z := Qamp 2 1 (H^2) W
  have hp (b) (hb : b ∈ s) : mass H W b ≤ (1/(2:ℝ)^j)^2*(Y b ^4+Z b ^4) := by
    have h := hx b hb
    have h1 : 0 ≤ Xamp H W b := (amp_mem _ hH).1
    exact massConst (Y b) (Z b) h1 h
  apply (sum_le_sum hp).trans
  rw [← mul_sum,sum_add_distrib]
  apply (mul_le_mul_of_nonneg_left (add_le_add hy hz) (by positivity)).trans
  push_cast
  field_simp
  linarith [polyScale j]

lemma massLe {H W b : ℕ} (hH : 0<H) : mass H W b ≤ Xamp H W b ^ 2 := by
  have h0 := pow_pos hH 2
  have hy : Qamp 1 0 (H^2) W b ∈ Set.Icc (0:ℝ) 1 := amp_mem _ h0
  have hz : Qamp 2 1 (H^2) W b ∈ Set.Icc (0:ℝ) 1 := amp_mem _ h0
  unfold mass
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hz.1 hz.2)).trans
    (mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hy.1 hy.2))

lemma massTail {H W : ℕ} (hH : 0<H) (hW : W=8*H^4)
    (j : ℕ) (s : Finset ℕ) (hs : s ⊆ range W) (hx : ∀ b ∈ s, Xamp H W b ≤ 1/2^j) :
    ∑ b ∈ s, mass H W b ≤ (2:ℝ)^63/2^j := by
  suffices he : ∀ t j : ℕ, W≤2^(j+t) → ∀ s ⊆ range W, (∀ b ∈ s, Xamp H W b ≤ 1/2^j) →
      ∑ b ∈ s, mass H W b ≤ (2:ℝ)^63/2^j from
    he W j ((Nat.lt_two_pow_self (n:=W)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))) s hs hx
  intro t
  induction t with
  | zero =>
    intro j hj s hs hx
    have hc : (s.card:ℝ) ≤ (2:ℝ)^j := by
      exact_mod_cast (card_le_card hs).trans ((card_range W).le.trans hj)
    have h (b) (hb : b ∈ s) : mass H W b ≤ (1/2^j)^2 :=
      (massLe hH).trans (pow_le_pow_left₀ (amp_mem _ hH).1 (hx b hb) _)
    apply (sum_le_sum h).trans
    rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans
    field_simp
    norm_num
  | succ t ih =>
    intro j hj s hs hx
    let f (b) := 1/(2:ℝ)^(j+1) ≤ Xamp H W b
    rw [← sum_filter_add_sum_filter_not s f]
    have h1 := massBand (j:=j) (s:=s.filter f) hH hW ((filter_subset _ _).trans hs)
      (fun b hb => hx b (mem_filter.mp hb).1) (fun b hb => (mem_filter.mp hb).2)
    have h2 := ih (j+1) (by rwa [show j+1+t=j+t.succ by omega])
      (s.filter (fun b => ¬f b)) ((filter_subset _ _).trans hs)
      (fun b hb => le_of_not_ge (mem_filter.mp hb).2)
    apply (add_le_add h1 h2).trans
    rw [pow_succ (2:ℝ) j]
    field_simp
    norm_num

lemma massTotal {H W : ℕ} (hH : 0<H) (hW : W=8*H^4) :
    ∑ b ∈ range W, mass H W b ≤ (2:ℝ)^63 := by
  have h := massTail hH hW 0 (range W) (Subset.refl _) (fun b _ => by
    simpa only [pow_zero,div_one] using (show Xamp H W b ≤ 1 from (amp_mem _ hH).2))
  simpa using h

def shiftCost (H W t b : ℕ) := mass H W b * ‖phase (t*freq W b)-1‖^2

def ShiftOK (H j t : ℕ) : Prop :=
    (∀ q, 0<q → q ≤ rad j → q ∣ t) ∧ t*(8*rad j*2^j) ≤ H^4

lemma phaseSmall {t H W b j : ℕ} (hH : rad j<H) (ht : ShiftOK H j t)
    (hb : 1/(2:ℝ)^j ≤ Xamp H W b) : ‖phase (t*freq W b)-1‖ ≤ 1/(2:ℝ)^j := by
  obtain ⟨q,hq,hu,a,ha⟩ := quarticArc hH hb
  obtain ⟨v,hv⟩ := ht.1 q hq hu
  let x := freq W b
  have he : phase (t*freq W b) = phase (v*(q*x-(a:ℝ))) := by
    have hh : (t:ℝ)*freq W b = v*(q*x-(a:ℝ))+((v*a:ℤ):ℝ) := by
      rw [hv];unfold x;push_cast;ring
    rw [hh,phase_add,phase_int,mul_one]
  rw [he]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs,abs_mul,abs_mul (v:ℝ),
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) v),abs_of_pos (by positivity : 0 < 2*Real.pi)]
  have hv' : v ≤ t := by rw [hv]; exact Nat.le_mul_of_pos_left v hq
  have hh : (t:ℝ)*(8*rad j*2^j) ≤ (H:ℝ)^4 := by exact_mod_cast ht.2
  have hH' : 0<H := by omega
  calc
    _ ≤ 8*((t:ℝ)*(rad j/(H:ℝ)^4)) := by
      apply mul_le_mul (by linarith [Real.pi_lt_four])
        (mul_le_mul (Nat.cast_le.mpr hv') ha (abs_nonneg _) (Nat.cast_nonneg t))
        (mul_nonneg (Nat.cast_nonneg v) (abs_nonneg _)) (by norm_num)
    _ ≤ _ := by field_simp;linarith

lemma shiftBound {H W j t : ℕ} (hH : rad j < H) (hW : W=8*H^4) (ht : ShiftOK H j t) :
    ∑ b ∈ range W, shiftCost H W t b ≤ (2:ℝ)^66/2^j := by
  have hpos : 0<H := by omega
  let f (b) := 1/(2:ℝ)^j ≤ Xamp H W b
  let s := (range W).filter (fun b => ¬ f b)
  have hx (b) : shiftCost H W t b ≤ mass H W b*(1/2^j) +
      if ¬ f b then 4*mass H W b else 0 := by
    unfold shiftCost
    have h0 := massNonneg H W b
    by_cases hb : ¬ f b
    · rw [if_pos hb]
      have h1 := norm_sub_le (phase (t*freq W b)) 1
      rw [phase_norm,norm_one] at h1
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : 0 ≤ mass H W b*(1/2^j) := by positivity
      linarith [mul_le_mul_of_nonneg_left h2 h0]
    · rw [if_neg hb,add_zero]
      have h1 := phaseSmall hH ht (not_not.mp hb)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : 1/(2:ℝ)^j ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
      exact mul_le_mul_of_nonneg_left (h2.trans (by
        rw [sq]; exact mul_le_of_le_one_right (by positivity) h3)) h0
  apply (sum_le_sum (s:=range W) (fun b _ => hx b)).trans
  rw [sum_add_distrib,← sum_filter,← sum_mul,← mul_sum]
  have htail := massTail hpos hW j s (filter_subset _ _) (fun b hb => le_of_not_ge (mem_filter.mp hb).2)
  apply (add_le_add (mul_le_mul_of_nonneg_right (massTotal hpos hW) (by positivity))
    (mul_le_mul_of_nonneg_left htail (by positivity : (0:ℝ)≤4))).trans
  field_simp
  norm_num

lemma phaseScale (x : ℝ) (n : ℕ) : phase (n*x) = phase x ^ n := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma nontrivial {x : ℝ} (hx : -1 < x) (hx' : x < 1) (hx0 : x ≠ 0) :
    phase x ≠ 1 := by
  intro h
  have h1 := phaseLower x
  rw [h,sub_self,norm_zero] at h1
  have h2 : x = (round x:ℝ) := sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith))
  have h3 : -(1:ℤ) < round x := by exact_mod_cast hx.trans_eq h2
  have h4 : round x < 1 := by exact_mod_cast h2.symm.trans_lt hx'
  rw [show round x=0 by omega,Int.cast_zero] at h2
  contradiction

lemma gridChar {W i j : ℕ} (hi : i<W) (hj : j<W) :
    ∑ b ∈ range W, phase (((i:ℝ)-j)*freq W b) = if i=j then (W:ℂ) else 0 := by
  by_cases he : i=j
  · subst j; simp [phase]
  rw [if_neg he]
  have hw : (0:ℝ)<W := by exact_mod_cast (show 0<W by omega)
  let x := ((i:ℝ)-j)/W
  have hx : phase x ≠ 1 := by
    apply nontrivial
    · unfold x
      have hj' : (j:ℝ)<W := by exact_mod_cast hj
      exact (lt_div_iff₀ hw).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) i])
    · exact (div_lt_one hw).mpr (by
        linarith [show (i:ℝ)<W by exact_mod_cast hi,Nat.cast_nonneg (α:=ℝ) j])
    · exact div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast he)) hw.ne'
  have h1 (b : ℕ) : phase (((i:ℝ)-j)*freq W b) = phase x ^ b := by
    rw [← phaseScale]
    dsimp [freq,x];congr 1;ring
  have h2 : phase x ^ W = 1 := by
    rw [← phaseScale,show (W:ℝ)*x = ((i:ℤ)-j:ℤ) by dsimp [x];push_cast;field_simp]
    exact phase_int _
  simp_rw [h1]
  apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hx)
  rw [geom_sum_mul,h2,sub_self]

def spec (s : Finset ℕ) (W b : ℕ) := ∑ n ∈ s, phase (n*freq W b)

lemma specParseval {s : Finset ℕ} {W : ℕ} (hs : s ⊆ range W) :
    ∑ b ∈ range W, ‖spec s W b‖^2 = (W:ℝ)*s.card := by
  have he (b : ℕ) : (↑(‖spec s W b‖^2):ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, phase (((i:ℝ)-j)*freq W b) := by
    rw [Complex.ofReal_pow,← Complex.mul_conj']
    simp only [spec,map_sum,sum_mul,mul_sum,sub_mul,phase_sub]
    rw [sum_comm]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [he]
  rw [sum_comm]
  calc
    _ = ∑ _i ∈ s, (W:ℂ) := by
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]
      trans ∑ j ∈ s, if i=j then (W:ℂ) else 0
      · exact sum_congr rfl (fun j hj => gridChar (mem_range.mp (hs hi)) (mem_range.mp (hs hj)))
      · simp [hi]
    _ = _ := by simp [mul_comm]

def triples (H : ℕ) := range H ×ˢ range (H^2) ×ˢ range (H^2)
def value (p : ℕ × ℕ × ℕ) := p.1^4+p.2.1^2+2*p.2.2^2+p.2.2
def series (H W b : ℕ) := ∑ p ∈ triples H, phase (value p*freq W b)

lemma seriesFactor (H W b : ℕ) :
    series H W b = wave (fun i => freq W b*i^4) H *
      wave (fun i => 1*freq W b*i^2+0*freq W b*i) (H^2) *
      wave (fun i => 2*freq W b*i^2+1*freq W b*i) (H^2) := by
  simp only [series,triples,sum_product,wave]
  rw [sum_mul,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => lhs; rw [mul_sum]
  rw [sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [← phase_add,← phase_add]
  unfold value
  push_cast
  congr 1
  ring

lemma seriesNorm {H : ℕ} (hH : 0<H) (W b : ℕ) :
    ‖series H W b‖^2 = (H:ℝ)^10*mass H W b := by
  rw [seriesFactor,norm_mul,norm_mul]
  unfold mass Xamp Qamp amp
  push_cast
  field_simp

lemma valueBound {H : ℕ} {p : ℕ × ℕ × ℕ} (h : p ∈ triples H) : value p < 5*H^4 := by
  obtain ⟨i,k,v⟩ := p
  simp only [triples,mem_product,mem_range] at h
  have hi := Nat.pow_lt_pow_left h.1 (by decide : 4≠0)
  have hk := Nat.pow_lt_pow_left h.2.1 (by decide : 2≠0)
  have hv := Nat.pow_lt_pow_left h.2.2 (by decide : 2≠0)
  rw [← pow_mul] at hk hv
  have hv' := Nat.le_self_pow (by decide : 2≠0) v
  dsimp [value]
  norm_num at hk hv
  omega

def visits (H t : ℕ) (s : Finset ℕ) :=
  ((triples H).filter (fun p => value p+t ∈ s)).card

lemma visitsEq {s : Finset ℕ} {H W t : ℕ} (hW : W=8*H^4)
    (ht : t ≤ H^4) (hs : s ⊆ range W) :
    (visits H t s:ℂ)*W =
      ∑ b ∈ range W, (phase (t*freq W b)*series H W b) * starRingEnd ℂ (spec s W b) := by
  have he (b : ℕ) : (phase (t*freq W b)*series H W b) * starRingEnd ℂ (spec s W b) =
      ∑ p ∈ triples H, ∑ n ∈ s, phase (((↑(value p+t:ℕ):ℝ)-n)*freq W b) := by
    rw [series,spec,map_sum]
    conv_lhs => lhs; rw [mul_sum]
    rw [sum_mul]
    apply sum_congr rfl
    intro p _
    rw [mul_sum]
    apply sum_congr rfl
    intro n _
    rw [← phase_add,Nat.cast_add,sub_mul,phase_sub,add_mul,add_comm]
  symm
  simp_rw [he]
  rw [sum_comm]
  calc
    _ = ∑ p ∈ triples H, if value p+t ∈ s then (W:ℂ) else 0 := by
      apply sum_congr rfl
      intro p hp
      rw [sum_comm]
      have ht' : value p+t<W := by have := valueBound hp;omega
      trans ∑ n ∈ s, if value p+t=n then (W:ℂ) else 0
      · exact sum_congr rfl (fun n hn => gridChar ht' (mem_range.mp (hs hn)))
      · simp
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul];rfl

lemma visitsDiff {s : Finset ℕ} {H W t : ℕ} (hW : W=8*H^4)
    (ht : t ≤ H^4) (hs : s ⊆ range W) :
    ((visits H t s:ℂ)-visits H 0 s)*W =
      ∑ b ∈ range W, ((phase (t*freq W b)-1)*series H W b) * starRingEnd ℂ (spec s W b) := by
  rw [sub_mul,visitsEq hW ht hs,visitsEq hW (Nat.zero_le _) hs,← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [Nat.cast_zero,zero_mul,show phase 0=1 by simp [phase]]
  ring

lemma shiftSize {H j t : ℕ} (ht : ShiftOK H j t) : t≤H^4 :=
  le_trans (Nat.le_mul_of_pos_right t (by unfold rad;positivity)) ht.2

lemma visitsBound {s : Finset ℕ} {H W j t : ℕ} (hH : rad j<H) (hW : W=8*H^4)
    (ht : ShiftOK H j t) (hs : s ⊆ range W) :
    ((visits H t s:ℝ)-visits H 0 s)^2 ≤ (H:ℝ)^10*(2^66/2^j) := by
  let F (b) := (phase (t*freq W b)-1)*series H W b
  let G := spec s W
  have hH0 : 0<H := by omega
  have hW0 : 0<W := by rw [hW];positivity
  have he (b : ℕ) : ‖F b‖^2 = (H:ℝ)^10 * shiftCost H W t b := by
    unfold F
    rw [norm_mul,mul_pow,seriesNorm hH0,shiftCost];ring
  have hF : ∑ b ∈ range W, ‖F b‖^2 ≤ (H:ℝ)^10*(2^66/2^j) := by
    simp_rw [he]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (shiftBound hH hW ht) (by positivity)
  have hG : ∑ b ∈ range W, ‖G b‖^2 ≤ (W:ℝ)^2 := by
    rw [show (∑ b ∈ range W, ‖G b‖^2) = _ from specParseval hs,sq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ((card_le_card hs).trans (card_range W).le))
      (by positivity)
  have hl : |(visits H t s:ℝ)-visits H 0 s| * W ≤ ∑ b ∈ range W, ‖F b‖*‖G b‖ := by
    have hh := congrArg (fun z : ℂ => ‖z‖) (visitsDiff hW (shiftSize ht) hs)
    rw [norm_mul,Complex.norm_natCast,← Complex.ofReal_natCast,← Complex.ofReal_natCast,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hh
    rw [hh]
    apply (norm_sum_le _ _).trans
    simp only [norm_mul,Complex.norm_conj,F,G,le_refl]
  have hu := pow_le_pow_left₀ (by positivity) hl 2
  rw [mul_pow,sq_abs] at hu
  apply le_of_mul_le_mul_right _ (show 0<(W:ℝ)^2 by positivity)
  exact hu.trans ((sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul hF hG (by positivity) (by positivity)))
