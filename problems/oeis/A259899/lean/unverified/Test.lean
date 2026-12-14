import TestBase
open OMA.S_oeis_a259899 Finset
namespace HeightSwitch
noncomputable section
open Real Filter Topology

namespace Isolation
open Bounds _root_.HeightSwitch.Lattice Threshold

def possible (s : ℝ) (h : ℕ) : Prop :=
  18*10^99 < h+2 ∧ grid s h < 0.18

lemma residual_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i h : ℕ} (hl : i ≤ h) (he : possible (K^2) h) :
    0 ≤ residual (K^2) (previous (K^2) h) h ∧
      residual (K^2) (previous (K^2) h) h ≤ 1/((i:ℝ)+2)^2 := by
  rcases he with ⟨hh,hg⟩
  obtain ⟨_,hp,_,hr,_⟩ := grid_facts hk hm h (by omega)
  rw [hr]
  refine ⟨by positivity,?_⟩
  rw [le_div_iff₀ (by positivity)]
  have hj : ((i:ℝ)+2)^2 ≤ ((h:ℝ)+2)^2 := by gcongr
  have ht := mul_le_mul_of_nonneg_left hj hp.le
  unfold grid at hg
  have h := (scale_bounds hk hm).2
  linarith only [mul_le_mul_of_nonneg_left hg.le (sq_nonneg K),
    mul_le_mul_of_nonneg_left ht (sq_nonneg K),h]

def Separation (s : ℝ) (D : ℕ) (δ : ℝ) : Prop :=
  ∀ u : ℕ, 1 ≤ u → u ≤ D^3 → ∀ v : ℤ, δ ≤ |(u:ℝ)-s*v|

def Sparse (s : ℝ) (N D : ℕ) : Prop :=
  ∀ i j k : ℕ, N ≤ i → i < j → j < k → k-i ≤ D →
    possible s i → possible s j → possible s k → False

lemma triangle {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i j k D : ℕ} (hij : i < j) (hjk : j < k) (hd : k-i ≤ D)
    (hi : possible (K^2) i) (hj : possible (K^2) j) (hk' : possible (K^2) k) :
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ D^3 ∧ ∃ v : ℤ,
      |(u:ℝ)-K^2*v| ≤ D*(1/((i:ℝ)+2)^2) := by
  let d := j-i
  let e := k-j
  let n := previous (K^2)
  let R := fun h => residual (K^2) (n h) h
  have hd' : d+e ≤ D := by unfold d e; omega
  have hd₁ : 0 < d := by unfold d; omega
  have he₁ : 0 < e := by unfold e; omega
  refine ⟨d*e*(d+e),by exact Nat.succ_le_of_lt (by positivity),?_,
    (e:ℤ)*n i + (d:ℤ)*n k - ((d:ℤ)+e)*n j,?_⟩
  · rw [pow_succ,pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hd'
  · have hh : (d:ℝ)*(e:ℝ)*(d+e:ℝ) -
        K^2*((e:ℝ)*n i + (d:ℝ)*n k - ((d:ℝ)+e)*n j) =
        e*R i+d*R k-((d:ℝ)+e)*R j := by
      unfold R residual d e
      rw [Nat.cast_sub hij.le, Nat.cast_sub hjk.le]
      ring
    push_cast
    rw [hh]
    let B := 1/((i:ℝ)+2)^2
    have hb : 0 < B := by unfold B; positivity
    have h0 : 0 ≤ R i ∧ R i ≤ B := residual_small hk hm le_rfl hi
    have h1 : 0 ≤ R j ∧ R j ≤ B := residual_small hk hm hij.le hj
    have h2 : 0 ≤ R k ∧ R k ≤ B := residual_small hk hm (hij.trans hjk).le hk'
    have hle : (d:ℝ)+e ≤ D := by exact_mod_cast hd'
    have hu := mul_le_mul_of_nonneg_right hle hb.le
    change |_| ≤ (D:ℝ)*B
    rw [abs_le]
    constructor <;> linarith only [hu,
      mul_le_mul_of_nonneg_left h0.2 (Nat.cast_nonneg (α := ℝ) e),
      mul_le_mul_of_nonneg_left h1.2 (by positivity : (0:ℝ) ≤ d+e),
      mul_le_mul_of_nonneg_left h2.2 (Nat.cast_nonneg (α := ℝ) d),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) e) h0.1,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) d) h2.1,
      mul_nonneg (by positivity : (0:ℝ) ≤ d+e) h1.1]
def P : ℕ := 334524194541648067222984613569340944788400897679019276688010789289960834239396126979859752110268168020454418429218613478543645378125691550393953595646
def Q : ℕ := 124823864474536434848438767446835191467750897181568167577686580156462940304344962417844004276467486785041201811608881652614298608518365671704446022047

set_option maxRecDepth 20000 in
lemma rational_cert : 10^147 < P ∧ Q ≤ 2*10^149 ∧ P.Coprime Q ∧
    -(S:ℤ) ≤ 10^149*((Q:ℤ)*betweenS.lo-P*S) ∧
    10^149*((Q:ℤ)*betweenS.hi-P*S) ≤ S := by decide +kernel

lemma rational_est {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    |(Q:ℝ)*K^2-P| ≤ 1/10^149 := by
  have hs := (fine_bounds hk hm).1
  obtain ⟨_,_,_,hl,hr⟩ := rational_cert
  have hl' : -(S:ℝ) ≤ 10^149*((Q:ℝ)*betweenS.lo-P*S) := by exact_mod_cast hl
  have hr' : 10^149*((Q:ℝ)*betweenS.hi-P*S) ≤ S := by exact_mod_cast hr
  rw [abs_le]
  have hq := Nat.cast_nonneg (α := ℝ) Q
  constructor
  · apply le_of_mul_le_mul_right _ S_pos
    linarith only [hl',mul_le_mul_of_nonneg_left hs.1 hq]
  · apply le_of_mul_le_mul_right _ S_pos
    linarith only [hr',mul_le_mul_of_nonneg_left hs.2 hq]

lemma separated {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Separation (K^2) (10^49) (1/10^150) := by
  intro u hu hu' v
  by_contra! he
  have hu0 : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hu1 : (u:ℝ) ≤ 10^147 := by
    exact_mod_cast (show u ≤ 10^147 from hu'.trans_eq (by norm_num))
  have hv : |(v:ℝ)| ≤ 10^147 := by
    have hy := abs_lt.mp he
    have hs := (scale_bounds hk hm).1
    rw [abs_le]
    constructor
    · by_contra! hv'
      nlinarith only [hu0,hy,mul_le_mul_of_nonpos_right hs (show (v:ℝ) ≤ 0 by linarith),hv']
    · by_contra! hv'
      nlinarith only [hu1,hy,mul_le_mul_of_nonneg_right hs (show (0:ℝ) ≤ v by linarith),hv']
  have hQ : (Q:ℝ) ≤ 2*10^149 := by exact_mod_cast rational_cert.2.1
  have h₁ := mul_le_mul hQ he.le (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul (rational_est hk hm) hv (abs_nonneg _) (by norm_num)
  have ht : |(Q:ℝ)*u-P*v| < 1 := by
    rw [show (Q:ℝ)*u-P*v = Q*(u-K^2*v) + (Q*K^2-P)*v by ring]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) Q)]
    linarith only [h₁,h₂]
  have hz : |(Q:ℤ)*u-P*v| < 1 := by exact_mod_cast ht
  have he' : (Q:ℤ)*u = P*v := by rw [abs_lt] at hz; omega
  have hv' : Q*u = P*v.natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs he'
  have hd := rational_cert.2.2.1.dvd_of_dvd_mul_left (show P ∣ Q*u from ⟨v.natAbs,hv'⟩)
  exact ((Nat.le_of_dvd hu hd).trans (show u ≤ 10^147 from hu'.trans_eq
    (by norm_num))).not_gt rational_cert.1

theorem isolated {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Sparse (K^2) 0 (10^49) := by
  intro i j k _ hij hjk hd hi hj hk'
  obtain ⟨u,hu,hu',v,hv⟩ := triangle hk hm hij hjk hd hi hj hk'
  have ht := separated hk hm u hu hu' v
  have he : 18*10^99 ≤ (i:ℝ)+2 := by exact_mod_cast hi.1.le
  have hb := ht.trans hv
  rw [mul_one_div,le_div_iff₀ (by positivity)] at hb
  push_cast at hb
  linarith only [hb,pow_le_pow_left₀ (by norm_num) he 2]

lemma irr_sep {s : ℝ} (hs : 0 < s) (hi : Irrational s) (D : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ Separation s D δ := by
  let f := fun u : ℕ => |(u:ℝ)-s*round ((u:ℝ)/s)|
  have hp (u : ℕ) (hu : 1 ≤ u) : 0 < f u := by
    have hu' : 0 < (u:ℝ) := by positivity
    apply abs_pos.mpr
    intro he
    have he' := sub_eq_zero.mp he
    let z := round ((u:ℝ)/s)
    have hz : (z:ℝ) ≠ 0 := by
      change (u:ℝ) = s*z at he'
      intro h
      rw [h,mul_zero] at he'
      exact hu'.ne' he'
    apply hi
    refine ⟨(u:ℚ)/z,?_⟩
    push_cast
    exact (div_eq_iff hz).mpr he'
  let U := Icc 1 (D^3+1)
  obtain ⟨m,hm,hmin⟩ := U.exists_min_image f ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  refine ⟨f m,hp m (mem_Icc.mp hm).1,?_⟩
  intro u hu hu' v
  refine (hmin u (mem_Icc.mpr ⟨hu,by omega⟩)).trans ?_
  have h := mul_le_mul_of_nonneg_left (round_le ((u:ℝ)/s) v) hs.le
  rwa [← abs_of_pos hs,← abs_mul,← abs_mul,mul_sub,mul_sub,abs_of_pos hs,mul_div_cancel₀ _ hs.ne'] at h

theorem sparse_all {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (D : ℕ) : ∃ N, Sparse (K^2) N D := by
  by_cases hi : Irrational (K^2)
  · obtain ⟨δ,hδ,hsep⟩ := irr_sep (sq_pos_of_pos hk) hi D
    obtain ⟨N,hN⟩ := exists_nat_gt (D/δ)
    rw [div_lt_iff₀ hδ] at hN
    refine ⟨N,?_⟩
    intro i j k hni hij hjk hd hi hj hk'
    obtain ⟨u,hu,hu',v,hv⟩ := triangle hk hm hij hjk hd hi hj hk'
    have hb := (hsep u hu hu' v).trans hv
    rw [mul_one_div,le_div_iff₀ (by positivity)] at hb
    have he : (N:ℝ) ≤ ((i:ℝ)+2)^2 := by
      nlinarith [show (N:ℝ) ≤ i by exact_mod_cast hni,Nat.cast_nonneg (α := ℝ) i]
    linarith only [hN,hb,mul_le_mul_of_nonneg_right he hδ.le]
  · obtain ⟨N,hN⟩ := eventually_atTop.mp ((rational_grid hk hm hi).eventually
      (eventually_ge_atTop 0.18))
    exact ⟨N,fun i _ _ hni _ _ _ hi _ _ => hi.2.not_ge (hN i hni)⟩

lemma miss_position {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n : ℕ} (hn : 1 ≤ n) (he : (modalHeight n:ℤ) ≠ guess (K^2) n) :
    let h := modalHeight n-1
    possible (K^2) h ∧ n = previous (K^2) h := by
  intro h
  have hg := all_rows hk hm n hn
  obtain ⟨ha,hb,_⟩ := mode_spec n hn
  have hf := lt_of_le_of_ne hg.1 (Ne.symm he)
  have hs := sq_pos_of_pos hk
  have hq := shift_range hk hm
  have hq' : 0 < shiftQ (K^2) := by linarith
  have ht : (h:ℤ) < (modalHeight n:ℤ) := by unfold h; omega
  have hr : ¬boundary (K^2) (shiftQ (K^2)) h ≤ n := by
    rw [floor_boundary hs n h (by positivity)]
    change ¬ (h:ℤ) < guess (K^2) n
    unfold h
    omega
  have hu := (floor_boundary (q := shiftQ (K^2)) hs (n+1) h (by positivity)).mpr
    (ht.trans_le hg.2)
  have hp : n = previous (K^2) h := by unfold previous; omega
  have hh : 1 ≤ h := by
    by_contra! hl
    rw [boundary_le hs] at hr
    have h0 : (h:ℝ) = 0 := by exact_mod_cast (by omega : h = 0)
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [h0] at hr
    nlinarith [(scale_bounds hk hm).1]
  have hi : h < modalHeight n := by exact_mod_cast ht
  have hh' := mode_strict n h hn hh hi
  rw [show modalHeight n = h+1 by unfold h; omega] at hh'
  have hl : 18*10^99 < h+2 := by
    by_contra! hlim
    exact hr (known_prefix hk hm hh (hlim.trans_lt covered) (hi.trans_le hb) hh')
  refine ⟨⟨hl,?_⟩,hp⟩
  by_contra! hbad
  have hw := (late_iff hk hm (by omega : 100 < h)).mp ((late_bounds hk hm (by omega : 100 < h)).2 hbad)
  rw [← hp] at hw
  exact hh'.not_ge hw

lemma sort_three (f : ℕ → Prop) (a b c : ℕ) (ha : f a) (hb : f b) (hc : f c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ i j k, i < j ∧ j < k ∧ f i ∧ f j ∧ f k := by
  rcases lt_or_gt_of_ne hab with h|h
  · rcases lt_or_gt_of_ne hbc with h'|h'
    · exact ⟨a,b,c,h,h',ha,hb,hc⟩
    · rcases lt_or_gt_of_ne hac with hu|hu
      · exact ⟨a,c,b,hu,h',ha,hc,hb⟩
      · exact ⟨c,a,b,hu,h,hc,ha,hb⟩
  · rcases lt_or_gt_of_ne hac with h'|h'
    · exact ⟨b,a,c,h,h',hb,ha,hc⟩
    · rcases lt_or_gt_of_ne hbc with hu|hu
      · exact ⟨b,c,a,hu,h',hb,hc,ha⟩
      · exact ⟨c,b,a,hu,h,hc,hb,ha⟩

lemma sparse_card {s : ℝ} {N D : ℕ} (h : Sparse s N D) (hd : 0 < D)
    (T : Finset ℕ) (H : ℕ) (ht : ∀ i ∈ T, i ≤ H ∧ N ≤ i ∧ possible s i) :
    T.card ≤ 2*(H/D+1) := by
  rw [← card_range (H/D+1)]
  apply card_le_mul_card_image_of_maps_to (f := fun i => i/D)
  · exact fun a ha => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (ht a ha).1))
  intro b _
  by_contra! he
  obtain ⟨u,v,w,hu,hv,hw,huv,huw,hvw⟩ := two_lt_card_iff.mp he
  obtain ⟨i,j,k,hij,hjk,hi,hj,hk⟩ := sort_three
    (fun i => i ∈ T ∧ i/D = b) u v w (mem_filter.mp hu) (mem_filter.mp hv) (mem_filter.mp hw)
    huv huw hvw
  have hl := Nat.div_mul_le_self i D
  have hr := Nat.lt_mul_div_succ k hd
  rw [hi.2] at hl
  rw [hk.2,mul_comm D,Nat.add_mul,one_mul] at hr
  exact h i j k (ht i hi.1).2.1 hij hjk (by omega)
    (ht i hi.1).2.2 (ht j hj.1).2.2 (ht k hk.1).2.2

lemma sparse_misses {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {B D : ℕ} (hb : Sparse (K^2) B D) (hd : 0 < D)
    (N : ℕ) : misses (K^2) N ≤ 1+B+2*((guess (K^2) N).toNat/D+1) := by
  classical
  let H := (guess (K^2) N).toNat
  let T := {i ∈ range (H+1) | B ≤ i ∧ possible (K^2) i}
  have hT : T.card ≤ 2*(H/D+1) := by
    apply sparse_card hb hd
    intro i hi
    exact ⟨Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1),(mem_filter.mp hi).2⟩
  let U := {n ∈ range N | (modalHeight n:ℤ) ≠ guess (K^2) n}
  have hU : U.card ≤ 1 + (U.erase 0).card := by
    by_cases h : 0 ∈ U
    · rw [card_erase_of_mem h]; omega
    · rw [erase_eq_of_notMem h]; omega
  have he (n : ℕ) (hn : n ∈ U.erase 0) : possible (K^2) (modalHeight n-1) ∧
      n = previous (K^2) (modalHeight n-1) := by
    obtain ⟨h1,h2⟩ := mem_erase.mp hn
    exact miss_position hk hm (by omega) (mem_filter.mp h2).2
  have hf : (U.erase 0).card ≤ (range B ∪ T).card := by
    apply card_le_card_of_injOn (fun n => modalHeight n-1)
    · intro n hn
      obtain ⟨h1,h2⟩ := mem_erase.mp hn
      have hl := mem_range.mp (mem_filter.mp h2).1
      have hc := ((all_rows hk hm n (by omega)).2.trans
        (guess_mono _ (sq_nonneg K) (show n+1 ≤ N by omega)))
      have hu : modalHeight n-1 < H+1 := by unfold H; omega
      rcases lt_or_ge (modalHeight n-1) B with h|h
      · exact mem_union_left _ (mem_range.mpr h)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr hu,h,(he n hn).1⟩)
    · intro n hn m hm' heq
      exact (he n hn).2.trans ((congrArg (previous (K^2)) heq).trans (he m hm').2.symm)
  have hh := hf.trans (card_union_le (range B) T)
  rw [card_range] at hh
  change U.card ≤ 1+B+2*(H/D+1)
  omega

lemma sparse_estimate {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {B D : ℕ} (hb : Sparse (K^2) B D) (hd : 0 < D)
    (N : ℕ) (hn : 1 ≤ N) :
    (misses (K^2) N:ℝ)*D ≤ ((B:ℝ)+3)*D + 6*√(N:ℝ) := by
  have h := Nat.mul_le_mul_right D (sparse_misses hk hm hb hd N)
  have he : misses (K^2) N*D ≤ (B+3)*D+2*(guess (K^2) N).toNat := by
    refine h.trans ?_
    linarith only [Nat.div_mul_le_self (guess (K^2) N).toNat D]
  have hh : (misses (K^2) N:ℝ)*D ≤ ((B:ℝ)+3)*D+2*((guess (K^2) N).toNat:ℝ) :=
    by exact_mod_cast he
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hh' : ((guess (K^2) N).toNat:ℝ) ≤ 3*√(N:ℝ) := by
    rcases le_total (guess (K^2) N) 0 with hu|hu
    · rw [Int.toNat_of_nonpos hu,Nat.cast_zero]; positivity
    · rw [← Int.cast_natCast, Int.toNat_of_nonneg hu]
      apply (Int.floor_le _).trans
      have h₁ : √(K^2*N+shiftQ (K^2)) ≤ 3*√(N:ℝ) := by
        rw [sqrt_le_iff]
        refine ⟨by positivity,?_⟩
        rw [mul_pow,sq_sqrt (by positivity)]
        linarith only [hn', (shift_range hk hm).2,
          mul_le_mul_of_nonneg_right (scale_bounds hk hm).2
            (Nat.cast_nonneg (α := ℝ) N)]
      linarith
  linarith only [hh,hh']

theorem uniform_exceptions {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (N : ℕ) (hn : 1 ≤ N) : (misses (K^2) N:ℝ) ≤ 3 + 6*√(N:ℝ)/10^49 := by
  have h := sparse_estimate hk hm (isolated hk hm) (by positivity) N hn
  push_cast at h
  linarith only [h]

theorem negligible {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Tendsto (fun N : ℕ => (misses (K^2) N:ℝ)/√(N:ℝ)) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · exact fun a ha => Eventually.of_forall fun n => ha.trans_le (by positivity)
  intro ε hε
  obtain ⟨D,hD⟩ := exists_nat_gt (12/ε)
  have hd' : (0:ℝ) < D := lt_trans (by positivity) hD
  have hd : 0 < D := by exact_mod_cast hd'
  rw [div_lt_iff₀ hε] at hD
  obtain ⟨B,hB⟩ := sparse_all hk hm D
  have ht := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,ht.eventually
    (eventually_gt_atTop (((B:ℝ)+3)*D))] with N hn hu
  have hp : 0 < √(N:ℝ) := by positivity
  change ((B:ℝ)+3)*D < √(N:ℝ) at hu
  rw [div_lt_iff₀ hp]
  apply lt_of_mul_lt_mul_right _ hd'.le
  linarith only [sparse_estimate hk hm hB hd N hn,hu,mul_lt_mul_of_pos_right hD hp,hp]

end Isolation

namespace Records
open Bounds _root_.HeightSwitch.Lattice Threshold

def num (α : ℝ) (m : ℕ) := round (m*α)

def err (α : ℝ) (m : ℕ) := |m*α - num α m|

def Record (α : ℝ) (m : ℕ) := 0 < m ∧ ∀ j : ℕ, 0 < j → j < m → err α m < err α j

lemma record_exists (α : ℝ) (N : ℕ) (hn : 0 < N) :
    ∃ m : ℕ, Record α m ∧ m ≤ N ∧ err α m ≤ 1/((N:ℝ)+1) := by
  let U := Icc 1 N
  obtain ⟨i,hi,hle⟩ := U.exists_min_image (err α) ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  let T := U.filter fun j => err α j = err α i
  have ht : T.Nonempty := ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  let m := T.min' ht
  obtain ⟨hm,he⟩ := mem_filter.mp (T.min'_mem ht)
  obtain ⟨hl,hu⟩ := mem_Icc.mp hm
  refine ⟨m,⟨hl,?_⟩,hu,?_⟩
  · intro j hj hj'
    have hmem : j ∈ U := mem_Icc.mpr ⟨hj,hj'.le.trans hu⟩
    rw [he]
    refine lt_of_le_of_ne (hle _ hmem) ?_
    intro hh
    exact hj'.not_ge (T.min'_le _ (mem_filter.mpr ⟨hmem,hh.symm⟩))
  · obtain ⟨k,hk,hk',h⟩ := Real.exists_nat_abs_mul_sub_round_le α hn
    rw [he]
    exact (hle k (mem_Icc.mpr ⟨hk,hk'⟩)).trans h

def classValue (s : ℝ) (m : ℕ) := ⌊(m:ℝ)*(shiftQ s/s)+2/3⌋

lemma class_forced {α β : ℝ} {m X n : ℕ} (hx : 0 < X)
    (hm : m ≤ 3*X) (he : err α m ≤ 1/((3:ℝ)*X+1))
    (hr : 0 < X*α-n-β) (hg : (X:ℝ)*(X*α-n-β) < 0.11) :
    num α m * (X:ℤ) - m*n = ⌊(m:ℝ)*β+2/3⌋ := by
  have hl : (m:ℝ) ≤ 3*X := by exact_mod_cast hm
  have hp : 0 ≤ X*α-n-β := hr.le
  have h1 : (m:ℝ)*(X*α-n-β) < 0.33 := by
    linarith only [hg,mul_le_mul_of_nonneg_right hl hp]
  have h2 : |(X:ℝ)*(m*α-num α m)| < 1/3 := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)) ?_
    rw [mul_one_div,div_lt_iff₀ (by positivity)]
    linarith
  have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hp
  rw [abs_lt] at h2
  symm
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith only [h1,h2,h3]

def aStar : ℕ := 2590431220199043400749284292952380615062909636784687422371234236139090198666330885731781025525514061786709231566486056117690156639086543963151627086991354527725092907078647136004799824377151815347295 
def mStar : ℕ := 6942277593315489080208500615085064466000655704591598639642714749735761588687013515131935886723788601382928234583418135376818604112050367972485228811253501538866648567799130166361028168149249937889534

lemma record_coprime {α : ℝ} {m : ℕ} (h : Record α m) :
    m.Coprime (num α m).natAbs := by
  apply Nat.coprime_of_dvd
  intro k hk hkm hkp
  obtain ⟨j,hj⟩ := hkm
  obtain ⟨z,hz⟩ := Int.natCast_dvd.mpr hkp
  have hj' : 0 < j := Nat.pos_of_ne_zero (by intro he; rw [he,mul_zero] at hj; exact h.1.ne' hj)
  have hlt : j < m := by nlinarith [hk.two_le]
  have h0 := h.2 j hj' hlt
  have h₁ : err α j ≤ |j*α-z| := round_le _ _
  have h₂ : err α m = k*|j*α-z| := by
    unfold err
    rw [hz,hj, Nat.cast_mul,Int.cast_mul, Int.cast_natCast,
      mul_assoc,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have h₃ : (1:ℝ) ≤ k := by exact_mod_cast hk.one_lt.le
  rw [h₂] at h0
  exact h0.not_ge (h₁.trans (le_mul_of_one_le_left (abs_nonneg _) h₃))

lemma unique_class {s : ℝ} {m : ℕ} (h : Record (1/s) m) {X Y : ℤ}
    (hx : num (1/s) m * X ≡ classValue s m [ZMOD (m:ℤ)])
    (hy : num (1/s) m * Y ≡ classValue s m [ZMOD (m:ℤ)]) :
    X ≡ Y [ZMOD (m:ℤ)] := by
  have hg : Int.gcd (m:ℤ) (num (1/s) m) = 1 := by
    change (Int.natAbs (m:ℤ)).gcd _ = _
    simpa using (record_coprime h).gcd_eq_one
  have hp : (0:ℤ) < m := by exact_mod_cast h.1
  simpa only [hg,Nat.cast_one,Int.ediv_one] using (hx.trans hy.symm).cancel_left_div_gcd hp

set_option maxRecDepth 10000 in
lemma check_star : mStar.Coprime aStar ∧ 10^198 < mStar ∧ mStar ≤ 10^199 ∧
    -(S:ℤ) ≤ 10^200*((aStar:ℤ)*betweenS.lo-mStar*S) ∧
    10^200*((aStar:ℤ)*betweenS.hi-mStar*S) ≤ S := by decide +kernel

lemma star_est {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    |(aStar:ℝ)*K^2-mStar| ≤ 1/10^200 := by
  have hs := (fine_bounds hk hm).1
  obtain ⟨_,_,_,hl,hr⟩ := check_star
  have hl' : -(S:ℝ) ≤ 10^200*((aStar:ℝ)*betweenS.lo-mStar*S) := by exact_mod_cast hl
  have hr' : 10^200*((aStar:ℝ)*betweenS.hi-mStar*S) ≤ S := by exact_mod_cast hr
  rw [abs_le]
  have hq := Nat.cast_nonneg (α := ℝ) aStar
  constructor
  · apply le_of_mul_le_mul_right _ S_pos
    linarith only [hl',mul_le_mul_of_nonneg_left hs.1 hq]
  · apply le_of_mul_le_mul_right _ S_pos
    linarith only [hr',mul_le_mul_of_nonneg_left hs.2 hq]

lemma record_large {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {m : ℕ} (h : Record (1/K^2) m) (he : err (1/K^2) m ≤ 1/10^200) :
    10^198 < m := by
  by_contra! hsmall
  have h1 : |mStar*(1/K^2) - aStar| ≤ 1/10^200 := by
    rw [show mStar*(1/K^2) - aStar = -(aStar*K^2-mStar)/K^2 by field_simp; ring,
      abs_div,abs_neg,abs_of_pos (sq_pos_of_pos hk)]
    exact (div_le_self (abs_nonneg _) (by linarith [(scale_bounds hk hm).1])).trans (star_est hk hm)
  let p := num (1/K^2) m
  have h2 : |m*(1/K^2) - (p:ℝ)| ≤ 1/10^200 := he
  have hu : (mStar:ℝ) ≤ 10^199 := by exact_mod_cast check_star.2.2.1
  have hv : (m:ℝ) ≤ 10^198 := by exact_mod_cast hsmall
  have hs : |(m:ℝ)*aStar-mStar*(p:ℝ)| < 1 := by
    rw [show (m:ℝ)*aStar-mStar*(p:ℝ) =
        mStar*(m*(1/K^2) - (p:ℝ)) - m*(mStar*(1/K^2) - (aStar:ℝ)) by ring]
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) mStar),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
    linarith only [mul_le_mul hu h2 (abs_nonneg _) (by positivity),
      mul_le_mul hv h1 (abs_nonneg _) (by positivity)]
  have hz : |(m:ℤ)*aStar-mStar*p| < 1 := by exact_mod_cast hs
  have hf : (m:ℤ)*aStar=mStar*p := by rw [abs_lt] at hz; omega
  have hd := check_star.1.dvd_of_dvd_mul_right
    (show mStar ∣ m*aStar by rw [← Int.natCast_dvd_natCast, Nat.cast_mul]; exact ⟨p,hf⟩)
  exact ((Nat.le_of_dvd h.1 hd).trans hsmall).not_gt check_star.2.1

def Candidate (s : ℝ) (m X : ℕ) : Prop :=
  m ≤ 3*X ∧ (3*(X:ℝ)+1)*err (1/s) m ≤ 1 ∧
    num (1/s) m * (X:ℤ) ≡ classValue s m [ZMOD (m:ℤ)]

lemma candidate_exists {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 18*10^99 < h+2) (hg : grid (K^2) h < 0.11) :
    ∃ m : ℕ, 10^198 < m ∧ Record (1/K^2) m ∧ Candidate (K^2) m ((h+2)^2) := by
  let X := (h+2)^2
  have hp : 0 < X := by unfold X; positivity
  obtain ⟨m,hrec,hm',he⟩ := record_exists (1/K^2) (3*X) (by positivity)
  push_cast at he
  have hh' : 18*10^99 ≤ (h:ℝ)+2 := by exact_mod_cast hh.le
  have hx : (10:ℝ)^200 ≤ X := by
    unfold X
    push_cast
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hh' 2)
  have he' : err (1/K^2) m ≤ 1/10^200 := he.trans
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
  refine ⟨m,record_large hk hm hrec he',hrec,hm',?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 3*(X:ℝ)+1)).mp he
  · have hr : (X:ℝ)*(1/K^2) - previous (K^2) h - shiftQ (K^2)/K^2 =
        remainder (K^2) h := by
      have hb := before_boundary hk hm (by omega : 100 < h)
      unfold X remainder
      rw [← hb.2]
      push_cast
      ring
    have ht := (grid_facts hk hm h (by omega)).2.1
    rw [← hr] at ht
    have hX : (X:ℝ) = ((h:ℝ)+2)^2 := by simp [X]
    have hi := class_forced hp hm' he ht (by rw [hr,hX]; exact hg)
    rw [Int.modEq_iff_dvd]
    change (m:ℤ) ∣ classValue (K^2) m - num (1/K^2) m * (X:ℤ)
    unfold classValue
    rw [← hi]
    exact ⟨-(previous (K^2) h:ℤ), by ring⟩

theorem record_criterion {K : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ m : ℕ, 10^198 < m → Record (1/K^2) m →
      ∀ h : ℕ, 18*10^99 < h+2 → Candidate (K^2) m ((h+2)^2) →
        cutoff (-2) < grid (K^2) h ∧ (grid (K^2) h < cutoff 2 → lateTest (K^2) h) := by
  rw [exact_test hk hm]
  constructor
  · exact fun ht _ _ _ h hh _ => ht h hh
  · intro ht h hh
    by_cases hg : grid (K^2) h < 0.11
    · obtain ⟨m,hm',hr,hc⟩ := candidate_exists hk hm hh hg
      exact ht m hm' hr h hh hc
    · have hl := edge_bounds.2.2.2
      have hu : cutoff (-2) < cutoff 2 := by linarith only [width_cutoff]
      exact ⟨by linarith, fun h' => by linarith⟩

def deviationAt (α : ℝ) (m : ℕ) := m*α - num α m

lemma record_opposite {α : ℝ} {m n : ℕ} (hm : Record α m) (hn : Record α n) (h : m < n)
    (hh : n < 2*m) : deviationAt α m * deviationAt α n < 0 := by
  have h1 := hn.2 m hm.1 h
  have h2 := hm.2 (n-m) (by omega) (by omega)
  have hd : err α (n-m) ≤ |deviationAt α n - deviationAt α m| := by
    have he := round_le ((n-m:ℕ)*α) (num α n-num α m)
    unfold err num deviationAt
    convert! he using 2
    push_cast [Nat.cast_sub h.le]
    ring
  change |deviationAt α n| < |deviationAt α m| at h1
  have hv : |deviationAt α m| < |deviationAt α n - deviationAt α m| := h2.trans_le hd
  generalize deviationAt α m = x, deviationAt α n = y at h1 hv ⊢
  rcases lt_trichotomy x 0 with hx|hx|hx
  · apply mul_neg_of_neg_of_pos hx
    by_contra! hy
    rw [abs_of_neg hx,abs_of_nonpos hy] at h1
    rw [abs_of_neg hx,abs_of_pos (by linarith : 0 < y-x)] at hv
    linarith
  · rw [hx,abs_zero] at h1
    exact (h1.not_ge (abs_nonneg _)).elim
  · apply mul_neg_of_pos_of_neg hx
    by_contra! hy
    rw [abs_of_pos hx,abs_of_nonneg hy] at h1
    rw [abs_of_pos hx,abs_of_neg (by linarith : y-x < 0)] at hv
    linarith

theorem records_double {α : ℝ} {i j k : ℕ}
    (hi : Record α i) (hj : Record α j) (hk : Record α k) (hij : i < j) (hjk : j < k) :
    2*i ≤ k := by
  by_contra! h
  have h₁ := record_opposite hi hj hij (by omega)
  have h₂ := record_opposite hi hk (by omega) h
  have h₃ := record_opposite hj hk hjk (by omega)
  have hh := mul_pos_of_neg_of_neg h₁ h₂
  linarith only [hh,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (deviationAt α i)) h₃.le]

lemma determinant_ne {α : ℝ} {m n : ℕ} (hm : Record α m) (hn : Record α n) (h : m < n) :
    (m:ℤ)*num α n - n*num α m ≠ 0 := by
  intro he
  have hh := hn.2 m hm.1 h
  have he' : (m:ℝ)*num α n = n*(num α m:ℝ) := by exact_mod_cast sub_eq_zero.mp he
  have hu : (m:ℝ)*err α n = n*err α m := by
    unfold err
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m), ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    simp only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    have eq : (m:ℝ)*(n*α-num α n) = n*(m*α-num α m) := by linarith
    simpa only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using congrArg abs eq
  have hp : (0:ℝ) < m := by exact_mod_cast hm.1
  have hq : (m:ℝ) ≤ n := by exact_mod_cast h.le
  have hge : 0 ≤ err α m := abs_nonneg _
  exact (hu ▸ (mul_lt_mul_of_pos_left hh hp) : (n:ℝ)*err α m < m*err α m).not_ge
    (mul_le_mul_of_nonneg_right hq hge)

lemma candidate_span {s : ℝ} {m n X : ℕ} (hm : Record (1/s) m) (hn : Record (1/s) n)
    (h : m < n) (hc : Candidate s m X) : 3*X+1 < m+n := by
  let α := 1/s
  have ht : (1:ℤ) ≤ |(m:ℤ)*num α n-n*num α m| :=
    Int.add_one_le_of_lt (abs_pos.mpr (determinant_ne hm hn h))
  have he : (1:ℝ) ≤ |(m:ℝ)*num α n-n*num α m| := by exact_mod_cast ht
  have hu : 1 < ((m:ℝ)+n)*err α m := by
    have hlt := hn.2 m hm.1 h
    have hp : (0:ℝ) < m := by exact_mod_cast hm.1
    rw [show (m:ℝ)*num α n-n*num α m =
        n*(m*α-num α m)-m*(n*α-num α n) by ring] at he
    have hh := he.trans (abs_sub _ _)
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hh
    change 1 ≤ n*err α m + m*err α n at hh
    change err α n < err α m at hlt
    linarith only [hh,mul_lt_mul_of_pos_left hlt hp]
  have hv := lt_of_mul_lt_mul_right (hc.2.1.trans_lt hu)
    (show 0 ≤ err α m by exact abs_nonneg _)
  exact_mod_cast hv

lemma candidate_unique {s : ℝ} {m n X Y : ℕ} (hm : Record (1/s) m) (hn : Record (1/s) n)
    (h : m < n) (hd : n ≤ 3*m)
    (hx : Candidate s m X) (hy : Candidate s m Y) : X = Y := by
  have he := unique_class hm hx.2.2 hy.2.2
  have ht : X ≡ Y [MOD m] := by
    change X%m = Y%m
    rw [← Int.natCast_inj,Int.natCast_emod,Int.natCast_emod]
    exact he
  have hu := candidate_span hm hn h hx
  have hv := candidate_span hm hn h hy
  apply ht.eq_of_abs_lt
  have hx' := hx.1
  have hy' := hy.1
  rw [abs_lt]
  omega

lemma later_record {α : ℝ} (hi : Irrational α) (m : ℕ) (hm : Record α m) :
    ∃ n : ℕ, Record α n ∧ m < n := by
  have hp : 0 < err α m :=
    abs_pos.mpr (sub_ne_zero.mpr ((hi.natCast_mul hm.1.ne').ne_int _))
  obtain ⟨N,hN⟩ := exists_nat_gt (1/err α m)
  rw [div_lt_iff₀ hp] at hN
  have hn : 0 < N := by by_contra! h; rw [show N=0 by omega,Nat.cast_zero,zero_mul] at hN; norm_num at hN
  obtain ⟨n,hr,_,he⟩ := record_exists α N hn
  have ht : err α n < err α m :=
    he.trans_lt ((div_lt_iff₀ (by positivity : (0:ℝ) < N+1)).mpr (by linarith))
  refine ⟨n,hr,?_⟩
  rcases lt_trichotomy n m with h|h|h
  · exact ((hm.2 n hr.1 h).asymm ht).elim
  · exact (ht.ne (congrArg _ h)).elim
  · exact h

def Required (s : ℝ) (m h : ℕ) :=
  18*10^99 < h+2 ∧ Candidate s m ((h+2)^2) ∧ grid s h < 0.11

theorem finite_step {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (m : ℕ) (hr : Record (1/K^2) m) : {h : ℕ | Required (K^2) m h}.Finite := by
  by_cases hi : Irrational (K^2)
  · have hi' : Irrational (1/K^2) := by simpa using hi.inv
    obtain ⟨n,hn,hlt⟩ := later_record hi' m hr
    refine (Set.finite_Iio (m+n)).subset ?_
    intro h hh
    have he := candidate_span hr hn hlt hh.2.1
    change h < m+n
    nlinarith
  · obtain ⟨N,hN⟩ := eventually_atTop.mp ((rational_grid hk hm hi).eventually
      (eventually_ge_atTop 0.11))
    refine (Set.finite_Iio N).subset ?_
    exact fun h hh => lt_of_not_ge fun ht => hh.2.2.not_ge (hN h ht)

theorem sparse_criterion {K : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ m : ℕ, 10^198 < m → Record (1/K^2) m → ∀ h, Required (K^2) m h →
      cutoff (-2) < grid (K^2) h ∧ (grid (K^2) h < cutoff 2 → lateTest (K^2) h) := by
  rw [record_criterion hk hm]
  constructor
  · exact fun ht m hm hr h hh => ht m hm hr h hh.1 hh.2.1
  · intro ht m hm hr h hh hc
    by_cases hg : grid (K^2) h < 0.11
    · exact ht m hm hr h ⟨hh,hc,hg⟩
    · have hl := edge_bounds.2.2.2
      have hu : cutoff (-2) < cutoff 2 := by linarith only [width_cutoff]
      exact ⟨by linarith, fun h' => by linarith⟩

def rootClass (s : ℝ) (m : ℕ) : ℕ :=
  ((Int.gcdB m (num (1/s) m) * classValue s m) % (m:ℤ)).toNat

lemma rootClass_spec {s : ℝ} {m : ℕ} (hr : Record (1/s) m) :
    rootClass s m < m ∧ num (1/s) m * (rootClass s m:ℤ) ≡ classValue s m [ZMOD (m:ℤ)] := by
  have hpos : (0:ℤ) < m := by exact_mod_cast hr.1
  let p := num (1/s) m
  let d := classValue s m
  let b := Int.gcdB m p
  let a := Int.gcdA m p
  have hg : Int.gcd (m:ℤ) p = 1 := by
    change (Int.natAbs (m:ℤ)).gcd _ = _
    simpa [p] using (record_coprime hr).gcd_eq_one
  have he : 1 = m*a+p*b := by
    have ht := Int.gcd_eq_gcd_ab m p
    rwa [hg,Nat.cast_one] at ht
  have hb : (rootClass s m:ℤ) = b*d%m := Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  constructor
  · have hl : (rootClass s m:ℤ) < m := hb.trans_lt (Int.emod_lt_of_pos _ hpos)
    exact_mod_cast hl
  · have h₁ : p*(b*d) ≡ d [ZMOD (m:ℤ)] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨a*d,by linear_combination d*he⟩
    have h₂ : (rootClass s m:ℤ) ≡ b*d [ZMOD (m:ℤ)] := by
      rw [hb]
      exact Int.emod_emod _ _
    exact (h₂.mul_left p).trans h₁

lemma candidate_mod {s : ℝ} {m X : ℕ} (hr : Record (1/s) m) (hc : Candidate s m X) :
    X % m = rootClass s m := by
  obtain ⟨h₁,h₂⟩ := rootClass_spec hr
  have ht := unique_class hr hc.2.2 h₂
  have he : X%m = rootClass s m % m := by
    rw [← Int.natCast_inj,Int.natCast_emod,Int.natCast_emod]
    exact ht
  exact he.trans (Nat.mod_eq_of_lt h₁)

def indexSquare (s : ℝ) (m j : ℕ) := rootClass s m + m*j

lemma candidate_index {s : ℝ} {m h : ℕ} (hr : Record (1/s) m)
    (hc : Candidate s m ((h+2)^2)) :
    ∃ j : ℕ, indexSquare s m j = (h+2)^2 ∧
      ∀ n, Record (1/s) n → m < n → 3*m*j < m+n := by
  let X := (h+2)^2
  refine ⟨X/m,?_,?_⟩
  · unfold indexSquare
    rw [← candidate_mod hr hc]
    exact Nat.mod_add_div X m
  · intro n hn hm
    have ht := candidate_span hr hn hm hc
    have hh := Nat.mul_div_le X m
    unfold X at *
    nlinarith

def Check (s : ℝ) (m j : ℕ) : Prop :=
  let X := indexSquare s m j
  let h := X.sqrt-2
  (h+2)^2 = X → Required s m h →
    cutoff (-2) < grid s h ∧ (grid s h < cutoff 2 → lateTest s h)

theorem final_criterion {K : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ m : ℕ, 10^198 < m → Record (1/K^2) m → ∀ j : ℕ,
      (∀ n, Record (1/K^2) n → m < n → 3*m*j < m+n) → Check (K^2) m j := by
  rw [sparse_criterion hk hm]
  constructor
  · intro ht m hm hr j _ _ hh
    exact ht m hm hr _ hh
  · intro ht m hm hr h hh
    obtain ⟨j,he,hj⟩ := candidate_index hr hh.2.1
    have hc := ht m hm hr j hj
    dsimp only [Check] at hc
    rw [he,pow_two (h+2),Nat.sqrt_eq,Nat.add_sub_cancel] at hc
    exact hc (by rw [pow_two]) hh

theorem by_records
    (H : ∀ K : ℝ, 0 < K → IsMaxOn heightDensity (Set.Ioi 0) K →
      ∀ m : ℕ, 10^198 < m → Record (1/K^2) m → ∀ j : ℕ,
        (∀ n, Record (1/K^2) n → m < n → 3*m*j < m+n) → Check (K^2) m j) :
    ∃ K q r : ℝ, K ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      ∀ n : ℕ, 1 ≤ n → 0 ≤ K ^ 2 * n + q ∧
        (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋ := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  exact (final_criterion hk hm).mpr (H K hk hm)

end Records
#print axioms HeightSwitch.Records.final_criterion
#print axioms HeightSwitch.Records.by_records
