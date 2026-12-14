import Audit5

namespace A239428.Basis
open OMA.S_oeis_a239428 A239428.Sift
open Finset Filter
open scoped Classical

def represents (k n : ℕ) := ∃ l : List ℕ, l.length = k ∧ l.sum = n ∧
  ∀ x ∈ l, (intervalCount x).Prime

theorem append {k n j m : ℕ} (h : represents k n) (h' : represents j m) :
    represents (k+j) (n+m) := by
  obtain ⟨l,hk,hn,h⟩ := h
  obtain ⟨r,hj,hm,h'⟩ := h'
  exact ⟨l++r,by simp [hk,hj],by simp [hn,hm],
    fun x hx => (List.mem_append.mp hx).elim (h x) (h' x)⟩

def P (k n : ℕ) := represents (2*k) (n+12*k)

theorem plus {k j n m : ℕ} (h : P k n) (h' : P j m) : P (k+j) (n+m) := by
  unfold P
  rw [mul_add,mul_add,show n+m+(12*k+12*j)=n+12*k+(m+12*j) by omega]
  exact append h h'

theorem base0 : P 1 0 := by
  exact ⟨[6,6],rfl,rfl,by simp;decide⟩

theorem base1 : P 1 1 := by
  exact ⟨[6,7],rfl,rfl,by intro x hx; simp at hx;rcases hx with rfl|rfl <;> decide⟩

theorem origin (k : ℕ) : P k 0 := by
  induction k with
  | zero => exact ⟨[],rfl,rfl,by simp⟩
  | succ k ih => exact plus ih base0

theorem shifted {n : ℕ} (ha : 5 < a n) : P 1 (n-12) := by
  obtain ⟨x,hx,hl⟩ : ∃ x ∈ reps n, 5 < x := by
    by_contra! h
    have hh : reps n ⊆ Icc 1 5 :=
      fun x hx => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hx).1).1,h x hx⟩
    exact ha.not_ge ((card_le_card hh).trans (by decide))
  obtain ⟨hx,h₁,h₂⟩ := mem_filter.mp hx
  have := mem_Icc.mp hx
  exact ⟨[x,n-x],rfl,by simp;omega,by
    intro y hy
    simp at hy
    rcases hy with rfl|rfl <;> assumption⟩

noncomputable def occupied (k n : ℕ) := (Ioc 0 n).filter (P k)

theorem mem_prefix {k n x : ℕ} : x ∈ occupied k n ↔ 0 < x ∧ x ≤ n ∧ P k x := by
  simp [occupied,and_assoc]

theorem large_prefix {Y n : ℕ} (hy : 7 ≤ Y) (hu : 4*Y^100 ≤ n) :
    (high (Y^100) 5).card ≤ (occupied 1 n).card := by
  have hl := Nat.le_self_pow (by decide : 100 ≠ 0) Y
  apply card_le_card_of_injOn (fun x => x-12)
  · intro x hx
    obtain ⟨h,h'⟩ := mem_filter.mp hx
    have := mem_Ioc.mp h
    exact mem_prefix.mpr ⟨by dsimp;omega,by dsimp;omega,shifted h'⟩
  · intro x hx y hy he
    have ha := mem_Ioc.mp (mem_filter.mp hx).1
    have hb := mem_Ioc.mp (mem_filter.mp hy).1
    dsimp at he
    omega

theorem cover_scale (B n : ℕ) (hn : 4*B^100 ≤ n) :
    ∃ Y ≥ B, 4*Y^100 ≤ n ∧ n < 4*(Y+1)^100 := by
  let T := (range (n+1)).filter fun y => 4*y^100 ≤ n
  have hb := Nat.le_self_pow (by decide : 100 ≠ 0) B
  have ht : B ∈ T := mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩
  have he := T.max'_mem ⟨B,ht⟩
  let Y := T.max' ⟨B,ht⟩
  refine ⟨Y,le_max' _ _ ht,(mem_filter.mp he).2,?_⟩
  by_contra! h
  have hh := Nat.le_self_pow (by decide : 100 ≠ 0) (Y+1)
  have hm : Y+1 ∈ T := mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩
  exact (Nat.lt_succ_self Y).not_ge (le_max' T _ hm)

set_option maxHeartbeats 500000 in
theorem basis_density (h : ¬Runs) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ n : ℕ, d*n ≤ (occupied 1 n).card := by
  obtain ⟨c,hc,hd⟩ := dense_of_no_runs h
  obtain ⟨A,hA⟩ := eventually_atTop.mp (hd 5)
  let B := A+7
  let F : ℝ := 4*2^100
  let Z := 4*B^100
  have hf : 0 < F := by unfold F;positivity
  have hz : 0 < Z := by unfold Z B;positivity
  let d := min (min 1 (c/F)) (1/(Z:ℝ))
  have h₁ : d ≤ 1 := (min_le_left ..).trans (min_le_left ..)
  have h₂ : d ≤ c/F := (min_le_left ..).trans (min_le_right ..)
  have h₃ : d ≤ 1/(Z:ℝ) := min_le_right ..
  have h₀ : 0 < d := lt_min (lt_min one_pos (div_pos hc hf)) (div_pos one_pos (Nat.cast_pos.mpr hz))
  clear_value d
  refine ⟨d,h₀,h₁,?_⟩
  intro n
  rcases Nat.eq_zero_or_pos n with he | hn
  · simp [he]
  rcases le_or_gt Z n with hl|hl
  · obtain ⟨Y,hy,hu,hv⟩ := cover_scale B n hl
    have hY : 7 ≤ Y := by unfold B at hy;omega
    have ht : (n:ℝ) ≤ F*Y^100 := by
      have hh : n ≤ 4*(2*Y)^100 := hv.le.trans
        (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 100))
      rw [mul_pow,← mul_assoc] at hh
      unfold F
      exact_mod_cast hh
    calc
      _ ≤ d*(F*Y^100) := mul_le_mul_of_nonneg_left ht h₀.le
      _ ≤ c*Y^100 := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          ((le_div_iff₀ hf).mp h₂) (pow_nonneg (Nat.cast_nonneg Y) 100)
      _ ≤ _ := (hA Y (by unfold B at hy;omega)).trans (Nat.cast_le.mpr (large_prefix hY hu))
  · have he : 1 ∈ occupied 1 n := mem_prefix.mpr ⟨by decide,hn,base1⟩
    have hp : 1 ≤ (occupied 1 n).card := card_pos.mpr ⟨1,he⟩
    refine le_trans (b := (1:ℝ)) ?_ (by exact_mod_cast hp)
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hl.le : (n:ℝ) ≤ Z) h₀.le).trans
      ((le_div_iff₀ (Nat.cast_pos.mpr hz)).mp h₃)
end A239428.Basis

namespace A239428.Basis
open OMA.S_oeis_a239428 A239428.Sift
open Finset Filter
open scoped Classical

theorem last_gap (k n : ℕ) :
    ((occupied k n).card = 0 ∧ (occupied 1 n).card ≤ (occupied (k+1) n).card) ∨
    ∃ t < n, (occupied k n).card = (occupied k t).card+1 ∧
      (occupied (k+1) t).card+1+(occupied 1 (n-(t+1))).card ≤ (occupied (k+1) n).card := by
  rcases (occupied k n).eq_empty_or_nonempty with he|he
  · refine Or.inl ⟨by simp [he],card_le_card ?_⟩
    intro x hx
    obtain ⟨hx,hx',hp⟩ := mem_prefix.mp hx
    exact mem_prefix.mpr ⟨hx,hx',by simpa using plus (origin k) hp⟩
  let z := (occupied k n).max' he
  obtain ⟨hz,hzn,hp⟩ := mem_prefix.mp ((occupied k n).max'_mem he)
  let t := z-1
  have he' : z=t+1 := by unfold t;omega
  have ha (j) : z ∉ occupied j t := fun h => by
    have := (mem_prefix.mp h).2.1
    omega
  have hf : occupied k n = insert z (occupied k t) := by
    ext x
    rw [mem_insert]
    constructor
    · intro h
      have hx : x ≤ z := le_max' _ _ h
      obtain ⟨hl,_,hp⟩ := mem_prefix.mp h
      rcases lt_or_eq_of_le hx with h | h
      · exact Or.inr (mem_prefix.mpr ⟨hl,by omega,hp⟩)
      · exact Or.inl h
    · rw [mem_prefix,mem_prefix]
      rintro (rfl|⟨h,hu,hp⟩) <;> exact ⟨by omega,by omega,hp⟩
  refine Or.inr ⟨t,by omega,by rw [hf,card_insert_of_notMem (ha k)],?_⟩
  let L := insert z (occupied (k+1) t)
  let R := (occupied 1 (n-(t+1))).image (z+·)
  have hdis : Disjoint L R := by
    rw [disjoint_left]
    intro i hi hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    have hx' := (mem_prefix.mp hx).1
    rcases mem_insert.mp hi with h|h
    · omega
    · have := (mem_prefix.mp h).2.1
      omega
  have hsub : L ∪ R ⊆ occupied (k+1) n := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · rcases mem_insert.mp h with rfl|h
      · exact mem_prefix.mpr ⟨hz,hzn,by simpa using plus hp base0⟩
      obtain ⟨h,h',hh⟩ := mem_prefix.mp h
      exact mem_prefix.mpr ⟨h,by omega,hh⟩
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨hx,hx',hh⟩ := mem_prefix.mp hx
      exact mem_prefix.mpr ⟨by omega, by omega,plus hp hh⟩
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdis] at hcard
  unfold L R at hcard
  rw [card_insert_of_notMem (ha _),card_image_of_injective _ (add_right_injective z)] at hcard
  exact hcard

theorem enlarge {d : ℝ} (hd : ∀ n : ℕ, d*n ≤ (occupied 1 n).card) (k n : ℕ) :
    d*n + (1-d)*(occupied k n).card ≤ (occupied (k+1) n).card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases last_gap k n with h|⟨t,ht,h₁,h₂⟩
    · rw [h.1,Nat.cast_zero,mul_zero,add_zero]
      exact (hd n).trans (Nat.cast_le.mpr h.2)
    have hh := hd (n-(t+1))
    rw [Nat.cast_sub ht,Nat.cast_add_one] at hh
    have h₃ := Nat.cast_le (α := ℝ) |>.mpr h₂
    push_cast at h₃
    rw [h₁,Nat.cast_add_one]
    linarith only [h₃,hh,ih t ht]

theorem repeated {d : ℝ} (hle : d ≤ 1) (hd : ∀ n : ℕ, d*n ≤ (occupied 1 n).card)
    (k n : ℕ) : (1-(1-d)^k)*n ≤ (occupied k n).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    linarith only [enlarge hd k n,mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hle)]

theorem fill {k n : ℕ} (hn : n < 2*(occupied k n).card) : P (k+k) n := by
  by_contra h
  let A := occupied k n
  have he : A ⊆ Ioc 0 n := filter_subset ..
  have ht : A.card ≤ (Ioc 0 n \ A).card := by
    apply card_le_card_of_injOn (fun x => n-x)
    · intro x hx
      obtain ⟨hx,hx',hp⟩ := mem_prefix.mp hx
      have hl : x < n := by
        rcases lt_or_eq_of_le hx' with hl|rfl
        · exact hl
        · exact (h (by simpa using plus hp (origin k))).elim
      exact mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨by dsimp;omega,by dsimp;omega⟩,fun hh =>
        h (by simpa [Nat.add_sub_of_le hx'] using plus hp (mem_prefix.mp hh).2.2)⟩
    · intro x hx y hy he'
      have h₁ := (mem_prefix.mp hx).2.1
      have h₂ := (mem_prefix.mp hy).2.1
      dsimp at he'
      omega
  rw [card_sdiff_of_subset he,Nat.card_Ioc] at ht
  unfold A at ht
  omega

theorem finite_order (h : ¬Runs) :
    ∃ b > 0, ∀ n ≥ 6*b, represents b n := by
  obtain ⟨d,h₁,h₂,h₃⟩ := basis_density h
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr h₂)
    (show 1-d < 1 by linarith)
  obtain ⟨k,hk,hk'⟩ := ((hl.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))).and
    (eventually_gt_atTop 0)).exists
  have hfull (n : ℕ) : P (k+k) n := by
    rcases Nat.eq_zero_or_pos n with he|he
    · rw [he]; exact origin _
    have hh := repeated h₂ h₃ k n
    have ht : (n:ℝ) < 2*(occupied k n).card := by
      linarith only [hh,mul_lt_mul_of_pos_right hk (Nat.cast_pos.mpr he)]
    exact fill (by exact_mod_cast ht)
  refine ⟨2*(k+k),by omega,?_⟩
  intro n hn
  have hu := hfull (n-12*(k+k))
  unfold P at hu
  rwa [Nat.sub_add_cancel (by omega)] at hu

theorem sum_or_difference :
    (∃ b > 0, ∀ n ≥ 6*b, represents b n) ∨
    (∀ d B : ℕ, ∃ x > B, (intervalCount x).Prime ∧ (intervalCount (x+d)).Prime) := by
  by_cases h : Runs
  · right
    intro d B
    obtain ⟨x,hx⟩ := h (B+1+d)
    exact ⟨x+(B+1),by omega,hx _ (by omega),by rw [add_assoc]; exact hx _ le_rfl⟩
  · exact Or.inl (finite_order h)
end A239428.Basis

namespace A239428.Basis
open OMA.S_oeis_a239428 A239428.Short A239428.Edge
open Finset Filter
open scoped Classical

def extra (n k : ℕ) := ∃ m, 53 ≤ m ∧ m ≤ n ∧ 1 < a m ∧ represents k (n-m)

theorem zero_extra {n : ℕ} (hn : 53 ≤ n) : extra n 0 ↔ 1 < a n := by
  constructor
  · rintro ⟨m,_,h,h₁,l,hl,he,_⟩
    simp only [List.length_eq_zero_iff] at hl
    rw [hl,List.sum_nil] at he
    rwa [show n=m by omega]
  · intro h
    exact ⟨n,hn,le_rfl,h,[],rfl,by simp,by simp⟩

theorem add_extra {x n k : ℕ} (hx : (intervalCount x).Prime) (hn : extra n k) :
    extra (n+x) (k+1) := by
  obtain ⟨m,hm,h',ha,hk⟩ := hn
  have hs : represents 1 x := ⟨[x],rfl,by simp,by simpa using hx⟩
  refine ⟨m,hm,by omega,ha,?_⟩
  rw [show n+x-m=n-m+x by omega]
  exact append hk hs

theorem crude {n : ℕ} (hn : 53 ≤ n) : ∃ k ≤ n, extra n k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases le_or_gt n 56 with h|h
    · exact ⟨0, by omega,(zero_extra hn).mpr (Seg.through_million hn (by omega))⟩
    obtain ⟨k,hk,h'⟩ := ih (n-4) (by omega) (by omega)
    refine ⟨k+1,by omega,?_⟩
    have he := add_extra (x := 4) (by decide) h'
    rwa [Nat.sub_add_cancel (by omega)] at he

theorem extra_exists {n : ℕ} (hn : 53 ≤ n) : ∃ k, extra n k :=
  let ⟨k,_,h⟩ := crude hn
  ⟨k,h⟩

noncomputable def defect (n : ℕ) :=
  if h : 53 ≤ n then Nat.find (extra_exists h) else 0

theorem defect_spec {n : ℕ} (hn : 53 ≤ n) : extra n (defect n) := by
  rw [defect,dif_pos hn]
  exact Nat.find_spec (extra_exists hn)

theorem defect_le {n k : ℕ} (h : extra n k) : defect n ≤ k := by
  by_cases hn : 53 ≤ n
  · rw [defect,dif_pos hn]
    exact Nat.find_min' (extra_exists hn) h
  · rw [defect,dif_neg hn]
    omega

theorem defect_zero {n : ℕ} (hn : 53 ≤ n) : defect n = 0 ↔ 1 < a n := by
  rw [← zero_extra hn]
  exact ⟨fun h => h ▸ defect_spec hn,fun h => Nat.eq_zero_of_le_zero (defect_le h)⟩

theorem shorten {D : ℕ} (hD : 1 < D) :
    ∀ᶠ n : ℕ in atTop, ∃ r ≥ 53, r*D ≤ n ∧ defect n ≤ defect r + 1 := by
  let k := 2*D
  have hk : 0 < k := by unfold k; omega
  have ht : Tendsto (fun n : ℕ => (n-53)/(k+1)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (53+b*(k+1))] with n hn
    exact (Nat.le_div_iff_mul_le (by omega : 0 < k+1)).mpr (by omega)
  filter_upwards [ht.eventually (plentiful hk), ht.eventually (eventually_ge_atTop (k+55)),
    eventually_ge_atTop 53] with n h₁ h₂ hn
  let t := (n-53)/(k+1)
  have hl : k+55 ≤ t := h₂
  have hc : 0 < (starts (k*t) ((k+1)*t)).card := by
    by_contra! h
    have he : (t:ℝ)/4 ≤ (starts (k*t) ((k+1)*t)).card * Real.log t^2 := h₁.1
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_mul] at he
    have : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    linarith
  obtain ⟨x,hx⟩ := card_pos.mp hc
  obtain ⟨h,h',hp⟩ := mem_filter.mp hx
  obtain ⟨hx,hu⟩ := mem_Ioc.mp h
  have hb : (k+1)*t ≤ n-53 := Nat.mul_div_le _ _
  have he : n-53 < (k+1)*(t+1) := Nat.lt_mul_div_succ _ (by omega)
  rw [mul_add,mul_one,add_mul,one_mul] at he
  rw [add_mul,one_mul] at hb hu
  have hr : 53 ≤ n-x := by omega
  refine ⟨n-x,hr,?_,?_⟩
  · have hh : n-x ≤ 2*t := by omega
    have h₃ := Nat.mul_le_mul_right D hh
    rw [show 2*t*D = k*t by unfold k;ring] at h₃
    omega
  · have hh := defect_le (add_extra hp (defect_spec hr))
    rwa [Nat.sub_add_cancel (by omega)] at hh

theorem sublog {D : ℕ} (hD : 1 < D) :
    ∃ C : ℕ, ∀ n : ℕ, defect n ≤ C + Nat.log D n := by
  obtain ⟨C,hC⟩ := eventually_atTop.mp (shorten hD)
  refine ⟨C,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases le_or_gt C n with h|h
    · obtain ⟨r,hr,he,h'⟩ := hC n h
      have hl := Nat.log_mono_right (b := D) he
      rw [Nat.log_mul_base hD (by omega)] at hl
      have hh := ih r (by nlinarith)
      omega
    · by_cases hn : 53 ≤ n
      · obtain ⟨k,hk,he⟩ := crude hn
        exact (defect_le he).trans (by omega)
      rw [defect,dif_neg hn]
      omega

theorem defect_rate (t : ℕ) :
    ∀ᶠ n : ℕ in atTop, t*defect n ≤ Nat.log 2 n := by
  rcases Nat.eq_zero_or_pos t with he|he
  · simp [he]
  have hD : 1 < 2^(2*t) := Nat.one_lt_two_pow (by omega)
  obtain ⟨C,hC⟩ := sublog hD
  filter_upwards [eventually_ge_atTop (2^(2*t*C)),eventually_gt_atTop 0] with n hn hn'
  have hh := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have ht := Nat.pow_log_le_self (2^(2*t)) hn'.ne'
  rw [← pow_mul] at ht
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) ht
  linarith only [hh,hl,Nat.mul_le_mul_left t (hC n)]

theorem no_extra :
    (∀ n, defect n = 0) ↔
      ((∀ n : ℕ, 9 < n → 0 < a n) ∧
       (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ)))) := by
  rw [reduction]
  constructor
  · exact fun h n hn => (defect_zero hn).mp (h n)
  · intro h n
    by_cases hn : 53 ≤ n
    · exact (defect_zero hn).mpr (h n hn)
    · rw [defect,dif_neg hn]
end A239428.Basis
#print axioms A239428.Basis.sum_or_difference
#print axioms A239428.Basis.defect_rate
#print axioms A239428.Basis.no_extra
