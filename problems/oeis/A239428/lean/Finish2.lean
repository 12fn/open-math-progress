import Verify2

namespace A239428.Valley
open A239428.Grid A239428.Translates
open Triple (order order_tends)
open Filter Finset

theorem square_exp {r : ℕ} (hr : 4 ≤ r) : r^2 ≤ 2^r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r h ih =>
    rw [pow_succ 2]
    nlinarith

theorem power_saving (p : ℕ) : ∀ᶠ k : ℕ in atTop, 2*len k*k^(p+2) ≤ saving k := by
  filter_upwards [order_tends.eventually (eventually_ge_atTop (64*(p+4))),
    eventually_gt_atTop 0] with k hk hk'
  let r := order k / 4
  have hr : 16*(p+4) ≤ r := by unfold r;omega
  have ht : rank k ≤ 8*r := by unfold rank r;omega
  have hu : 2*(rank k*(p+4)) ≤ root k := by
    apply le_trans _ (square_exp (by omega : 4 ≤ r))
    linarith only [Nat.mul_le_mul_right (p+4) ht,Nat.mul_le_mul_left r hr]
  have hv : len k ≤ k := (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (sizes hk').1
  have hp : 2 ≤ 2^rank k := le_self_pow₀ (by decide) (rank_pos k).ne'
  calc
    _ ≤ 2^rank k * 2^rank k * (2^rank k)^(p+2) :=
      Nat.mul_le_mul (Nat.mul_le_mul hp (hv.trans (pow_rank k)))
        (Nat.pow_le_pow_left (pow_rank k) _)
    _ = 2^(rank k*(p+4)) := by rw [← pow_mul,← pow_add,← pow_add];ring_nf
    _ ≤ saving k := Nat.pow_le_pow_right (by decide) (by omega : rank k*(p+4) ≤ root k/2)

theorem fast_decay {A : ℝ} (ha : 0 < A) (p : ℕ) :
    ∀ᶠ k : ℕ in atTop, (irregular A (2^k)).card * k^(p+2) ≤ 2^k := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).eventually
    (rare ha),power_saving p] with k hk hp
  rw [show order (2^k) = k from Nat.log_pow (by decide) k] at hk
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*len k by have := len_pos k;positivity)
  linarith only [hk,Nat.mul_le_mul_left (irregular A (2^k)).card hp]
end A239428.Valley

namespace A239428.Valley
open Triple (order)
open Finset Filter
open scoped Classical

noncomputable def blockSum (A : ℝ) (p k : ℕ) :=
  ∑ n ∈ irregular A (2^k), (k:ℝ)^p / n

theorem blocks {A : ℝ} (ha : 0 < A) (p : ℕ) : Summable (blockSum A p) := by
  apply Summable.of_norm_bounded_eventually_nat
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ)))
  filter_upwards [fast_decay ha p,eventually_gt_atTop 0] with k hk h
  rw [Real.norm_of_nonneg (show 0 ≤ blockSum A p k by
    exact sum_nonneg fun _ _ => by positivity)]
  let S := irregular A (2^k)
  calc
    _ ≤ ∑ _ ∈ S, (k:ℝ)^p / ↑(2^k:ℕ) := by
      apply sum_le_sum
      intro n hn
      have ht : 2^k < n := (mem_Ioc.mp (mem_filter.mp hn).1).1
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast ht.le)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
        mul_assoc,← pow_add]
      exact_mod_cast hk

abbrev Site (A : ℝ) := Σ k : ℕ, ↥(irregular A (2^k))

theorem sites {A : ℝ} (ha : 0 < A) (p : ℕ) :
    Summable (fun z : Site A => (z.1:ℝ)^p / z.2.val) := by
  refine (summable_sigma_of_nonneg (fun _ => by positivity)).mpr ⟨fun _ => (hasSum_fintype _).summable,?_⟩
  have h (k : ℕ) : (∑' n : ↥(irregular A (2^k)), (k:ℝ)^p / n.val) = blockSum A p k := by
    simp only [tsum_fintype,← Finset.attach_eq_univ]
    exact sum_attach (irregular A (2^k)) (fun n => (k:ℝ)^p / n)
  simp only [h]
  exact blocks ha p

def level (n : ℕ) := order (n-1)
def rareSet (A : ℝ) : Set ℕ := {n | n ∈ irregular A (2^level n)}

theorem weighted_summable {A : ℝ} (ha : 0 < A) (p : ℕ) :
    Summable ((rareSet A).indicator fun n => (level n:ℝ)^p / n) := by
  let f := fun n : rareSet A => (⟨level n.val,n.val,n.property⟩ : Site A)
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (congrArg (fun z : Site A => z.2.val) he)
  apply summable_subtype_iff_indicator.mp
  have h := (sites ha p).comp_injective hf
  simpa only [Function.comp_def, f] using h

theorem summable {A : ℝ} (ha : 0 < A) :
    Summable ((rareSet A).indicator fun n => 1/(n:ℝ)) := by
  simpa only [pow_zero] using weighted_summable ha 0
end A239428.Valley

namespace A239428.Valley
open Triple (order)
open OMA.S_oeis_a239428
open Finset Filter
open scoped Classical

theorem outside {A : ℝ} {n : ℕ} (hn : 1 < n) (hc : a n ≤ 1) (hr : n ∉ rareSet A) :
    ∀ d ∈ Icc 1 (len (level n)),
      A*(level n:ℝ)^2*len (level n)*(ordered (n-d)).card ≤ n := by
  have h₁ : 2^(level n) ≤ n-1 := Nat.pow_log_le_self 2 (by omega)
  have h₂ : n-1 < 2^(level n+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at h₂
  have hh : order (2^level n)=level n := Nat.log_pow (by decide) _
  intro d hd
  by_contra! h
  apply hr
  simp only [rareSet,Set.mem_ofPred_eq]
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hc,d,(mem_Icc.mp hd).1,?_,?_⟩
  · rw [hh]
    exact (mem_Icc.mp hd).2
  · rw [hh]
    exact lt_trans (by exact_mod_cast (show 2^level n < n by omega)) h

theorem reciprocal_alternative {A : ℝ} (ha : 0 < A) :
    ∃ D : Set ℕ, (∀ p : ℕ, Summable (D.indicator fun n => (level n:ℝ)^p / n)) ∧
      (∀ n ∈ D, a n ≤ 1) ∧ ∀ n > 1, n ∉ D → a n ≤ 1 →
      ∀ d ∈ Icc 1 (len (level n)),
        A*(level n:ℝ)^2*len (level n)*(ordered (n-d)).card ≤ n := by
  refine ⟨rareSet A,weighted_summable ha,?_,fun _ hn hr hc => outside hn hc hr⟩
  intro n hn
  simp only [rareSet,Set.mem_ofPred_eq] at hn
  exact (mem_filter.mp hn).2.1

theorem if_windows {A : ℝ} (ha : 0 < A)
    (h : ∀ᶠ n : ℕ in atTop, ∃ d ∈ Icc 1 (len (level n)),
      (n:ℝ) < A*(level n:ℝ)^2*len (level n)*(ordered (n-d)).card) (p : ℕ) :
    Summable ({n : ℕ | a n ≤ 1}.indicator fun n => (level n:ℝ)^p / n) := by
  apply Summable.of_norm_bounded_eventually_nat (weighted_summable ha p)
  filter_upwards [h,eventually_gt_atTop 1] with n hw hn
  by_cases hc : a n ≤ 1
  · obtain ⟨d,hd,hg⟩ := hw
    have hr : n ∈ rareSet A := by
      by_contra he
      exact hg.not_ge (outside hn hc he d hd)
    rw [Set.indicator_of_mem (show n ∈ {j | a j ≤ 1} from hc),Set.indicator_of_mem hr,
      Real.norm_of_nonneg (by positivity)]
  · rw [Set.indicator_of_notMem (show n ∉ {j | a j ≤ 1} from hc),norm_zero]
    exact Set.indicator_nonneg (fun _ _ => by positivity) _
end A239428.Valley

namespace A239428.Search
open OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Triple (order depth base)
open Finset Filter
open Real (log)

def sieveSet (b k : ℕ) := (range (2*k)).filter (fun i => (b+1+i).Prime)

theorem counting (b k : ℕ) :
    Nat.primeCounting (b+2*k) = Nat.primeCounting b + (sieveSet b k).card := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [show b+2*k+1=b+1+2*k by omega,Nat.count_add,Nat.count_eq_card_filter_range _ (2*k)]
  rfl

theorem exclude {p b k : ℕ} (hp : p.Prime) (hb : p ≤ b) :
    (support (sieveSet b k) p).card+1 ≤ p := by
  let u := back p 0 ((b+1)%p)
  have hu : u < p := Nat.mod_lt _ hp.pos
  have he : u ∉ support (sieveSet b k) p := by
    intro h
    obtain ⟨x,hx,h⟩ := mem_image.mp h
    have hd : p ∣ b+1+x := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,h]
      exact back_add hp.pos (Nat.mod_lt _ hp.pos)
    exact Nat.not_prime_of_dvd_of_lt hd hp.two_le (by omega) (mem_filter.mp hx).2
  have hs : insert u (support (sieveSet b k) p) ⊆ range p := by
    intro a ha
    rcases mem_insert.mp ha with h|h
    · exact mem_range.mpr (by omega)
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (Nat.mod_lt _ hp.pos)
  have hh := card_le_card hs
  rwa [card_insert_of_notMem he,card_range] at hh

theorem uniform :
    ∃ D : ℕ, ∀ k b : ℕ, 1600 ≤ order k → k ≤ b →
      order k*(sieveSet b k).card ≤ D*k := by
  have h₀ := Triple.base_pos 8
  obtain ⟨D,hD⟩ := exists_nat_gt ((20480:ℝ)*(1+10*log 8)/base 8)
  rw [div_lt_iff₀ h₀] at hD
  refine ⟨D,?_⟩
  intro k b hk hb
  have h₁ : order k ≤ k := Nat.log_le_self _ _
  have h₂ := Triple.depth_pow (by omega : 0 < k)
  have h₃ := Triple.deep_enough hk
  unfold Triple.large at h₃
  let Y := depth (order k)
  have hy : 8 ≤ Y := by unfold Y;omega
  have hh : Y ≤ k := (Nat.le_self_pow (by decide : 80 ≠ 0) _).trans h₂
  have ht := Translates.general_bound (K := 8) (s := 1) (P := primes 8 Y)
    (X := 2*k) (A := sieveSet b k) le_rfl hy le_rfl (by decide) Subset.rfl
    (by simp;norm_num) (by
      rw [pow_one]
      exact (Nat.pow_le_pow_right (by omega : 0 < Y) (by decide : 40 ≤ 80)).trans
        (h₂.trans (by omega))) (filter_subset ..)
    (fun p h => exclude (prime_info.mp h).1 ((prime_info.mp h).2.2.trans (hh.trans hb)))
  simp only [Nat.cast_mul,Nat.cast_ofNat,pow_one] at ht
  have hl : (order k:ℝ) ≤ 320*log Y := Triple.depth_log hk
  have he : (order k:ℝ)*(sieveSet b k).card ≤ (D:ℝ)*k := by
    apply le_of_mul_le_mul_right _ h₀
    linarith only [ht,mul_le_mul_of_nonneg_right hD.le (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_right hl (show 0 ≤ (sieveSet b k).card * base 8 by positivity)]
  exact_mod_cast he
end A239428.Search

namespace A239428.Search
open OMA.S_oeis_a239428
open Triple (order order_tends)
open Filter Finset Topology
open Real (log)

theorem pnt_lower :
    ∀ᶠ n : ℕ in atTop, n ≤ 4*intervalCount n * order n := by
  have hl := Short.interval_rate (k := 1) (by decide)
  unfold Short.rate at hl
  simp only [one_mul,pow_one,Nat.cast_one] at hl
  filter_upwards [hl.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),
    eventually_gt_atTop 0,order_tends.eventually (eventually_ge_atTop 1)] with n hh hn hk
  rw [lt_div_iff₀ (by positivity : (0:ℝ)<n)] at hh
  have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have he := Real.log_le_log (by positivity : (0:ℝ)<n)
    (show (n:ℝ) ≤ (2:ℝ)^(order n+1) by exact_mod_cast ht.le)
  rw [Real.log_pow] at he
  have hm : (1:ℝ) ≤ order n := by exact_mod_cast hk
  rw [Nat.cast_add_one] at he
  have hg : log n ≤ 2*(order n:ℝ) := by
    linarith only [he,hm,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (by positivity : (0:ℝ) ≤ order n + 1)]
  have : (n:ℝ) ≤ 4*(intervalCount n:ℝ)*order n := by
    linarith only [hh,mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) (intervalCount n))]
  exact_mod_cast this

theorem first_size :
    ∀ᶠ n : ℕ in atTop, n ≤ 4*intervalCount n * order n ∧ n ≤ (intervalCount n)^2 := by
  filter_upwards [pnt_lower,order_tends.eventually Translates.rank_small,
    order_tends.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0] with n hn hr hk hu
  have h₀ := Translates.size_lower hu hr
  have ht := Translates.rank_pos (order n)
  have h₁ : 16*(order n)^2 ≤ n := by
    apply le_trans _ h₀
    have := Nat.pow_le_pow_right hk (by decide : 2 ≤ 4)
    nlinarith
  refine ⟨hn,?_⟩
  apply Nat.le_of_mul_le_mul_left _ hu
  linarith only [Nat.pow_le_pow_left hn 2,Nat.mul_le_mul_right (intervalCount n ^ 2) h₁]

theorem distance :
    ∃ D : ℕ, ∀ n k g : ℕ, 1600 ≤ order g → k ≤ n/2 →
      intervalCount (n-k) + g ≤ intervalCount n → order g*g ≤ D*k := by
  obtain ⟨D,hD⟩ := uniform
  refine ⟨D,?_⟩
  intro n k g hg hk hh
  have he := interval_le_add (n-k) k
  rw [Nat.sub_add_cancel (by omega)] at he
  have h₀ : g ≤ k := by omega
  have ho : order g ≤ order k := Nat.log_mono_right h₀
  have hv := hD k (2*(n-k)) (hg.trans ho) (by omega)
  have ht := counting (2*(n-k)) k
  rw [show 2*(n-k)+2*k=2*n by omega] at ht
  have hm := Nat.monotone_primeCounting (Nat.sub_le n k)
  have h₁ := Nat.monotone_primeCounting (show n ≤ 2*n by omega)
  unfold intervalCount at hh
  exact (Nat.mul_le_mul ho (by omega : g ≤ (sieveSet (2*(n-k)) k).card)).trans hv
end A239428.Search

namespace A239428.Search
open OMA.S_oeis_a239428
open Triple (order order_tends)
open Finset Filter

theorem square_index {n r : ℕ} (hr : 0 < order r)
    (hn : n ≤ 4*intervalCount n * order n) (hs : n ≤ (intervalCount n)^2)
    (hp : intervalCount n ≤ 4*r^2) : n ≤ 192*r^2*order r := by
  have ht : n ≤ 2^(4+(order r+1)*4) := by
    have hu : r ≤ 2^(order r+1) := (Nat.lt_pow_succ_log_self (by decide) _).le
    apply le_trans (hs.trans (Nat.pow_le_pow_left
      (hp.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hu 2))) 2))
    rw [pow_add (2:ℕ) 4,pow_mul]
    exact le_of_eq (by ring)
  have hb := Nat.log_mono_right (b := 2) ht
  rw [Nat.log_pow (by decide)] at hb
  have hm : order n ≤ 12*order r := by unfold order at *;omega
  exact hn.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left _ hp) hm).trans (by exact le_of_eq (by ring)))

theorem growth_clash {r n k C D : ℕ} (hr : 0 < r) (ho : 192*D^2*C^2 < order r)
    (hn : n ≤ 192*r^2*order r) (hk : k ≤ C*n.sqrt) (hg : order r*r ≤ D*k) :
    False := by
  have ht : k^2 ≤ C^2*n := by
    apply le_trans (Nat.pow_le_pow_left hk 2)
    rw [mul_pow,pow_two n.sqrt]
    exact Nat.mul_le_mul_left _ (Nat.sqrt_le _)
  have h₁ := Nat.pow_le_pow_left hg 2
  rw [mul_pow D] at h₁
  have h₂ := h₁.trans (Nat.mul_le_mul_left _ (ht.trans (Nat.mul_le_mul_left _ hn)))
  have hh : 0 < order r := by omega
  linarith only [h₂,Nat.mul_lt_mul_of_pos_right ho (show 0 < order r*r^2 by positivity)]

theorem legendre_of_sqrt (C : ℕ)
    (h : ∀ᶠ n : ℕ in atTop, ∃ k ∈ reps n, k ≤ C*n.sqrt) :
    ∀ᶠ r : ℕ in atTop, ∃ p, p.Prime ∧ r^2 < p ∧ p < (r+1)^2 := by
  obtain ⟨D,hD⟩ := distance
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and first_size)
  filter_upwards [eventually_ge_atTop N,order_tends.eventually (eventually_ge_atTop 1600),
    order_tends.eventually (eventually_gt_atTop (192*D^2*C^2)),eventually_gt_atTop 0]
    with r hn hk ho hr
  obtain ⟨n,hn',he,hf⟩ := first_hit (r^2+2*r)
  obtain ⟨⟨k,hk',hl⟩,hs,hs'⟩ := hN n (by omega)
  obtain ⟨hi,_,hp⟩ := mem_filter.mp hk'
  obtain ⟨hi,hj⟩ := mem_Icc.mp hi
  have hu := square_index (r := r) (by omega) hs hs' (by rw [he];nlinarith)
  have hh : intervalCount n < intervalCount (n-k)+r := by
    by_contra! hx
    exact growth_clash hr ho hu hl (hD n k r hk hj hx)
  have ht := hf (n-k) (by omega)
  exact ⟨_,hp,by omega,by nlinarith⟩
end A239428.Search

namespace A239428.Search
open OMA.S_oeis_a239428
open Triple (order order_tends)
open Finset Filter

def wheel (r : ℕ) := ∏ p ∈ r.primesLE, p

theorem wheel_pos (r : ℕ) : 0 < wheel r :=
  prod_pos fun _ h => (Nat.mem_primesLE.mp h).2.pos

theorem composite {r p : ℕ} (hl : wheel r+2 ≤ p) (hu : p ≤ wheel r+r) :
    ¬ p.Prime := by
  let d := p-wheel r
  have hd : 2 ≤ d := by unfold d;omega
  have hv : d ≤ r := by unfold d;omega
  have hp : d.minFac.Prime := Nat.minFac_prime (by omega)
  have hx : d.minFac ≤ d := Nat.minFac_le (by omega)
  have ht : d.minFac ∣ wheel r := dvd_prod_of_mem (fun i => i)
    (Nat.mem_primesLE.mpr ⟨hx.trans hv,hp⟩)
  have hh : d.minFac ∣ p := by
    have he := dvd_add ht (Nat.minFac_dvd d)
    rwa [show wheel r+d=p by unfold d;omega] at he
  have := wheel_pos r
  exact Nat.not_prime_of_dvd_of_lt hh hp.two_le (by unfold d at *;omega)

theorem wheel_bound {n g : ℕ} (hg : 2 ≤ g) (hk : 1 ≤ order g)
    (hn : n ≤ (wheel (g+1)+(g+1))^2) :
    order n * order (order n) ≤ 32*(order g * g) := by
  let r := g+1
  have he : wheel r+r ≤ 2^(2*r+1) := by
    have hw : wheel r ≤ 4^r := primorial_le_four_pow r
    have hh : r ≤ 4^r := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _)
    rw [pow_succ,pow_mul,show (2:ℕ)^2=4 by decide]
    omega
  have hx := hn.trans (Nat.pow_le_pow_left he 2)
  rw [← pow_mul] at hx
  have h₀ := Nat.log_mono_right (b := 2) hx
  rw [Nat.log_pow (by decide)] at h₀
  have h₁ : order n ≤ 8*g := by unfold order;unfold r at h₀;omega
  have h₂ := Nat.log_mono_right (b := 2) h₁
  rw [show 8*g=g*2*2*2 by ring,Nat.log_mul_base (by decide) (by omega),
    Nat.log_mul_base (by decide) (by omega),Nat.log_mul_base (by decide) (by omega)] at h₂
  have h₃ : order (order n) ≤ 4*order g := by
    change order (order n) ≤ order g+1+1+1 at h₂
    omega
  exact (Nat.mul_le_mul h₁ h₃).trans (le_of_eq (by ring))
end A239428.Search

namespace A239428.Search
open OMA.S_oeis_a239428
open Triple (order order_tends)
open Finset Filter

theorem long_desert :
    ∃ B : ℕ, ∀ N : ℕ, ∃ n > N, ∀ k ≤ n/2, (intervalCount (n-k)).Prime →
      order n*order (order n) ≤ B*k := by
  obtain ⟨D,hD⟩ := distance
  obtain ⟨M,hM⟩ := eventually_atTop.mp first_size
  refine ⟨32*D,?_⟩
  intro N
  obtain ⟨g,ho,hg,hn,hm⟩ := ((order_tends.eventually (eventually_ge_atTop 1600)).and
    ((eventually_ge_atTop 2).and ((eventually_gt_atTop N).and (eventually_ge_atTop M)))).exists
  obtain ⟨n,hu,he,hf⟩ := first_hit (wheel (g+1)+(g+1))
  have hs := (hM n (by omega)).2
  rw [he] at hs
  have hh := wheel_bound hg (by omega : 1 ≤ order g) hs
  refine ⟨n,by omega,?_⟩
  intro k hk hp
  have hl : intervalCount (n-k) ≤ wheel (g+1)+(g+1) := by
    rcases Nat.eq_zero_or_pos k with h|h
    · simp [h,he]
    · exact (hf (n-k) (by omega)).le
  have h₁ : intervalCount (n-k)+g ≤ intervalCount n := by
    rw [he]
    by_contra! h
    exact composite (by omega) hl hp
  exact hh.trans ((Nat.mul_le_mul_left 32 (hD _ _ _ ho hk h₁)).trans_eq
    (mul_assoc _ _ _).symm)

theorem no_log_witness (C : ℕ) :
    ∀ N : ℕ, ∃ n > N, ∀ k ∈ reps n, C*order n < k := by
  obtain ⟨B,hB⟩ := long_desert
  have ht := (order_tends.comp order_tends).eventually (eventually_gt_atTop (B*C))
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.and (order_tends.eventually (eventually_gt_atTop 0)))
  intro N
  obtain ⟨n,hn,hh⟩ := hB (M+N)
  obtain ⟨ho,hp⟩ := hM n (by omega)
  change B*C < order (order n) at ho
  refine ⟨n,by omega,?_⟩
  intro k hk
  obtain ⟨hi,_,h⟩ := mem_filter.mp hk
  have he := hh k (mem_Icc.mp hi).2 h
  by_contra! h
  linarith only [he,Nat.mul_le_mul_left B h,Nat.mul_lt_mul_of_pos_left ho hp]
end A239428.Search

namespace A239428.Search
open OMA.S_oeis_a239428
open Triple (order order_tends)
open Finset Filter

theorem interval_good :
    ∀ᶠ t : ℕ in atTop, ∃ x, t < x ∧ x ≤ 2*t ∧ (intervalCount x).Prime := by
  filter_upwards [Frequency.enough,eventually_gt_atTop 0] with t h ht
  have hc : 0 < (Sift.enters t).card := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,mul_zero] at h
    omega
  obtain ⟨x,hx⟩ := card_pos.mp hc
  obtain ⟨h₁,h₂,h₃,_⟩ := Sift.enter_info ht hx
  exact ⟨x,h₁,h₂,h₃⟩

theorem before {n : ℕ} (h : ∃ x, n/2 < x ∧ x ≤ 2*(n/2) ∧ (intervalCount x).Prime) :
    ∃ y, n/2 < y ∧ y ≤ n ∧ (intervalCount y).Prime ∧
      ∀ t, y < t → t ≤ n → ¬(intervalCount t).Prime := by
  obtain ⟨x,hl,hu,hx⟩ := h
  have ht : x ∈ good (n/2) n := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,by omega⟩,hx⟩
  obtain ⟨y,hy,he⟩ := exists_max_image (good (n/2) n) id ⟨x,ht⟩
  obtain ⟨hy,hg⟩ := mem_filter.mp hy
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hy
  refine ⟨y,h₁,h₂,hg,?_⟩
  intro t ht hu hh
  exact ht.not_ge (he t (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hu⟩,hh⟩))

def Least (t s : ℕ) := s ∈ reps t ∧ ∀ k ∈ reps t, s ≤ k

theorem least_of_gap {n y s : ℕ} (hy : (intervalCount y).Prime)
    (he : ∀ t, y < t → t ≤ n → ¬(intervalCount t).Prime)
    (hl : s ≤ y) (hu : y+s ≤ n) (hs : (intervalCount s).Prime) : Least (y+s) s := by
  have := pos_of_good hs
  constructor
  · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hs,by rwa [Nat.add_sub_cancel]⟩
  intro k hk
  by_contra! h
  exact he (y+s-k) (by omega) (by omega) (mem_filter.mp hk).2.2
end A239428.Search

namespace A239428.Search
open OMA.S_oeis_a239428
open Triple (order order_tends)
open Finset Filter

theorem least_family :
    ∃ B : ℕ, ∀ M : ℕ, ∃ y H : ℕ, M < y ∧ M ≤ H ∧
      (∀ s ≤ 2*H, (intervalCount s).Prime → Least (y+s) s) ∧
      ∀ s ∈ Ioc H (2*H), order (y+s)*order (order (y+s)) < B*s := by
  obtain ⟨D,hD⟩ := long_desert
  let B := 4*(D+1)
  have hb : 0 < B := by unfold B;omega
  refine ⟨B,?_⟩
  intro M
  obtain ⟨T,hT⟩ := eventually_atTop.mp interval_good
  obtain ⟨U,hU⟩ := eventually_atTop.mp ((order_tends.eventually (eventually_ge_atTop (B*M))).and
    ((order_tends.comp order_tends).eventually (eventually_ge_atTop 1)))
  obtain ⟨n,hn,he⟩ := hD (U+2*T+2*M)
  obtain ⟨hk,hl⟩ := hU n (by omega)
  change 1 ≤ order (order n) at hl
  let L := order n * order (order n)
  let H := L/B
  have hH : M ≤ H := by
    rw [show H=L/B from rfl,Nat.le_div_iff_mul_le hb,mul_comm M]
    exact hk.trans (Nat.le_mul_of_pos_right _ hl)
  obtain ⟨y,hy',hu,hy,hg⟩ := before (n := n) (hT _ (by omega))
  have hd : L ≤ D*(n-y) := he _ (by omega) (by rwa [show n-(n-y)=y by omega])
  have h₁ : B*H ≤ L := Nat.mul_div_le _ _
  have h₂ : y+2*H ≤ n := by
    have he' : B*(2*H) ≤ B*(n-y) := by
      unfold B at *
      linarith only [hd,h₁,Nat.zero_le (n-y),Nat.zero_le (D*(n-y))]
    have ht := Nat.le_of_mul_le_mul_left he' hb
    omega
  refine ⟨y,H,by omega,hH,fun s hs hp => least_of_gap hy hg (by omega) (by omega) hp,?_⟩
  intro s hs
  obtain ⟨hs,ht⟩ := mem_Ioc.mp hs
  have ho : order (y+s) ≤ order n := Nat.log_mono_right (by omega)
  have he : L < B*(H+1) := Nat.lt_mul_div_succ L hb
  exact lt_of_le_of_lt (Nat.mul_le_mul ho (Nat.log_mono_right (b := 2) ho))
    (he.trans_le (Nat.mul_le_mul_left B hs))

theorem fixed_least {s : ℕ} (hs : (intervalCount s).Prime) (M : ℕ) :
    ∃ n > M, Least n s := by
  obtain ⟨_,hh⟩ := least_family
  obtain ⟨y,H,hy,hH,he,_⟩ := hh (M+s)
  exact ⟨y+s,by omega,he s (by omega) hs⟩

theorem large_least :
    ∃ B : ℕ, ∀ M : ℕ, ∃ n > M, ∃ s, Least n s ∧ order n * order (order n) < B*s := by
  obtain ⟨B,hh⟩ := least_family
  obtain ⟨T,hT⟩ := eventually_atTop.mp interval_good
  refine ⟨B,?_⟩
  intro M
  obtain ⟨y,H,hy,hH,he,hg⟩ := hh (M+T)
  obtain ⟨s,hl,hu,hp⟩ := hT H (by omega)
  exact ⟨y+s,by omega,s,he s hu hp,hg s (mem_Ioc.mpr ⟨hl,hu⟩)⟩
end A239428.Search

namespace A239428.Scale
open OMA.S_oeis_a239428 Nat Finset

theorem half_mass {m n : ℕ} (hm : 32 ≤ m) (hn : 2^m ≤ n) :
    2^(m+1) < 64*(m+1)^2*(good 0 (n/2)).card := by
  let j := m/2
  have hj : 16 ≤ j := by unfold j; omega
  have he : 2*j ≤ m := by unfold j; omega
  have hu : m ≤ 2*j+1 := by unfold j; omega
  let b := 2^(2*j-9)
  have hb : 512*b = 2^(2*j) := by
    unfold b
    rw [show 512 = 2^9 by decide, ← pow_add, Nat.add_sub_of_le (by omega)]
  have hN := (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans hn
  let R := (good 0 (n/2)).card
  have hs : 2^(2*j) ≤ 16*(2*j)^2*R := by
    have hd := dyadic_mass hj hb
    rw [hb] at hd
    apply le_trans hd
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro k hk
    obtain ⟨h,hg⟩ := mem_filter.mp hk
    obtain ⟨hl,hr⟩ := mem_Ioc.mp h
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hg⟩
  have hr : 0 < R := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hs)
  calc
    _ ≤ 2^(2*j+2) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 4*2^(2*j) := by rw [pow_add]; ring
    _ ≤ 4*(16*(2*j)^2*R) := Nat.mul_le_mul_left _ hs
    _ = 64*(2*j)^2*R := by ring
    _ < 64*(m+1)^2*R := by gcongr; omega

end A239428.Scale

namespace A239428.Scale
open OMA.S_oeis_a239428 Nat Finset
open Triple (order order_tends)

def G (n i : ℕ) := F n i + 2^i

theorem quadratic {n : ℕ} (hm : 32 ≤ order n) :
    4^(order n+1) < 4096*(order n+1)^4*G n (order n+1) := by
  have hn : n ≠ 0 := by
    intro h
    simp [order,h] at hm
  have h := half_mass hm (pow_log_le_self 2 hn)
  have ht : (good 0 (n/2)).card^2 ≤ G n (order n+1) :=
    (top_sum (lt_pow_succ_log_self (by decide : 1 < 2) n)).trans (Nat.le_add_right _ _)
  calc
    _ = (2^(order n+1))^2 := by rw [← pow_mul, mul_comm, pow_mul]; rfl
    _ < (64*(order n+1)^2*(good 0 (n/2)).card)^2 := by gcongr
    _ = 4096*(order n+1)^4*(good 0 (n/2)).card^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ht

theorem grow {n : ℕ} (ha : a n ≤ 1) {j : ℕ} {c : ℝ} (hc : 0 < c)
    (h : ∀ i < j, (G n (i+1) : ℝ) ≤ c * G n i) :
    (G n j : ℝ) ≤ 3*c^j := by
  induction j with
  | zero =>
    have hh := ordered_small ha
    simp [G,F]
    norm_cast
    omega
  | succ j ih =>
    apply (h j (by omega)).trans
    rw [pow_succ, ← mul_assoc, mul_comm _ c]
    exact mul_le_mul_of_nonneg_left (ih (fun i hi => h i (by omega))) hc.le

end A239428.Scale

namespace A239428.Scale
open OMA.S_oeis_a239428 Filter
open Triple (order order_tends)

theorem jump {n : ℕ} (hm : 32 ≤ order n) (ha : a n ≤ 1)
    {c : ℝ} (hc : 0 < c)
    (hp : 12288*((order n:ℝ)+1)^4*c^(order n+1) ≤ 4^(order n+1)) :
    ∃ i ≤ order n, c*G n i < (G n (i+1):ℝ) := by
  by_contra! h
  have hq : (4:ℝ)^(order n+1) < 4096*((order n:ℝ)+1)^4*G n (order n+1) := by
    exact_mod_cast quadratic hm
  apply hq.not_ge
  calc
    _ ≤ 4096*((order n:ℝ)+1)^4*(3*c^(order n+1)) :=
      mul_le_mul_of_nonneg_left (grow ha hc fun i hi => h i (by omega)) (by positivity)
    _ = 12288*((order n:ℝ)+1)^4*c^(order n+1) := by ring
    _ ≤ _ := hp

theorem factor {c : ℝ} (hc : 0 < c) (hc' : c < 4) :
    ∀ᶠ J : ℕ in atTop, 12288*(J:ℝ)^4*c^J ≤ 4^J := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 4 ((one_lt_div hc).mpr hc')
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/12288))] with J hJ
  rw [div_pow, div_div_eq_mul_div] at hJ
  have ht := (div_lt_iff₀ (by positivity : (0:ℝ) < 4^J)).mp hJ
  linarith

theorem eventual_jump {c : ℝ} (hc : 0 < c) (hc' : c < 4) :
    ∀ᶠ n : ℕ in atTop, a n ≤ 1 → ∃ i ≤ order n, c*G n i < (G n (i+1):ℝ) := by
  have ht : Tendsto (fun n => order n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ (order n)) order_tends
  filter_upwards [order_tends.eventually (eventually_ge_atTop 32),
    ht.eventually (factor hc hc')] with n hn hp
  intro ha
  apply jump hn ha hc
  simpa using hp

end A239428.Scale

namespace A239428.Scale
open OMA.S_oeis_a239428
open Triple (order)

theorem three_step (J : ℕ) (hJ : 128 ≤ J) : 3*(J+1)^4 ≤ 4*J^4 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hJ
  ring_nf
  gcongr <;> norm_num

theorem factor_three (J : ℕ) (hJ : 128 ≤ J) : 12288*J^4*3^J ≤ 4^J := by
  induction J, hJ using Nat.le_induction with
  | base => decide +kernel
  | succ J hJ ih =>
    calc
      _ = 12288*(3*(J+1)^4)*3^J := by rw [pow_succ 3]; ring
      _ ≤ 12288*(4*J^4)*3^J := by exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 12288 (three_step J hJ))
      _ = (12288*J^4*3^J)*4 := by ring
      _ ≤ _ := by rw [pow_succ 4]; exact Nat.mul_le_mul_right 4 ih

theorem triple_jump {n : ℕ} (hm : 127 ≤ order n) (ha : a n ≤ 1) :
    ∃ i ≤ order n, 3*F n i + 2^i < F n (i+1) := by
  obtain ⟨i,hi,h⟩ := jump (by omega : 32 ≤ order n) ha (by norm_num : (0:ℝ) < 3)
    (by exact_mod_cast factor_three (order n+1) (by omega))
  refine ⟨i,hi,?_⟩
  have h' : 3*G n i < G n (i+1) := by exact_mod_cast h
  unfold G at h'
  rw [pow_succ] at h'
  omega

end A239428.Scale

namespace A239428.Scale
open OMA.S_oeis_a239428 Filter
open Triple (order order_tends)

theorem margin_iteration {n : ℕ} (ha : a n ≤ 1) {j : ℕ} {B c : ℝ}
    (hb : 1 ≤ B) (hc : 2 ≤ c)
    (h : ∀ i < j, (F n (i+1):ℝ) ≤ c*F n i + (c-2)*B*2^i) :
    (F n j:ℝ)+B*2^j ≤ 3*B*c^j := by
  induction j with
  | zero =>
    have h₀ : F n 0 ≤ 2 := by simpa [F] using ordered_small ha
    have h' : (F n 0:ℝ) ≤ 2 := by exact_mod_cast h₀
    simp only [pow_zero,mul_one]
    linarith
  | succ j ih =>
    have hu := ih (fun i hi => h i (by omega))
    calc
      _ ≤ c*((F n j:ℝ)+B*2^j) := by rw [pow_succ]; linarith only [h j (by omega)]
      _ ≤ c*(3*B*c^j) := mul_le_mul_of_nonneg_left hu (by linarith)
      _ = _ := by rw [pow_succ]; ring

theorem margin {n : ℕ} (hm : 32 ≤ order n) (ha : a n ≤ 1)
    {c r : ℝ} (hc : 2 ≤ c) (hr : 1 ≤ r)
    (hp : 12288*((order n:ℝ)+1)^4*(c*r)^(order n+1) ≤ 4^(order n+1)) :
    ∃ i ≤ order n, c*F n i+(c-2)*r^(order n+1)*2^i < (F n (i+1):ℝ) := by
  by_contra! h
  have hq : (4:ℝ)^(order n+1) < 4096*((order n:ℝ)+1)^4*G n (order n+1) := by
    exact_mod_cast quadratic hm
  have hb := one_le_pow₀ hr (n := order n+1)
  have ht := margin_iteration ha hb hc (j := order n+1) fun i hi => h i (by omega)
  have hg : (G n (order n+1):ℝ) ≤ 3*r^(order n+1)*c^(order n+1) := by
    unfold G
    push_cast
    exact le_trans (add_le_add_right (le_mul_of_one_le_left (by positivity) hb) _) ht
  apply hq.not_ge
  calc
    _ ≤ 4096*((order n:ℝ)+1)^4*(3*r^(order n+1)*c^(order n+1)) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = 12288*((order n:ℝ)+1)^4*(c*r)^(order n+1) := by rw [mul_pow]; ring
    _ ≤ _ := hp

end A239428.Scale

namespace A239428.Scale
open Finset Triple

def shell (n i : ℕ) := Ico (n+1-2^(i+1)) (n+1-2^i)

theorem mem_shell {n i m : ℕ} : m ∈ shell n i ↔ m+2^i ≤ n ∧ n < m+2*2^i := by
  rw [shell,mem_Ico,pow_succ]
  omega

theorem shell_size (n i : ℕ) : (shell n i).card ≤ 2^i := by
  rw [shell,Nat.card_Ico,pow_succ]
  omega

theorem split (n i : ℕ) :
    (F n (i+1):ℝ) = (∑ m ∈ shell n i, count m) + F n i := by
  have hd : Disjoint (shell n i) (Icc (n+1-2^i) n) := by
    simp only [disjoint_left,mem_shell,mem_Icc]
    intros
    omega
  have h : Icc (n+1-2^(i+1)) n = shell n i ∪ Icc (n+1-2^i) n := by
    ext m
    rw [mem_union,mem_shell,mem_Icc,mem_Icc,pow_succ]
    omega
  unfold F count
  rw [h,sum_union hd,Nat.cast_add,Nat.cast_sum]

theorem shift_le (n i : ℕ) :
    (∑ m ∈ shell n i, count (m+2^i)) ≤ (F n i:ℝ) := by
  have he : (shell n i).image (fun m => m+2^i) ⊆ Icc (n+1-2^i) n := by
    intro k hk
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hk
    have := mem_shell.mp hm
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hinj : Set.InjOn (fun m => m+2^i) ↑(shell n i) := fun _ _ _ _ h => Nat.add_right_cancel h
  rw [← sum_image (f := count) hinj]
  unfold F count
  rw [Nat.cast_sum]
  exact sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => by positivity)

end A239428.Scale

namespace A239428.Scale
open Triple OMA.S_oeis_a239428 Filter Finset

theorem drop {n i : ℕ} {c B : ℝ} (hc : 2 ≤ c) (hb : 0 ≤ B)
    (h : c*F n i+(c-2)*B*2^i < (F n (i+1):ℝ)) :
    ∃ m ∈ shell n i, (c-1)*count (m+2^i)+(c-2)*B < count m := by
  by_contra! hh
  have ht := sum_le_sum hh
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at ht
  have hs : ((shell n i).card:ℝ) ≤ 2^i := by exact_mod_cast shell_size n i
  have hu := mul_le_mul_of_nonneg_left (shift_le n i) (show 0 ≤ c-1 by linarith)
  have hv := mul_le_mul_of_nonneg_right hs (mul_nonneg (sub_nonneg.mpr hc) hb)
  rw [split] at h
  linarith

theorem drops {c r : ℝ} (hc : 2 ≤ c) (hr : 1 ≤ r) (hcr : c*r < 4) :
    ∀ᶠ n : ℕ in atTop, a n ≤ 1 → ∃ i ≤ order n, ∃ m : ℕ,
      m+2^i ≤ n ∧ n < m+2*2^i ∧
      (c-1)*count (m+2^i)+(c-2)*r^(order n+1) < count m := by
  have ht : Tendsto (fun n => order n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ (order n)) order_tends
  have hr' : 0 < r := by linarith
  have hc' : 0 < c := by linarith
  filter_upwards [order_tends.eventually (eventually_ge_atTop 32),
    ht.eventually (factor (mul_pos hc' hr') hcr)] with n hn hp
  intro ha
  obtain ⟨i,hi,h⟩ := margin hn ha hc hr (by simpa using hp)
  obtain ⟨m,hm,hh⟩ := drop hc (by positivity) h
  exact ⟨i,hi,m,(mem_shell.mp hm).1,(mem_shell.mp hm).2,hh⟩

end A239428.Scale

namespace A239428.Scale
open OMA.S_oeis_a239428 Nat Finset
open Triple (order)

theorem factor_ratio211 (J : ℕ) (hJ : 41 ≤ J) :
    8192*J^4*211^J ≤ 400^J := by
  induction J, hJ using Nat.le_induction with
  | base => decide +kernel
  | succ J hJ ih =>
    have hs : 211*(J+1)^4 ≤ 400*J^4 := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hJ
      ring_nf
      gcongr <;> norm_num
    calc
      _ = 8192*(211*(J+1)^4)*211^J := by rw [pow_succ 211];ring
      _ ≤ 8192*(400*J^4)*211^J := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
      _ = (8192*J^4*211^J)*400 := by ring
      _ ≤ _ := by rw [pow_succ 400]; exact Nat.mul_le_mul_right _ ih

set_option maxRecDepth 4096 in
theorem middle_ratio211 : ∀ i : Fin 16,
    2*211^(i.val+24+1) < (estimate (i.val+24))^2*100^(i.val+24+1) := by
  decide +kernel

theorem low_ratio211 {m n : ℕ} (hn : 1000001 < n) (hp : 2^m ≤ n) (hm : m < 40) :
    2*211^(m+1) < (good 0 (n/2)).card^2*100^(m+1) := by
  by_cases hl : m ≤ 23
  · have hs : 12168 ≤ (good 0 (n/2)).card := by
      apply head_lower.trans
      apply card_le_card
      exact filter_subset_filter _ (Ioc_subset_Ioc_right (by omega))
    have h : ∀ j : Fin 24, 2*211^(j.val+1) < 12168^2*100^(j.val+1) := by decide +kernel
    exact lt_of_lt_of_le (h ⟨m,by omega⟩)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs _))
  have h := middle_ratio211 ⟨m-24,by omega⟩
  dsimp only at h
  rw [Nat.sub_add_cancel (by omega : 24 ≤ m)] at h
  exact lt_of_lt_of_le h
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (estimate_lower (by omega) hp) _))

end A239428.Scale

namespace A239428.Scale
open OMA.S_oeis_a239428 Nat Finset
open Triple (order)

theorem high_ratio211 {m n : ℕ} (hm : 40 ≤ m) (hn : 2^m ≤ n) :
    2*211^(m+1) < (good 0 (n/2)).card^2*100^(m+1) := by
  let R := (good 0 (n/2)).card
  have hs : 4^(m+1) < 4096*(m+1)^4*R^2 := by
    calc
      _ = (2^(m+1))^2 := by rw [← pow_mul,mul_comm,pow_mul];rfl
      _ < (64*(m+1)^2*R)^2 := Nat.pow_lt_pow_left (half_mass (by omega) hn) (by decide)
      _ = _ := by ring
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 4096*(m+1)^4)
  calc
    _ = 8192*(m+1)^4*211^(m+1) := by ring
    _ ≤ 400^(m+1) := factor_ratio211 _ (by omega)
    _ = 4^(m+1)*100^(m+1) := by rw [← mul_pow];rfl
    _ < (4096*(m+1)^4*R^2)*100^(m+1) := Nat.mul_lt_mul_of_pos_right hs (by positivity)
    _ = _ := by unfold R;ring

theorem top_ratio211 {n : ℕ} (hn : 1000001 < n) :
    2*211^(order n+1) < F n (order n+1)*100^(order n+1) := by
  have ht := top_sum (lt_pow_succ_log_self (by decide : 1 < 2) n)
  have hp := pow_log_le_self 2 (by omega : n ≠ 0)
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ ht)
  rcases lt_or_ge (order n) 40 with hm|hm
  · exact low_ratio211 hn hp hm
  · exact high_ratio211 hm hp

theorem ratio211_iteration {n : ℕ} (ha : a n ≤ 1) {j : ℕ}
    (h : ∀ i < j, 100*F n (i+1) ≤ 211*F n i) :
    F n j*100^j ≤ 2*211^j := by
  induction j with
  | zero => simpa [F] using ordered_small ha
  | succ j ih =>
    have ht := Nat.mul_le_mul_right (100^j) (h j (by omega))
    have hs := Nat.mul_le_mul_left 211 (ih fun i hi => h i (by omega))
    rw [pow_succ 100,pow_succ 211]
    linarith only [ht,hs]

theorem ratio211_jump {n : ℕ} (hn : 1000001 < n) (ha : a n ≤ 1) :
    ∃ i ≤ order n, 211*F n i < 100*F n (i+1) := by
  by_contra! h
  exact (top_ratio211 hn).not_ge (ratio211_iteration ha (fun i hi => h i (by omega)))

end A239428.Scale

namespace A239428.Scale
open OMA.S_oeis_a239428 Triple

theorem ratio211_drop {n : ℕ} (hn : 1000001 < n) (ha : a n ≤ 1) :
    ∃ i ≤ order n, ∃ m ∈ shell n i, 111*(ordered (m+2^i)).card < 100*(ordered m).card := by
  obtain ⟨i,hi,h⟩ := ratio211_jump hn ha
  have h' : 211*(F n i:ℝ) < 100*F n (i+1) := by exact_mod_cast h
  obtain ⟨m,hm,ht⟩ := drop (n := n) (i := i) (by norm_num : (2:ℝ) ≤ 211/100)
    (by norm_num : (0:ℝ) ≤ 0) (by linarith)
  refine ⟨i,hi,m,hm,?_⟩
  have hu : 111*count (m+2^i) < 100*count m := by linarith
  unfold count at hu
  exact_mod_cast hu

theorem triple_drop {n : ℕ} (hn : 127 ≤ order n) (ha : a n ≤ 1) :
    ∃ i ≤ order n, ∃ m ∈ shell n i, 2*(ordered (m+2^i)).card + 1 < (ordered m).card := by
  obtain ⟨i,hi,h⟩ := triple_jump hn ha
  have h' : 3*(F n i:ℝ)+2^i < F n (i+1) := by exact_mod_cast h
  obtain ⟨m,hm,ht⟩ := drop (n := n) (i := i) (by norm_num : (2:ℝ) ≤ 3)
    (by norm_num : (0:ℝ) ≤ 1) (by linarith)
  refine ⟨i,hi,m,hm,?_⟩
  have hu : 2*count (m+2^i)+1 < count m := by linarith
  unfold count at hu
  exact_mod_cast hu

end A239428.Scale

namespace A239428.Scale
open OMA.S_oeis_a239428 Triple Lag

def abrupt (n : ℕ) : Prop :=
  (∃ i ≤ order n, 211*F n i < 100*F n (i+1)) ∧
  (127 ≤ order n → ∃ i ≤ order n, 3*F n i + 2^i < F n (i+1))

theorem obstruction {i : ℕ} (hi : 53 ≤ i) (ha : a i ≤ 1) :
    ∃ n > 1000001, abrupt n ∧
      (∀ d ≤ n, (ordered (n-d)).card ≤ 2*(d+1) + Fan.profile n d) ∧
      (∀ D, (pool n D).card ≤ 2) ∧
      ∀ d, 1 ≤ d → d + 53 ≤ n → 2 * (opposite n d).card < (same n d).card := by
  let T : Set ℕ := {v | ∃ k ≥ 53, (ordered k).card = v}
  have hm : (ordered i).card ∈ T := ⟨i,hi,rfl⟩
  let s := sInf T
  have hs : s ≤ 2 := (Nat.sInf_le hm).trans (ordered_small ha)
  have hmin : ∀ j ≥ 53, s ≤ (ordered j).card :=
    fun j hj => Nat.sInf_le (show (ordered j).card ∈ T from ⟨j,hj,rfl⟩)
  have hex : ∃ k, 53 ≤ k ∧ (ordered k).card = s := Nat.sInf_mem ⟨_,hm⟩
  let n := Nat.find hex
  have hn : 53 ≤ n ∧ (ordered n).card = s := Nat.find_spec hex
  have hbad : a n ≤ 1 := le_of_not_gt fun h => (ordered_large h).not_ge (hn.2.le.trans hs)
  have hl : 1000001 < n := lt_of_not_ge fun h => hbad.not_gt (Seg.through_million hn.1 h)
  refine ⟨n,hl,⟨ratio211_jump hl hbad,fun h => triple_jump h hbad⟩,?_,
    fun D => (Finset.card_le_card (pool_sub n D)).trans (hn.2.le.trans hs),?_⟩
  · intro d hd
    exact (Fan.upper hd).trans (Nat.add_le_add_right
      ((Nat.mul_le_mul_left _ (hn.2.le.trans hs)).trans_eq (mul_comm _ _)) _)
  intro d hd hu
  have hc : (ordered (n-d)).card ≠ s :=
    fun h => Nat.find_min hex (show n-d < n by omega) ⟨by omega,h⟩
  have h₁ := hmin (n-d) (by omega)
  have h₂ := hmin (n+d) (by omega)
  have h₃ := lag_diff (by omega : d ≤ n)
  omega

theorem criterion
    (h : ∀ n > 1000001, abrupt n →
      (∃ d ≤ n, 2*(d+1)+Fan.profile n d < (ordered (n-d)).card) ∨
      (∃ D, 2 < (pool n D).card) ∨
      ∃ d, 1 ≤ d ∧ d+53 ≤ n ∧ (same n d).card ≤ 2 * (opposite n d).card) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
  apply reduction.mpr
  intro i hi
  by_contra! ha
  obtain ⟨n,hn,hj,hf,h₁,h₂⟩ := obstruction hi ha
  rcases h n hn hj with ⟨d,hd,he⟩ | ⟨D,hD⟩ | ⟨d,hd,hu,he⟩
  · exact he.not_ge (hf d hd)
  · exact hD.not_ge (h₁ D)
  · exact he.not_gt (h₂ d hd hu)

end A239428.Scale

namespace A239428.Scale
open Edge Finset

theorem reflection_bound (v : ℕ → ℤ) (n : ℕ) :
    2*(∑ j ∈ range (n+1), v j)^2 ≤
    ((n:ℤ)+1)*((∑ j ∈ range (n+1), (v j)^2) + conv v v n) := by
  have h := sq_sum_le_card_mul_sum_sq (s := range (n+1)) (f := fun j => v j+v (n-j))
  have hr (f : ℕ → ℤ) :
      (∑ j ∈ range (n+1), f (n-j)) = ∑ j ∈ range (n+1), f j := by
    simpa using sum_range_reflect f (n+1)
  have ht := hr (fun j => (v j)^2)
  simp only [add_sq,sum_add_distrib,card_range,Nat.cast_add,Nat.cast_one,hr v,ht,
    mul_assoc,← mul_sum] at h
  unfold conv
  linarith only [h]

end A239428.Scale

namespace A239428.Scale
open Edge Lag Finset

def moving (h x : ℕ) : ℤ := ∑ i ∈ range h, delay i Q x

theorem moving_left (h n : ℕ) (f : ℕ → ℤ) :
    conv (moving h) f n = ∑ i ∈ range h, conv (delay i Q) f n := by
  simp only [conv,moving,sum_mul]
  rw [sum_comm]

theorem moving_square {h n : ℕ} (hn : 2*h ≤ n) :
    conv (moving h) (moving h) n =
    ∑ i ∈ range h, ∑ j ∈ range h, ((ordered (n-i-j)).card:ℤ) := by
  rw [moving_left]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [conv_comm,moving_left]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have hq : Q 0 = 0 := by decide
  rw [← count_conv,← conv_delay hq Q i,show n-i-j+i=n-j by omega,conv_comm (delay i Q) Q,
    ← conv_delay hq (delay i Q) j,show n-j+j=n by omega]

theorem moving_bound {h n : ℕ} (hn : 2*h ≤ n) :
    2*(∑ j ∈ range (n+1), moving h j)^2 ≤
    ((n:ℤ)+1)*((∑ j ∈ range (n+1), (moving h j)^2) +
      ∑ i ∈ range h, ∑ j ∈ range h, ((ordered (n-i-j)).card:ℤ)) := by
  rw [← moving_square hn]
  exact reflection_bound _ _

end A239428.Scale
