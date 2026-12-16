import Mathlib

/-!
# OEIS A395008: records for the minimum spread of three squares

Source: https://oeis.org/A395008, conjecture of Nenad Micic.
Credit: @gblacher2
-/

namespace OMA.S_oeis_a395008

/-- The least `x - z` among representations as `x² + y² + z²` with `x ≥ y ≥ z`. -/
def spread (n : ℕ) : Option ℕ := Id.run do
  let mut best := none
  for z in [0:n.sqrt + 1] do
    let remaining := n - z ^ 2
    for y in [z:(remaining / 2).sqrt + 1] do
      let last := remaining - y ^ 2
      let x := last.sqrt
      if y ≤ x ∧ x ^ 2 = last then
        best := some (min (best.getD (x - z)) (x - z))
  return best

/-- The positive record locations up to `bound`, in increasing order. -/
def recordsThrough (bound : ℕ) : Array ℕ := Id.run do
  let mut largest := 0
  let mut records := #[]
  for k in [1:bound + 1] do
    if let some s := spread k then
      if largest < s then
        largest := s
        records := records.push k
  return records

noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth (fun k => k ∈ recordsThrough k) (n - 1)

end OMA.S_oeis_a395008

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0ceef4d7562c48ef85a787340a06b931720e9cb8/reductions/oeis-a395008.R1.H2.R1.lean (via LTS Wiki)
namespace ThreeSquareSpread
open OMA.S_oeis_a395008

private def zs (n : ℕ) := List.range' 0 (n.sqrt+1)
private def ys (n z : ℕ) := List.range' z (((n-z^2)/2).sqrt+1-z)
private def root (n z y : ℕ) := (n-z^2-y^2).sqrt
private def Good (n z y : ℕ) : Prop := y ≤ root n z y ∧ (root n z y)^2 = n-z^2-y^2
private instance (n z y : ℕ) : Decidable (Good n z y) := inferInstanceAs (Decidable (_ ∧ _))
private def cell (n z : ℕ) (s : Option ℕ) (y : ℕ) : Option ℕ :=
  if Good n z y then some (min (s.getD (root n z y-z)) (root n z y-z)) else s
private def row (n : ℕ) (s : Option ℕ) (z : ℕ) : Option ℕ := (ys n z).foldl (cell n z) s

private theorem inner_loop (n z : ℕ) (L : List ℕ) (init : Option ℕ) :
    (forIn (m:=Id) L init fun y s =>
      if Good n z y then pure (.yield (some (min (s.getD (root n z y-z)) (root n z y-z))))
      else pure (.yield s)).run = L.foldl (cell n z) init := by
  induction L generalizing init with
  | nil => rfl
  | cons y L ih =>
    by_cases h : Good n z y <;> simp [List.forIn_cons, cell,h,Id.run] at * <;> apply ih

theorem spread_eq (n : ℕ) : spread n = (zs n).foldl (row n) none := by
  unfold spread
  simp
  change (List.foldlM (m:=Id) (fun s z => forIn (ys n z) s (fun y a =>
    if Good n z y then pure (.yield (some (min (a.getD (root n z y-z)) (root n z y-z))))
    else pure (.yield a))) none (zs n)).run = _
  generalize zs n = L
  generalize (none : Option ℕ) = init
  induction L generalizing init with
  | nil => rfl
  | cons z L ih =>
    change (List.foldlM (m:=Id) _ _ L : Option ℕ) = L.foldl _ _
    refine (ih _).trans ?_
    exact congrArg (fun a => L.foldl (row n) a) (inner_loop n z (ys n z) init)

private def Attains (s : Option ℕ) (w : ℕ) : Prop := ∃ t, s = some t ∧ t ≤ w

private theorem cell_attains (n z y w : ℕ) (s : Option ℕ) :
    Attains (cell n z s y) w ↔ Attains s w ∨ Good n z y ∧ root n z y-z ≤ w := by
  by_cases hg : Good n z y
  · cases s <;> simp [Attains,cell,hg]
  · simp [cell,hg]

private theorem row_attains (n z w : ℕ) (s : Option ℕ) : Attains (row n s z) w ↔
    Attains s w ∨ ∃ y ∈ ys n z, Good n z y ∧ root n z y-z ≤ w := by
  unfold row
  generalize ys n z = L
  induction L generalizing s with
  | nil => simp
  | cons y L ih => simp only [List.foldl_cons,ih,cell_attains,List.mem_cons]; aesop

theorem scan_attains (n w : ℕ) : Attains (spread n) w ↔
    ∃ z ∈ zs n, ∃ y ∈ ys n z, Good n z y ∧ root n z y-z ≤ w := by
  rw [spread_eq]
  suffices h : ∀ (L : List ℕ) (s : Option ℕ), Attains (L.foldl (row n) s) w ↔
      Attains s w ∨ ∃ z ∈ L, ∃ y ∈ ys n z, Good n z y ∧ root n z y-z ≤ w by
    simpa [Attains] using h (zs n) none
  intro L
  induction L with
  | nil => simp
  | cons z L ih =>
    intro s
    simp only [List.foldl_cons,ih,row_attains,List.mem_cons]; aesop

private def Rep (n x y z : ℕ) : Prop := z ≤ y ∧ y ≤ x ∧ n = x^2+y^2+z^2

theorem spread_attains (n w : ℕ) :
    Attains (spread n) w ↔ ∃ x y z, Rep n x y z ∧ x-z ≤ w := by
  rw [scan_attains]
  constructor
  · rintro ⟨z,hz,y,hy,⟨hyx,hx⟩,hwd⟩
    have hz' : z ≤ n.sqrt := by simpa [zs,List.mem_range'_1] using hz
    have hzy : z ≤ y := (List.mem_range'_1.mp hy).1
    have hy' : y ≤ ((n-z^2)/2).sqrt := by
      have := (List.mem_range'_1.mp hy).2
      omega
    have hs := Nat.le_sqrt.mp hy'
    have h₂ := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp hs
    have h₃ := Nat.le_sqrt.mp hz'
    rw [← pow_two] at h₂ h₃
    exact ⟨root n z y, y, z, ⟨hzy,hyx,by omega⟩, hwd⟩
  · rintro ⟨x,y,z,⟨hzy,hyx,hn⟩,hwd⟩
    have hzz : z ≤ n.sqrt := Nat.le_sqrt.mpr (by nlinarith only [hn])
    have hy' : y ≤ ((n-z^2)/2).sqrt := by
      apply Nat.le_sqrt.mpr
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
      have h := Nat.pow_le_pow_left hyx 2
      rw [hn,Nat.add_sub_cancel]
      nlinarith only [h]
    have he : n-z^2-y^2 = x^2 := by omega
    have hx : root n z y = x := by simp [root,he,Nat.sqrt_eq']
    refine ⟨z, ?_, y, ?_, ⟨by rwa [hx],by rw [hx,he]⟩,by rwa [hx]⟩
    · simpa [zs,List.mem_range'_1] using hzz
    · apply List.mem_range'_1.mpr
      omega
end ThreeSquareSpread

namespace ThreeSquareSpread
open OMA.S_oeis_a395008

private theorem even_of_rep {n x y z : ℕ} (h : Rep (4*n) x y z) :
    x = 2*(x/2) ∧ y = 2*(y/2) ∧ z = 2*(z/2) := by
  have ht : ∀ a b c : Fin 4, (a.val^2+b.val^2+c.val^2)%4=0 →
      a.val%2=0 ∧ b.val%2=0 ∧ c.val%2=0 := by decide
  have hm := (((Nat.mod_modEq x 4).pow 2).add ((Nat.mod_modEq y 4).pow 2)).add
    ((Nat.mod_modEq z 4).pow 2)
  have h0 : ((x%4)^2+(y%4)^2+(z%4)^2)%4=0 := by
    rw [show ((x%4)^2+(y%4)^2+(z%4)^2)%4=(x^2+y^2+z^2)%4 from hm,← h.2.2]
    omega
  have := ht ⟨x%4,by omega⟩ ⟨y%4,by omega⟩ ⟨z%4,by omega⟩ h0
  change (x%4)%2=0 ∧ (y%4)%2=0 ∧ (z%4)%2=0 at this
  omega

theorem four_attains (n w : ℕ) :
    Attains (spread (4*n)) w ↔ Attains (spread n) (w/2) := by
  rw [spread_attains,spread_attains]
  constructor
  · rintro ⟨x,y,z,hr,hw⟩
    obtain ⟨hx,hy,hz⟩ := even_of_rep hr
    obtain ⟨hzy,hyx,hn⟩ := hr
    refine ⟨x/2,y/2,z/2,⟨by omega,by omega,?_⟩,by omega⟩
    calc
      n = (x^2+y^2+z^2)/4 := by omega
      _ = ((2*(x/2))^2+(2*(y/2))^2+(2*(z/2))^2)/4 := by
        conv_lhs => rw [hx,hy,hz]
      _ = _ := by
        rw [show (2*(x/2))^2+(2*(y/2))^2+(2*(z/2))^2 =
          4*((x/2)^2+(y/2)^2+(z/2)^2) by ring]
        omega
  · rintro ⟨x,y,z,⟨hzy,hyx,hn⟩,hw⟩
    exact ⟨2*x,2*y,2*z,⟨by omega,by omega,by rw [hn]; ring⟩,by omega⟩

theorem spread_four (n : ℕ) : spread (4*n) = (spread n).map (2*·) := by
  have h := four_attains n
  cases ha : spread (4*n) with
  | none =>
    cases hb : spread n with
    | none => rfl
    | some b => simpa [ha,hb,Attains] using h (2*b)
  | some a =>
    cases hb : spread n with
    | none => simpa [ha,hb,Attains] using h a
    | some b =>
      have h₁ := h a
      have h₂ := h (2*b)
      simp [ha,hb,Attains] at h₁ h₂
      simp
      omega

end ThreeSquareSpread


/-! Strict records for the numerical spread. The record-loop specifications up to le_of_mem_F are adapted from the accepted proof of A395008.R1.H1. -/

namespace ThreeSquareSpread
open OMA.S_oeis_a395008

/-- One pass of the record loop. -/
private def stp (st : ℕ × Array ℕ) (k : ℕ) : ℕ × Array ℕ :=
  match spread k with
  | some s => if st.1 < s then (s, st.2.push k) else st
  | none => st

/-- The loop state after processing `1, ..., b`. -/
private def F (b : ℕ) : ℕ × Array ℕ := (List.range' 1 b).foldl stp (0, #[])

theorem records_eq (b : ℕ) : recordsThrough b = (F b).2 := by
  unfold recordsThrough
  simp
  show _ = (List.foldl stp (0, #[]) (List.range' 1 b)).2
  generalize List.range' 1 b = L
  generalize ((0 : ℕ), (#[] : Array ℕ)) = init
  induction L generalizing init with
  | nil => simp
  | cons a L ih =>
    rw [List.forIn_cons, List.foldl_cons]
    cases hs : spread a with
    | none => simpa [stp, hs] using ih init
    | some s =>
      by_cases hlt : init.1 < s
      · simpa [stp, hs, hlt] using ih (s, init.2.push a)
      · simpa [stp, hs, hlt] using ih init

theorem F_succ (b : ℕ) : F (b + 1) = stp (F b) (b + 1) := by
  unfold F
  rw [List.range'_1_concat, List.foldl_append]
  simp [Nat.add_comm]

theorem mem_stp {st : ℕ × Array ℕ} {k x : ℕ} (h : x ∈ (stp st k).2) : x ∈ st.2 ∨ x = k := by
  unfold stp at h
  split at h
  · split at h
    · simpa using h
    · exact Or.inl h
  · exact Or.inl h

theorem mem_stp_of_mem {st : ℕ × Array ℕ} {k x : ℕ} (h : x ∈ st.2) : x ∈ (stp st k).2 := by
  unfold stp
  split
  · split
    · simp [h]
    · exact h
  · exact h

theorem le_of_mem_F (b : ℕ) : ∀ x ∈ (F b).2, x ≤ b := by
  induction b with
  | zero => intro x hx; simp [F] at hx
  | succ b ih =>
    intro x hx
    rw [F_succ] at hx
    rcases mem_stp hx with h | h
    · exact Nat.le_succ_of_le (ih x h)
    · omega


private def width (n : ℕ) : ℕ := (spread n).getD 0

theorem step_peak (s : ℕ × Array ℕ) (k : ℕ) :
    (stp s k).1 = max s.1 (width k) := by
  cases hs : spread k with
  | none => simp [stp,width,hs]
  | some v =>
    by_cases h : s.1 < v
    · simp [stp,width,hs,h,max_eq_right h.le]
    · simp [stp,width,hs,h,max_eq_left (le_of_not_gt h)]

theorem peak_lt (b r : ℕ) :
    (F b).1 < r ↔ 0 < r ∧ ∀ i, 0 < i → i ≤ b → width i < r := by
  induction b with
  | zero => simp [F]; omega
  | succ b ih =>
    rw [F_succ,step_peak,max_lt_iff,ih]
    constructor
    · rintro ⟨⟨hr,hi⟩,hs⟩
      refine ⟨hr,fun i hp hb => ?_⟩
      rcases Nat.le_or_eq_of_le_succ hb with h | rfl
      · exact hi i hp h
      · exact hs
    · rintro ⟨hr,h⟩
      exact ⟨⟨hr,fun i hp hi => h i hp (by omega)⟩,h _ (by omega) (by omega)⟩

private def Record (k : ℕ) : Prop := k ∈ recordsThrough k

theorem record_iff {k : ℕ} (hk : 0 < k) :
    Record k ↔ 0 < width k ∧ ∀ i, 0 < i → i < k → width i < width k := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hprev : b+1 ∉ (F b).2 := fun hm => (by have := le_of_mem_F b _ hm; omega)
  have h : Record (b+1) ↔ (F b).1 < width (b+1) := by
    rw [Record,records_eq,F_succ]
    cases hs : spread (b+1) with
    | none => simp [stp,width,hs,hprev]
    | some v =>
      by_cases hp : (F b).1 < v <;> simp [stp,width,hs,hp,hprev]
  rw [h,peak_lt]
  simp only [Nat.lt_succ_iff]

theorem width_four (n : ℕ) : width (4*n) = 2*width n := by
  unfold width
  rw [spread_four]
  cases spread n <;> simp

theorem width_scale (b t : ℕ) : width (4^t*b) = 2^t * width b := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ',Nat.mul_assoc,width_four,ih,pow_succ',Nat.mul_assoc]


end ThreeSquareSpread

namespace ThreeSquareSpread
open OMA.S_oeis_a395008

theorem width_sq_le (n : ℕ) : (width n)^2 ≤ n := by
  cases hs : spread n with
  | none => simp [width, hs]
  | some w =>
    obtain ⟨x,y,z,hr,hxz⟩ := (spread_attains n w).mp ⟨w,hs,le_rfl⟩
    have hl : w ≤ x-z := by
      obtain ⟨v,hv,hvle⟩ := (spread_attains n (x-z)).mpr ⟨x,y,z,hr,le_rfl⟩
      rw [hs] at hv
      cases hv
      exact hvle
    have hle : w ≤ x := le_trans hl (Nat.sub_le x z)
    have hh := Nat.pow_le_pow_left hle 2
    simp only [width,hs,Option.getD_some]
    have he := hr.2.2
    omega

theorem width_power_four (t : ℕ) : width (4^t) = 2^t := by
  have h1 : width 1 = 1 := by decide +kernel
  simpa [h1] using width_scale 1 t

theorem power_four_record (t : ℕ) : 4^t ∈ recordsThrough (4^t) := by
  apply (record_iff (by positivity : 0 < 4^t)).mpr
  rw [width_power_four]
  refine ⟨by positivity, fun i hi hit => ?_⟩
  have hs := width_sq_le i
  have he : (2^t)^2 = (4:ℕ)^t := by rw [← pow_mul, Nat.mul_comm t 2, pow_mul]; norm_num
  by_contra! h
  have := Nat.pow_le_pow_left h 2
  omega

theorem infinitely_many_records : Set.Infinite {k : ℕ | k ∈ recordsThrough k} := by
  have hi : Function.Injective (fun t : ℕ => 4^t) := by
    intro a b h
    exact (Nat.pow_right_inj (by decide : 1 < (4:ℕ))).mp h
  exact (Set.infinite_range_of_injective hi).mono (by
    rintro k ⟨t,rfl⟩
    exact power_four_record t)

theorem record_does_not_always_scale :
    10 ∈ recordsThrough 10 ∧ 40 ∉ recordsThrough 40 := by decide +kernel

theorem record_four_imp_record (n : ℕ) (hn : 0 < n)
    (hr : 4*n ∈ recordsThrough (4*n)) : n ∈ recordsThrough n := by
  obtain ⟨hp,hh⟩ := (record_iff (by omega : 0 < 4*n)).mp hr
  rw [width_four] at hp
  apply (record_iff hn).mpr
  refine ⟨by omega, fun i hi hin => ?_⟩
  have h := hh (4*i) (by omega) (by omega)
  rw [width_four, width_four] at h
  omega

theorem sequence_upper_bound (n : ℕ) : a n ≤ 4^(n-1) := by
  apply Nat.nth_le_of_strictMonoOn_of_mapsTo (fun t : ℕ => 4^t)
  · intro t ht
    exact power_four_record t
  · exact (pow_right_strictMono₀ (by decide : 1 < (4:ℕ))).strictMonoOn _

theorem sequence_strictMono : StrictMono (fun i => a (i+1)) := by
  simpa [a] using Nat.nth_strictMono infinitely_many_records

end ThreeSquareSpread

namespace ThreeSquareSpread
open OMA.S_oeis_a395008

theorem tail_scaling_from_finite_cores {B : ℕ}
    (hfree : ∀ n, B < n → ¬ 4 ∣ n → ¬Record n) :
    ∃ K : ℕ, 0 < K ∧ Record K ∧ ∀ k, 4*K ≤ k →
      (Record k ↔ ∃ m, K ≤ m ∧ Record m ∧ k=4*m) := by
  let t := B
  have ht : B < (4:ℕ)^t := Nat.lt_pow_self (by decide : 1 < (4:ℕ))
  let K := 4^t
  have hK : 0 < K := by positivity
  have hBK : B<K := ht
  have hbase : ∀ i, i≤B → width i < width K := by
    intro i hi
    have hs := width_sq_le i
    have hKsq : (width K)^2=K := by
      dsimp [K]
      rw [width_power_four]
      rw [← pow_mul,show t*2=2*t by omega,pow_mul]
      norm_num
    nlinarith
  refine ⟨K,hK,power_four_record t,?_⟩
  intro k hk
  constructor
  · intro hr
    have hd : 4∣k := by
      by_contra hd
      exact hfree k (by omega) hd hr
    obtain ⟨m,rfl⟩ := hd
    exact ⟨m,by omega,record_four_imp_record m (by omega) hr,rfl⟩
  · rintro ⟨m,hm,hr,rfl⟩
    obtain ⟨hp,hl⟩ := (record_iff (by omega : 0 < m)).mp hr
    have hKm : width K ≤ width m := by
      rcases eq_or_lt_of_le hm with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (hl K hK hlt)
    apply (record_iff (by omega)).mpr
    rw [width_four]
    refine ⟨by omega,?_⟩
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi hi4
      by_cases hsmall : i≤B
      · have hb := hbase i hsmall
        omega
      by_cases hdiv : 4∣i
      · obtain ⟨j,rfl⟩ := hdiv
        rw [width_four]
        have hh := hl j (by omega) (by omega)
        omega
      · by_contra! hbig
        apply hfree i (by omega) hdiv
        apply (record_iff hi).mpr
        refine ⟨by omega,fun j hj hjr => ?_⟩
        have hh := ih j hjr hj (by omega)
        omega



-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0ceef4d7562c48ef85a787340a06b931720e9cb8/reductions/oeis-a395008.R1.lean (via LTS Wiki)
open Finset
theorem count_tail_scaled {p : ℕ → Prop} [DecidablePred p]
    (K : ℕ) (h : ∀ k, 4*K ≤ k → (p k ↔ ∃ j, K ≤ j ∧ p j ∧ k = 4 * j))
    (m : ℕ) (hm : K ≤ m) :
    Nat.count p (4 * m) + Nat.count p K = Nat.count p m + Nat.count p (4*K) := by
  let mid := (range m).filter fun j => K ≤ j ∧ p j
  let f := fun j : ℕ => 4 * j
  have split_scaled : (range (4 * m)).filter p = (range (4*K)).filter p ∪ mid.image f := by
    ext k
    simp only [mem_filter, mem_range, mem_union, mem_image, mid, f, and_assoc]
    constructor
    · rintro ⟨hlt, hp⟩
      by_cases small : k < (4*K)
      · exact Or.inl ⟨small, hp⟩
      · obtain ⟨j, hj, hjp, rfl⟩ := (h k (by omega)).mp hp
        exact Or.inr ⟨j, by omega, hj, hjp, rfl⟩
    · rintro (⟨hlt, hp⟩ | ⟨j, hjlt, hj, hjp, rfl⟩)
      · exact ⟨by omega, hp⟩
      · exact ⟨by omega, (h (4 * j) (by omega)).mpr ⟨j, hj, hjp, rfl⟩⟩
  have split_unscaled : (range m).filter p = (range K).filter p ∪ mid := by
    ext k
    simp only [mem_filter, mem_range, mem_union, mid, and_assoc]
    by_cases hk : p k <;> simp [hk] <;> omega
  have hd1 : Disjoint ((range (4*K)).filter p) (mid.image f) := by
    refine Finset.disjoint_left.mpr ?_
    intro k hk₁ hk₂
    simp only [mem_filter, mem_range] at hk₁
    simp only [mem_image, mem_filter, mem_range, mid, f] at hk₂
    obtain ⟨j, ⟨_, hj, _⟩, rfl⟩ := hk₂
    omega
  have hd2 : Disjoint ((range K).filter p) mid := by
    refine Finset.disjoint_left.mpr ?_
    intro k hk₁ hk₂
    simp only [mem_filter, mem_range, mid] at hk₁ hk₂
    omega
  have scaledCount : Nat.count p (4 * m) = Nat.count p (4*K) + mid.card := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range, split_scaled,
      card_union_of_disjoint hd1]
    rw [card_image_of_injective mid (show Function.Injective f from fun x y hxy => by
      dsimp [f] at hxy
      omega)]
  have baseCount : Nat.count p m = Nat.count p K + mid.card := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range, split_unscaled,
      card_union_of_disjoint hd2]
  omega


theorem eventual_period_from_finite_cores {B : ℕ}
    (hfree : ∀ n, B < n → ¬ 4 ∣ n → ¬Record n) :
    ∃ h N : ℕ, 0 < h ∧ ∀ n, N ≤ n → a (n+h)=4*a n := by
  obtain ⟨K,hK,hrK,hscale⟩ := tail_scaling_from_finite_cores hfree
  let p : ℕ → Prop := fun k => k∈recordsThrough k
  letI : DecidablePred p := fun k => inferInstanceAs (Decidable (k∈recordsThrough k))
  have hstrict : Nat.count p K < Nat.count p (4*K) :=
    Nat.count_strict_mono hrK (by omega)
  let h := Nat.count p (4*K)-Nat.count p K
  refine ⟨h,Nat.count p K+1,by dsimp [h]; omega,?_⟩
  intro n hn
  let m := Nat.nth p (n-1)
  have hm : p m := Nat.nth_mem_of_infinite infinitely_many_records _
  have hcm : Nat.count p m=n-1 := Nat.count_nth_of_infinite infinitely_many_records _
  have hKm : K ≤ m := by
    by_contra! hsmall
    have hs := Nat.count_strict_mono hm hsmall
    rw [hcm] at hs
    omega
  have h4m : p (4*m) := (hscale (4*m) (by omega)).mpr ⟨m,hKm,hm,rfl⟩
  have hcount := count_tail_scaled (p:=p) K hscale m hKm
  rw [hcm] at hcount
  have hindex : Nat.count p (4*m)=n+h-1 := by dsimp [h]; omega
  have hi := Nat.nth_count (p:=p) h4m
  rw [hindex] at hi
  change Nat.nth p (n+h-1)=4*Nat.nth p (n-1)
  exact hi

end ThreeSquareSpread
