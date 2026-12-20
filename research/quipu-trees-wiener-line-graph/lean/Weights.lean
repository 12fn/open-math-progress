import MetricTree
open Finset
namespace Quipu.Tree
variable {V : Type} [DecidableEq V] (T : Tree V) {x y z : V} {A : Finset V}

def q (x : V) : ℤ := #(T.P x)
def r (x : V) : ℤ := (#(T.N x)-1).choose 2
def R := ∑ x ∈ T.s, T.r x
def Q := ∑ x ∈ T.s, T.q x
def n : ℤ := #T.s
def tau (x : V) := ∑ y ∈ T.s, T.d x y
def W := ∑ x ∈ T.s, T.tau x
def W2 := ∑ x ∈ T.s, ∑ y ∈ T.s, ∑ A ∈ T.P x, ∑ B ∈ T.P y, T.wd (x,A) (y,B)
def energy := ∑ x ∈ T.s, ∑ y ∈ T.s, T.r x * T.r y * T.d x y

theorem avoid (hz : z ∈ T.N x) :
    (∑ A ∈ T.P x, if z ∉ A then (1:ℤ) else 0) = T.r x := by
  have h : {A ∈ T.P x | z ∉ A} = (T.N x |>.erase z).powersetCard 2 := by
    ext u
    simp only [mem_filter, memP, mem_powersetCard, subset_erase, and_left_comm, and_comm]
  rw [sum_boole, h,card_powersetCard,card_erase_of_mem hz]; rfl

theorem sum_miss (hx : x ∈ T.s) (hy : y ∈ T.s) (ne : x ≠ y) :
    ∑ A ∈ T.P x, T.miss x A y = T.r x := by
  obtain ⟨z,hz,e,f⟩ := T.step x hx y hy ne
  rw [← T.avoid hz]
  apply sum_congr rfl; intro A ha
  by_cases h : z ∈ A
  · rw [T.hit h e, if_neg (not_not.mpr h)]
  rw [if_pos h]
  apply if_neg
  rintro ⟨w,hw,ew⟩
  have := f w ((T.memP.mp ha).1 hw) (by rintro rfl; contradiction)
  omega

theorem gap_sum (ha : A ∈ T.P x) : ∑ B ∈ T.P x, gap A B = 2 * T.r x := by
  have h (B : Finset V) : gap A B = ∑ a ∈ A, if a ∉ B then (1:ℤ) else 0 := by
    rw [sum_boole]
    have e : A \ B = A.filter (fun a => a ∉ B) := by ext; simp
    unfold gap; rw [e]
  simp_rw [h]
  rw [sum_comm]
  trans ∑ _a ∈ A, T.r x
  · exact sum_congr rfl fun a h => T.avoid ((T.memP.mp ha).1 h)
  rw [sum_const,(T.memP.mp ha).2]; simp

theorem block (hx : x ∈ T.s) (hy : y ∈ T.s) :
    (∑ A ∈ T.P x, ∑ B ∈ T.P y, T.wd (x,A) (y,B)) =
    T.q x * T.q y * T.d x y + T.r x * T.q y + T.q x * T.r y := by
  by_cases h : x = y
  · subst y
    simp only [wd,if_true,T.zero]
    rw [sum_congr rfl (fun a ha => T.gap_sum ha),sum_const,nsmul_eq_mul]
    unfold q; ring
  simp only [wd,if_neg h,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    T.sum_miss hx hy h, T.sum_miss hy hx (Ne.symm h)]
  unfold q; ring

theorem weighted :
    T.W2 = (∑ x ∈ T.s, ∑ y ∈ T.s, T.q x * T.q y * T.d x y) + 2 * T.R * T.Q := by
  unfold W2
  rw [sum_congr rfl (fun x hx => sum_congr rfl (fun y hy => T.block hx hy))]
  simp only [sum_add_distrib,← mul_sum,← sum_mul]
  unfold R Q; ring

theorem qr (hn : ∀ a ∈ T.s, (T.N a).Nonempty) (hx : x ∈ T.s) :
    T.q x = T.r x + #(T.N x) - 1 := by
  have p := card_pos.mpr (hn x hx)
  unfold q P r
  rw [card_powersetCard]
  generalize #(T.N x) = m at *
  cases m with
  | zero => omega
  | succ m => simp [Nat.choose_succ_succ]; ring

def down (y x : V) := (T.N x).filter fun z => T.d z y = T.d x y - 1
def up (y x : V) := (T.N x).filter fun z => T.d z y = T.d x y + 1
theorem down_self (y : V) : T.down y y = ∅ := by
  apply eq_empty_of_forall_notMem
  intro z h
  obtain ⟨h,e⟩ := mem_filter.mp h
  rw [T.zero,T.sym,(T.memN.mp h).2] at e; contradiction

theorem down_one (hx : x ∈ T.s) (hy : y ∈ T.s) (ne : x ≠ y) :
    ∃ z, T.down y x = {z} ∧ T.d z y = T.d x y - 1 := by
  obtain ⟨z,hz,e,f⟩ := T.step x hx y hy ne
  refine ⟨z,?_,e⟩
  ext w; simp only [down,mem_filter,mem_singleton]
  constructor
  · rintro ⟨hw,k⟩
    by_contra l; have := f w hw l; omega
  · rintro rfl; exact ⟨hz,e⟩

theorem up_card (hx : x ∈ T.s) (hy : y ∈ T.s) :
    (#(T.up y x) : ℤ) = #(T.N x) - 1 + if x = y then 1 else 0 := by
  have h : T.up y x = T.N x \ T.down y x := by
    ext z; simp only [up,down,mem_filter,mem_sdiff]
    by_cases hz : z ∈ T.N x
    · have := T.along hx hy hz; simp only [hz,true_and]; omega
    simp [hz]
  have hc := card_sdiff_add_card_eq_card (show T.down y x ⊆ T.N x from filter_subset _ _)
  rw [h]
  by_cases e : x = y
  · subst x; simp [T.down_self]
  obtain ⟨z,hz,_⟩ := T.down_one hx hy e
  rw [hz,card_singleton] at hc; rw [if_neg e,hz]; omega

theorem orient (hy : y ∈ T.s) (f : ℤ → ℤ) :
    (∑ x ∈ T.s, ((#(T.N x):ℤ) - 1) * f (T.d x y)) + f 0 =
    (∑ x ∈ T.s, f (T.d x y - 1)) - f (-1) := by
  have l : (∑ x ∈ T.s, ∑ _z ∈ T.up y x, f (T.d x y)) =
      (∑ x ∈ T.s, ((#(T.N x):ℤ) - 1) * f (T.d x y)) + f 0 := by
    simp only [sum_const,nsmul_eq_mul]
    rw [sum_congr rfl (fun x hx => congrArg (· * f (T.d x y)) (T.up_card hx hy))]
    simp [add_mul,ite_mul,sum_add_distrib,hy,T.zero]
  have u : (∑ x ∈ T.s, ∑ z ∈ T.down y x, f (T.d z y)) =
      (∑ x ∈ T.s, f (T.d x y - 1)) - f (-1) := by
    trans ∑ x ∈ T.s, (f (T.d x y - 1) - if x = y then f (-1) else 0)
    · apply sum_congr rfl; intro x hx
      by_cases e : x = y
      · subst x; simp [T.down_self,T.zero]
      obtain ⟨z,hz,ez⟩ := T.down_one hx hy e
      simp [hz,ez,e]
    simp [sum_sub_distrib,hy]
  rw [← l,← u]
  simp only [up,down,N,ns,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl; intro x hx
  apply sum_congr rfl; intro z hz
  rw [T.sym z x]
  have eq : T.d x y = T.d z y + 1 ↔ T.d z y = T.d x y - 1 := by omega
  simp only [eq]

def bil (f g : V → ℤ) := ∑ x ∈ T.s, ∑ y ∈ T.s, f x * g y * T.d x y
theorem flip (f g : V → ℤ) : T.bil f g = T.bil g f := by
  unfold bil; rw [sum_comm]
  apply sum_congr rfl; intro x hx; apply sum_congr rfl; intro y hy
  rw [T.sym, mul_comm (f y)]

theorem shift (hn : ∀ a ∈ T.s, (T.N a).Nonempty) (f : V → ℤ) :
    T.bil T.q f = T.bil T.r f + T.bil (fun _ => 1) f -
      (T.n - 1) * ∑ x ∈ T.s, f x := by
  have eq (y) (hy : y ∈ T.s) :
      (∑ x ∈ T.s, T.q x * f y * T.d x y) =
      (∑ x ∈ T.s, T.r x * f y * T.d x y) + (∑ x ∈ T.s, 1 * f y * T.d x y) -
      (T.n - 1) * f y := by
    rw [sum_congr rfl (fun x hx => show T.q x * f y * T.d x y =
        T.r x * f y * T.d x y + f y * (((#(T.N x) : ℤ) - 1) * T.d x y) by
          rw [T.qr hn hx]; ring)]
    have h := T.orient hy id
    simp only [id,sum_sub_distrib,sum_const,nsmul_eq_mul] at h
    simp only [sum_add_distrib,← mul_sum,one_mul,n]
    linear_combination f y * h
  unfold bil
  rw [sum_comm, sum_congr rfl (fun y hy => eq y hy),sum_sub_distrib,sum_add_distrib,
      ← mul_sum, sum_comm, sum_comm (s := T.s) (t := T.s) (f := fun y x => 1 * f y * T.d x y)]

theorem sizeQ (hn : ∀ a ∈ T.s, (T.N a).Nonempty) (hy : y ∈ T.s) :
    T.Q = T.R + T.n - 2 := by
  have h := T.orient hy (fun _ => 1)
  unfold Q R n
  rw [sum_congr rfl (fun _ hx => T.qr hn hx)]
  simp only [mul_one,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at *
  omega

theorem identity (hn : ∀ a ∈ T.s, (T.N a).Nonempty) (hy : y ∈ T.s) :
    T.W2 - T.W = 2 * (∑ x ∈ T.s, T.r x * T.tau x) + T.energy +
      2 * T.R * (T.R - 1) - 2 * (T.n - 1)^2 := by
  let o : V → ℤ := fun _ => 1
  have b : T.bil T.r o = ∑ x ∈ T.s, T.r x * T.tau x := by
    simp [bil,o,tau,mul_sum]
  have a : T.bil o o = T.W := by simp [bil,o,W,tau]
  have c : (∑ x ∈ T.s, o x) = T.n := by simp [o,n]
  rw [T.weighted]
  change T.bil T.q T.q + _ - _ = _
  rw [T.shift hn, T.flip T.r T.q, T.flip o T.q, T.shift hn, T.shift hn, T.flip o T.r,
    b,a,c]
  change T.energy + _ - (T.n - 1) * T.R + _ - (T.n - 1) * T.Q + _ - _ = _
  rw [T.sizeQ hn hy]
  ring
end Quipu.Tree
