import Branch
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace OOC
open Finset
variable {v k : ℕ} {x : ℕ → ZMod v} {s : State} {vs : List ℕ}

def unit (a i : ℕ) : ℤ := if i = a then 1 else 0

def Q.row (q : Q) (i : ℕ) :=
  unit q.a i - unit q.b i - (unit q.c i - unit q.d i)

def combo : State → List ℤ → ℕ → ℤ
  | q::qs,n::ns,i => n * q.row i + combo qs ns i
  | _,_,_ => 0

theorem unit_sum {a} (ha : a < k) :
    ∑ i ∈ range k, (unit a i : ZMod v) * x i = x a := by
  simp [unit,ite_mul,ha]

theorem combo_zero (S : Holds k x s) (cs : List ℤ) :
    ∑ i ∈ range k, (combo s cs i : ZMod v) * x i = 0 := by
  induction s generalizing cs with
  | nil => simp [combo]
  | cons q s ih =>
    cases cs with
    | nil => simp [combo]
    | cons n ns =>
      have hq := S q (by simp)
      obtain ⟨a,b,c,d,_⟩ := form_iff.mp hq.1
      simp only [combo,Int.cast_add,Int.cast_mul,add_mul,mul_assoc,sum_add_distrib,
        ← mul_sum,ih (fun t ht => S t (by simp [ht])),Q.row,Int.cast_sub,sub_mul,
        sum_sub_distrib,unit_sum a,unit_sum b,unit_sum c,unit_sum d,hq.2,
        sub_self,mul_zero,add_zero]

/-- A certificate that g annihilates one particular difference. -/
structure Claim where
  g : ℕ
  a : ℕ
  b : ℕ
  cs : List ℤ

def cert (k : ℕ) (s : State) (p : Claim) : Bool :=
  p.a < k && p.b < k &&
    (List.range k).all fun i =>
      combo s p.cs i == (p.g : ℤ) * (unit p.a i - unit p.b i)

theorem annihilate (S : Holds k x s) {p} (hp : cert k s p) :
    (p.g : ZMod v) * (x p.a - x p.b) = 0 := by
  simp only [cert,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,beq_iff_eq] at hp
  have he := combo_zero S p.cs
  rw [sum_congr (s₂ := range k) (g := fun i =>
    (((p.g : ℤ)*(unit p.a i - unit p.b i) : ℤ) : ZMod v) * x i)
    rfl (by intro i hi; rw [hp.2 i (mem_range.mp hi)])] at he
  simpa only [Int.cast_mul,Int.cast_natCast,Int.cast_sub,mul_assoc,← mul_sum,
    sub_mul,sum_sub_distrib,unit_sum hp.1.1,unit_sum hp.1.2] using he

theorem gcd_kill (g : ℕ) (z : ZMod v) (hz : (g : ZMod v) * z = 0) :
    (g.gcd v : ZMod v) * z = 0 := by
  have h := congrArg (fun t : ℤ => (t : ZMod v)) (Nat.gcd_eq_gcd_ab g v)
  simp only [Int.cast_natCast,Int.cast_add,Int.cast_mul,ZMod.natCast_self,
    zero_mul,add_zero] at h
  rw [h,mul_right_comm,hz,zero_mul]

def clash (s : State) (ps : List Claim)
    (h : (ps.all (fun p => cert k s p && p.a != p.b) &&
      vs.all (fun v => ps.any (fun p => p.g.gcd v == 1))) = true) : Ref k vs :=
  ⟨s,by
    intro v hv x G S
    simp only [Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
      bne_iff_ne,beq_iff_eq] at h
    obtain ⟨p,hp,he⟩ := h.2 v hv
    obtain ⟨hc,hn⟩ := h.1 p hp
    have e := gcd_kill p.g _ (annihilate S hc)
    rw [he,Nat.cast_one,one_mul] at e
    simp only [cert,Bool.and_eq_true,decide_eq_true_eq] at hc
    exact hn (G.inj _ _ hc.1.1 hc.1.2 (sub_eq_zero.mp e))⟩

def small (s : State) (g : ℕ) (ps : List Claim)
    (h : (ps.all (cert k s) &&
      (List.range k).all (fun i => ps.any fun p => p.a == i && p.b == 0 && p.g == g) &&
      vs.all (fun v => g.gcd v < k*(k-1)/2)) = true) : Ref k vs :=
  ⟨s,by
    intro v hv x G S
    simp only [Bool.and_eq_true,List.all_eq_true,List.any_eq_true,List.mem_range,
      beq_iff_eq,decide_eq_true_eq] at h
    apply G.spread g (h.2 v hv)
    intro i hi
    obtain ⟨p,hp,⟨ea,eb⟩,eg⟩ := h.1.2 i hi
    simpa only [ea,eb,eg] using annihilate S (h.1.1 p hp)⟩

end OOC
