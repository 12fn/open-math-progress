import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card

/-! A unary subtraction set. One time step occupies 200 successive heap sizes.
The Boolean value "true" represents a losing position. -/
namespace Subtraction

def anchors : List ℕ := [0,1,4]
def sites : List ℕ := [0,1,4,40,69,88,94,132,156,170,188]

-- The complement of the difference set modulo 200.
def base : List ℕ :=
  [2,5,7,8,9,10,11,15,17,20,21,22,23,26,27,28,33,35,37,41,42,43,46,
   47,49,50,51,53,55,57,58,59,60,61,64,66,67,71,73,74,75,77,78,79,
   80,83,85,86,89,91,95,96,97,98,102,103,104,105,109,111,114,115,
   117,120,121,122,123,125,126,127,129,133,134,136,139,140,141,142,
   143,145,147,149,150,151,153,154,157,158,159,163,165,167,172,173,
   174,177,178,179,180,183,185,189,190,191,192,193,195,198]

inductive Lag where
  | now | prev | long

open Lag

def delay (n : ℕ) : Lag → ℕ
  | now => 0
  | prev => 1
  | long => n

structure Wire where
  src : ℕ
  dst : ℕ
  lag : Lag

def wires : List Wire :=
  [⟨0,40,prev⟩, ⟨40,69,now⟩, ⟨88,69,long⟩, ⟨69,88,now⟩,
   ⟨88,94,now⟩, ⟨156,94,prev⟩, ⟨188,132,long⟩,
   ⟨94,156,now⟩, ⟨132,156,now⟩, ⟨88,170,now⟩, ⟨156,170,prev⟩,
   ⟨188,170,long⟩, ⟨156,188,now⟩, ⟨170,188,now⟩]

def cost (n : ℕ) (e : Wire) := 200 * delay n e.lag + e.dst - e.src
def rules (n : ℕ) : Finset ℕ := (base ++ wires.map (cost n)).toFinset

theorem mem_rules {s n : ℕ} :
    s ∈ rules n ↔ s ∈ base ∨ ∃ e ∈ wires, cost n e = s := by
  simp only [rules,List.mem_toFinset,List.mem_append,List.mem_map]

set_option maxHeartbeats 2000000

theorem cover {r : ℕ} (hr : r < 200) (h : r ∉ sites) :
    ∃ a ∈ anchors, a ≤ r ∧ r-a ∈ base := by
  have cert : (List.range 200).all (fun i => decide (i ∈ sites) ||
      anchors.any (fun a => decide (a ≤ i ∧ i-a ∈ base))) = true := by decide +kernel
  simp only [List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq,
    List.any_eq_true] at cert
  exact (cert r hr).resolve_left h

theorem noShort {x s : ℕ} (hx : x ∈ sites) (hs : s ∈ base) :
    (x+s)%200 ∉ sites := by
  have cert : sites.all (fun i => base.all (fun d =>
      decide ((i+d)%200 ∉ sites))) = true := by decide +kernel
  simp only [List.all_eq_true,decide_eq_true_eq] at cert
  exact cert x hx s hs

theorem uniquePair {x y : ℕ} {e : Wire} (he : e ∈ wires) (hx : x ∈ sites)
    (hy : y ∈ sites) (hd : (x + e.dst)%200 = (y + e.src)%200) :
    x = e.src ∧ y = e.dst := by
  have cert : wires.all (fun w => sites.all (fun i => sites.all (fun j =>
      decide ((i+w.dst)%200 = (j+w.src)%200 → i = w.src ∧ j = w.dst)))) = true := by
    decide +kernel
  simp only [List.all_eq_true,decide_eq_true_eq] at cert
  exact cert e he x hx y hy hd

theorem baseBounds {s : ℕ} (hs : s ∈ base) : 0 < s ∧ s < 200 := by
  have cert : base.all (fun d => decide (0 < d ∧ d < 200)) = true := by decide +kernel
  simp only [List.all_eq_true,decide_eq_true_eq] at cert
  exact cert s hs

theorem siteBound {r : ℕ} (hr : r ∈ sites) : r < 200 := by
  have cert : sites.all (fun d => decide (d < 200)) = true := by decide +kernel
  simp only [List.all_eq_true,decide_eq_true_eq] at cert
  exact cert r hr

theorem destSafe {e : Wire} (he : e ∈ wires) : e.dst ∉ anchors := by
  have cert : wires.all (fun w => decide (w.dst ∉ anchors)) = true := by decide +kernel
  simp only [List.all_eq_true,decide_eq_true_eq] at cert
  exact cert e he

theorem wireCost {n : ℕ} (hn : 0 < n) {e : Wire} (he : e ∈ wires) :
    0 < cost n e ∧ cost n e ≤ 200*n+40 ∧
      cost n e + e.src = 200 * delay n e.lag + e.dst := by
  simp only [wires,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e <;>
    simp [cost,delay] <;> omega

theorem ruleBounds {n s : ℕ} (hn : 0 < n) (hs : s ∈ rules n) :
    0 < s ∧ s ≤ 200*n+40 := by
  rcases mem_rules.mp hs with hb|⟨e,he,rfl⟩
  · have := baseBounds hb
    omega
  · exact ⟨(wireCost hn he).1,(wireCost hn he).2.1⟩

theorem ruleNonempty (n : ℕ) : (rules n).Nonempty :=
  ⟨2,mem_rules.mpr (.inl (by decide +kernel))⟩

theorem ruleCard (n : ℕ) : (rules n).card ≤ 122 := by
  apply le_trans (List.toFinset_card_le _)
  rw [List.length_append,List.length_map]
  decide +kernel

end Subtraction
