import Repeat

open Finset
namespace OrdinalSched
variable {m : ℕ}

-- The data have no infinite word field. The zero-based prefix has length L+P.
structure PlanData (m : ℕ) where
  r : ℚ
  L : ℕ
  P : ℕ
  word : Fin (L+P) → Fin m
  cut : Fin m → ℕ
  slope : Fin m → ℚ

namespace PlanData
def pad (c : PlanData m) (hm : 0 < m) (j : ℕ) :=
  if h : j < c.L + c.P then c.word ⟨j,h⟩ else ⟨0,hm⟩

def labels (c : PlanData m) (hm : 0 < m) :=
  splice (c.pad hm) c.L (fun j => c.pad hm (c.L + j % c.P))

def Checked (c : PlanData m) (hm : 0 < m) : Prop :=
  let a := c.pad hm
  0 < c.P ∧ (∀ i, c.cut i ≤ c.L) ∧
  (∀ i, (0:ℝ) ≤ c.slope i) ∧
  (∀ i, ∀ x ∈ Poly.samples m (c.cut i),
    Poly.cost (Poly.beginAt (c.cut i) a) i x +
      c.slope i * ((m:ℝ) - Poly.mass (c.cut i) x) ≤ c.r) ∧
  (∀ i k, k ≤ c.L+c.P →
    rc (profile a) i k ≤ line (profile a) i (c.cut i) (c.slope i) k) ∧
  (∀ i, rc (profile a) i (c.L+c.P) ≤ rc (profile a) i c.L + (c.slope i:ℝ)*c.P)

theorem determined {c : PlanData m} {hm : 0 < m} {w : ℕ → Fin m}
    (hp : 0 < c.P) (per : repeats w c.L c.P)
    (same : ∀ j < c.L+c.P, w j = c.pad hm j) : w = c.labels hm := by
  funext j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases lt_or_ge j c.L with lt|ge
    · simpa [labels,splice,lt] using same j (by omega)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ge
    rcases lt_or_ge k c.P with small|large
    · simpa [labels,splice,Nat.mod_eq_of_lt small] using same (c.L+k) (by omega)
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le large
    rw [per, ih (c.L+n) (by omega)]
    simp [labels,splice,Nat.add_mod_left]

theorem sound (c : PlanData m) (hm : 0 < m) (ok : c.Checked hm) :
    repeats (c.labels hm) c.L c.P ∧ competitive (c.labels hm) c.r := by
  obtain ⟨hp,le,nn,loc,dom,inc⟩ := ok
  obtain ⟨w,per,same,h⟩ := pump (u := fun i => (c.slope i:ℝ)) hp le dom inc
  rw [← determined hp per same]
  refine ⟨per,(equivalence _ _).mpr (fun X g t f i => ?_)⟩
  exact (eval_mono g (h i)).trans
    (lineSafe (Poly.local_iff.mpr (loc i)) (nn i) g f)

end PlanData

theorem exact_data (hm : 0 < m) :
    ∃ c : PlanData m, c.Checked hm ∧ fluidRatio m (c.L+c.P) = c.r ∧ (c.r:ℝ) = ratio m := by
  obtain ⟨N,st⟩ := stabilization hm
  obtain ⟨q,hq⟩ := rational_ratio hm
  obtain ⟨a,h⟩ := (optimum hm).1
  obtain ⟨d,u,cert,top,dom⟩ := lines h
  have rat (i) : ∃ t : ℚ, u i = t := by
    obtain ⟨A,D,_,eq⟩ := Poly.contact (cert.2.1 i) (top i)
    exact ⟨(q-A)/D,by rw [eq,hq]; push_cast; rfl⟩
  choose t ht using rat
  obtain ⟨L,P,le,hp,hd,inc⟩ := repeatable cert.1 (fun i => ⟨t i,ht i⟩) dom N
  let c : PlanData m := ⟨q,L,P,fun j => a j,d,t⟩
  refine ⟨c,?_,(st (L+P) (by omega)).trans hq,hq.symm⟩
  have same (j) (lt : j < L+P) : a j = c.pad hm j := by simp [PlanData.pad,c,lt]
  have eq (i k) (l : k ≤ L+P) : rc (profile (c.pad hm)) i k = rc (profile a) i k := by
    simp only [rc,profile]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [same j ((mem_range.mp hj).trans_le l)]
  refine ⟨hp,hd,fun i => (ht i) ▸ cert.1 i,fun i => ?_,fun i k hk => ?_,fun i => ?_⟩
  · apply Poly.local_iff.mp
    change LocalRate (profile (c.pad hm)) i q (t i) (d i)
    rw [← hq,← ht]
    exact takeLocal (fun j hj => same j (by have := hd i; omega)) (cert.2.1 i)
  · change rc (profile (c.pad hm)) i k ≤ line (profile (c.pad hm)) i (d i) (t i) k
    rw [eq _ k hk,← ht,line,eq i _ ((min_le_left _ _).trans hk)]
    exact dom i k
  · change rc (profile (c.pad hm)) i (L+P) ≤ rc (profile (c.pad hm)) i L + (t i:ℝ)*P
    rw [eq _ _ le_rfl,eq _ _ (Nat.le_add_right _ _),← ht]
    exact inc i

theorem accepted_optimal (hm : 0 < m) (c : PlanData m) (ok : c.Checked hm)
    (lower : (c.r:ℝ) ≤ fluidRatio m (c.L+c.P)) :
    (c.r:ℝ) = ratio m ∧ competitive (c.labels hm) (ratio m) := by
  have good := (c.sound hm ok).2
  have eq := le_antisymm (lower.trans (share_lower hm ((Nat.zero_lt_of_lt
    (Nat.lt_add_of_pos_right ok.1))))) ((optimum hm).2 ⟨_,good⟩)
  exact ⟨eq,eq ▸ good⟩

theorem optimal_periodic (hm : 0 < m) :
    ∃ c : PlanData m, (c.r:ℝ) = ratio m ∧ 0 < c.P ∧
      repeats (c.labels hm) c.L c.P ∧ competitive (c.labels hm) (ratio m) := by
  obtain ⟨c,ok,_,eq⟩ := exact_data hm
  exact ⟨c,eq,ok.1,(c.sound hm ok).1,eq ▸ (c.sound hm ok).2⟩

#print axioms PlanData.sound
#print axioms accepted_optimal
#print axioms exact_data
#print axioms optimal_periodic
end OrdinalSched
