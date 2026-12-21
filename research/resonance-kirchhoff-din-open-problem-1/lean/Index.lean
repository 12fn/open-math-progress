import Pauling
import Closure
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace Star
noncomputable section
open Finset

abbrev Col (h : ℕ) := Fin (2*h+1) × Bool
abbrev Vtx (a b c : ℕ) := Col a ⊕ Col b ⊕ Col c
variable {a b c : ℕ}

def address : Vtx a b c → ℕ × ℕ × Bool
  | .inl (j,t) => (0,j.val,t)
  | .inr (.inl (j,t)) => (1,j.val,t)
  | .inr (.inr (j,t)) => (2,j.val,t)

def pulse (s : ℕ) (x : Vtx a b c) (j : ℕ) : ℝ :=
  if (address x).1=s ∧ (address x).2.1=j then 1 else 0

def sign (x : Vtx a b c) : ℝ := if (address x).2.2 then 1 else -1

def demand (s : ℕ) (x y : Vtx a b c) : Load :=
  ⟨fun j => pulse s x j - pulse s y j,
   fun j => pulse s x j * sign x - pulse s y j * sign y⟩

def zeroLoad : Load := ⟨fun _ => 0,fun _ => 0⟩

def value (x : Vtx a b c) (u v w : Volt) :=
  let r := address x
  let z := if r.1=0 then u else if r.1=1 then v else w
  if r.2.2 then top z r.2.1 else bot z r.2.1

def atSite (s : ℕ) (x : Vtx a b c) (v : Volt) (j : ℕ) :=
  pulse s x j * (v.x j + sign x * v.d j)

def tot (s n : ℕ) (x : Vtx a b c) := ∑ j ∈ range (n+1), pulse s x j
def sample (s n : ℕ) (x : Vtx a b c) (v : Volt) := ∑ j ∈ range (n+1), atSite s x v j

lemma charge (s n : ℕ) (x y : Vtx a b c) (g : Weight) :
    (reduce g (demand s x y) n).Q = tot s n x - tot s n y := by
  unfold tot
  induction n with
  | zero => simp [reduce,demand]
  | succ j ih =>
    simp only [reduce,step,ih,sum_range_succ _ (j+1)]
    unfold demand
    ring

lemma read (s n : ℕ) (x y : Vtx a b c) (g : Weight) (v : Volt) :
    score g (demand s x y) v n =
     2*(sample s n x v - sample s n y v) + score g zeroLoad v n := by
  unfold sample
  induction n with
  | zero => simp [score,site,demand,atSite,zeroLoad]; ring
  | succ j ih =>
    rw [score,score,ih]
    simp only [site, demand, zeroLoad, sum_range_succ _ (j+1),atSite]
    ring

lemma unit (x : Vtx a b c) :
    tot 0 (2*a) x + tot 1 (2*b) x + tot 2 (2*c) x = 1 := by
  rcases x with ⟨i,t⟩ | ⟨⟨i,t⟩ | ⟨i,t⟩⟩ <;> simp [tot,pulse,address,i.isLt]

lemma read_vertex (x : Vtx a b c) (u v w : Volt) :
    sample 0 (2*a) x u + sample 1 (2*b) x v + sample 2 (2*c) x w = value x u v w := by
  rcases x with ⟨i,t⟩ | ⟨⟨i,t⟩ | ⟨i,t⟩⟩ <;> cases t <;>
    simp [sample,atSite,pulse,address,sign,value,top,bot,i.isLt,ite_mul,sub_eq_add_neg]

def energy (a b c : ℕ) (u v w : Volt) :=
  -score (empirical a b c first) zeroLoad u (2*a)
  -score (empirical a b c second) zeroLoad v (2*b)
  -score (empirical a b c third) zeroLoad w (2*c)
  +prob a b c (fun m => m.1.y (a+1)) * (bot u (2*a) - top v (2*b))^2
  +prob a b c (fun m => m.2.1.y (b+1)) * (bot v (2*b) - top w (2*c))^2
  +prob a b c (fun m => m.2.2.y (c+1)) * (bot w (2*c) - top u (2*a))^2

def resistance (x y : Vtx a b c) :=
  sSup {r | ∃ u v w, 2*(value x u v w - value y u v w) - energy a b c u v w = r}

def RKf (a b c : ℕ) := (∑ x : Vtx a b c, ∑ y, resistance x y)/2

def left (x y : Vtx a b c) : Piece :=
  ⟨weights a (P b c) (M a b c),demand 0 x y,2*a⟩
def middle (x y : Vtx a b c) : Piece :=
  ⟨weights b (P a c) (M a b c),demand 1 x y,2*b⟩
def right (x y : Vtx a b c) : Piece :=
  ⟨weights c (P a b) (M a b c),demand 2 x y,2*c⟩

def pairFormula (x y : Vtx a b c) :=
  answer (M a b c) (resp (left x y)) (resp (middle x y)) (resp (right x y))
def formula (a b c : ℕ) := (∑ x : Vtx a b c, ∑ y, pairFormula x y)/2

theorem solved (x y : Vtx a b c) :
    best (M a b c) (left x y) (middle x y) (right x y) (pairFormula x y) := by
  apply solve
  · exact weights_pos (by unfold P; positivity) _ (by unfold M P; ring)
  · exact weights_pos (by unfold P; positivity) _ (by unfold M P; ring)
  · exact weights_pos (by unfold P; positivity) _ (by unfold M P; ring)
  · unfold M; positivity
  · simp only [resp,left,middle,right,charge]
    linarith only [unit x, unit y]

lemma swapRow (f : Triple → Marks) (h : ℕ)
    (leg : ∀ m, Perfect a b c m → Legal h (f m)) :
    prob a b c (fun m => (f m).y (h+1)) = prob a b c (fun m => (f m).x (h+1)) := by
  have he : occurrences a b c (fun m => (f m).y (h+1)) =
      occurrences a b c (fun m => (f m).x (h+1)) :=
    sum_congr rfl fun m _ => congrFun (row_agree (leg _ m.property)).symm _
  unfold prob
  rw [he]

theorem graph_identity (x y : Vtx a b c) (u v w : Volt) :
    2*(value x u v w - value y u v w) - energy a b c u v w =
    objective (M a b c) (left x y) (middle x y) (right x y) u v w := by
  obtain ⟨ma,mb,mc⟩ := margins a b c
  have ja := (swapRow first a (a:=a) (b:=b) (c:=c) (fun _ h => h.A)).trans (join_order ma)
  have jb := (swapRow second b (a:=a) (b:=b) (c:=c) (fun _ h => h.B)).trans (join_order mb)
  have jc := (swapRow third c (a:=a) (b:=b) (c:=c) (fun _ h => h.C)).trans (join_order mc)
  unfold first at ja
  unfold second at jb
  unfold third at jc
  rw [← read_vertex x, ← read_vertex y,energy,ja,jb,jc,order_formula ma,
      order_formula mb,order_formula mc]
  simp only [objective,internal,left,middle,right,botRoot,topRoot,read]
  ring

theorem pair_exact (x y : Vtx a b c) : resistance x y = pairFormula x y := by
  obtain ⟨bound,u,v,w,attain⟩ := solved x y
  unfold resistance
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨u,v,w,(graph_identity x y u v w).trans attain⟩
  · rintro r ⟨i,j,k,rfl⟩
    rw [graph_identity]
    exact bound i j k

theorem starphene (a b c : ℕ) : RKf a b c = formula a b c := by
  simp only [RKf,formula,pair_exact]

#print axioms starphene
end
end Star
