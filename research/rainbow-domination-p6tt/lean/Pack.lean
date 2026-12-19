import Trace
import Mathlib.Tactic.Ring
namespace Rainbow
set_option autoImplicit false
variable {k n i w u j : ℕ}

def has (x i : ℕ) := x.testBit i = true
instance (x i : ℕ) : Decidable (has x i) := by unfold has; infer_instance

lemma has_or (x y i : ℕ) : has (x ||| y) i ↔ has x i ∨ has y i := by
  simp [has, Nat.testBit_or]
lemma has_and (x y i : ℕ) : has (x &&& y) i ↔ has x i ∧ has y i := by
  simp [has, Nat.testBit_and]
lemma shift {x i : ℕ} (h : has x i) (d : ℕ) : has (x <<< d) (d+i) := by
  simp [has,Nat.testBit_shiftLeft,show x.testBit i = true from h]
lemma move {x m a b i j : ℕ} (h : has x i) (le : a ≤ i) (hm : has m (i-a))
    (e : j+a = i+b) : has (((x >>> a) &&& m) <<< b) j := by
  rw [show j = b + (i-a) by omega]
  apply shift
  rw [has_and]
  exact ⟨by simpa [has,Nat.testBit_shiftRight,Nat.add_sub_of_le le] using h,hm⟩

def ones (d : ℕ) := (1 <<< d) - 1
lemma has_ones (h : i < w) : has (ones w) i := by
  simp [has,ones,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,h]

def fan (x d : ℕ) : ℕ → ℕ
  | 0 => 0
  | a+1 => (x <<< (d*a)) ||| fan x d a

lemma fan_bit {x a q : ℕ} (h : has x i) (d : ℕ) (ha : a < q) :
    has (fan x d q) (d*a+i) := by
  induction q with
  | zero => omega
  | succ q ih =>
    rw [fan,has_or]
    by_cases e : a = q
    · subst a; exact .inl (shift h _)
    exact .inr (ih (by omega))

def spray (q : ℕ) (d : ℕ → ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | m+1 => fan (spray q d x m) (d m) q
def off (d : ℕ → ℕ) (s : ℕ → D k) (n : ℕ) := ∑ i ∈ Finset.range n, d i * (s i).val
lemma spray_bit {x : ℕ} (h : has x i) (d : ℕ → ℕ) (s : ℕ → D k) (n : ℕ) :
    has (spray (k+3) d x n) (off d s n+i) := by
  induction n with
  | zero => simpa [off,spray] using h
  | succ n ih =>
    rw [spray,off,Finset.sum_range_succ,add_comm _ (d n * _),add_assoc]
    exact fan_bit ih _ (s n).isLt

def stepSize (k w r : ℕ) := w * (k+3)^r
def addr (w : ℕ) (s : ℕ → D k) (n : ℕ) := off (stepSize k w) s n
def hole (k w i r : ℕ) := if r = i then 0 else stepSize k w r

lemma decomp (s : ℕ → D k) (hi : i < n) (w : ℕ) :
    addr w s n = stepSize k w i * (s i).val + off (hole k w i) s n := by
  have e : ∀ r, stepSize k w r * (s r).val =
      (if i = r then stepSize k w i * (s i).val else 0) + hole k w i r * (s r).val := by
    intro r; by_cases g : i = r
    · subst r; simp [hole]
    · simp [hole,g,Ne.symm g]
  unfold addr off
  conv_lhs => arg 2; ext r; rw [e r]
  rw [Finset.sum_add_distrib]
  simp [hi]

def joinBits {α : Type} (l : List α) (f : α → ℕ) := l.foldr (fun a b => f a ||| b) 0
lemma has_join {α : Type} {l : List α} {a : α} (f : α → ℕ)
    (ha : a ∈ l) (h : has (f a) i) : has (joinBits l f) i := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [show joinBits (b::l) f = f b ||| joinBits l f from rfl,has_or]
    rcases List.mem_cons.mp ha with rfl|g
    · exact .inl h
    exact .inr (ih g)

def choices (d : D k) :=
  ((List.finRange (k+3)).flatMap fun a =>
    (List.finRange (k+3)).flatMap fun b =>
      (List.finRange (k+3)).map fun c => (a,b,c)).filter fun (a,b,c) => decide (Cell a b c d)
lemma choice_mem {a b c d : D k} (h : Cell a b c d) : (a,b,c) ∈ choices d := by
  simp [choices,h,List.mem_finRange]

def mask (k w i n : ℕ) := spray (k+3) (hole k w i) (ones w) n
def layer (w u i n : ℕ) (x : D k → ℕ) (d : D k) :=
  joinBits (choices d) fun (a,b,c) =>
    (((x c) >>> (stepSize k w i * a.val)) &&& mask k w i n) <<<
      (stepSize k w i * b.val + u * cost b d)

lemma layer_bit {x : D k → ℕ} {s t : ℕ → D k} {c d : D k} (hi : i < n)
    (hc : Cell (s i) (t i) c d) (eq : ∀ r, r ≠ i → s r = t r)
    (h : has (x c) (addr w s n+j)) (hj : j < w) :
    has (layer w u i n x d) (addr w t n+(j+u*cost (t i) d)) := by
  have same : off (hole k w i) s n = off (hole k w i) t n := by
    apply Finset.sum_congr rfl
    intro r _
    by_cases g : r = i
    · simp [hole,g]
    rw [eq r g]
  apply has_join _ (choice_mem hc)
  apply move h
  · rw [decomp s hi]; omega
  · rw [decomp s hi, add_assoc, Nat.add_sub_cancel_left]
    exact spray_bit (has_ones hj) _ s n
  · rw [decomp s hi, decomp t hi,same]; ring

def sweep (w u : ℕ) (x : D k → ℕ) : ℕ → D k → ℕ
  | 0 => x
  | i+1 => layer w u i 6 (sweep w u x i)

def dig (s : State k) (i : ℕ) := s (Fin.ofNat 6 i)
def pos (w : ℕ) (s : State k) := addr w (dig s) 6
def seed (c : D k) (x : ℕ) (d : D k) := if c = d then x else 0
def push (w u : ℕ) (c : D k) (x : ℕ) := sweep w u (seed c x) 6 c

lemma sweep_bit {s b v : State k} (e : Valid s b v) {x : ℕ}
    (h : has x (pos w s+j)) (hb : j+u*bill b v < w) :
    has (push w u (v 0) x) (pos w b+(j+u*bill b v)) := by
  let mix (i r : ℕ) := if r < i then dig b r else dig s r
  let z (r : ℕ) := cost (dig b r) (dig v (r+1))
  let pay (i : ℕ) := ∑ r ∈ Finset.range i, z r
  have dg (r : ℕ) : dig v (r+1) = v (Fin.ofNat 6 r + 1) := by
    apply congrArg v; apply Fin.ext; simp [Fin.ofNat,Fin.val_add,Nat.mod_add_mod]
  have full : pay 6 = bill b v := by
    rw [show pay 6 = _ from (Fin.sum_univ_eq_sum_range z 6).symm]
    apply Finset.sum_congr rfl
    intro r _
    unfold z; rw [dg]; have hr : Fin.ofNat 6 r.val = r := Fin.ext (Nat.mod_eq_of_lt r.isLt); unfold dig; rw [hr]
  have m (i : ℕ) (hi : i ≤ 6) : has (sweep w u (seed (v 0) x) i (dig v i))
      (addr w (mix i) 6 + (j+u*pay i)) := by
    induction i with
    | zero => simpa [pos,sweep,pay,mix,show dig v 0 = v 0 from rfl,seed] using h
    | succ i ih =>
      have hlt : i < 6 := hi
      have le : pay i ≤ pay 6 := by
        unfold pay
        rw [show 6 = i + (6-i) by omega,Finset.sum_range_add]; omega
      have hc : Cell (mix i i) (mix (i+1) i) (dig v i) (dig v (i+1)) := by
        rw [dg]; simpa [mix,dig] using e (Fin.ofNat 6 i)
      rw [sweep,show pay (i+1) = pay i + z i from Finset.sum_range_succ z i,
          Nat.mul_add,← add_assoc j,show z i = cost (mix (i+1) i) (dig v (i+1)) by simp [mix,z]]
      apply layer_bit hlt hc _ (ih (by omega))
      · rw [full] at le
        exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _) hb
      · intro r hr
        simp [mix,show (r < i+1) = (r < i) by simp; omega]
  have last : addr w (mix 6) 6 = pos w b := by
    unfold pos addr off
    apply Finset.sum_congr rfl
    intro r hr
    simp [mix,Finset.mem_range.mp hr]
  specialize m 6 le_rfl
  rw [last,full] at m
  exact m
end Rainbow
