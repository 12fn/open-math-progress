import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

structure State where
  d : Nat
  a : Nat
  b : Nat
  c : Nat
  z : Nat
  u : Nat
  v : Nat
  o : Nat

def step (D W : Nat) (s : State) : State :=
  let f := D-1
  ⟨D*s.d, f*s.a + max s.a (W*s.d),
   f*s.b + max s.b (W*s.d+s.a),
   f*s.c + max s.c (W*s.d+s.b),
   f*s.z, f*s.u+s.z, f*s.v+s.u, D*s.o + W*(s.z+s.u+s.v)⟩

def block (D W : Nat) (s : State) : Nat → State
  | 0 => s
  | n+1 => step D W (block D W s n)

def initial : State := ⟨1,0,0,0,1,0,0,0⟩

-- The second coordinate is the number of equally likely outcomes.
abbrev Ticket := Nat × Nat
def mass : List Ticket → Nat
  | [] => 1
  | (_,d)::ts => d * mass ts

-- Sum over histories. Record just the successes in chronological order.
def total : List Ticket → (List Nat → Nat) → Nat
  | [], F => F []
  | (w,d)::ts, F => (d-1)*total ts F + total ts (fun l => F (w::l))

def best : Nat → List Nat → Nat
  | _, [] => 0
  | 0, _::_ => 0
  | j+1, w::l => max (best (j+1) l) (w + best j l)

def online : List Ticket → Nat → Nat
  | [], _ => 0
  | _::_, 0 => 0
  | (w,d)::ts, j+1 =>
    (d-1)*online ts (j+1) + max (online ts (j+1)) (w*mass ts + online ts j)

def count (ts : List Ticket) (j : Nat) :=
  total ts (fun l => if l.length = j then 1 else 0)
def offline (ts : List Ticket) := total ts (best 3)

theorem best_short (j : Nat) (l : List Nat) (h : l.length ≤ j) :
    best j l = l.sum := by
  induction l generalizing j with
  | nil => simp [best]
  | cons x xs ih =>
    cases j with
    | zero => simp at h
    | succ j =>
      simp at h
      rw [best, ih _ h, ih (j+1) (by omega), List.sum_cons, max_eq_right (by omega)]

theorem best_extra (w j : Nat) (l : List Nat)
    (h : j < l.length) (p : ∀ a ∈ l, w ≤ a) :
    w + best j l ≤ best (j+1) l := by
  induction l generalizing j with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at p
    simp only [List.length_cons] at h
    cases j with
    | zero => rw [best, best]; omega
    | succ j =>
      have hu := ih j (by omega) p.2
      rw [best, best]
      by_cases h' : j+1 < xs.length
      · have := ih (j+1) h' p.2
        omega
      · omega

theorem best_step (w : Nat) (l : List Nat) (p : ∀ a ∈ l, w ≤ a) :
    best 3 (w::l) = best 3 l +
    w * (((if l.length = 0 then 1 else 0) + (if l.length = 1 then 1 else 0)) +
      (if l.length = 2 then 1 else 0)) := by
  by_cases h : 2 < l.length
  · have ht := best_extra w 2 l h p
    rw [best, max_eq_left ht]
    simp [show l.length ≠ 0 by omega, show l.length ≠ 1 by omega,
      show l.length ≠ 2 by omega]
  · rw [best_short _ _ (by simp; omega), best_short 3 l (by omega), List.sum_cons]
    have : l.length = 0 ∨ l.length = 1 ∨ l.length = 2 := by omega
    rcases this with h0|h1|h2 <;> simp [*, Nat.add_comm]

theorem total_zero (ts : List Ticket) : total ts (fun _ => 0) = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [total, ih]

theorem total_add (ts : List Ticket) (f g : List Nat → Nat) :
    total ts (fun l => f l + g l) = total ts f + total ts g := by
  induction ts generalizing f g with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨w,d⟩
    simp only [total, ih f g, ih (fun l => f (w::l)) (fun l => g (w::l))]
    ring

theorem total_mul (ts : List Ticket) (k : Nat) (f : List Nat → Nat) :
    total ts (fun l => k * f l) = k * total ts f := by
  induction ts generalizing f with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨w,d⟩
    simp only [total, ih f, ih (fun l => f (w::l))]
    ring

def Above (w : Nat) (ts : List Ticket) := ∀ t ∈ ts, w ≤ t.1

theorem total_congr (ts : List Ticket) (w : Nat) (p : Above w ts)
    (f g : List Nat → Nat) (h : ∀ l, (∀ a ∈ l, w ≤ a) → f l = g l) :
    total ts f = total ts g := by
  induction ts generalizing f g with
  | nil => apply h; simp
  | cons t ts ih =>
    rcases t with ⟨x,d⟩
    have pt : Above w ts := fun t ht => p t (by simp [ht])
    have px : w ≤ x := p (x,d) (by simp)
    rw [total, total, ih pt f g h]
    congr 1
    apply ih pt
    intro l hl
    apply h
    simp [px]
    exact hl

theorem offline_step (ts : List Ticket) (w d : Nat) (p : Above w ts)
    (hd : 0 < d) : offline ((w,d)::ts) = d * offline ts +
    w * (count ts 0 + count ts 1 + count ts 2) := by
  unfold offline count
  rw [total, total_congr ts w p (fun l => best 3 (w::l)) _ (best_step w)]
  rw [total_add, total_mul, total_add, total_add]
  conv => rhs; lhs; lhs; rw [← Nat.sub_add_cancel (show 1 ≤ d by omega)]
  ring

def summary (ts : List Ticket) : State :=
  ⟨mass ts, online ts 1, online ts 2, online ts 3,
   count ts 0, count ts 1, count ts 2, offline ts⟩

theorem summary_step (ts : List Ticket) (w d : Nat) (p : Above w ts) (hd : 0 < d) :
    summary ((w,d)::ts) = step d w (summary ts) := by
  have h : online ts 0 = 0 := by cases ts <;> simp [online]
  simp [summary, step, online, mass, h, offline_step ts w d p hd, count, total, total_zero]

theorem summary_block (ts : List Ticket) (w d k : Nat) (p : Above w ts) (hd : 0 < d) :
    summary (List.replicate k (w,d) ++ ts) = block d w (summary ts) k := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, summary_step _ w d _ hd, ih, block]
    intro t ht
    rcases List.mem_append.mp ht with hp | hp
    · have := (List.mem_replicate.mp hp).2
      subst t
      exact le_rfl
    · exact p t hp

def D := 2048
def n := 2356
def m := 2758
def unitPrice := D^(n+m)
def mid := unitPrice - (D-1)^n*D^m
def bottom := mid - n*(D-1)^(n+m-1)
def lastTicket : Ticket := (1000000 * unitPrice, 1000000)
def units := List.replicate n (unitPrice,D) ++ [lastTicket]
def middle := List.replicate m (mid,D) ++ units
def instance3 := List.replicate 3 (bottom,1) ++ middle

def witness :=
  let jackpot := step 1000000 (1000000*unitPrice) initial
  let s := block D unitPrice jackpot n
  let t := block D mid s m
  block 1 bottom t 3

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

theorem above_block {w x d k : Nat} {ts : List Ticket} (h : w ≤ x) (p : Above w ts) :
    Above w (List.replicate k (x,d) ++ ts) := by
  intro t ht
  rcases List.mem_append.mp ht with hp | hp
  · have := (List.mem_replicate.mp hp).2
    subst t
    exact h
  · exact p t hp

theorem singleton_eq : summary [lastTicket] = step 1000000 (1000000*unitPrice) initial := by
  rw [show lastTicket = (1000000*unitPrice,1000000) from rfl, summary_step _ _ _ (by intro t ht; simp at ht) (by decide)]
  rfl

theorem evaluation : summary instance3 = witness := by
  have h₁ : bottom ≤ mid := Nat.sub_le _ _
  have h₂ : mid ≤ unitPrice := Nat.sub_le _ _
  have h₃ : unitPrice ≤ lastTicket.1 := by decide +kernel
  have p (w : Nat) (h : w ≤ unitPrice) : Above w [lastTicket] := by
    intro t ht
    rw [List.mem_singleton.mp ht]
    exact h.trans h₃
  have hu : Above mid units := above_block h₂ (p _ h₂)
  have hm : Above bottom middle :=
    above_block h₁ (above_block (h₁.trans h₂) (p _ (h₁.trans h₂)))
  have hd : 0 < D := by decide
  unfold instance3
  rw [summary_block _ _ _ _ hm (by decide)]
  unfold middle
  rw [summary_block _ _ _ _ hu hd]
  unfold units
  rw [summary_block _ _ _ _ (p _ le_rfl) hd]
  rw [singleton_eq]
  unfold witness
  rfl

theorem arithmetic_check : 100000 * witness.c < 68525 * witness.o := by decide +kernel

theorem compare_of_summary (ts : List Ticket) (s : State) (hs : summary ts = s)
    (h : 100000 * s.c < 68525 * s.o) : 100000 * online ts 3 < 68525 * offline ts := by
  subst s
  exact h

theorem ceiling : 100000 * online instance3 3 < 68525 * offline instance3 :=
  compare_of_summary instance3 witness evaluation arithmetic_check

#print axioms ceiling

-- A deterministic contingent plan can use unrelated subplans on the two
-- branches. Its value is the sum over all equally likely elementary outcomes.
inductive Attains : List Ticket → Nat → Nat → Prop where
  | done (k) : Attains [] k 0
  | empty (ts) : Attains ts 0 0
  | pass {ts k f r} (w d : Nat)
      (failure : Attains ts (k+1) f) (success : Attains ts (k+1) r) :
      Attains ((w,d)::ts) (k+1) ((d-1)*f + r)
  | take {ts k f r} (w d : Nat)
      (failure : Attains ts (k+1) f) (success : Attains ts k r) :
      Attains ((w,d)::ts) (k+1) ((d-1)*f + (w*mass ts+r))

theorem optimal {ts k v} (h : Attains ts k v) : v ≤ online ts k := by
  induction h with
  | done => exact Nat.zero_le _
  | empty => exact Nat.zero_le _
  | pass w d _ _ ih ij =>
    rw [online]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (le_trans ij (le_max_left _ _))
  | take w d _ _ ih ij =>
    rw [online]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih)
      (le_trans (Nat.add_le_add_left ij _) (le_max_right _ _))

theorem attainable (ts : List Ticket) (k : Nat) : Attains ts k (online ts k) := by
  induction ts generalizing k with
  | nil => rw [online]; exact .done _
  | cons t ts ih =>
    rcases t with ⟨w,d⟩
    cases k with
    | zero => rw [online]; exact .empty _
    | succ k =>
      rw [online]
      rcases le_total (online ts (k+1)) (w * mass ts + online ts k) with h | h
      · rw [max_eq_right h]
        exact .take _ _ (ih _) (ih _)
      · rw [max_eq_left h]
        exact .pass _ _ (ih _) (ih _)

theorem policy_ceiling {v : Nat} (h : Attains instance3 3 v) :
    100000 * v < 68525 * offline instance3 :=
  lt_of_le_of_lt (Nat.mul_le_mul_left _ (optimal h)) ceiling

#print axioms attainable
#print axioms policy_ceiling

def between (v p : Nat) : Prop :=
  6852488491048 * p < 10000000000000 * v ∧
  10000000000000 * v < 6852488491049 * p

theorem interval_check : between witness.c witness.o := by
  unfold between
  decide +kernel

theorem transfer_interval (ts : List Ticket) (s : State) (hs : summary ts = s)
    (h : between s.c s.o) : between (online ts 3) (offline ts) := by
  subst s
  exact h

theorem finite_interval : between (online instance3 3) (offline instance3) :=
  transfer_interval instance3 witness evaluation interval_check

#print axioms finite_interval
