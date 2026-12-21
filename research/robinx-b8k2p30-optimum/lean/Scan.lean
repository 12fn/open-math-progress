import Game

namespace B8

inductive T where
  | tip (p m : Nat)
  | join (p : Nat) (l r : T)

def low : T → Nat
  | .tip p _ => p
  | .join p _ _ => p

def payload : T → Nat
  | .tip _ m => m
  | .join _ _ _ => 0

def child : T → Bool → T
  | .tip _ _, _ => .tip 16 0
  | .join _ l r, b => if b then r else l

-- An optional extra split on slot bit z with required value v.
def build (h a z : Nat) (v : Bool) : List Nat → Nat → T
  | [], m => .tip (if pop m == 7 then price m else 16) m
  | x::xs, m =>
    let l := if h &&& x == 0 && (x != z || !v) then build h a z v xs m else .tip 16 0
    let r := if a &&& x == 0 && (x != z || v) then build h a z v xs (m+x) else .tip 16 0
    .join (min (low l) (low r)) l r

-- Do not trust any precomputed minimum. This invariant only states the
-- direction needed for the pruning argument along the actual schedule.
def trace (t : T) (xs : List Nat) (m : Nat) : Prop :=
  low t ≤ price m ∧
  match xs with
  | [] => payload t = m
  | x::ys => trace (child t (home m x)) ys m

theorem trace_le {t : T} {xs : List Nat} {m : Nat} (h : trace t xs m) : low t ≤ price m := by
  rw [trace.eq_def] at h
  exact h.1

theorem built {h a z m : Nat} {v : Bool} (size : pop m = 7) (xs : List Nat) (u : Nat)
    (fixed : ∀ x ∈ xs, allowed h a x (home m x) = true)
    (extra : ∀ x ∈ xs, x = z → home m x = v)
    (key : u + rebuild xs m = m) :
    trace (build h a z v xs u) xs m := by
  induction xs generalizing u with
  | nil =>
    have e : u = m := by simpa [rebuild] using key
    subst u
    simp [build, trace, size, low, payload]
  | cons x xs ih =>
    have fx := fixed x (by simp)
    have ex := extra x (by simp)
    have cont := fun w => ih w (fun y hy => fixed y (by simp [hy]))
      (fun y hy => extra y (by simp [hy]))
    rw [trace,build]
    cases hx : home m x with
    | false =>
      have b : (h &&& x == 0 && (x != z || !v)) = true := by
        simp [allowed,hx] at fx ex
        simp [fx]
        by_cases eq : x = z
        · simp [ex eq]
        · simp [eq]
      have hx' := cont u (by simpa [rebuild,hx] using key)
      simp only [b,if_true,child,Bool.false_eq_true,if_false,low]
      exact ⟨Nat.le_trans (Nat.min_le_left _ _) (trace_le hx'), hx'⟩
    | true =>
      have b : (a &&& x == 0 && (x != z || v)) = true := by
        simp [allowed,hx] at fx ex
        simp [fx]
        by_cases eq : x = z
        · simp [ex eq]
        · simp [eq]
      have hx' := cont (u+x) (by simpa [rebuild,hx,Nat.add_assoc] using key)
      simp only [b,if_true,child,low]
      exact ⟨Nat.le_trans (Nat.min_le_right _ _) (trace_le hx'), hx'⟩

theorem start {m h a : Nat} (ok : rowOK m h a) (z : Nat) :
    trace (build h a z (home m z) order 0) order m :=
  built ok.2.1 _ _ (List.all_eq_true.mp ok.2.2) (by intros; subst_vars; rfl)
    (by simp [ok.1])

def split (x : T) (c n l : Nat) (k : T → Nat → Nat → Bool) : Bool :=
 match x with
 | .tip _ _ => false
 | .join p a b =>
    let u := c - p + low a
    let v := c - p + low b
    (decide (l < n) || decide (15 < u) || k a u n) &&
    (n == 0 || decide (15 < v) || k b v (n-1))

theorem pass {t : T} {c n l : Nat} {k : T → Nat → Nat → Bool}
    (ok : split t c n l k = true) (b : Bool) (s r : Nat)
    (num : n = b.toNat + r) (cap : r ≤ l)
    (cost : c - low t + low (child t b) = s) (small : s ≤ 15) :
    k (child t b) s r = true := by
  cases t with
  | tip => simp [split] at ok
  | join p a d =>
    rw [split,Bool.and_eq_true] at ok
    subst n
    subst s
    cases b with
    | false =>
      simp only [child, low,Bool.false_eq_true,if_false] at *
      simpa [Nat.not_lt.mpr cap, Nat.not_lt.mpr small] using ok.1
    | true =>
      simp only [child, low,if_true] at *
      simpa [Nat.not_lt.mpr small, Nat.add_comm 1] using ok.2

def scan (book : Rows → Cut) : Nat → T → T → T → T → T → T → T → T → Nat → Bool
 | 0, a,b,c,d,e,f,g,h,s =>
   let r : Rows := ⟨payload a,payload b,payload c,payload d,payload e,payload f,payload g,payload h⟩
   refutes r 29 pairs [] (15-s) (book r)
 | r+1, a,b,c,d,e,f,g,h,s =>
   split a s 4 7 fun a s n =>
   split b s n 6 fun b s n =>
   split c s n 5 fun c s n =>
   split d s n 4 fun d s n =>
   split e s n 3 fun e s n =>
   split f s n 2 fun f s n =>
   split g s n 1 fun g s n =>
   split h s n 0 fun h s _ =>
   scan book r a b c d e f g h s

end B8
