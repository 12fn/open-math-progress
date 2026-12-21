import Model

namespace B8

inductive Cut where
  | stop
  | node (p : Pair) (children : Dates → Cut)

-- 'stop' can never prove anything. A node with no legal, affordable
-- placement closes the branch without reading its children.
def refutes (r : Rows) :
    Nat → List Pair → List (Pair × Dates) → Nat → Cut → Bool
  | 0, _, _, _, _ => false
  | _+1, _, _, _, .stop => false
  | n+1, ps, used, w, .node p next =>
    decide (p ∈ ps) &&
    (datesFor r p.1 p.2).all fun s =>
      (datesFor r p.2 p.1).all fun t =>
        let d := (s,t)
        decide (w < deficit d) ||
        !(used.all fun u => apart p u.1 d u.2) ||
        refutes r n (ps.erase p) ((p,d)::used) (w - deficit d) (next d)

theorem sep_cons (g : Calendar) (ps : List Pair) {p : Pair} (h : p ∈ ps) :
    sep g ps = deficit (g p) + sep g (ps.erase p) := by
  induction ps with
  | nil => contradiction
  | cons a l ih =>
    by_cases ha : a = p
    · subst a
      simp [sep]
    · have hp : p ∈ l := by simpa [Ne.symm ha] using h
      have e : (a::l).erase p = a :: l.erase p := by simp [List.erase,beq_eq_false_iff_ne.mpr ha]
      rw [e]
      specialize ih hp
      simp only [sep,List.map_cons,List.sum_cons] at *
      omega

theorem sound {r : Rows} {g : Calendar} (v : valid r g) (n : Nat)
    (ps : List Pair) (used : List (Pair × Dates)) (w : Nat) (t : Cut)
    (ok : refutes r n ps used w t = true)
    (sub : ps ⊆ pairs) (nd : ps.Nodup)
    (past : ∀ p ∈ ps, (used.all fun u => apart p u.1 (g p) u.2) = true)
    (money : sep g ps ≤ w) : False := by
  induction n generalizing ps used w t with
  | zero => simp [refutes] at ok
  | succ n ih =>
    cases t with
    | stop => simp [refutes] at ok
    | node p next =>
      rw [refutes, Bool.and_eq_true] at ok
      have hp := of_decide_eq_true ok.1
      have vp := List.all_eq_true.mp v.2 p (sub hp)
      rw [Bool.and_eq_true, Bool.and_eq_true] at vp
      have step := List.all_eq_true.mp (List.all_eq_true.mp ok.2 (g p).1
        (of_decide_eq_true vp.1.1)) (g p).2 (of_decide_eq_true vp.1.2)
      rw [sep_cons g ps hp] at money
      have le : deficit (g p) ≤ w := by omega
      have ok' : refutes r n (ps.erase p) ((p,g p)::used) (w-deficit (g p))
          (next (g p)) = true := by
        simpa [Nat.not_lt.mpr le, past p hp] using step
      apply ih _ _ _ _ ok' (fun _ h => sub (List.mem_of_mem_erase h)) (nd.erase p) _ (by omega)
      intro q hq
      have ne : p ≠ q := by
        rintro rfl
        exact nd.not_mem_erase hq
      have h := List.mem_of_mem_erase hq
      have a := List.all_eq_true.mp vp.2 q (sub h)
      simpa [ne, past q h] using a

theorem noGames {r : Rows} {g : Calendar} (v : valid r g)
    (t : Cut) (w : Nat) (ok : refutes r 29 pairs [] w t = true)
    (money : sep g pairs ≤ w) : False :=
  sound v _ _ _ _ _ ok (fun _ h => h) (by decide +kernel) (by simp) money

end B8
