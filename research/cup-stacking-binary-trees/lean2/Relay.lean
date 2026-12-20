import Finish
namespace Cup.Large
open Multiset Finsupp

/-- A list of requests for leaf loads can be distributed over disjoint
height-45 trees, with one request per tree. -/
theorem harvest (m l c : ℕ) (hm : 45 ≤ m) (hl : l<c)
    (hw : 5400 ≤ m+c) (hu : m+c < 2^20)
    (xs : List ℕ) (hs : xs.length ≤ 2^(m-45)) (hx : ∀ d ∈ xs, 4 ≤ d ∧ d ≤ 8) :
    Harvest m l c (loads 0 xs) := by
  induction m,hm using Nat.le_induction generalizing l c xs with
  | base =>
    have base (d) (hd : Allowed d) : Harvest 45 l c (obj d 0) :=
      normal _ _ _ _ le_rfl hl hw hu hd
    cases xs with
    | nil => simpa [obj] using base 0 (.inl rfl)
    | cons x xs =>
      have h := hx x (by simp)
      have e : xs = [] := by simpa using hs
      subst xs
      change Harvest 45 l c (loads 0 (x ::ₘ 0))
      rw [loads_cons,loads_nil,add_zero]
      simpa [obj,show x ≠ 0 by omega] using base x (.inr h)
  | succ m hm ih =>
    let n := 2^(m-45)
    have len : xs.length ≤ n*2 := by
      rw [show m+1-45=m-45+1 by omega,pow_succ] at hs
      exact hs
    have a := ih (l+1) (c+1) (by omega) (by omega) (by omega)
      (xs.take n) (List.length_take_le _ _) (fun d hd => hx d (List.mem_of_mem_take hd))
    have b := ih 0 (c+1) (by omega) (by omega) (by omega)
      (xs.drop n) (by rw [List.length_drop]; change _ ≤ n;omega)
      (fun d hd => hx d (List.mem_of_mem_drop hd))
    have g := Harvest.split hl a b
    rw [← loads_add, Multiset.coe_add, List.take_append_drop] at g
    exact g

/-- Put a play on one side together with the export of the sibling
and the common root. -/
lemma pairPlay {m a b} (ra : Reach m (init m) a)
    (rb : Reach (m+1) (stem 1 (init m)) (below 1 b)) :
    Reach (m+1) (init (m+1)) (glue 0 a b) := by
  have r := joinHalves (m := m) (l := 0) rb ra
  change Reach (m+1) (init (m+1)) (glue 0 b a) at r
  obtain ⟨e,q,he,_⟩ := r.copy (flipPath [true]) (init (m+1)) (H := m+1)
    (by simp [init])
    (fun _ _ _ _ eq => by simpa using congrArg (flipPath [true]) eq)
    (fun p q _ _ => flip_dist [true] p q) (by simp [init])
  have eq : e = glue 0 a b := by
    funext p
    have f : glue 0 b a (flipPath [true] p) = glue 0 a b p := by
      match p with
      | [] | false::_ | true::_ => rfl
    rw [← f]
    by_cases h : p.length ≤ m+1
    · simpa only [flip_twice] using he (flipPath [true] p) (by simp [init,h])
    · exact (q.zero_stays p (by simp [init,h])).trans
        (r.zero_stays (flipPath [true] p) (by simp [init,h])).symm
  rwa [← eq]

end Cup.Large
