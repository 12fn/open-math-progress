import Basic
namespace Schur
inductive Tree where
  | leaf (b : Bool) (xs : List ℕ)
  | force (b : Bool) (xs : List ℕ) (next : Tree)
  | fork (x : ℕ) (left right : Tree)

def add (s x : ℕ) := s ||| (2^x)
def Good (c : ℕ → Bool) (b : Bool) (s : ℕ) : Prop :=
  ∀ x : ℕ, s.testBit x → 0 < x ∧ c x = b

theorem extend {c b s x} (hs : Good c b s) (hx : 0 < x) (hb : c x = b) :
    Good c b (add s x) := by
  intro t h
  simp only [add,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with h | rfl
  · exact hs _ h
  · exact ⟨hx,hb⟩

def valid (k l n s : ℕ) (xs : List ℕ) :=
  (xs.length == k) && (xs.dedup.length == l) && (xs.sum ≤ n) && (0 < xs.sum) &&
    xs.all (fun x => s.testBit x)

def verify (k l n : ℕ) : Tree → ℕ → ℕ → Bool
  | .leaf b xs, r, u =>
    let s := if b then u else r
    valid k l n s xs && s.testBit xs.sum
  | .force b xs t, r, u =>
    valid k l n (if b then u else r) xs &&
     (if b then verify k l n t (add r xs.sum) u else verify k l n t r (add u xs.sum))
  | .fork x t v, r, u =>
    (0 < x) && verify k l n t (add r x) u && verify k l n v r (add u x)

theorem valid_sound {k l n s xs b c} (g : Good c b s) (v : valid k l n s xs)
    (h : c xs.sum = b) : Hit false k l n c := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at v
  have hs : xs.dedup.toFinset = xs.toFinset := by ext; simp
  refine ⟨xs,v.1.1.1.1,?_,v.1.1.2,fun x hx => ?_⟩
  · simpa only [Bool.false_eq_true,if_false,← hs,List.toFinset_card_of_nodup xs.nodup_dedup]
      using v.1.1.1.2
  · rw [h]
    exact g x (v.2 _ hx)

theorem sound {k l n c t r u} (hr : Good c false r) (hu : Good c true u)
    (v : verify k l n t r u) : Hit false k l n c := by
  induction t generalizing r u with
  | leaf b xs =>
    have g : Good c b (if b then u else r) := by cases b <;> assumption
    simp only [verify,Bool.and_eq_true] at v
    exact valid_sound g v.1 (g _ v.2).2
  | fork x t w ht hw =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at v
    cases h : c x with
    | false => exact ht (extend hr v.1.1 h) hu v.1.2
    | true => exact hw hr (extend hu v.1.1 h) v.2
  | force b xs t ih =>
    simp only [verify,Bool.and_eq_true] at v
    have g : Good c b (if b then u else r) := by cases b <;> assumption
    by_cases h : c xs.sum = b
    · exact valid_sound g v.1 h
    have hp : 0 < xs.sum := by
      have a := v.1
      simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at a
      exact a.1.2
    cases b
    · exact ih hr (extend hu hp (by simpa using h)) v.2
    · exact ih (extend hr hp (by simpa using h)) hu v.2

theorem certified {k l} (t : Tree) (h : verify k l (N k l) t 2 0) :
    Forces false k l (N k l) := by
  intro c
  let f := fun x => c x ^^ c 1
  have g : Good f false 2 :=
    extend (s:=0) (x:=1) (by simp [Good]) (by decide) (by simp [f])
  obtain ⟨xs,a,b,d,e⟩ := sound g (by simp [Good]) h
  refine ⟨xs,a,b,d,fun x hx => ?_⟩
  simpa [f] using e x hx
end Schur
