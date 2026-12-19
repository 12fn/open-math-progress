import Sidon
import Mathlib.Data.Finset.Sort

namespace Huber

-- Reference specification for checking one prefix at a time.
-- v and b are indexed by 0-based positions and cardinalities respectively.
def blocked (v : ℕ → ℕ) (x : ℕ) (s : List ℕ) : Bool :=
  s.any fun a => s.any fun y => s.any fun z =>
    decide (x < a ∧ a ≤ y ∧ y < z ∧ v x + v z = v a + v y)

def walk (v b : ℕ → ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | k+1, stop, s =>
    (List.range stop).any fun x =>
      decide (b (k+1) ≤ x+1) && !blocked v x s && walk v b k x (x::s)

def violation (v b : ℕ → ℕ) (k : ℕ) : Bool :=
  (List.range (b (k+1) - 1)).any fun x =>
    decide (b k ≤ x) && walk v b k x [x]

def test (v b : ℕ → ℕ) (U : ℕ) : Bool :=
  !((List.range (U+1)).any (violation v b))

section
variable {N U : ℕ} {A : Finset ℕ} {v b f : ℕ → ℕ}

def Increasing (v : ℕ → ℕ) (N : ℕ) : Prop := ∀ i j, i < j → j < N → v i < v j

theorem clear {x : ℕ} {s : List ℕ} (inc : Increasing v N) (sid : sidon A)
    (hx : x < N ∧ v x ∈ A) (hs : ∀ i ∈ s, i < N ∧ v i ∈ A) :
    blocked v x s = false := by
  by_contra! h
  have h' : blocked v x s = true := Bool.eq_true_of_not_eq_false h
  simp only [blocked, List.any_eq_true, decide_eq_true_eq] at h'
  obtain ⟨a,ha,y,hy,z,hz,xa,ay,yz,eq⟩ := h'
  have va := inc x a xa (hs a ha).1
  have vz := inc x z (by omega) (hs z hz).1
  have vy : v a ≤ v y := by
    rcases ay.eq_or_lt with e|lt
    · rw [e]
    exact (inc _ _ lt (hs y hy).1).le
  exact va.ne (sid _ hx.2 _ (hs z hz).2 _ (hs a ha).2 _ (hs y hy).2 vz.le vy eq).1

theorem reaches {k stop : ℕ} {s : List ℕ}
    (inc : Increasing v N) (sid : sidon A) (inA : ∀ i ≤ U, f i < N ∧ v (f i) ∈ A)
    (ord : Increasing f (U+1)) (hk : k ≤ U)
    (known : ∀ i < k, b (i+1) ≤ f i + 1)
    (below : ∀ i < k, f i < stop) (hs : ∀ i ∈ s, i < N ∧ v i ∈ A) :
    walk v b k stop s = true := by
  induction k generalizing stop s with
  | zero => rfl
  | succ k ih =>
    rw [walk, List.any_eq_true]
    refine ⟨f k, List.mem_range.mpr (below k (by omega)), ?_⟩
    have good := inA k (by omega)
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨known k (by omega), ?_⟩, ih (by omega) (fun i hi => known i (by omega))
      (fun i hi => ord i k hi (by omega)) ?_⟩
    · rw [clear inc sid good hs]; rfl
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|h
      · exact good
      exact hs _ h

theorem propagate (inc : Increasing v N) (sid : sidon A)
    (inA : ∀ i ≤ U, f i < N ∧ v (f i) ∈ A) (ord : Increasing f (U+1))
    (zero : b 0 = 0) (ok : test v b U = true) :
    ∀ k ≤ U, b (k+1) ≤ f k + 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have known : ∀ i < k, b (i+1) ≤ f i + 1 := fun i hi => ih i hi (by omega)
    have prev : b k ≤ f k := by
      cases k with
      | zero => rw [zero]; omega
      | succ i => exact le_trans (known i (by omega)) (ord i (i+1) (by omega) (by omega))
    by_contra! bad
    have fails : (List.range (U+1)).any (violation v b) = true := by
      refine List.any_eq_true.mpr ⟨k, List.mem_range.mpr (by omega), ?_⟩
      rw [violation, List.any_eq_true]
      refine ⟨f k, List.mem_range.mpr (by omega), ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨prev, ?_⟩
      exact reaches inc sid inA ord hk known (fun i hi => ord i k hi (by omega))
        (by simp only [List.mem_singleton]; rintro i rfl; exact inA k hk)
    simp [test, fails] at ok

theorem upper {P : ℕ → Prop} (inc : Increasing v N)
    (cover : ∀ x, P x → ∃ i < N, v i = x)
    (zero : b 0 = 0) (last : b (U+1) = N+1) (ok : test v b U = true)
    (sub : ∀ x ∈ A, P x) (sid : sidon A) : A.card ≤ U := by
  by_contra! h
  let e := A.orderEmbOfCardLe (show U+1 ≤ A.card from h)
  have ex : ∀ j : Fin (U+1), ∃ i < N, v i = e j :=
    fun j => cover _ (sub _ (A.orderEmbOfCardLe_mem _ j))
  let f : ℕ → ℕ := fun i => if hi : i ≤ U then (ex ⟨i,Nat.lt_succ_of_le hi⟩).choose else 0
  have info (i) (hi : i ≤ U) : f i < N ∧ v (f i) = e ⟨i,Nat.lt_succ_of_le hi⟩ := by
    simp only [f, dif_pos hi]
    exact (ex _).choose_spec
  have inA (i) (hi : i ≤ U) : f i < N ∧ v (f i) ∈ A :=
    ⟨(info i hi).1, (info i hi).2.symm ▸ A.orderEmbOfCardLe_mem _ _⟩
  have ord : Increasing f (U+1) := by
    intro i j ij hj
    have lt : v (f i) < v (f j) := by
      rw [(info i (by omega)).2, (info j (by omega)).2]
      exact e.strictMono (Fin.mk_lt_mk.mpr ij)
    rcases lt_trichotomy (f i) (f j) with a|a|a
    · exact a
    · rw [a] at lt; exact (lt_irrefl _ lt).elim
    exact (not_lt_of_ge lt.le (inc _ _ a (info i (by omega)).1)).elim
  have bound := propagate inc sid inA ord zero ok U le_rfl
  have small := (info U le_rfl).1
  omega

end
#print axioms upper
end Huber

namespace Huber

def atPos (l : List ℕ) (i : ℕ) := l[i]?.getD 0

def covers (l : List ℕ) (num : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, rem, d => decide (rem = 0) && l.contains (num / d)
  | k+1, cap, rem, d =>
    if rem = 0 then l.contains (num / d)
    else (List.range (min cap rem)).all fun i =>
      covers l num k (i+1) (rem-(i+1)) (d*(i+1).factorial)

theorem covers_mem {l p : List ℕ} {num fuel cap d : ℕ}
    (pos : ∀ i ∈ p, 0 < i) (desc : p.Pairwise (· ≥ ·))
    (lim : ∀ i ∈ p, i ≤ cap) (enough : p.sum ≤ fuel)
    (ok : covers l num fuel cap p.sum d = true) :
    num / (d * (p.map Nat.factorial).prod) ∈ l := by
  induction p generalizing fuel cap d with
  | nil =>
    cases fuel <;> simpa [covers] using ok
  | cons a p ih =>
    rw [List.pairwise_cons] at desc
    simp only [List.mem_cons, forall_eq_or_imp] at pos lim
    rw [List.sum_cons] at enough ok
    cases fuel with
    | zero => omega
    | succ k =>
      rw [covers, if_neg (by omega), List.all_eq_true] at ok
      have h := ok (a-1) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel pos.1, Nat.add_sub_cancel_left] at h
      rw [List.map_cons, List.prod_cons, ← mul_assoc]
      exact ih pos.2 desc.2 desc.1 (by omega) h

theorem part_le_sum (p : List ℕ) (i : ℕ) (h : i ∈ p) : i ≤ p.sum := by
  induction p with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl|mem
    · omega
    exact Nat.le_trans (ih mem) (Nat.le_add_left _ _)

def bounded (l : List ℕ) (u : ℕ) : Prop :=
  ∀ A : Finset ℕ, (∀ x ∈ A, x ∈ l) → sidon A → A.card ≤ u

theorem sidon_sub {A B : Finset ℕ} (h : B ⊆ A) (s : sidon A) : sidon B := by
  intro x hx y hy u hu v hv
  exact s x (h hx) y (h hy) u (h hu) v (h hv)

theorem combine_bounds {l r : List ℕ} {u w : ℕ} (a : bounded l u) (b : bounded r w) :
    bounded (l ++ r) (u+w) := by
  intro A sub sid
  rw [← Finset.card_filter_add_card_filter_not (s := A) (fun x => x ∈ l)]
  apply Nat.add_le_add
  · exact a _ (fun _ hx => (Finset.mem_filter.mp hx).2)
      (sidon_sub (Finset.filter_subset _ _) sid)
  · refine b _ ?_ (sidon_sub (Finset.filter_subset _ _) sid)
    intro x hx
    obtain ⟨h,k⟩ := Finset.mem_filter.mp hx
    exact (List.mem_append.mp (sub x h)).resolve_left k

theorem block {U : ℕ} {l t : List ℕ}
    (inc : ascending l = true)
    (first : atPos t 0 = 0) (last : atPos t (U+1) = l.length+1)
    (ok : test (atPos l) (atPos t) U = true) : bounded l U := by
  intro A sub sid
  refine upper (P := fun x => x ∈ l) (N := l.length) (v := atPos l) ?_ ?_ first last ok sub sid
  · intro i j hij hj
    have h := (chain (R := (· < ·)) (fun _ _ e => of_decide_eq_true e) l inc).pairwise
    simp only [atPos, List.getElem?_eq_getElem (show i < l.length by omega),
      List.getElem?_eq_getElem hj, Option.getD_some]
    exact List.pairwise_iff_getElem.mp h _ _ _ _ hij
  · intro x mem
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
    exact ⟨i,hi, by simp [atPos, List.getElem?_eq_getElem hi, eq]⟩

theorem from_blocks {n U : ℕ} {l : List ℕ}
    (all : covers l n.factorial n n n 1 = true)
    (b : bounded l U) :
    ∀ A : Finset ℕ, (∀ x ∈ A, coefficient n x) → sidon A → A.card ≤ U := by
  intro A sub sid
  refine b A ?_ sid
  intro x hx
  obtain ⟨p, rfl, pos, desc, rfl⟩ := sub x hx
  have mem := covers_mem pos desc (part_le_sum p) le_rfl all
  rw [one_mul] at mem
  exact mem

theorem upperList {n U : ℕ} {l t : List ℕ}
    (inc : ascending l = true)
    (all : covers l n.factorial n n n 1 = true)
    (first : atPos t 0 = 0) (last : atPos t (U+1) = l.length+1)
    (ok : test (atPos l) (atPos t) U = true) :
    ∀ A : Finset ℕ, (∀ x ∈ A, coefficient n x) → sidon A → A.card ≤ U :=
  from_blocks all (block inc first last ok)

#print axioms upperList
#print axioms combine_bounds
end Huber
