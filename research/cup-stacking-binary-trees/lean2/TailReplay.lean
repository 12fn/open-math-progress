import Plus
import Bank

/-! For long stems the heap numbering would leave exponential gaps.
Keep the complete tree in the ordinary heap and the stem in the next l slots. -/
namespace Cup.Tail
open Fast

def cap (m : ℕ) := 2^(m+1)
def At (m l i : ℕ) (p : V) :=
  (∃ q : V, q.length ≤ m ∧ i = idx q ∧ p = line l ++ q) ∨
    (∃ j < l, i = cap m+j ∧ p = line j)

lemma upper {m : ℕ} {q : V} (h : q.length ≤ m) : 0 < idx q ∧ idx q < cap m :=
  ⟨lt_of_lt_of_le (by positivity) (bounds q).1,
    (bounds q).2.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩

lemma exist {m l i} (hi : 0 < i) (hu : i < cap m+l) : ∃ p, At m l i p := by
  by_cases e : i < cap m
  · obtain ⟨q,rfl⟩ := surj _ hi.ne'
    have hq : q.length ≤ m := by
      by_contra hn
      exact (not_lt.mpr ((Nat.pow_le_pow_right (by decide) (by omega : m+1 ≤ q.length)).trans
        (bounds q).1)) e
    exact ⟨_,.inl ⟨_,hq,rfl,rfl⟩⟩
  · exact ⟨_,.inr ⟨i-cap m,by omega,by omega,rfl⟩⟩

lemma loc {m l i p} (h : At m l i p) : p.length ≤ m+l := by
  rcases h with ⟨q,hq,rfl,rfl⟩|⟨j,hj,rfl,rfl⟩ <;> simp <;> omega

lemma same {m l i j p q} (hp : At m l i p) (hq : At m l j q) : i = j ↔ p = q := by
  rcases hp with ⟨u,hu,rfl,rfl⟩|⟨a,ha,rfl,rfl⟩ <;>
    rcases hq with ⟨v,hv,rfl,rfl⟩|⟨b,hb,rfl,rfl⟩
  · simp [idx_inj.eq_iff]
  · have := upper hu
    constructor
    · intro e; omega
    · intro e; have := congrArg List.length e; simp at this;omega
  · have := upper hv
    constructor
    · intro e; omega
    · intro e; have := congrArg List.length e; simp at this;omega
  · simp only [add_right_inj]
    exact ⟨congrArg _,fun e => by simpa using congrArg List.length e⟩

lemma distStem {i l : ℕ} (hi : i ≤ l) (p : V) : dist (line i) (line l++p) = l-i+p.length := by
  induction i generalizing l with
  | zero => simp
  | succ i ih =>
    cases l with
    | zero => omega
    | succ l => simpa using ih (l := l) (by omega)

lemma lengthTest {q a} (h : idx q >>> a = 1) : q.length = a := by
  obtain ⟨r,u,rfl,rfl,e⟩ := ancestor q a (by omega)
  have := idx_inj (show idx r = idx [] from e.trans h)
  simp [this]

def distance (B l x y a b : ℕ) : Bool :=
  if x<B then
    if y<B then ds x y a b else (x >>> a == 1 && b+y == B+l)
  else if y<B then (y >>> b == 1 && a+x == B+l)
  else x+a+b == y || y+a+b == x

lemma dist_ok {m l x y p q} (hx : At m l x p) (hy : At m l y q) (a b)
    (h : distance (cap m) l x y a b = true) : dist p q = a+b := by
  rcases hx with ⟨u,hu,rfl,rfl⟩|⟨i,hi,rfl,rfl⟩ <;>
    rcases hy with ⟨v,hv,rfl,rfl⟩|⟨j,hj,rfl,rfl⟩
  · simp [distance,(upper hu).2,(upper hv).2] at h
    have := ds_sound u v a b h
    clear h
    induction l <;> simp [*]
  · simp [distance,(upper hu).2] at h
    rw [dist_comm,distStem hj.le,lengthTest h.1];omega
  · simp [distance,(upper hv).2] at h
    rw [distStem hi.le,lengthTest h.1];omega
  · simp [distance] at h
    by_cases e : i ≤ j
    · have := distStem e []
      simp at this
      omega
    · rw [dist_comm]
      have := distStem (le_of_not_ge e) []
      simp at this
      omega

def Fits (m l n : ℕ) (c : Config) := ∀ i p, At m l i p → c p = digit n i

def runOne (B l x y a b n : ℕ) : ℕ :=
  let k := digit n x
  let v := digit n y
  if 0<x && 0<y && x < B+l && y < B+l && k == a+b && k != 0 && v != 0 &&
      k+v < 1024 && distance B l x y a b then
    n - (k <<< (10*x)) + (k <<< (10*y))
  else 0

lemma runOne_zero (B l x y a b) : runOne B l x y a b 0 = 0 := by simp [runOne,digit]

lemma runOne_ok {m l n x y a b} {c : Config} (f : Fits m l n c)
    (h : runOne (cap m) l x y a b n ≠ 0) :
    ∃ d, Reach (m+l) c d ∧ Fits m l (runOne (cap m) l x y a b n) d := by
  simp only [runOne] at h ⊢
  split at h
  · rename_i he
    rw [if_pos he]
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at he
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨x0,y0⟩,hx⟩,hy⟩,hs⟩,hk⟩,hv⟩,hkv⟩,hd⟩ := he
    obtain ⟨p,hp⟩ := exist x0 hx
    obtain ⟨q,hq⟩ := exist y0 hy
    have hdist := dist_ok hp hq a b hd
    have ne : q ≠ p := by rintro rfl; rw [dist_self] at hdist; omega
    refine ⟨_, Reach.single _ p q (loc hp) (loc hq) (by rwa [f _ _ hp]) (by rwa [f _ _ hq])
      (by rw [f _ _ hp,hs,hdist]),?_⟩
    intro i r hr
    rw [add_digit _ _ _ _ (by rw [clear_digit, if_neg (mt (same hq hp).mp ne)]; omega),clear_digit]
    simp only [same hr hp,same hr hq,move,f _ p hp,f _ q hq,f _ r hr]
    by_cases e : r = q
    · subst r; simp [ne,(same hr hq).mpr rfl,add_comm]
    · simp [e]
  · contradiction

def jump (B l e n : ℕ) :=
  if e = 0 then n else runOne B l (e % 65536) (e >>> 16 % 65536) (e >>> 32 % 256) (e >>> 40) n

def go (B l : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, n => n
  | k+1, e, n => go B l k (e >>> 48) (jump B l (e % 281474976710656) n)

def via (B l : ℕ) : List ℕ → ℕ → ℕ
  | [], n => n
  | e::es, n => via B l es (go B l 24 e n)

theorem jump_zero (B l e) : jump B l e 0 = 0 := by simp [jump, runOne_zero]

theorem go_zero (B l k e) : go B l k e 0 = 0 := by
  induction k generalizing e <;> simp [go,jump_zero, *]

theorem via_zero (B l es) : via B l es 0 = 0 := by
  induction es <;> simp [via,go_zero, *]

theorem go_ok {m l n k e} {c : Config} (f : Fits m l n c)
    (h : go (cap m) l k e n ≠ 0) :
    ∃ d, Reach (m+l) c d ∧ Fits m l (go (cap m) l k e n) d := by
  induction k generalizing c n e with
  | zero => exact ⟨_,Reach.refl' _,f⟩
  | succ k ih =>
    rw [go] at h ⊢
    unfold jump at h ⊢
    split at h
    · rename_i he; rw [if_pos he]; exact ih f h
    · rename_i he; rw [if_neg he]
      have ok : ∀ v, go (cap m) l k (e >>> 48) v ≠ 0 → v ≠ 0 := by
        rintro _ hn rfl; exact hn (go_zero _ _ _ _)
      obtain ⟨d,rd,fd⟩ := runOne_ok f (ok _ h)
      obtain ⟨z,rz,fz⟩ := ih fd h
      exact ⟨z,rd.trans' rz,fz⟩

theorem via_ok {m l n es} {c : Config} (f : Fits m l n c)
    (h : via (cap m) l es n ≠ 0) :
    ∃ d, Reach (m+l) c d ∧ Fits m l (via (cap m) l es n) d := by
  induction es generalizing c n with
  | nil => exact ⟨_,Reach.refl' _,f⟩
  | cons e es ih =>
    rw [via] at h ⊢
    have ok : ∀ v, via (cap m) l es v ≠ 0 → v ≠ 0 := by
      rintro _ hn rfl; exact hn (via_zero _ _ _)
    obtain ⟨d,rd,fd⟩ := go_ok f (ok _ h)
    obtain ⟨z,rz,fz⟩ := ih fd h
    exact ⟨z,rd.trans' rz,fz⟩

def check (m l c src dst : ℕ) (ms : List ℕ) :=
  decide (l < c) && dst != 0 && via (cap m) l ms src == dst &&
    scan (fun i d _ => digit src i == 1 && (digit dst i == 0 || digit dst i == c+d))
      m 1 0 (CT.full m) &&
    (List.range l).all (fun j => digit src (cap m+j) == 1 && digit dst (cap m+j) == 0)

theorem sound (m l c src dst : ℕ) (ms : List ℕ) (h : check m l c src dst ms = true) :
    ZP m l c := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hc,hd⟩,hv⟩,hs⟩,ht⟩ := h
  have tail (j) (hj : j < l) := List.all_eq_true.mp ht j (List.mem_range.mpr hj)
  have tree (p : V) (hp : p.length ≤ m) := scan_ok hs p [] rfl rfl hp
  simp only [List.nil_append,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at tree tail
  have f : Fits m l src (stem l (init m)) := by
    intro i p hi
    rcases hi with ⟨q,hq,rfl,rfl⟩|⟨j,hj,rfl,rfl⟩
    · simp [stem_get,init,hq,(tree q hq).1]
    · rw [stem_line _ _ hj,(tail j hj).1]
  obtain ⟨b,rb,fb⟩ := via_ok (es := ms) f (by rwa [hv])
  rw [hv] at fb
  apply asPlus hc rb
  · intro j hj; rw [fb _ _ (.inr ⟨j,hj,rfl,rfl⟩),(tail j hj).2]
  · intro q hq
    rw [fb _ _ (.inl ⟨q,hq,rfl,rfl⟩)]
    exact (tree q hq).2.resolve_left

end Cup.Tail
