import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic
open Finset

/- A local criterion for exact shortest path lengths. -/
namespace Quipu
variable {V : Type} [DecidableEq V]
inductive Route {U : Type} (E : U → U → Prop) : U → U → ℕ → Prop
| nil (x) : Route E x x 0
| step {x z y n} : E x z → Route E z y n → Route E x y (n+1)

def Shortest {U : Type} (E : U → U → Prop) (x y : U) (d : ℤ) :=
  (∃ n, Route E x y n ∧ (n:ℤ) = d) ∧ ∀ n, Route E x y n → d ≤ n

theorem exact_length {U : Type} {E : U → U → Prop} {ok : U → Prop} (D : U → ℤ)
    (y : U) (zero : D y = 0) (pos : ∀ x, ok x → x ≠ y → 0 < D x)
    (lip : ∀ x z, E x z → ok z ∧ D x ≤ 1 + D z)
    (desc : ∀ x, ok x → x ≠ y → ∃ z, E x z ∧ D z < D x)
    (x : U) (hx : ok x) : Shortest E x y (D x) := by
  have lower : ∀ {x n}, Route E x y n → D x ≤ n := by
    clear hx x
    intro a n r
    induction r with
    | nil => omega
    | step h _ ih => have := (lip _ _ h).2; specialize ih zero pos desc; omega
  refine ⟨?_, fun n r => lower r⟩
  suffices ∀ m : ℕ, ∀ a, ok a → D a ≤ m → ∃ n, Route E a y n ∧ (n:ℤ) = D a by
    exact this (D x).toNat x hx (by omega)
  intro m
  induction m with
  | zero =>
    intro a ha he
    by_cases e : a = y
    · subst a; exact ⟨0, .nil y, by omega⟩
    · have := pos a ha e; omega
  | succ m ih =>
    intro a ha he
    by_cases e : a = y
    · subst a; exact ⟨0, .nil y, by omega⟩
    obtain ⟨z,hz,hd⟩ := desc a ha e
    obtain ⟨n,r,en⟩ := ih z (lip _ _ hz).1 (by omega)
    have := (lip _ _ hz).2
    exact ⟨n+1, .step hz r, by omega⟩

def ns (s : Finset V) (d : V → V → ℤ) (x : V) := s.filter (fun z => d x z = 1)

structure Tree (V : Type) [DecidableEq V] where
  s : Finset V
  d : V → V → ℤ
  sym : ∀ x y, d x y = d y x
  zero : ∀ x, d x x = 0
  pos : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 0 < d x y
  step : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
    ∃ z ∈ ns s d x, d z y = d x y - 1 ∧
      ∀ w ∈ ns s d x, w ≠ z → d w y = d x y + 1

namespace Tree
variable (T : Tree V) {x y z : V} {A B : Finset V}
def N := ns T.s T.d
theorem memN : z ∈ T.N x ↔ z ∈ T.s ∧ T.d x z = 1 := mem_filter
theorem rev (hx : x ∈ T.s) (hz : z ∈ T.N x) : x ∈ T.N z :=
  T.memN.mpr ⟨hx, T.sym _ _ ▸ (T.memN.mp hz).2⟩
theorem ne (hz : z ∈ T.N x) : x ≠ z := by
  rintro rfl
  have := (T.memN.mp hz).2
  rw [T.zero] at this; contradiction
theorem along (hx : x ∈ T.s) (hy : y ∈ T.s) (hz : z ∈ T.N x) :
    T.d z y = T.d x y - 1 ∨ T.d z y = T.d x y + 1 := by
  by_cases h : x = y
  · subst x; right; rw [T.zero, T.sym, (T.memN.mp hz).2]; rfl
  obtain ⟨w,_,he,hw⟩ := T.step x hx y hy h
  by_cases e : z = w
  · exact .inl (e.symm ▸ he)
  exact .inr (hw z hz e)

def edge (x z : V) := x ∈ T.s ∧ z ∈ T.N x
theorem original (hx : x ∈ T.s) (hy : y ∈ T.s) : Shortest T.edge x y (T.d x y) := by
  apply exact_length (ok := (· ∈ T.s)) (fun a => T.d a y) y (T.zero y)
    (fun a ha => T.pos a ha y hy) _ _ x hx
  · intro a z h
    have := T.along h.1 hy h.2
    exact ⟨(T.memN.mp h.2).1, by omega⟩
  · intro a ha hn
    obtain ⟨z,hz,he,_⟩ := T.step a ha y hy hn
    exact ⟨z,⟨ha,hz⟩,by omega⟩

/-- The unordered pairs of incident edges at x are represented by their other ends. -/
def P (x : V) := (T.N x).powersetCard 2
theorem memP : A ∈ T.P x ↔ A ⊆ T.N x ∧ #A = 2 := mem_powersetCard
def valid (u : V × Finset V) := u.1 ∈ T.s ∧ u.2 ∈ T.P u.1
def adj (u v : V × Finset V) :=
  T.valid u ∧ T.valid v ∧
    if u.1 = v.1 then u.2 ≠ v.2 ∧ ∃ w ∈ u.2, w ∈ v.2
    else v.1 ∈ u.2 ∧ u.1 ∈ v.2

def miss (x : V) (A : Finset V) (y : V) : ℤ :=
  if ∃ a ∈ A, T.d a y = T.d x y - 1 then 0 else 1
def gap (A B : Finset V) : ℤ := ↑(#(A \ B))
def wd (u v : V × Finset V) : ℤ :=
  if u.1 = v.1 then gap u.2 v.2
  else T.d u.1 v.1 + T.miss u.1 u.2 v.1 + T.miss v.1 v.2 u.1

theorem miss01 (x : V) (A : Finset V) (y : V) :
    T.miss x A y = 0 ∨ T.miss x A y = 1 := by unfold miss; split <;> simp
theorem hit (h : z ∈ A) (e : T.d z y = T.d x y - 1) :
    T.miss x A y = 0 := if_pos ⟨_,h,e⟩

theorem sameMiss (hx : x ∈ T.s) (hy : y ∈ T.s) (hz : z ∈ T.N x)
    (hne : z ≠ y) (he : T.d z y = T.d x y - 1) (hB : B ∈ T.P y) :
    T.miss y B x = T.miss y B z := by
  obtain ⟨w,hw,ew,fw⟩ := T.step y hy z (T.memN.mp hz).1 (Ne.symm hne)
  have e1 := T.along hx (T.memN.mp hw).1 hz
  rw [T.sym z w, T.sym x w] at e1
  rw [T.sym y z] at ew
  have e2 := T.along hy hx hw
  rw [T.sym y x] at e2
  have ew' : T.d w x = T.d y x - 1 := by rw [T.sym y x]; omega
  obtain ⟨v,_,_,fv⟩ := T.step y hy x hx (by
    intro h; subst y; rw [T.zero] at he
    have := T.pos z (T.memN.mp hz).1 x hx hne
    omega)
  have eq : w = v := by by_contra h; have := fv w hw h; omega
  subst v
  unfold miss
  have same : (∃ a ∈ B, T.d a x = T.d y x - 1) ↔ (∃ a ∈ B, T.d a z = T.d y z - 1) := by
    constructor
    · rintro ⟨a,ha,ea⟩
      have hh : a = w := by by_contra h; have := fv a ((T.memP.mp hB).1 ha) h; omega
      exact ⟨w,hh ▸ ha,by rw [T.sym y z]; exact ew⟩
    · rintro ⟨a,ha,ea⟩
      have hh : a = w := by by_contra h; have := fw a ((T.memP.mp hB).1 ha) h; omega
      exact ⟨w,hh ▸ ha,ew'⟩
  simp only [same]

theorem gapFacts (ha : #A = 2) (hb : #B = 2) :
    0 ≤ gap A B ∧ gap A B ≤ 2 ∧ (gap A B = 0 ↔ A = B) ∧
    (gap A B = 1 ↔ A ≠ B ∧ ∃ a ∈ A, a ∈ B) := by
  have h := card_sdiff_add_card_inter A B
  have e : #(A \ B) = 0 ↔ A = B := by
    rw [card_eq_zero, sdiff_eq_empty_iff_subset]
    exact ⟨fun t => eq_of_subset_of_card_le t (by omega), fun t => t ▸ Subset.rfl⟩
  have f : 0 < #(A ∩ B) ↔ ∃ a ∈ A, a ∈ B := by rw [card_pos]; simp only [Finset.Nonempty, mem_inter]
  unfold gap
  simp only [ne_eq, ← e, ← f]
  omega

theorem lip {u v t : V × Finset V} (h : T.adj u v) (ht : T.valid t) :
    T.wd u t ≤ 1 + T.wd v t := by
  rcases u with ⟨x,A⟩; rcases v with ⟨z,C⟩; rcases t with ⟨y,B⟩
  rcases h with ⟨⟨hx,hA⟩,⟨hz,hC⟩,h⟩
  rcases ht with ⟨hy,hB⟩
  simp only [wd] at *
  have a := (T.memP.mp hA).2
  have b := (T.memP.mp hB).2
  have c := (T.memP.mp hC).2
  have ga := gapFacts a b
  have gc := gapFacts c b
  by_cases e : x = z
  · subst z; rw [if_pos rfl] at h
    by_cases f : x = y
    · subst y
      simp only [if_true]
      by_cases g : C = B
      · subst C; have := (gapFacts a b).2.2.2.mpr h; omega
      · have := mt gc.2.2.1.mp g; omega
    · rw [if_neg f, if_neg f]
      have := T.miss01 x A y; have := T.miss01 x C y; omega
  rw [if_neg e] at h
  have zn := (T.memP.mp hA).1 h.1
  by_cases f : x = y
  · subst y; rw [if_pos rfl, if_neg (Ne.symm e)]
    have := T.pos z hz x hx (Ne.symm e)
    have := T.miss01 z C x; have := T.miss01 x B z; omega
  rw [if_neg f]
  by_cases g : z = y
  · subst y; rw [if_pos rfl, (T.memN.mp zn).2, T.hit h.1 (by rw [T.zero,(T.memN.mp zn).2]; rfl)]
    by_cases l : C = B
    · subst C
      rw [T.hit h.2 (by rw [T.zero, T.sym z x, (T.memN.mp zn).2]; rfl)]
      omega
    have := mt gc.2.2.1.mp l
    have := T.miss01 z B x; omega
  rw [if_neg g]
  rcases T.along hx hy zn with k|k
  · rw [T.hit h.1 k, T.sameMiss hx hy zn g k hB]
    have := T.miss01 z C y; omega
  · have := T.miss01 x A y; have := T.miss01 y B x
    have := T.miss01 z C y; have := T.miss01 y B z; omega

theorem pair {a b : V} (ha : a ∈ T.N x) (hb : b ∈ T.N x) (h : a ≠ b) :
    ({a,b} : Finset V) ∈ T.P x :=
  T.memP.mpr ⟨by intro t ht; simp at ht; rcases ht with rfl|rfl <;> assumption, by simp [h]⟩

theorem swap (hx : x ∈ T.s) (ha : A ∈ T.P x) (hz : z ∈ T.N x) (hn : z ∉ A) :
    ∃ C, T.adj (x,A) (x,C) ∧ z ∈ C := by
  obtain ⟨a,ea⟩ := card_pos.mp (show 0 < #A by rw [(T.memP.mp ha).2]; decide)
  have ne : z ≠ a := by rintro rfl; contradiction
  exact ⟨{z,a}, ⟨⟨hx,ha⟩,⟨hx,T.pair hz ((T.memP.mp ha).1 ea) ne⟩,
    by
      simp only [if_true]
      exact ⟨fun e => hn (by rw [e]; simp),a,ea,by simp⟩
    ⟩, by simp⟩

theorem diag (u : V × Finset V) : T.wd u u = 0 := by simp [wd,gap]

theorem descent {u t : V × Finset V} (hu : T.valid u) (ht : T.valid t) (ne : u ≠ t) :
    ∃ v, T.adj u v ∧ T.wd v t < T.wd u t := by
  rcases u with ⟨x,A⟩; rcases t with ⟨y,B⟩
  rcases hu with ⟨hx,hA⟩
  rcases ht with ⟨hy,hB⟩
  change x ∈ T.s at hx; change y ∈ T.s at hy
  change A ∈ T.P x at hA; change B ∈ T.P y at hB
  obtain ⟨sb,cb⟩ := T.memP.mp hB
  by_cases e : x = y
  · subst y
    have n : A ≠ B := by rintro rfl; contradiction
    have ga := gapFacts (T.memP.mp hA).2 cb
    by_cases h : ∃ a ∈ A, a ∈ B
    · refine ⟨(x,B), ⟨⟨hx,hA⟩,⟨hx,hB⟩,by simpa using And.intro n h⟩, ?_⟩
      rw [T.diag]; simp only [wd, if_true, ga.2.2.2.mpr ⟨n,h⟩]; decide
    have h0 : gap A B ≠ 0 := mt ga.2.2.1.mp n
    have hl := ga.1
    have h1 : gap A B ≠ 1 := fun k => h (ga.2.2.2.mp k).2
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < #B by omega)
    obtain ⟨C,ha,hc⟩ := T.swap hx hA (sb hb) (fun k => h ⟨b,k,hb⟩)
    refine ⟨(x,C),ha,?_⟩
    simp only [wd, if_true]
    have gc := gapFacts (T.memP.mp ha.2.1.2).2 cb
    change 0 ≤ gap C B ∧ _ at gc
    by_cases e : C = B
    · have : gap C B = 0 := gc.2.2.1.mpr e; omega
    · have : gap C B = 1 := gc.2.2.2.mpr ⟨e,b,hc,hb⟩; omega
  obtain ⟨z,hz,ez,fz⟩ := T.step x hx y hy e
  by_cases h : z ∈ A
  · have zx := T.rev hx hz
    have zs := (T.memN.mp hz).1
    have ex := T.ne hz
    by_cases g : z = y
    · subst z
      by_cases i : x ∈ B
      · refine ⟨(y,B),⟨⟨hx,hA⟩,⟨hy,hB⟩,by simpa [e] using And.intro h i⟩,?_⟩
        rw [T.diag]; simp only [wd, if_neg e]
        have := T.pos x hx y hy e
        have := T.miss01 x A y; have := T.miss01 y B x; omega
      obtain ⟨C,ha,hc⟩ := T.swap hy hB zx i
      refine ⟨(y,C),⟨⟨hx,hA⟩,ha.2.1, by simpa [e] using And.intro h hc⟩,?_⟩
      have h1 : gap C B = 1 := by
        apply (gapFacts (T.memP.mp ha.2.1.2).2 cb).2.2.2.mpr
        have hab : B ≠ C ∧ ∃ a ∈ B, a ∈ C := by simpa using ha.2.2
        exact ⟨Ne.symm hab.1,by obtain ⟨a,k,l⟩ := hab.2; exact ⟨a,l,k⟩⟩
      have m : T.miss y B x = 1 := by
        apply if_neg
        rintro ⟨a,ab,ea⟩
        rw [(T.memN.mp zx).2] at ea
        have n : a ≠ x := by rintro rfl; contradiction
        have := T.pos a (T.memN.mp (sb ab)).1 x hx n
        omega
      simp only [wd, if_true, if_neg e, h1, m, (T.memN.mp hz).2]
      have := T.miss01 x A y; omega
    obtain ⟨w,hw,ew,_⟩ := T.step z zs y hy g
    have n : x ≠ w := by rintro rfl; omega
    refine ⟨(z,{x,w}),⟨⟨hx,hA⟩,⟨zs,T.pair zx hw n⟩,by simp [ex,h]⟩,?_⟩
    simp only [wd, if_neg e, if_neg g]
    rw [T.hit (show w ∈ ({x,w} : Finset V) by simp) ew, T.sameMiss hx hy hz g ez hB]
    have := T.miss01 x A y; omega
  obtain ⟨C,ha,hc⟩ := T.swap hx hA hz h
  refine ⟨(x,C),ha,?_⟩
  have m : T.miss x A y = 1 := by
    apply if_neg
    rintro ⟨a,ab,ea⟩
    have := fz a ((T.memP.mp hA).1 ab) (by rintro rfl; contradiction)
    omega
  simp only [wd, if_neg e]
  rw [T.hit hc ez,m]; omega

theorem quadratic {u t : V × Finset V} (hu : T.valid u) (ht : T.valid t) :
    Shortest T.adj u t (T.wd u t) := by
  apply exact_length (ok := T.valid) (fun a => T.wd a t) t (T.diag t) _
    (fun _ _ h => ⟨h.2.1,T.lip h ht⟩) (fun _ h => T.descent h ht) u hu
  rcases t with ⟨y,B⟩
  rintro ⟨x,A⟩ h ne
  by_cases e : x = y
  · subst x
    have ga := gapFacts (T.memP.mp h.2).2 (T.memP.mp ht.2).2
    have g := mt ga.2.2.1.mp (show A ≠ B by rintro rfl; contradiction)
    have l : 0 ≤ gap A B := ga.1
    change gap A B ≠ 0 at g
    simp only [wd,if_true]; omega
  simp only [wd,if_neg e]
  have p : 0 < T.d x y := T.pos _ h.1 _ ht.1 e
  have := T.miss01 x A y; have := T.miss01 y B x; omega
end Tree
end Quipu
