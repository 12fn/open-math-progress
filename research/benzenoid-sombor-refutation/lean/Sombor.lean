import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- Normalized axial representation, see faithfulness.md. -/
namespace Benzenoid
abbrev Site := ℤ × ℤ

structure Box where
  a : ℤ
  c : ℤ
  l : ℤ
  u : ℤ

def Box.hi (P : Box) := P.a + P.c - 2 - P.u
def Box.width (P : Box) := P.hi - P.l + 1
def Box.p (P : Box) := P.a + P.c + P.width
def Box.size (P : Box) :=
  P.a * P.c - (P.l * (P.l+1) + P.u * (P.u+1)) / 2
def Box.inside (P : Box) (v : Site) : Bool :=
  let (x,y) := v
  0 ≤ x && x < P.a && 0 ≤ y && y < P.c && P.l ≤ x+y && x+y ≤ P.hi

def Box.good (P : Box) : Bool :=
  0 ≤ P.l && 0 ≤ P.u && P.l < P.a && P.l < P.c &&
  P.u < P.a && P.u < P.c && 0 < P.p

def dirs : List Site := [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def around (P : Box) (ds : List Site) (v : Site) : List Bool :=
  dirs.map fun d =>
    let w := (v.1 + d.1, v.2 + d.2)
    P.inside w && !(ds.contains w)

-- Link is one nonempty proper arc of the six-cycle.
def oneRun (bs : List Bool) : Bool :=
  ((bs.zip (bs.drop 1 ++ bs.take 1)).countP fun p => p.1 && !p.2) == 1

-- Number of occupied triples in cyclic order around a missing site.
def triples (bs : List Bool) : ℕ :=
  let t := bs ++ bs.take 2
  ((bs.zip (t.drop 1)).zip (t.drop 2)).countP fun p => p.1.1 && p.1.2 && p.2

-- Deletions are made from the tail first.
def shell (P : Box) : List Site → Bool
  | [] => true
  | v::ds => oneRun (around P ds v) && shell P ds

def linked (f : Site → Bool) : Prop :=
  ∀ v w, f v → f w → Relation.ReflTransGen
    (fun x y : Site => f x ∧ f y ∧ (y.1-x.1,y.2-x.2) ∈ dirs) v w

structure Patch where
  box : Box
  cut : List Site
  marks : List Site

def Patch.occ (G : Patch) (v : Site) := G.box.inside v && !(G.cut.contains v)

def Patch.checkBox (G : Patch) : Bool :=
  let P := G.box
  let ms := G.marks
  P.good && G.cut.all P.inside && decide G.cut.Nodup && ms.all G.occ &&
  ms.any (fun p => p.1 == 0) && ms.any (fun p => p.1 == P.a-1) &&
  ms.any (fun p => p.2 == 0) && ms.any (fun p => p.2 == P.c-1) &&
  ms.any (fun p => p.1+p.2 == P.l) && ms.any (fun p => p.1+p.2 == P.hi)

def Patch.valid (G : Patch) : Prop :=
  G.checkBox ∧ (shell G.box G.cut ∨ (linked G.occ ∧ linked (fun v => !(G.occ v))))

def Patch.h (G : Patch) := G.box.size - (G.cut.length : ℤ)
-- Look beyond a missing site. Stop at the supporting line of the box.
def ahead (G : Patch) (d : Site) : ℕ → Site → Bool
  | 0, _ => false
  | n+1, v =>
    let w := (v.1 + d.1, v.2 + d.2)
    G.box.inside w && (!(G.cut.contains w) || ahead G d n w)

-- Count the first missing site of each internal gap on a lattice line.
def gaps (G : Patch) (v : Site) : ℕ :=
  (dirs.take 3).countP fun d =>
    G.occ (v.1-d.1, v.2-d.2) && ahead G d (G.cut.length+1) v
def Patch.s (G : Patch) := G.box.p + ((G.cut.map (gaps G)).sum : ℕ)
def Patch.b (G : Patch) : ℤ :=
  ((G.cut.map fun v => triples (around G.box G.cut v)).sum : ℕ)
def Patch.ni (G : Patch) := 2 * G.h + 1 - G.s

noncomputable def score (h s b : ℤ) : ℝ :=
  (6 + (b:ℝ)) * (2 * √2) + 2 * ((s:ℝ)-3-b) * √13 +
    (3 * (h:ℝ)-s+b) * (3 * √2)
noncomputable def Patch.so (G : Patch) := score G.h G.s G.b

def ceilRoot (h S : ℤ) : Prop :=
  0 < S ∧ (S-1)^2 < 12*h-3 ∧ 12*h-3 ≤ S^2

def conjecture (h : ℤ) : Prop :=
  ∀ S, ceilRoot h S → ∀ G : Patch, G.valid → G.h = h → G.ni < 2*h+1-S →
    ∃ H : Patch, H.valid ∧ H.h = h ∧ H.ni > G.ni ∧ H.so < G.so

def extended : Patch where
  box := ⟨122,121,60,61⟩
  cut := [
    (121, 56), (121, 3), (120, 58), (120, 2), (119, 60), (119, 1),
    (118, 62), (118, 0), (63, 117), (63, 0), (61, 118), (61, 1),
    (59, 119), (59, 2), (57, 120), (57, 3), (3, 120), (3, 57),
    (2, 119), (2, 59), (1, 118), (1, 61), (0, 117), (0, 63),
    (121, 57), (121, 2), (120, 59), (120, 1), (119, 61), (119, 0),
    (62, 118), (62, 0), (60, 119), (60, 1), (58, 120), (58, 2),
    (2, 120), (2, 58), (1, 119), (1, 60), (0, 118), (0, 62),
    (121, 58), (121, 1), (120, 60), (120, 0), (61, 119), (61, 0),
    (59, 120), (59, 1), (1, 120), (1, 59), (0, 119), (0, 61),
    (121, 59), (121, 0), (60, 120), (60, 0), (0, 120), (0, 60)]

  marks := [(0, 90), (121, 29), (90, 0), (30, 120), (30, 30), (90, 90)]

def first : Patch where
  box := ⟨103,103,51,51⟩
  cut := [
    (102, 48), (102, 3), (101, 50), (101, 2), (100, 52), (100, 1),
    (99, 54), (99, 0), (54, 99), (52, 100), (50, 101), (48, 102),
    (3, 102), (2, 101), (1, 100), (0, 99), (102, 49), (102, 2),
    (101, 51), (101, 1), (100, 53), (100, 0), (53, 100), (53, 0),
    (51, 101), (51, 1), (49, 102), (49, 2), (2, 102), (2, 49),
    (1, 101), (1, 51), (0, 100), (0, 53), (102, 50), (102, 1),
    (101, 52), (101, 0), (52, 101), (52, 0), (50, 102), (50, 1),
    (1, 102), (1, 50), (0, 101), (0, 52), (102, 51), (102, 0),
    (51, 102), (51, 0), (0, 102), (0, 51)]
  marks := [(0, 76), (102, 25), (76, 0), (25, 102), (25, 26), (76, 77)]

set_option maxHeartbeats 2000000
theorem extended_ok : extended.checkBox = true ∧ shell extended.box extended.cut = true ∧
    extended.h = 10981 ∧ extended.s = 364 ∧ extended.b = 24 := by decide +kernel
theorem first_ok : first.checkBox = true ∧ shell first.box first.cut = true ∧
    first.h = 7905 ∧ first.s = 309 ∧ first.b = 22 := by decide +kernel

lemma even_pair (a : ℤ) : 2 * (a * (a+1) / 2) = a * (a+1) := by
  rcases Int.even_or_odd a with ⟨k,h⟩ | ⟨k,h⟩
  · have he : a * (a+1) = 2 * (k * (a+1)) := by rw [h]; ring
    omega
  · have he : a * (a+1) = 2 * (a * (k+1)) := by rw [h]; ring
    omega

theorem capacity (P : Box) : 12 * P.size ≤ P.p^2+3 := by
  have he : 2 * (P.a*P.c-P.size) = P.l*(P.l+1)+P.u*(P.u+1) := by
    unfold Box.size
    have hl := even_pair P.l
    have hu := even_pair P.u
    omega
  have hid : P.p^2+3 - 12 * P.size =
      2*((P.a-P.c)^2+(P.c-P.width)^2+(P.width-P.a)^2)+3*(P.l-P.u)^2 := by
    unfold Box.p Box.width Box.hi
    linarith only [he]
  nlinarith only [hid, sq_nonneg (P.a-P.c), sq_nonneg (P.c-P.width),
    sq_nonneg (P.width-P.a), sq_nonneg (P.l-P.u)]

lemma pos (G : Patch) (v : G.valid) : 0 < G.box.p := by
  have ht := v.1
  simp only [Patch.checkBox, Box.good, Bool.and_eq_true, decide_eq_true_eq] at ht
  exact ht.1.1.1.1.1.1.1.1.1.2

theorem rigidity (h S : ℤ) (root : ceilRoot h S) (full : S^2+3 < 12*(h+1))
    (G : Patch) (v : G.valid) (hg : G.h = h) (hs : G.s ≤ S) :
    G.s = S ∧ G.cut = [] := by
  have hp := pos G v
  have ps : G.box.p ≤ G.s := by
    unfold Patch.s
    exact le_add_of_nonneg_right (Int.natCast_nonneg _)
  have cap := capacity G.box
  have ha : h ≤ G.box.size := by unfold Patch.h at hg; omega
  have step : S ≤ G.box.p := by
    by_contra! hb
    have h1 : G.box.p ≤ S-1 := by omega
    nlinarith only [cap, ha, root.2.1, mul_nonneg (sub_nonneg.mpr h1)
      (show 0 ≤ S-1+G.box.p by omega)]
  have eq : G.box.p = S := by omega
  rw [eq] at cap
  have hc : G.cut.length = 0 := by unfold Patch.h at hg; omega
  exact ⟨by omega, List.length_eq_zero_iff.mp hc⟩

lemma drop22 (h S : ℤ) (b : ℤ) (hb : 22 ≤ b) :
    score h (S+1) b < score h S 0 := by
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h13 := Real.sq_sqrt (show (0:ℝ) ≤ 13 by norm_num)
  have hq : 0 < 2*√13 - 5*√2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 13]
  have h22 : 107*√2 < 42*√13 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 13]
  have hbr : (22:ℝ) ≤ (b:ℝ) := by exact_mod_cast hb
  unfold score
  push_cast
  linarith only [h22, mul_nonneg (sub_nonneg.mpr hbr) hq.le]

theorem refute (h S : ℤ) (root : ceilRoot h S) (full : S^2+3 < 12*(h+1))
    (G : Patch) (v : G.valid) (hg : G.h = h) (hs : G.s = S+1) (hb : 22 ≤ G.b) :
    ¬ conjecture h := by
  intro claim
  obtain ⟨H,vh,hh,hn,better⟩ := claim S root G v hg (by unfold Patch.ni; omega)
  have small : H.s ≤ S := by unfold Patch.ni at hn; omega
  obtain ⟨eq,empty⟩ := rigidity h S root full H vh hh small
  have zero : H.b = 0 := by unfold Patch.b; rw [empty]; rfl
  unfold Patch.so at better
  rw [hh, eq, zero, hg, hs] at better
  exact (drop22 h S G.b hb).not_ge better.le

theorem failure10981 : ¬ conjecture 10981 := by
  obtain ⟨c,t,h,s,b⟩ := extended_ok
  exact refute 10981 363 (by unfold ceilRoot; decide +kernel) (by decide +kernel)
    extended ⟨c,Or.inl t⟩ h s (by rw [b]; decide +kernel)

theorem failure7905 : ¬ conjecture 7905 := by
  obtain ⟨c,t,h,s,b⟩ := first_ok
  exact refute 7905 308 (by unfold ceilRoot; decide +kernel) (by decide +kernel)
    first ⟨c,Or.inl t⟩ h s (by rw [b])

theorem corrupted : ({ first with cut := (102, 48) :: first.cut } : Patch).checkBox = false ∧
    ({ extended with cut := extended.cut.tail } : Patch).h ≠ 10981 := by decide +kernel

#print axioms failure10981
#print axioms failure7905
end Benzenoid
