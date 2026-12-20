import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
The numerical obstruction for L11a496. Equal pairs are exactly those
in Theorem 6(ii) of McCoy–Park, in the basis supplied by that theorem.
-/
namespace L496

structure Vec where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def B (x y : Vec) : ℤ :=
  2*(x.a*y.a + x.b*y.b + x.c*y.c) + x.d*y.d

abbrev Seven := Fin 7 → ℤ

def paired (v : Seven) : Prop :=
  v 0 = v 3 ∧ v 1 = v 4 ∧ v 2 = v 5

def D (x y : Seven) : ℤ :=
  x 0*y 0 + x 1*y 1 + x 2*y 2 + x 3*y 3 + x 4*y 4 + x 5*y 5 + x 6*y 6

def take4 (v : Seven) : Vec := ⟨v 0, v 1, v 2, v 6⟩

theorem compress {v w : Seven} (hv : paired v) (hw : paired w) :
    B (take4 v) (take4 w) = D v w := by
  unfold B take4 D
  dsimp
  rw [← hv.1, ← hv.2.1, ← hv.2.2, ← hw.1, ← hw.2.1, ← hw.2.2]
  ring

private theorem small {x : ℤ} (h : x*x ≤ 7) :
    x*x = 0 ∨ x*x = 1 ∨ x*x = 4 := by
  have h₁ : -2 ≤ x := by
    by_contra! h'
    nlinarith [show x ≤ -3 by omega]
  have h₂ : x ≤ 2 := by
    by_contra! h'
    nlinarith [show 3 ≤ x by omega]
  interval_cases x <;> norm_num

private theorem impossibleSeven (a b c : ℤ) (h : a*a + b*b + c*c = 7) : False := by
  have ha := mul_self_nonneg a
  have hb := mul_self_nonneg b
  have hc := mul_self_nonneg c
  have ea := small (x:=a) (by omega)
  have eb := small (x:=b) (by omega)
  have ec := small (x:=c) (by omega)
  omega

private theorem lastUnit (z : Vec) (hz : B z z = 7) : z.d*z.d = 1 := by
  unfold B at hz
  have ha := mul_self_nonneg z.a
  have hb := mul_self_nonneg z.b
  have hc := mul_self_nonneg z.c
  have e := small (x:=z.d) (by omega)
  omega

private theorem forced (x z : Vec) (hx : B x x = 4) (hz : B z z = 7)
    (h : B x z = -2) : x.a = 0 ∧ x.b = 0 ∧ x.c = 0 ∧ x.d ≠ 0 := by
  have u := lastUnit z hz
  unfold B at hx hz h
  have ha := mul_self_nonneg x.a
  have hb := mul_self_nonneg x.b
  have hc := mul_self_nonneg x.c
  have e := small (x:=x.d) (by omega)
  have hd : x.d ≠ 0 := by
    intro h0
    rw [h0] at hx h
    apply impossibleSeven (x.a-z.a) (x.b-z.b) (x.c-z.c)
    nlinarith
  have nz : x.d*x.d ≠ 0 := mul_ne_zero hd hd
  have sq0 : ∀ t : ℤ, t*t = 0 → t = 0 := by
    intro t ht
    exact (Int.mul_eq_zero.mp ht).elim id id
  exact ⟨sq0 _ (by omega), sq0 _ (by omega), sq0 _ (by omega), hd⟩

theorem nonembedding (x y z : Vec)
    (hx : B x x = 4) (hy : B y y = 4) (hz : B z z = 7)
    (hxy : B x y = 0) (hxz : B x z = -2) (hyz : B y z = -2) : False := by
  obtain ⟨ha,hb,hc,hd⟩ := forced x z hx hz hxz
  have hd' := (forced y z hy hz hyz).2.2.2
  apply mul_ne_zero hd hd'
  simpa [B,ha,hb,hc] using hxy

def Fits (xx yy zz xy xz yz : ℤ) : Prop :=
  ∃ x y z : Seven, paired x ∧ paired y ∧ paired z ∧
    D x x = xx ∧ D y y = yy ∧ D z z = zz ∧
    D x y = xy ∧ D x z = xz ∧ D y z = yz

theorem noFit : ¬ Fits 4 4 7 0 (-2) (-2) := by
  rintro ⟨x,y,z,hx,hy,hz,a,b,c,d,e,f⟩
  exact nonembedding (take4 x) (take4 y) (take4 z)
    ((compress hx hx).trans a) ((compress hy hy).trans b)
    ((compress hz hz).trans c) ((compress hx hy).trans d)
    ((compress hx hz).trans e) ((compress hy hz).trans f)

#print axioms noFit

/- Finite PD checks. Every strand visit is named by its initial incoming edge. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

structure Row where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

def pd : List Row := [
  ⟨6,1,7,2⟩, ⟨12,4,13,3⟩, ⟨14,8,15,7⟩, ⟨16,10,17,9⟩,
  ⟨8,16,9,15⟩, ⟨22,17,19,18⟩, ⟨20,12,21,11⟩, ⟨10,20,11,19⟩,
  ⟨18,21,5,22⟩, ⟨2,5,3,6⟩, ⟨4,14,1,13⟩]

def initial : List (List ℕ) := [List.range' 1 4, List.range' 5 14, List.range' 19 4]
def white : List (List ℕ) :=
  [[6,1,13,3], [19,18,21,11], [7,2,5,22,17,9,15], [12,4,14,8,16,10,20]]
def black : List (List ℕ) :=
  [[1,7,14], [2,6], [4,13], [3,12,21,5], [8,15], [10,17,19], [9,16], [18,22], [11,20]]

def cyclic {α : Type} (l : List α) := l.zip (l.drop 1 ++ l.take 1)
def follows := initial.flatMap cyclic

def Row.pos (r : Row) : Bool := follows.contains (r.d,r.b)
def Row.top (r : Row) : ℕ := if r.pos then r.d else r.b
def Row.strands (r : Row) : List (ℕ × ℕ) :=
  [(r.a,r.c), if r.pos then (r.d,r.b) else (r.b,r.d)]

def covers (xs : List ℕ) : Bool :=
  xs.length == 22 && (List.range' 1 22).all xs.contains

def partitionOK (ls : List (List ℕ)) : Bool :=
  ls.all (!·.isEmpty) && covers ls.flatten

def checkPD : Bool :=
  partitionOK initial &&
  pd.all (fun r => (r.pos != follows.contains (r.b,r.d)) &&
    r.strands.all (fun e => follows.contains e)) &&
  covers (pd.flatMap Row.strands |>.map Prod.fst) &&
  covers (pd.flatMap fun r => [r.a,r.c]) &&
  covers (pd.flatMap fun r => [r.b,r.d])

def hitsBoth (i j : List ℕ) : Bool :=
  pd.any (fun r => (i.contains r.a && j.contains r.top) ||
                   (j.contains r.a && i.contains r.top))

-- Three components joined in a chain in the projection.
def connectedPD : Bool :=
  match initial with
  | [i,j,k] => hitsBoth i j && hitsBoth j k
  | _ => false

def checkRegions : Bool :=
  partitionOK white && partitionOK black &&
  pd.all (fun r =>
    (white.flatMap cyclic).contains (r.a,r.b) &&
    (white.flatMap cyclic).contains (r.c,r.d) &&
    (black.flatMap cyclic).contains (r.b,r.c) &&
    (black.flatMap cyclic).contains (r.d,r.a) &&
    !(white.any (fun w => w.contains r.a && w.contains r.c)) &&
    !(black.any (fun w => w.contains r.b && w.contains r.d))) &&
  white.length + black.length == pd.length + 2

def positives : List ℕ :=
  (pd.zipIdx 1).filterMap fun (r,i) => if r.pos then some i else none

def incidence (i : ℕ) (r : Row) : ℤ :=
  let f := white[i]?.getD []
  (if f.contains r.a then 1 else 0) - (if f.contains r.c then 1 else 0)

def G (i j : ℕ) : ℤ := (pd.map fun r => incidence i r * incidence j r).sum
def rankG : ℕ := white.length - 1
def sigma : ℤ := (rankG : ℤ) - (positives.length : ℤ)

def matrix : List (List ℤ) :=
  (List.range rankG).map fun i => (List.range rankG).map (G i)

def minors : List ℤ :=
  let a := G 0 0
  let b := G 0 1
  let c := G 0 2
  let d := G 1 1
  let e := G 1 2
  let f := G 2 2
  [a, a*d-b*b, a*d*f + 2*b*c*e - a*e*e - d*c*c - f*b*b]

theorem diagram : checkPD = true ∧ connectedPD = true ∧ checkRegions = true ∧
    positives = [2,3,4,5,7,8,11] ∧ initial.length = 3 ∧ rankG = 3 ∧
    matrix = [[4,0,-2],[0,4,-2],[-2,-2,7]] ∧ minors = [4,16,80] ∧
    sigma = -4 := by decide +kernel

theorem latticeFromPD : ¬ Fits (G 0 0) (G 1 1) (G 2 2) (G 0 1) (G 0 2) (G 1 2) := by
  have e : G 0 0 = 4 ∧ G 1 1 = 4 ∧ G 2 2 = 7 ∧ G 0 1 = 0 ∧
      G 0 2 = -2 ∧ G 1 2 = -2 := by decide +kernel
  obtain ⟨a,b,c,d,f,g⟩ := e
  rw [a,b,c,d,f,g]
  exact noFit

#print axioms diagram
#print axioms latticeFromPD

/- Movie replay using cyclic words. A side (x,y) starts at signed dart x
   and arrives at signed dart y. Positive means incoming. -/
abbrev Side := ℤ × ℤ
abbrev State := List (List ℕ)
def changes : List ℕ := [1,2,3,4]

def corners (r : Row) : List Side :=
  let x : ℤ := r.a
  let y : ℤ := if r.pos then -(r.top : ℤ) else r.top
  cyclic [x,y,-x,-y]

def vertex (x : ℕ) : ℕ :=
  ((pd.zipIdx 1).find? fun (r,_) => r.a == x || r.top == x).map Prod.snd |>.getD 0

def high (x : ℕ) : Bool :=
  (pd.any (fun r => r.top == x)) != changes.contains (vertex x)

def heights (s : Side) : ℕ := (high s.1.natAbs).toNat + (high s.2.natAbs).toNat

def along (w : State) (s : Side) : Bool :=
  let edges := w.flatMap cyclic
  let (x,y) := s
  (x < 0 && 0 < y && edges.contains (x.natAbs,y.natAbs)) ||
  (y < 0 && 0 < x && edges.contains (y.natAbs,x.natAbs))

-- Before each move b is live. Each other live component meets it.
def liveConnected : State → Bool
  | [a,b,c] => !b.isEmpty && (a.isEmpty || hitsBoth a b) && (c.isEmpty || hitsBoth c b)
  | _ => false

def legal (w : State) (face : List Side) : Bool :=
  let vs := face.map (fun s => vertex s.1.natAbs)
  let endpoints := face.flatMap fun s => [s.1.natAbs, s.2.natAbs]
  let h := face.map heights
  liveConnected w && face.all (along w) &&
    (cyclic face).all (fun (s,t) => (pd.flatMap corners).contains (s.2,t.1)) &&
    !vs.contains 0 && decide vs.Nodup && decide endpoints.Nodup &&
    (match face.length with
      | 1 => h == [1]
      | 2 => h.contains 0 && h.contains 2
      | 3 => h.contains 0 && h.contains 1 && h.contains 2
      | _ => false)

def applyMove (w : State) (face : List Side) : State :=
  let pairs := face.map (fun s => (s.1.natAbs,s.2.natAbs))
  if face.length == 3 then
    w.map fun l => l.map fun x => pairs.foldl (fun v (a,b) =>
      if v == a then b else if v == b then a else v) x
  else
    w.map (fun l => l.filter (fun x => !pairs.any (fun (a,b) => x == a || x == b)))

def replay (w : State) : List (List Side) → Bool
  | [] => w == [[],[],[]]
  | face::rest => legal w face && replay (applyMove w face) rest

def movie : List (List Side) := [
  [(2,-1),(6,-5)],
  [(4,-3),(-12,13)],
  [(8,-7),(-14,15)],
  [(-9,10),(-19,20),(-11,16)],
  [(-9,16)],
  [(-11,17),(-22,20)],
  [(-18,10),(-19,21)] ]

def movieOK : Bool :=
  decide changes.Nodup && changes.all (fun n => 1 ≤ n && n ≤ pd.length) &&
  replay initial movie

theorem upper : movieOK = true ∧ changes.length = 4 := by decide +kernel
#print axioms upper

/- Abstract transfer. The hypotheses below are applications of the cited
   topology and the geometric interpretation of the validated movie. -/
def diagramOK : Bool := checkPD && connectedPD && checkRegions

theorem endpoints (c u : ℕ)
    (traceBound : c ≤ u)
    (movieBound : movieOK = true → u ≤ changes.length)
    (signatureBound : diagramOK = true →
      -(sigma : ℤ) + initial.length - 1 ≤ 2 * (c : ℤ))
    (mp : diagramOK = true → sigma ≤ 0 →
      2 * (c : ℤ) = -sigma + initial.length - 1 →
      c = 3 → (rankG : ℤ) - sigma = 7 →
      Fits (G 0 0) (G 1 1) (G 2 2) (G 0 1) (G 0 2) (G 1 2)) :
    c = 4 ∧ u = 4 := by
  obtain ⟨h,k,r,_,components,rk,_,_,sig⟩ := diagram
  have ok : diagramOK = true := by simp [diagramOK,h,k,r]
  have b := signatureBound ok
  have t := movieBound upper.1
  have len := upper.2
  have ne : c ≠ 3 := by
    intro e
    apply latticeFromPD
    exact mp ok (by omega) (by omega) e (by omega)
  omega

#print axioms endpoints

/- Alternate obstruction. Compute the signed passages of B under A and C,
   and the XY coefficient by summing all ordered A,C pairs. -/

def mixed (i j : List ℕ) : List ℤ :=
  (pd.zipIdx 1).filterMap fun (r,k) =>
    if (i.contains r.a && j.contains r.top) || (j.contains r.a && i.contains r.top)
    then some (if r.pos then (k : ℤ) else -(k : ℤ)) else none

def middle : List ℕ := initial[1]?.getD []

def passages : List (ℕ × ℤ) :=
  middle.filterMap fun visit =>
    ((pd.zipIdx 1).find? (fun (r,_) => r.a == visit && !middle.contains r.top)).map
      fun (r,k) =>
        let i : ℤ := if (initial[0]?.getD []).contains r.top then 1 else 2
        (k,if r.pos then i else -i)

def coeffXY : List ℤ → ℤ
  | [] => 0
  | x::xs =>
    (if x.natAbs == 1 then x * ((xs.filter (fun y => y.natAbs == 2)).map Int.sign).sum
     else 0) + coeffXY xs

theorem milnorData :
    pd.all (fun r => middle.contains r.a || middle.contains r.top) = true ∧
    mixed (initial[0]?.getD []) middle = [-1,2,-10,11] ∧
    mixed middle (initial[2]?.getD []) = [-6,7,8,-9] ∧
    passages.map Prod.fst = [1,8,2,9] ∧
    passages.map Prod.snd = [-1,2,1,-2] ∧
    (coeffXY (passages.map Prod.snd)).natAbs = 1 := by decide +kernel

#print axioms milnorData
end L496
