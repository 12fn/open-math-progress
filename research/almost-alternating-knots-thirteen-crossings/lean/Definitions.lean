import Init
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

abbrev Word := List Nat
abbrev PD := List (List Nat)

def opp (a : Nat) := a / 4 * 4 + (a + 2) % 4
def prev (a : Nat) := a / 4 * 4 + (a + 3) % 4

def get (w : Word) (i : Nat) := w[i % w.length]?.getD 0

def turns (w : Word) (i : Nat) :=
  (get w i, opp (get w (i+1)))

def fits (w : Word) (pd : PD) : Bool :=
  w.length == 2 * pd.length && (List.range w.length).all fun i =>
    let a := get w i
    let r := pd[a/4]?.getD []
    r.length == 4 && get r (opp a % 4) == i+1 &&
      get r (a%4) == (i+1)%w.length+1

def valid (w : Word) : Bool :=
  let n := w.length
  n > 0 && n%2 == 0 &&
  (List.range n).all fun i =>
    let x := 4 * (i/2) + i%2
    w.contains x || w.contains (opp x)

def side (w : Word) (i a b : Nat) : Bool :=
  let (x,y) := turns w i
  (x == a && y == prev b) || (y == a && x == prev b)

def r3 (w z : Word) (a b c i j k offset : Nat) : Bool :=
  a/4 != b/4 && b/4 != c/4 && c/4 != a/4 &&
  (a%2 != b%2 || b%2 != c%2) &&
  side w i a b && side w j b c && side w k c a &&
  w.length == z.length && valid z &&
  (List.range w.length).all fun t =>
    let f := [i,j,k]
    let u := if f.contains t then t+1 else
      if f.contains ((t+w.length-1)%w.length) then t+w.length-1 else t
    get w u == get z (t+offset)

def curl (w z : Word) (i : Nat) : Bool :=
  z.length == w.length+2 && valid z &&
  get z i / 4 == w.length / 2 && get z (i+1) / 4 == w.length / 2 &&
  z.filter (fun a => a/4 != w.length/2) == w

def alt (w : Word) (v : Nat) : Bool :=
  (List.range w.length).all fun i =>
    let a := get w i
    (a%2 + (if a/4 == v then 1 else 0)) % 2 == i%2

def smooth (pd : PD) (b : Nat) : List (Nat × Nat) :=
  pd.flatMap fun r =>
    [(get r b, get r (b+1)), (get r (b+2), get r (b+3))]

def near (xy : Nat × Nat) (s : Word) : Bool :=
  (List.range s.length).any fun i =>
    let a := get s i
    let b := get s (i+1)
    (a == xy.1 && b == xy.2) || (a == xy.2 && b == xy.1)

def state (pd : PD) (b : Nat) (cycles : List Word) (size : Nat) : Bool :=
  size == cycles.length &&
  cycles.flatten.length == 2 * pd.length &&
  (List.range (2*pd.length)).all (fun x => cycles.flatten.contains (x+1)) &&
  cycles.all (fun s => s.length >= 2) &&
  (smooth pd b).all (fun xy => cycles.any fun s => near xy s) &&
  cycles.all (fun s => (List.range s.length).all fun i =>
    (smooth pd b).any (fun xy =>
      (xy.1 == get s i && xy.2 == get s (i+1)) ||
      (xy.2 == get s i && xy.1 == get s (i+1))))

-- Each directed port is paired with the index of the arc used in that direction.
def sphere (w : Word) (faces : List (List (Nat × Nat))) : Bool :=
  let ports := faces.flatten.map Prod.fst
  faces.length == w.length / 2 + 2 &&
  ports.length == w.length * 2 &&
  (List.range (w.length * 2)).all ports.contains &&
  faces.all (fun s =>
    !s.isEmpty && (List.range s.length).all fun i =>
      let a := s[i]?.getD (0,0)
      let b := s[(i+1)%s.length]?.getD (0,0)
      side w a.2 a.1 b.1)
