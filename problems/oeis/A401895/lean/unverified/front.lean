import Mathlib

namespace A401895.Prefix

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ab3c0e38b9ca5763f4f08210db83dd76c86b73a5/reductions/oeis-a401895.R1.H3.R1.lean#L31 (via LTS Wiki)
lemma ends (s : List ℕ) (small : ∀ x ∈ s, x < 10) (k : ℕ) (hk : k ≤ s.length) :
    let a := Nat.ofDigits 10 (s.take k)
    let A := Nat.ofDigits 10 (s.take k).reverse
    let P := 10 ^ (s.length - k)
    Nat.ofDigits 10 s ≡ a [MOD 10^k] ∧
      A * P ≤ Nat.ofDigits 10 s.reverse ∧ Nat.ofDigits 10 s.reverse < (A+1)*P := by
  dsimp only
  let u := s.take k
  let v := s.drop k
  have hu : u.length = k := List.length_take_of_le hk
  have hv : v.length = s.length - k := List.length_drop
  have split : s = u ++ v := (List.take_append_drop k s).symm
  have forward := congrArg (Nat.ofDigits (10 : ℕ)) split
  rw [Nat.ofDigits_append, hu] at forward
  have backward := congrArg (fun w : List ℕ => Nat.ofDigits 10 w.reverse) split
  rw [List.reverse_append, Nat.ofDigits_append, List.length_reverse, hv] at backward
  have tail := Nat.ofDigits_lt_base_pow_length (b := 10) (l := v.reverse) (by decide)
    (fun x hx => small x (List.mem_of_mem_drop (List.mem_reverse.mp hx)))
  rw [List.length_reverse, hv] at tail
  constructor
  · change Nat.ofDigits 10 s % 10^k = Nat.ofDigits 10 u % 10^k
    rw [forward, Nat.add_mul_mod_self_left]
  · change Nat.ofDigits 10 u.reverse * _ ≤ _ ∧ _ < (Nat.ofDigits 10 u.reverse + 1) * _
    rw [backward, Nat.add_mul, one_mul, Nat.mul_comm (Nat.ofDigits 10 u.reverse)]
    omega


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ab3c0e38b9ca5763f4f08210db83dd76c86b73a5/reductions/oeis-a401895.R1.H3.R1.lean#L57 (via LTS Wiki)
lemma prefix_tests (B P x y u v a b : ℕ) (hp : 0 < P) (eqn : 3*x*y+2 = 2*(B*P)^2)
    (hx : u*P ≤ x) (hx' : x < (u+1)*P) (hy : v*P ≤ y) (hy' : y < (v+1)*P)
    (ha : y ≡ a [MOD B]) (hb : x ≡ b [MOD B]) :
    3*u*v < 2*B^2 ∧ 2*B^2 ≤ 3*(u+1)*(v+1) ∧ (3*a*b+2) % B = 0 := by
  have h₁ := Nat.mul_le_mul hx hy
  have h₂ := Nat.mul_lt_mul_of_lt_of_lt hx' hy'
  have lower : (3*u*v)*P^2 < (2*B^2)*P^2 := by nlinarith only [h₁, eqn]
  have upper : (2*B^2)*P^2 ≤ (3*(u+1)*(v+1))*P^2 := by nlinarith only [h₂, eqn]
  refine ⟨Nat.lt_of_mul_lt_mul_right lower, Nat.le_of_mul_le_mul_right upper (by positivity : 0 < P^2), ?_⟩
  have hc : 3*x*y+2 ≡ 3*a*b+2 [MOD B] := by
    simpa only [Nat.mul_right_comm 3 y x] using (((ha.mul_left 3).mul hb).add_right 2)
  rw [eqn] at hc
  apply Nat.mod_eq_zero_of_dvd
  apply Nat.modEq_zero_iff_dvd.mp
  apply hc.symm.trans
  apply Nat.modEq_zero_iff_dvd.mpr
  exact dvd_mul_of_dvd_right ((dvd_mul_right B P).trans (dvd_pow_self _ (by decide : 2 ≠ 0))) 2


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ab3c0e38b9ca5763f4f08210db83dd76c86b73a5/reductions/oeis-a401895.R1.H3.R1.lean#L75 (via LTS Wiki)
lemma prefix_extend (s : List ℕ) (k : ℕ) (hk : k < s.length) :
    Nat.ofDigits 10 (s.take (k+1)).reverse = 10*Nat.ofDigits 10 (s.take k).reverse + s[k] ∧
    Nat.ofDigits 10 (s.take (k+1)) = Nat.ofDigits 10 (s.take k) + 10^k*s[k] := by
  rw [List.take_succ_eq_append_getElem hk, List.reverse_append]
  constructor
  · simp [Nat.ofDigits_cons, Nat.add_comm]
  · rw [Nat.ofDigits_append, List.length_take_of_le hk.le, Nat.ofDigits_singleton]


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ab3c0e38b9ca5763f4f08210db83dd76c86b73a5/reductions/oeis-a401895.R1.H3.R1.lean#L101 (via LTS Wiki)
lemma forced_digit {B a b c d : ℕ} (hB : 0 < B) (h10 : 10 ∣ B)
    (ha : a % 10 = 7) (hb : b % 10 = 8) (hd : d < 10)
    (fine : (3*(a+B*c)*(b+B*d)+2) % (10*B) = 0) :
    d = (9*((3*a*b+2)/B+4*c)) % 10 := by
  let t := (3*a*b+2)/B
  have fine' : 10*B ∣ 3*(a+B*c)*(b+B*d)+2 := Nat.dvd_of_mod_eq_zero fine
  have expand : 3*(a+B*c)*(b+B*d)+2 =
      (3*a*b+2) + B*(3*b*c+3*a*d+3*B*c*d) := by ring
  rw [expand] at fine'
  have coarse : B ∣ 3*a*b+2 :=
    (Nat.dvd_add_iff_left (dvd_mul_right B _)).mpr ((dvd_mul_left B 10).trans fine')
  have ht : B*t = 3*a*b+2 := Nat.mul_div_cancel' coarse
  have hsum : 10 ∣ t+3*b*c+3*a*d+3*B*c*d := by
    apply Nat.dvd_of_mul_dvd_mul_left hB
    convert fine' using 1
    · ring
    · rw [← ht]; ring
  obtain ⟨w, hw⟩ := h10
  let i := a/10
  let j := b/10
  have hai : a = 10*i+7 := by dsimp [i]; omega
  have hbj : b = 10*j+8 := by dsimp [j]; omega
  have split : t+3*b*c+3*a*d+3*B*c*d =
      t+4*c+d+10*(3*j*c+2*c+3*i*d+2*d+3*w*c*d) := by rw [hai,hbj,hw]; ring
  rw [split] at hsum
  change d = 9*(t+4*c)%10
  omega


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ab3c0e38b9ca5763f4f08210db83dd76c86b73a5/reductions/oeis-a401895.R1.H3.R1.lean#L129 (via LTS Wiki)
lemma first_digit {s : List ℕ} {d : ℕ} (small : ∀ z ∈ s, z < 10)
    (hd : 0 < d) (he : Nat.ofDigits 10 s % 10 = d) : s.take 1 = [d] := by
  cases s with
  | nil => simp at he; omega
  | cons c t =>
    have hc := small c (by simp)
    rw [Nat.ofDigits_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc] at he
    simp [he]



structure Edge where
  u : ℕ
  v : ℕ
  a : ℕ
  b : ℕ
deriving DecidableEq, Repr

def edge (s : List ℕ) (k : ℕ) : Edge :=
  ⟨Nat.ofDigits 10 (s.take k).reverse, Nat.ofDigits 10 (s.reverse.take k).reverse,
   Nat.ofDigits 10 (s.take k), Nat.ofDigits 10 (s.reverse.take k)⟩

def next (q : ℕ) (p : Edge) : List Edge :=
  let cap := 2*(10*q)^2
  let carry := (3*p.a*p.b+2)/q
  (List.range 10).filterMap fun c =>
    let d := 9*(carry+4*c)%10
    let u := 10*p.u+c
    let v := 10*p.v+d
    if 3*u*v < cap && cap ≤ 3*(u+1)*(v+1) then
      some ⟨u,v,p.a+q*c,p.b+q*d⟩ else none

theorem edge_ok {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    (k : ℕ) (hk : k ≤ s.length) :
    let p := edge s k
    3*p.u*p.v < 2*(10^k)^2 ∧ 2*(10^k)^2 ≤ 3*(p.u+1)*(p.v+1) ∧
      (3*p.a*p.b+2)%(10^k) = 0 := by
  obtain ⟨ha,hu,hu'⟩ := ends s small k hk
  have back := ends s.reverse (fun d hd => small d (List.mem_reverse.mp hd)) k (by simpa using hk)
  simp only [List.reverse_reverse, List.length_reverse] at back
  obtain ⟨hb,hv,hv'⟩ := back
  apply prefix_tests (10^k) (10^(s.length-k)) _ _ _ _ _ _ (by positivity) _ hu hu' hv hv' ha hb
  rwa [← pow_add, Nat.add_sub_of_le hk, ← pow_mul, Nat.mul_comm s.length 2]

theorem edge_mem_next {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    {k : ℕ} (positive : 0 < k) (hk : k < s.length) :
    edge s (k+1) ∈ next (10^k) (edge s k) := by
  have hkr : k < s.reverse.length := by simpa using hk
  let c := s[k]
  let d := s.reverse[k]
  let q := 10^k
  let p := edge s k
  have hc : c < 10 := small c (List.getElem_mem ..)
  have hd : d < 10 := small d (List.mem_reverse.mp (List.getElem_mem ..))
  have extn : edge s (k+1) = ⟨10*p.u+c,10*p.v+d,p.a+q*c,p.b+q*d⟩ := by
    obtain ⟨h₁,h₂⟩ := prefix_extend s k hk
    obtain ⟨h₃,h₄⟩ := prefix_extend s.reverse k hkr
    simp [edge, p, q, c, d, h₁, h₂, h₃, h₄]
  have valid := edge_ok small product (k+1) hk
  rw [extn] at valid
  simp only [pow_succ' (10 : ℕ) k] at valid
  have dq : 10 ∣ q := dvd_pow_self _ positive.ne'
  have a7 : p.a % 10 = 7 := Eq.trans ((ends s small k hk.le).1.of_dvd dq).symm h7
  have b8 : p.b % 10 = 8 :=
    Eq.trans ((ends s.reverse (fun z hz => small z (List.mem_reverse.mp hz)) k hkr.le).1.of_dvd dq).symm h8
  have forced := forced_digit (by positivity : 0 < (10:ℕ)^k) dq a7 b8 hd valid.2.2
  rw [extn]
  apply List.mem_filterMap.mpr
  refine ⟨c, List.mem_range.mpr hc, ?_⟩
  change (if decide (3*(10*p.u+c)*(10*p.v+_) < _) && decide (_ ≤ 3*(10*p.u+c+1)*(10*p.v+_+1))
    then some _ else none) = some _
  rw [← forced]
  simp only [valid.1, valid.2.1, decide_true, Bool.and_self, if_true]
  rfl


def seed : Edge := ⟨7,8,7,8⟩

def frontier : ℕ → List Edge
  | 0 => [seed]
  | j+1 => (frontier j).flatMap (next (10^(j+1)))

theorem edge_mem {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length)) :
    ∀ j, j+1 ≤ s.length → edge s (j+1) ∈ frontier j := by
  intro j
  induction j with
  | zero =>
    intro _
    have x := first_digit small (by decide) h7
    have y := first_digit (fun d hd => small d (List.mem_reverse.mp hd)) (by decide) h8
    simp [frontier, seed, edge, x, y]
  | succ j ih =>
    intro hj
    exact List.mem_flatMap.mpr ⟨_, ih (by omega), edge_mem_next small h7 h8 product (by omega) hj⟩

def terminal (q : ℕ) (p : Edge) : Bool :=
  p.u == p.b && 3*p.u*p.v+2 == 2*q^2

/-- This test also detects a solution whose width ends inside the search. -/
def alive : ℕ → ℕ → Edge → Bool
  | 0, _, _ => true
  | fuel+1, q, p => terminal q p || (next q p).any (alive fuel (10*q))

theorem alive_of_solution {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    (fuel k : ℕ) (hk : 0 < k) (len : k ≤ s.length) :
    alive fuel (10^k) (edge s k) = true := by
  induction fuel generalizing k with
  | zero => rfl
  | succ f ih =>
    simp only [alive, Bool.or_eq_true]
    rcases len.eq_or_lt with eq | lt
    · left
      subst k
      have tk : s.reverse.take s.length = s.reverse := List.take_of_length_le (by simp)
      simp only [terminal, edge, List.take_length, tk,
        List.reverse_reverse, beq_self_eq_true, Bool.true_and, beq_iff_eq]
      simpa only [List.length_reverse, ← pow_mul, mul_comm s.length 2] using product
    · right
      apply List.any_eq_true.mpr
      refine ⟨_, edge_mem_next small h7 h8 product hk lt, ?_⟩
      simpa only [pow_succ' (10 : ℕ)] using ih (k+1) (by omega) lt

def pureBlocks : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | r+1, u, v =>
    ((u%1000000 == 0 || u%1000000 == 777000) &&
     (v%1000000 == 0 || v%1000000 == 858000)) &&
      pureBlocks r (u/1000000) (v/1000000)

/-- A finite certificate can be used at any longer input width. -/
theorem pure_of_certificate {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    (j r fuel : ℕ) (len : j+1 ≤ s.length)
    (cert : ∀ p ∈ frontier j, pureBlocks r p.u p.v = false →
      alive fuel (10^(j+1)) p = false) :
    pureBlocks r (edge s (j+1)).u (edge s (j+1)).v = true := by
  cases h : pureBlocks r (edge s (j+1)).u (edge s (j+1)).v with
  | true => rfl
  | false =>
    have no := cert _ (edge_mem small h7 h8 product j len) h
    exact Bool.noConfusion (no.symm.trans (alive_of_solution small h7 h8 product fuel _ (by omega) len))


structure Frame where
  depth : ℕ
  edges : List Edge
deriving DecidableEq, Repr

def advance (f : Frame) : Option Frame :=
  let q := 10^f.depth
  if f.edges.any (terminal q) then none
  else some ⟨f.depth+1,f.edges.flatMap (next q)⟩

def runSteps : ℕ → Option Frame → Option Frame
  | 0, f => f
  | n+1, f => runSteps n (f.bind advance)

theorem runSteps_add (a b : ℕ) (f : Option Frame) :
    runSteps (a+b) f = runSteps b (runSteps a f) := by
  induction a generalizing f with
  | zero => simp [runSteps]
  | succ a ih => rw [Nat.succ_add, runSteps, runSteps, ih]

def badFrame (j r : ℕ) : Frame :=
  ⟨j+1,(frontier j).filter fun p => !(pureBlocks r p.u p.v)⟩

theorem pure_of_run {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    (j r fuel k : ℕ) (len : j+1 ≤ s.length)
    (check : runSteps fuel (some (badFrame j r)) = some ⟨k, []⟩) :
    pureBlocks r (edge s (j+1)).u (edge s (j+1)).v = true := by
  let valid (g : Option Frame) := ∀ f, g = some f →
    0 < f.depth ∧ f.depth ≤ s.length ∧ edge s f.depth ∈ f.edges
  have step {g} (h : valid g) : valid (g.bind advance) := by
    intro t ht
    cases g with
    | none => simp at ht
    | some f =>
      obtain ⟨pos, le, mem⟩ := h f rfl
      simp only [Option.bind_some, advance] at ht
      split at ht
      · contradiction
      · rename_i miss
        cases ht
        have lt : f.depth < s.length := by
          by_contra hn
          have eq : f.depth = s.length := by omega
          have end_hit : terminal (10^f.depth) (edge s f.depth) = true := by
            rw [eq]
            have tk : s.reverse.take s.length = s.reverse := List.take_of_length_le (by simp)
            simp only [terminal, edge, List.take_length, tk, List.reverse_reverse,
              beq_self_eq_true, Bool.true_and, beq_iff_eq]
            simpa only [← pow_mul, Nat.mul_comm s.length 2] using product
          exact miss (List.any_eq_true.mpr ⟨_,mem,end_hit⟩)
        exact ⟨by simp, lt, List.mem_flatMap.mpr
          ⟨_, mem, edge_mem_next small h7 h8 product pos lt⟩⟩
  have many (n) {g} (h : valid g) : valid (runSteps n g) := by
    induction n generalizing g with
    | zero => exact h
    | succ n ih => exact ih (step h)
  by_contra! hn
  have start : valid (some (badFrame j r)) := by
    intro f eq
    cases eq
    exact ⟨by simp [badFrame], len, List.mem_filter.mpr
      ⟨edge_mem small h7 h8 product j len, by simpa [badFrame] using hn⟩⟩
  have last := many fuel start _ check
  exact List.not_mem_nil last.2.2

end A401895.Prefix
