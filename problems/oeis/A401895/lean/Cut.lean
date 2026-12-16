import front
namespace A401895.Prefix

/-- A certificate consists of a narrow family of lines and one integer
strictly bracketing the square root on each line. -/
structure Cut where
  d : ℤ
  e : ℤ
  m : ℤ
  c : ℤ
  first : ℤ
  roots : List ℤ
deriving Repr, DecidableEq

def noSq (V r : ℤ) : Bool := decide (V < 0 ∨ (0 ≤ r ∧ r*r < V ∧ V < (r+1)*(r+1)))

theorem noSq_sound {V r : ℤ} (test : noSq V r = true) (z : ℤ) : z*z ≠ V := by
  obtain neg | ⟨rp,lo,hi⟩ := of_decide_eq_true test
  · nlinarith [sq_nonneg z]
  · intro eq
    have h : |z| ≤ r ∨ r+1 ≤ |z| := by omega
    have abs : |z| * |z| = V := by simpa only [←abs_mul,abs_of_nonneg (mul_self_nonneg z)] using eq
    rcases h with lt | gt
    · have := mul_self_le_mul_self (abs_nonneg z) lt
      nlinarith only [this,abs,lo]
    · have := mul_self_le_mul_self (show 0 ≤ r+1 by omega) gt
      nlinarith only [this,abs,hi]

def rejectLines (D : ℤ → ℤ) (j : ℤ) : List ℤ → Bool
  | [] => true
  | r::s => noSq (D j) r && rejectLines D (j+1) s

theorem rejectLines_sound {D : ℤ → ℤ} {j n : ℤ} {rs : List ℤ}
    (test : rejectLines D j rs = true) (lo : j ≤ n) (hi : n < j+rs.length) (z : ℤ) :
    z*z ≠ D n := by
  induction rs generalizing j with
  | nil => simp at hi; omega
  | cons r s ih =>
    obtain ⟨f,t⟩ := Bool.and_eq_true_iff.mp test
    by_cases eq : n=j
    · subst n; exact noSq_sound f z
    · apply ih t (by omega)
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hi
      omega

def cutCheck (q : ℤ) (p : Edge) (w : Cut) : Bool :=
  let A : ℤ := p.v
  let B : ℤ := p.u
  let X : ℤ := p.a
  let Y : ℤ := p.b
  let E := (3*X*Y+2)/q
  let F := 2*q^2-3*A*B
  let L := F*q-3*(q+A+B)
  let H := F*q
  let G := -3*(B*w.d+A*w.e)
  let lower := min (w.d*L) (w.d*H) + min 0 (G*q) - 3*A*w.c
  let upper := max (w.d*L) (w.d*H) + max 0 (G*q) - 3*A*w.c
  let discr j := (w.c*q+q^2*j+w.d*(B*q^2+Y)-w.e*(A*q^2+X))^2 +
    4*w.d*w.e*(2*(q^6-1)/3)
  decide (0 < A ∧ E*q = 3*X*Y+2 ∧ w.d ≡ 3*X*w.m [ZMOD q] ∧
    -w.e ≡ 3*Y*w.m [ZMOD q] ∧ w.c ≡ -E*w.m [ZMOD q] ∧
    3*A*q*(w.first-1) < lower ∧ upper < 3*A*q*(w.first+w.roots.length)) &&
      rejectLines discr w.first w.roots

private theorem coeff_interval {a u l h : ℤ} (left : l ≤ u) (right : u ≤ h) :
    min (a*l) (a*h) ≤ a*u ∧ a*u ≤ max (a*l) (a*h) := by
  rcases le_total 0 a with pos | neg
  · exact ⟨(min_le_left ..).trans (mul_le_mul_of_nonneg_left left pos),
      (mul_le_mul_of_nonneg_left right pos).trans (le_max_right ..)⟩
  · exact ⟨(min_le_right ..).trans (mul_le_mul_of_nonpos_left right neg),
      (mul_le_mul_of_nonpos_left left neg).trans (le_max_left ..)⟩

theorem cutCheck_sound {q : ℤ} {p : Edge} {w : Cut} (test : cutCheck q p w = true)
    (qp : 0 < q) (u v x y : ℤ)
    (up : 0 ≤ u) (ul : u < q) (vp : 0 ≤ v) (vl : v < q)
    (xx : x = (p.v:ℤ)*q^2+u*q+p.a) (yy : y = (p.u:ℤ)*q^2+v*q+p.b)
    (lo : 3*((p.v:ℤ)*q+u)*(p.u*q+v) < 2*q^4)
    (hi : 2*q^4 ≤ 3*((p.v:ℤ)*q+u+1)*(p.u*q+v+1)) :
    3*x*y+2 ≠ 2*q^6 := by
  intro prod
  let A : ℤ := p.v
  let B : ℤ := p.u
  let X : ℤ := p.a
  let Y : ℤ := p.b
  let E := (3*X*Y+2)/q
  let F := 2*q^2-3*A*B
  let S := 3*(B*u+A*v)
  let G := -3*(B*w.d+A*w.e)
  let D (j : ℤ) := w.c*q+q^2*j+w.d*(B*q^2+Y)-w.e*(A*q^2+X)
  let K := 2*(q^6-1)/3
  change x=A*q^2+u*q+X at xx
  change y=B*q^2+v*q+Y at yy
  change 3*(A*q+u)*(B*q+v) < 2*q^4 at lo
  change 2*q^4 ≤ 3*(A*q+u+1)*(B*q+v+1) at hi
  have kxy : K=x*y := by
    have he : 2*(q^6-1)=3*(x*y) := by linear_combination -prod
    dsimp only [K];rw [he];omega
  obtain ⟨chk,lines⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨Ap,carry,md,me,mc,low,high⟩ := of_decide_eq_true chk
  change 0 < A at Ap
  change E*q=3*X*Y+2 at carry
  change w.d ≡ 3*X*w.m [ZMOD q] at md
  change -w.e ≡ 3*Y*w.m [ZMOD q] at me
  change w.c ≡ -E*w.m [ZMOD q] at mc
  have zero : E+3*X*v+3*Y*u ≡ 0 [ZMOD q] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨3*(A*B*q^2+A*v*q+B*u*q+A*Y+B*X+u*v)-2*q^4,?_⟩
    apply mul_left_cancel₀ qp.ne'
    rw [xx,yy] at prod
    linear_combination -prod-carry
  have congr : w.d*v-w.e*u ≡ w.c [ZMOD q] := by
    calc
      w.d*v-w.e*u = w.d*v+(-w.e)*u := by ring
      _ ≡ (3*X*w.m)*v+(3*Y*w.m)*u [ZMOD q] := (md.mul_right _).add (me.mul_right _)
      _ = (E+3*X*v+3*Y*u)*w.m+(-E*w.m) := by ring
      _ ≡ 0*w.m+(-E*w.m) [ZMOD q] := (zero.mul_right _).add_right _
      _ ≡ w.c [ZMOD q] := by simpa using mc.symm
  obtain ⟨n,hn⟩ := Int.modEq_iff_dvd.mp congr.symm
  have line : w.d*v-w.e*u=w.c+q*n := by omega
  have right : S ≤ F*q := by
    apply le_of_mul_le_mul_left (a:=q) _ qp
    dsimp only [S,F]
    nlinarith only [lo,mul_nonneg up vp]
  have left : F*q-3*(q+A+B) ≤ S := by
    apply le_of_mul_le_mul_left (a:=q) _ qp
    have bnd := mul_le_mul (show u+1 ≤ q by omega) (show v+1 ≤ q by omega)
      (by omega : 0 ≤ v+1) qp.le
    dsimp only [S,F]
    nlinarith only [hi,bnd]
  have hS := coeff_interval (a:=w.d) left right
  have hU := coeff_interval (a:=G) up ul.le
  simp only [mul_zero] at hU
  have form : w.d*S+G*u-3*A*w.c = 3*A*q*n := by
    dsimp only [S,G]
    linear_combination 3*A*line
  change 3*A*q*(w.first-1) < min (w.d*_) (w.d*_) + min 0 (G*q) - 3*A*w.c at low
  change max (w.d*_) (w.d*_) + max 0 (G*q) - 3*A*w.c < 3*A*q*(w.first+w.roots.length) at high
  change 3*A*q*(w.first-1) < min (w.d*(F*q-3*(q+A+B))) (w.d*(F*q)) + min 0 (G*q) - 3*A*w.c at low
  change max (w.d*(F*q-3*(q+A+B))) (w.d*(F*q)) + max 0 (G*q) - 3*A*w.c < 3*A*q*(w.first+w.roots.length) at high
  have lower : w.first-1 < n := by
    apply lt_of_mul_lt_mul_left (a:=3*A*q) _ (by positivity)
    linarith only [hS.1,hU.1,low,form]
  have upper : n < w.first+w.roots.length := by
    apply lt_of_mul_lt_mul_left (a:=3*A*q) _ (by positivity)
    linarith only [hS.2,hU.2,high,form]
  have fn : D n=w.d*y-w.e*x := by
    dsimp only [D];rw [xx,yy];linear_combination -q*line
  have reject := rejectLines_sound lines (n:=n) (by omega) upper (w.d*y+w.e*x)
  apply reject
  change (w.d*y+w.e*x)*(w.d*y+w.e*x)=(D n)^2+4*w.d*w.e*K
  rw [kxy,fn];ring

def validCuts (q : ℤ) : List Edge → List Cut → Bool
  | [], [] => true
  | p::ps,w::ws => cutCheck q p w && validCuts q ps ws
  | _,_ => false

theorem validCuts_mem {q : ℤ} {ps : List Edge} {ws : List Cut}
    (check : validCuts q ps ws = true) {p : Edge} (mem : p ∈ ps) :
    ∃ w, cutCheck q p w = true := by
  induction ps generalizing ws with
  | nil => simp at mem
  | cons a ps ih =>
    cases ws with
    | nil => contradiction
    | cons b ws =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp check
      rcases List.mem_cons.mp mem with rfl | h
      · exact ⟨b,head⟩
      · exact ih tail h

private theorem split_middle {x q A X : ℤ} (qp : 0 < q)
    (l : A*q^2 ≤ x) (h : x < (A+1)*q^2) (zpos : 0 ≤ X) (zlt : X < q)
    (res : x ≡ X [ZMOD q]) :
    ∃ u : ℤ, 0 ≤ u ∧ u < q ∧ x = A*q^2+u*q+X := by
  obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.mp res.symm
  let u := w-A*q
  have eq : x=A*q^2+u*q+X := by dsimp only [u]; linear_combination hw
  refine ⟨u,?_,?_,eq⟩
  · by_contra! hn
    have a := mul_le_mul_of_nonneg_right (show u ≤ -1 by omega) qp.le
    nlinarith only [eq,l,a,zlt]
  · by_contra! hn
    have a := mul_le_mul_of_nonneg_right hn qp.le
    nlinarith only [eq,h,a,zpos]

/-- Exclude an entire width by checking only its outer thirds. -/
theorem excluded_by_cuts {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    {j : ℕ} (len : s.length = 3*(j+1)) {ws : List Cut}
    (checked : validCuts (10^(j+1)) (frontier j) ws = true) :
    3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 ≠ 2*10^(2*s.length) := by
  intro prod
  let k := j+1
  let q : ℕ := 10^k
  let p := edge s k
  let x := Nat.ofDigits 10 s
  let y := Nat.ofDigits 10 s.reverse
  have kl : k ≤ s.length := by dsimp [k];omega
  obtain ⟨w,test⟩ := validCuts_mem checked (edge_mem small h7 h8 prod j kl)
  have kr : k ≤ s.reverse.length := by simpa using kl
  have small' : ∀ d ∈ s.reverse, d < 10 := fun d hd => small d (List.mem_reverse.mp hd)
  have pwr : 10^(s.length-k) = q^2 := by
    dsimp only [q];rw [←pow_mul,show s.length-k=k*2 by dsimp [k];omega]
  obtain ⟨lo,le,lt⟩ := ends s small k kl
  have back := ends s.reverse small' k kr
  simp only [List.reverse_reverse, List.length_reverse] at back
  obtain ⟨lo',le',lt'⟩ := back
  rw [pwr] at le lt le' lt'
  have aval (s' : List ℕ) (good : ∀ d ∈ s', d < 10) (l : k ≤ s'.length) :
      Nat.ofDigits 10 (s'.take k) < q := by
    simpa only [q, List.length_take_of_le l] using Nat.ofDigits_lt_base_pow_length (l:=s'.take k)
      (by decide : 1 < 10) (fun z hz => good z (List.mem_of_mem_take hz))
  have qp : 0 < (q:ℤ) := by dsimp [q];positivity
  have xhi : p.a < q := aval s small kl
  have yhi : p.b < q := aval s.reverse small' kr
  have xp := split_middle (q:=(q:ℤ)) (A:=(p.v:ℤ)) (x:=(x:ℤ)) (X:=(p.a:ℤ)) qp
    (by exact_mod_cast le') (by exact_mod_cast lt') (by positivity) (by exact_mod_cast xhi)
    (Int.natCast_modEq_iff.mpr lo)
  have yp := split_middle (q:=(q:ℤ)) (A:=(p.u:ℤ)) (x:=(y:ℤ)) (X:=(p.b:ℤ)) qp
    (by exact_mod_cast le) (by exact_mod_cast lt) (by positivity) (by exact_mod_cast yhi)
    (Int.natCast_modEq_iff.mpr lo')
  obtain ⟨u,up,ul,xx⟩ := xp
  obtain ⟨v,vp,vl,yy⟩ := yp
  have eq : 3*(x:ℤ)*y+2 = 2*(q:ℤ)^6 := by
    have ex : 2*s.length=k*6 := by dsimp [k];omega
    rw [ex,pow_mul] at prod
    change 3*y*x+2=2*q^6 at prod
    have h : 3*x*y+2=2*q^6 := by rwa [Nat.mul_right_comm 3 y x] at prod
    exact_mod_cast h
  let A := (p.v:ℤ)*q+u
  let B := (p.u:ℤ)*q+v
  have bounds (a z t b : ℤ) (bt : 0 ≤ b) (ub : b < q) (val : z=a*q^2+t*q+b) :
      (a*q+t)*q ≤ z ∧ z < (a*q+t+1)*q := by constructor <;> linarith only [val,bt,ub]
  obtain ⟨xl,xu⟩ := bounds p.v x u p.a (by positivity) (by exact_mod_cast xhi) xx
  obtain ⟨yl,yu⟩ := bounds p.u y v p.b (by positivity) (by exact_mod_cast yhi) yy
  change A*q ≤ x at xl
  change x < (A+1)*q at xu
  change B*q ≤ y at yl
  change y < (B+1)*q at yu
  have Ap : 0 ≤ A := by dsimp [A];positivity
  have Bp : 0 ≤ B := by dsimp [B];positivity
  have lo2 := mul_le_mul xl yl (by positivity) (by positivity)
  have hi2 := mul_lt_mul_of_nonneg_of_pos xu yu (by positivity) (by positivity)
  have lower : 3*A*B < 2*(q:ℤ)^4 := by
    apply lt_of_mul_lt_mul_right (a:=(q:ℤ)^2) _ (by positivity)
    nlinarith only [eq,lo2]
  have upper : 2*(q:ℤ)^4 ≤ 3*(A+1)*(B+1) := by
    apply le_of_mul_le_mul_right (a:=(q:ℤ)^2) _ (by positivity)
    nlinarith only [eq,hi2]
  exact cutCheck_sound test qp u v x y up ul vp vl xx yy lower upper eq

end A401895.Prefix
