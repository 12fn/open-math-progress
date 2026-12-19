import Auto
noncomputable section
namespace GCA
set_option linter.unusedSectionVars false
variable {ι A : Type} [Finite ι] [AddCommGroup A] {p : ℕ}

abbrev Op (ι A : Type) [AddCommGroup A] := AddMonoid.End (L ι → A)
def sh (v : L ι) : Op ι A where
  toFun f x := f (x+v)
  map_zero' := rfl
  map_add' _ _ := rfl

variable {T U : Op ι A}
lemma op_add (T U : Op ι A) (f : L ι → A) : (T + U) f = T f + U f := rfl
lemma op_mul (T U : Op ι A) (f : L ι → A) : (T * U) f = T (U f) := rfl
lemma op_one (f : L ι → A) : (1 : Op ι A) f = f := rfl
lemma sh_app (v : L ι) (f : L ι → A) (x : L ι) : sh v f x = f (x+v) := rfl

-- Operators built from translations to strictly earlier times.
inductive Pos : Op ι A → Prop
  | zero : Pos 0
  | shift (v : L ι) (h : v none < 0) : Pos (sh v)
  | add {T U : Op ι A} : Pos T → Pos U → Pos (T+U)
  | mul {T U : Op ι A} : Pos T → Pos U → Pos (T*U)

lemma Pos.comm (h : Pos T) (k : Pos U) : Commute T U := by
  induction h with
  | zero => exact Commute.zero_left _
  | add _ _ i j => exact i.add_left j
  | mul _ _ i j => exact i.mul_left j
  | shift v _ =>
    induction k with
    | zero => exact Commute.zero_right _
    | add _ _ i j => exact i.add_right j
    | mul _ _ i j => exact i.mul_right j
    | shift w _ =>
      show sh v * (sh w : Op ι A) = sh w * sh v
      ext f x
      simp [op_mul, sh_app, add_right_comm]

lemma Pos.auto (hp : 2 ≤ p) (h : Pos T) {f : L ι → A} (hf : Auto p f) : Auto p (T f) := by
  induction h generalizing f with
  | zero => exact const_auto _ 0
  | shift v _ => exact hf.shift hp v
  | add _ _ i j => exact (i hf).pair (j hf) (· + ·)
  | mul _ _ i j => exact i (j hf)

lemma Pos.local_comp (h : Pos T) {E : (L ι → A) → L ι → A} (e : Local E) :
    Local (fun g => T (E g)) := by
  induction h generalizing E with
  | zero => exact ⟨0,fun _ _ _ _ => rfl⟩
  | shift v _ => exact e.shift v
  | add _ _ i j => exact (i e).combine (j e) (· + ·)
  | mul _ _ i j => exact i (j e)

lemma Pos.dep (h : Pos T) (x : L ι) (f g : L ι → A)
    (he : ∀ v : L ι, v none < 0 → f (x+v) = g (x+v)) : T f x = T g x := by
  induction h generalizing x f g with
  | zero => rfl
  | shift v hv => exact he v hv
  | add _ _ i j => exact congrArg₂ (· + ·) (i x f g he) (j x f g he)
  | mul _ _ i j =>
    apply i
    intro v hv
    apply j
    intro w hw
    rw [add_assoc]
    exact he _ (by simp only [Pi.add_apply]; omega)

lemma sh_pow (v : L ι) (n : ℕ) : (sh v : Op ι A)^n = sh (n • v) := by
  induction n with
  | zero => ext f x; simp [op_one, sh_app]
  | succ n ih =>
    rw [pow_succ, ih, succ_nsmul]
    ext f x
    simp only [op_mul, sh_app, add_assoc]

lemma Pos.neg (hp : 2 ≤ p) (he : ∀ a : A, p • a = 0) (h : Pos T) : Pos (-T) := by
  have hn (n : ℕ) : Pos (n • T) := by
    induction n with
    | zero => simpa using (Pos.zero (ι:=ι) (A:=A))
    | succ n ih => rw [succ_nsmul]; exact ih.add h
  have e : (p-1) • T = -T := by
    apply eq_neg_of_add_eq_zero_left
    rw [← succ_nsmul, Nat.sub_add_cancel (by omega : 1 ≤ p)]
    ext f x
    exact he (T f x)
  rw [← e]
  exact hn _

-- Frobenius dilation for sums and compositions of commuting shifts.
lemma Pos.scale (hp : Nat.Prime p) (he : ∀ a : A, p • a = 0)
    (h : Pos T) (d : L ι) (g : L ι → A) : T (sec p d g) = sec p d ((T^p) g) := by
  have h0 : (p : Op ι A) = 0 := by
    rw [← nsmul_one]
    ext f x
    exact he (f x)
  induction h generalizing g with
  | zero => rw [zero_pow hp.ne_zero]; rfl
  | shift v _ =>
    rw [sh_pow]
    ext x
    change g (step p d (x+v)) = g (step p d x + p • v)
    congr 1
    ext i
    simp [step, mul_add, add_right_comm, nsmul_eq_mul]
  | @add T U ht hu i j =>
    have e : (T+U)^p = T^p + U^p := by
      simpa only [pow_one,h0,zero_mul,add_zero] using
        Commute.add_pow_prime_pow_eq hp (ht.comm hu) 1
    rw [e, op_add, i, j]
    rfl
  | mul ht hu i j =>
    rw [(ht.comm hu).mul_pow, op_mul, j, i]; rfl

def geom (T : Op ι A) : ℕ → Op ι A
  | 0 => 0
  | n+1 => 1 + T * geom T n
lemma geom_local (h : Pos T) (n : ℕ) : Local (geom T n) := by
  induction n with
  | zero => exact ⟨0, fun _ _ _ _ => rfl⟩
  | succ n ih => exact local_id.combine (h.local_comp ih) (· + ·)
lemma geom_sub (T : Op ι A) (n : ℕ) (g : L ι → A) :
    geom T n (g - T g) = g - (T^n) g := by
  induction n with
  | zero => simp [geom, op_one]
  | succ n ih =>
    rw [geom, op_add, op_one, op_mul, ih, map_sub, pow_succ', op_mul]
    abel

variable [Finite A]
lemma lin_solve (hp : Nat.Prime p) (he : ∀ a : A, p • a = 0)
    (h : Pos T) {f : L ι → A} (hf : Past 0 f)
    (ha : Auto p (f - T f)) : Auto p f := by
  refine solve hp.two_le 0 (fun g => g - T g) (geom T p) ?_ (geom_local h p) ?_ hf ha
  · intro g k hg hk e
    apply past_eq hg hk
    intro x ih
    have := congrFun e x
    simp only [Pi.sub_apply, h.dep x g k ih, sub_left_inj] at this
    exact this
  · intro d g
    rw [geom_sub, h.scale hp he]
    rfl


variable {J : Type} {X : J → L ι → A} {s : Finset J} {f g : L ι → A}

-- Expressions in the variables in s, with an automatic inhomogeneous term.
inductive Gen (p : ℕ) (X : J → L ι → A) (s : Finset J) : (L ι → A) → Prop
  | base {f : L ι → A} : Auto p f → Gen p X s f
  | term {j : J} {T : Op ι A} : j ∈ s → Pos T → Gen p X s (T (X j))
  | plus {f g : L ι → A} : Gen p X s f → Gen p X s g → Gen p X s (f+g)

lemma Gen.auto (hp : 2 ≤ p) (e : Gen p X s f) (hx : ∀ j ∈ s, Auto p (X j)) : Auto p f := by
  induction e with
  | base h => exact h
  | term h t => exact t.auto hp (hx _ h)
  | plus _ _ i j => exact i.pair j (· + ·)

lemma Gen.act (hp : 2 ≤ p) (e : Gen p X s f) (h : Pos T) : Gen p X s (T f) := by
  induction e with
  | base a => exact .base (h.auto hp a)
  | term m k => exact .term m (h.mul k)
  | plus _ _ i j => rw [map_add]; exact i.plus j

lemma Gen.neg (hp : 2 ≤ p) (he : ∀ a : A, p • a = 0) (e : Gen p X s f) : Gen p X s (-f) := by
  induction e with
  | base a => exact .base (a.map (-·))
  | term m k => exact .term m (k.neg hp he)
  | plus _ _ i j => rw [neg_add]; exact i.plus j

lemma Gen.split [DecidableEq J] {a : J} (e : Gen p X (insert a s) f) :
    ∃ (T : Op ι A) (g : L ι → A), Pos T ∧ Gen p X s g ∧ f = T (X a) + g := by
  induction e with
  | @base f h => exact ⟨0, f, .zero, .base h, (zero_add f).symm⟩
  | @term j T hj ht =>
    rcases Finset.mem_insert.mp hj with rfl|h
    · exact ⟨T, 0, ht, .base (const_auto _ _), (add_zero _).symm⟩
    · exact ⟨0, _, .zero, .term h ht, (zero_add _).symm⟩
  | plus _ _ i j =>
    obtain ⟨T,g,h,k,e⟩ := i
    obtain ⟨U,r,l,m,w⟩ := j
    exact ⟨T+U,g+r,h.add l,k.plus m,by rw [e,w,op_add]; abel⟩

-- Eliminate a from the other equations by applying 1 - T, with T its self coefficient.
lemma system (hp : Nat.Prime p) (he : ∀ a : A, p • a = 0)
    (hx : ∀ j, Past 0 (X j)) (eq : ∀ j ∈ s, Gen p X s (X j)) :
    ∀ j ∈ s, Auto p (X j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    obtain ⟨T,r,ht,hr,ea⟩ := (eq a (by simp)).split
    have rest : ∀ j ∈ s, Auto p (X j) := by
      apply ih
      intro j hj
      obtain ⟨U,b,hu,hb,ej⟩ := (eq j (Finset.mem_insert_of_mem hj)).split
      have h := ((Gen.term hj ht).plus (hr.act hp.two_le hu)).plus
        (hb.plus ((hb.act hp.two_le ht).neg hp.two_le he))
      have ee : T (U (X a)) = U (T (X a)) := by
        rw [← op_mul, (ht.comm hu).eq, op_mul]
      have rew : X j = T (X j) + U r + (b + -T b) := by
        rw [ej, map_add, ee]
        conv => lhs; rw [ea, map_add]
        abel
      exact rew.symm ▸ h
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|w
    · apply lin_solve hp he ht (hx _)
      have ee : X j - T (X j) = r := sub_eq_iff_eq_add'.mpr ea
      rw [ee]
      exact hr.auto hp.two_le rest
    · exact rest j w


-- Only single shifts are needed in the original system, before elimination.
inductive Raw (p : ℕ) (X : J → L ι → A) : (L ι → A) → Prop
  | base {f : L ι → A} : Auto p f → Raw p X f
  | term (j : J) (v : L ι) : v none < 0 → Raw p X (fun x => X j (x+v))
  | plus {f g : L ι → A} : Raw p X f → Raw p X g → Raw p X (f+g)

lemma Raw.gen [Fintype J] (h : Raw p X f) : Gen p X Finset.univ f := by
  induction h with
  | base h => exact .base h
  | term j v hv => exact .term (Finset.mem_univ j) (.shift v hv)
  | plus _ _ i j => exact i.plus j

lemma Raw.scale (h : Raw p X f) : Raw p (fun j x => p • X j x) (p • f) := by
  induction h with
  | base h => exact .base (h.map (p • ·))
  | term j v hv => exact .term j v hv
  | plus _ _ i j => rw [smul_add]; exact i.plus j

lemma Raw.lift (hp : 2 ≤ p) (H : AddSubgroup A) (Y : J → L ι → H)
    (hz : ∀ j, Auto p (fun x => X j x - (Y j x).val)) (h : Raw p X f) :
    ∃ u : L ι → H, Raw p Y u ∧ Auto p (fun x => f x - (u x).val) := by
  induction h with
  | @base f h => exact ⟨0, .base (const_auto p 0), h.congr (by simp)⟩
  | term j v hv => exact ⟨_,.term j v hv, (hz j).shift hp v⟩
  | plus _ _ i j =>
    obtain ⟨a,ha,ka⟩ := i
    obtain ⟨b,hb,kb⟩ := j
    exact ⟨a+b, ha.plus hb, (ka.pair kb (· + ·)).congr (by intro; simp; abel)⟩

-- Solve p times the system first. The differences from chosen representatives
-- then take values in the subgroup killed by p.
lemma abelian [Finite J] (hp : Nat.Prime p) (n : ℕ) (hx : ∀ j, Past 0 (X j))
    (he : ∀ j x, p^n • X j x = 0) (h : ∀ j, Raw p X (X j)) : ∀ j, Auto p (X j) := by
  classical
  induction n generalizing X with
  | zero =>
    intro j
    exact (const_auto p 0).congr fun x => by simpa using (he j x).symm
  | succ n ih =>
    have pa : ∀ j, Auto p (fun x => p • X j x) :=
      ih (X := fun j x => p • X j x)
        (fun j x e => by simp [hx j x e])
        (fun j x => by rw [← mul_smul, ← pow_succ]; exact he j x) (fun j => (h j).scale)
    let H : AddSubgroup A := (nsmulAddMonoidHom (α:=A) p).ker
    let rep (a : A) := if e : a ≠ 0 ∧ ∃ b, p • b = a then e.2.choose else 0
    have r0 : rep 0 = 0 := by simp [rep]
    have rp (a : A) : p • rep (p • a) = p • a := by
      by_cases e : p • a = 0
      · rw [e,r0,smul_zero]
      · have ex : p • a ≠ 0 ∧ ∃ b, p • b = p • a := ⟨e,a,rfl⟩
        simp only [rep, dif_pos ex]
        exact ex.2.choose_spec
    let Y (j : J) (x : L ι) : H := ⟨X j x - rep (p • X j x), by
      change p • (X j x - rep (p • X j x)) = 0
      rw [smul_sub, rp, sub_self]⟩
    have hz (j : J) : Auto p (fun x => X j x - (Y j x).val) :=
      ((pa j).map rep).congr fun x => by dsimp [Y]; abel
    let := Fintype.ofFinite J
    have hy : ∀ j ∈ Finset.univ, Gen p Y Finset.univ (Y j) := by
      intro j _
      obtain ⟨u,hu,au⟩ := (h j).lift hp.two_le H Y hz
      have e : Auto p (Y j - u) :=
        (au.pair (hz j) (· - ·)).reflect Subtype.val Subtype.val_injective
          (by intro; simp)
      simpa using (Gen.base (X:=Y) (s:=Finset.univ) e).plus hu.gen
    have ap (a : H) : p • a = 0 := Subtype.ext a.property
    have py (j : J) : Past 0 (Y j) := by
      intro x e
      exact Subtype.ext (by simp [Y, hx j x e, r0])
    intro j
    have ys := system hp ap py hy j (Finset.mem_univ _)
    exact ((hz j).pair ys (fun a b => a+b.val)).congr fun x => sub_add_cancel _ _

end GCA
