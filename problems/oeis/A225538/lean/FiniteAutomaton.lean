import Mathlib

/-!
# OEIS A225538: reverse-and-add-one process, least n with no palindrome

Source: https://oeis.org/A225538
Credit: @max-otc

Claim (Peter J. C. Moses): the least n with a(n) = 0 are 1895, 1985, 2894, 2984, 3893, 3983.
Stated as: for every n ≤ 3983, a(n) = 0 holds iff n is one of these six numbers.
Conventions: offset 0; n_1 = f(n), n_m = f(n_{m-1}) with f(k) = k+1 + rev(k+1); a(n) is the least m ≥ 1
with n_m a palindrome in base 10, or 0 if there is none.
-/

namespace OMA.S_oeis_a225538

/-- Decimal reversal of a natural number. -/
def rev (k : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 k).reverse

/-- One step: k ↦ (k+1) + rev(k+1). -/
def step (k : ℕ) : ℕ := (k + 1) + rev (k + 1)

/-- Base-10 palindrome predicate. -/
def IsPal (k : ℕ) : Prop := (Nat.digits 10 k).reverse = Nat.digits 10 k

/-- A225538: least m ≥ 1 with step^[m] n a palindrome, or 0 if none exists. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ m, 1 ≤ m ∧ IsPal (step^[m] n) then Nat.find h else 0

end OMA.S_oeis_a225538

open OMA.S_oeis_a225538

namespace AutomatonCertificate

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
abbrev Word := List Nat
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
def small (w : Word) := ∀ d ∈ w, d < 10
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
def cols (w : Word) := w.zipWith (· + ·) w.reverse
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
def wrap (a : Nat) (w : Word) (b : Nat) := a :: (w ++ [b])

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
theorem cols_wrap (a b : Nat) (w : Word) :
    cols (wrap a w b) = wrap (a+b) (cols w) (a+b) := by
  simp [cols, wrap, List.zipWith_append, Nat.add_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
theorem cols_bound {w : Word} (hw : small w) : ∀ s ∈ cols w, s ≤ 18 := by
  intro s hs
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hs
  simp only [cols, List.length_zipWith, List.length_reverse, min_self] at hi
  have hr : i < w.reverse.length := by simpa using hi
  have h₁ := hw _ (List.getElem_mem hi)
  have h₂ := hw _ (List.mem_reverse.mp (List.getElem_mem hr))
  simp only [cols, List.getElem_zipWith] at eq
  omega

-- Carry the initial unit through a list of uncarried column sums.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
def addCols (p : Nat) : Word → Word × Nat
  | [] => ([], p)
  | s :: ss =>
    let z := addCols ((s+p)/10) ss
    ((s+p)%10 :: z.1, z.2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
theorem add_length (p : Nat) (ss : Word) :
    (addCols p ss).1.length = ss.length := by
  induction ss generalizing p with
  | nil => rfl
  | cons s ss ih => simp [addCols, ih]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
theorem add_small (p : Nat) (ss : Word) : small (addCols p ss).1 := by
  induction ss generalizing p with
  | nil => simp [small, addCols]
  | cons s ss ih =>
    intro d hd
    rcases List.mem_cons.mp hd with h | h
    · subst d; exact Nat.mod_lt _ (by decide)
    · exact ih _ _ h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
theorem carry_bound {p : Nat} (hp : p ≤ 1) (ss : Word)
    (hs : ∀ s ∈ ss, s ≤ 18) : (addCols p ss).2 ≤ 1 := by
  induction ss generalizing p with
  | nil => exact hp
  | cons s ss ih =>
    have h := hs s (by simp)
    exact ih (by omega) (fun d hd => hs d (by simp [hd]))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
theorem add_append (p : Nat) (ss ts : Word) :
    addCols p (ss ++ ts) =
      let z := addCols p ss
      let u := addCols z.2 ts
      (z.1 ++ u.1, u.2) := by
  induction ss generalizing p with
  | nil => rfl
  | cons s ss ih => simp [addCols, ih]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
theorem add_value (p : Nat) (ss : Word) :
    Nat.ofDigits 10 (addCols p ss).1 + 10 ^ ss.length * (addCols p ss).2 =
      Nat.ofDigits 10 ss + p := by
  induction ss generalizing p with
  | nil => simp [addCols]
  | cons s ss ih =>
    have h := congrArg (10 * ·) (ih ((s+p)/10))
    simp only [addCols, Nat.ofDigits_cons, List.length_cons, pow_succ]
    simp only [Nat.mul_add] at h
    have hm := Nat.mod_add_div (s+p) 10
    nlinarith only [h, hm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
structure Frame where
  lo : Nat
  hi : Nat
  extra : Option Nat

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
def initial (q : Nat) : Frame := ⟨1, q, if q = 0 then none else some q⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
def jump (u : Nat) := u + Nat.ofDigits 10 (Nat.digits 10 u).reverse + 1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
theorem decimal_jump (u : Nat) :
    let w := Nat.digits 10 u
    let z := addCols 1 (cols w)
    z.2 ≤ 1 ∧ Nat.digits 10 (jump u) = z.1 ++ (initial z.2).extra.toList := by
  let w := Nat.digits 10 u
  let z := addCols 1 (cols w)
  have hw : small w := fun _ hd => Nat.digits_lt_base (by decide) hd
  have hc : z.2 ≤ 1 := carry_bound (by decide) _ (cols_bound hw)
  refine ⟨hc, ?_⟩
  change Nat.digits 10 (jump u) = z.1 ++ (initial z.2).extra.toList
  have hz : small z.1 := add_small _ _
  have hlen : z.1.length = w.length := by
    simp [z, add_length, cols]
  have hval : Nat.ofDigits 10 z.1 + 10^w.length*z.2 = jump u := by
    have hv := add_value 1 (cols w)
    have hcols := Nat.ofDigits_add_ofDigits_eq_ofDigits_zipWith_of_length_eq
      (b := 10) (l1 := w) (l2 := w.reverse) (by simp)
    change _ = Nat.ofDigits 10 (cols w) at hcols
    rw [← hcols] at hv
    simpa only [cols, List.length_zipWith, List.length_reverse, min_self,
      z, w, jump, Nat.ofDigits_digits] using hv
  by_cases hq : z.2 = 0
  · simp [initial, hq]
    simp [hq] at hval
    refine Nat.ofDigits_inj_of_len_eq (by decide : 1 < 10) ?_ (fun _ h => Nat.digits_lt_base (by decide) h) hz ?_
    · apply Nat.le_antisymm
      · apply (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr
        rw [← hval]
        exact Nat.ofDigits_lt_base_pow_length (by decide) hz
      · rw [hlen]
        exact Nat.le_length_digits_le 10 u (jump u) (by unfold jump; omega)
    · rw [Nat.ofDigits_digits, hval]
  · have hq' : z.2 = 1 := by omega
    simp only [initial, hq', one_ne_zero, if_false, Option.toList_some]
    have hv : Nat.ofDigits 10 (z.1 ++ [1]) = jump u := by
      simpa [Nat.ofDigits_append, hlen, hq'] using hval
    rw [← hv]
    apply Nat.digits_ofDigits 10 (by decide)
    · intro d hd
      rcases List.mem_append.mp hd with hd | hd
      · exact hz d hd
      · simp at hd; omega
    · simp

structure Machine (Q : Type*) where
  next : Q → Nat → Q
  even : Q → Prop
  odd : Q → Nat → Prop

def recognizes {Q : Type*} (M : Machine Q) (q : Q) (w : Word) : Prop :=
  List.bidirectionalRec (motive := fun _ => Q → Prop) M.even
    (fun d q => M.odd q d)
    (fun a _ b ih q => ih (M.next q (a+b))) w q

@[simp] theorem recognizes_nil {Q : Type*} (M : Machine Q) (q : Q) :
    recognizes M q [] = M.even q := by simp [recognizes]

@[simp] theorem recognizes_singleton {Q : Type*} (M : Machine Q) (q : Q) (d : Nat) :
    recognizes M q [d] = M.odd q d := by simp [recognizes]

@[simp] theorem recognizes_wrap {Q : Type*} (M : Machine Q) (q : Q)
    (a b : Nat) (w : Word) :
    recognizes M q (wrap a w b) = recognizes M (M.next q (a+b)) w := by
  simp [recognizes, wrap]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
def innerFrame (f : Frame) (s r : Nat) : Frame :=
  ⟨(s+f.lo)/10, r, f.extra.map fun _ => (s+r)%10⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
def outerSum (f : Frame) (s r : Nat) : Nat :=
  (s+f.lo)%10 + f.extra.getD ((s+r)%10)

structure ProductCertificate {Q : Type*} (M : Machine Q) (R : Q → Frame → Q → Prop) : Prop where
  empty : ∀ qi f qo, R qi f qo → f.lo = f.hi →
    M.even qi → recognizes M qo f.extra.toList
  center : ∀ qi f qo d, R qi f qo → d < 10 → (2*d+f.lo)/10 = f.hi →
    M.odd qi d → recognizes M qo ([(2*d+f.lo)%10] ++ f.extra.toList)
  edge : ∀ qi f qo s r, R qi f qo → s ≤ 18 → r ≤ 1 → (s+r)/10 = f.hi →
    R (M.next qi s) (innerFrame f s r) (M.next qo (outerSum f s r))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a225538.R2.H2.lean (via LTS Wiki)
theorem product_sound {Q : Type*} (M : Machine Q) (R : Q → Frame → Q → Prop)
    (H : ProductCertificate M R) (w : Word) (hw : small w)
    (qi qo : Q) (f : Frame) (hf : f.lo ≤ 1) (hr : R qi f qo)
    (hc : (addCols f.lo (cols w)).2 = f.hi) (ha : recognizes M qi w) :
    recognizes M qo ((addCols f.lo (cols w)).1 ++ f.extra.toList) := by
  induction w using List.bidirectionalRecOn generalizing qi qo f with
  | H0 =>
    simp only [cols, List.reverse_nil, List.zipWith_nil_right, addCols] at hc ⊢
    simp only [List.nil_append]
    exact H.empty qi f qo hr hc (by simpa using ha)
  | H1 d =>
    have hd := hw d (by simp)
    have he : cols [d] = [2*d] := by simp [cols]; omega
    rw [he] at hc ⊢
    simp only [addCols] at hc ⊢
    exact H.center qi f qo d hr hd hc (by simpa using ha)
  | Hn a w b ih =>
    change small (wrap a w b) at hw
    change recognizes M qi (wrap a w b) at ha
    change (addCols f.lo (cols (wrap a w b))).2 = f.hi at hc
    change recognizes M qo ((addCols f.lo (cols (wrap a w b))).1 ++ f.extra.toList)
    let s := a+b
    let z := addCols ((s+f.lo)/10) (cols w)
    let r := z.2
    have hw' : small w := fun d hd => hw d (by simp [wrap, hd])
    have hab : s ≤ 18 := by
      have h₁ := hw a (by simp [wrap])
      have h₂ := hw b (by simp [wrap])
      dsimp [s]; omega
    have hp' : (s+f.lo)/10 ≤ 1 := by omega
    have hr' : r ≤ 1 := carry_bound hp' _ (cols_bound hw')
    have hv : addCols f.lo (cols (wrap a w b)) =
        (wrap ((s+f.lo)%10) z.1 ((s+r)%10), (s+r)/10) := by
      rw [cols_wrap]
      simp [wrap, addCols, add_append, z, r, s]
    rw [hv] at hc ⊢
    have hrel := H.edge qi f qo s r hr hab hr' hc
    have hacc : recognizes M (M.next qi s) w := by simpa [s] using ha
    have hi := ih hw' (M.next qi s) (M.next qo (outerSum f s r))
      (innerFrame f s r) hp' hrel rfl hacc
    have he : wrap ((s+f.lo)%10) z.1 ((s+r)%10) ++ f.extra.toList =
        wrap ((s+f.lo)%10) (z.1 ++ (innerFrame f s r).extra.toList)
          (f.extra.getD ((s+r)%10)) := by
      cases hh : f.extra <;> simp [wrap, innerFrame, hh]
    change recognizes M qo (wrap ((s+f.lo)%10) z.1 ((s+r)%10) ++ f.extra.toList)
    rw [he, recognizes_wrap]
    exact hi


theorem jump_recognizes {Q : Type*} (M : Machine Q) (R : Q → Frame → Q → Prop)
    (H : ProductCertificate M R) (start : Q)
    (hi : ∀ q ≤ 1, R start (initial q) start) (u : Nat)
    (ha : recognizes M start (Nat.digits 10 u)) :
    recognizes M start (Nat.digits 10 (jump u)) := by
  obtain ⟨hq, he⟩ := decimal_jump u
  rw [he]
  exact product_sound M R H _ (fun _ hd => Nat.digits_lt_base (by decide) hd)
    start start _ (by rfl) (hi _ hq) rfl ha

structure SafetyCertificate {Q : Type*} (M : Machine Q) (S : Q → Prop) : Prop where
  next : ∀ q s, S q → s < 10 → S (M.next q s)
  even : ∀ q, S q → ¬ M.even q
  odd : ∀ q d, S q → d < 5 → ¬ M.odd q d

theorem safety_sound {Q : Type*} (M : Machine Q) (S : Q → Prop)
    (H : SafetyCertificate M S) (w : Word)
    (hw : ∀ s ∈ cols w, s < 10) (q : Q) (hq : S q) : ¬ recognizes M q w := by
  induction w using List.bidirectionalRecOn generalizing q with
  | H0 => simpa using H.even q hq
  | H1 d =>
    have hd : 2*d < 10 := by simpa [cols, two_mul] using hw (d+d) (by simp [cols])
    simpa using H.odd q d hq (by omega)
  | Hn a w b ih =>
    change ∀ s ∈ cols (wrap a w b), s < 10 at hw
    rw [cols_wrap] at hw
    have hab : a+b < 10 := hw _ (by simp [wrap])
    have hm : ∀ s ∈ cols w, s < 10 := fun s hs => hw s (by simp [wrap, hs])
    change ¬ recognizes M q (wrap a w b)
    rw [recognizes_wrap]
    exact ih hm _ (H.next q _ hq hab)

theorem all_iterates_have_large_pair {Q : Type*} (M : Machine Q)
    (R : Q → Frame → Q → Prop) (S : Q → Prop)
    (H : ProductCertificate M R) (HS : SafetyCertificate M S)
    (start : Q) (hstart : S start) (hi : ∀ q ≤ 1, R start (initial q) start)
    (u : Nat) (hu : recognizes M start (Nat.digits 10 u)) :
    ∀ k, ∃ s ∈ cols (Nat.digits 10 (jump^[k] u)), 10 ≤ s := by
  have hacc : ∀ k, recognizes M start (Nat.digits 10 (jump^[k] u)) := by
    intro k
    induction k with
    | zero => exact hu
    | succ k ihk =>
      rw [Function.iterate_succ_apply']
      exact jump_recognizes M R H start hi _ ihk
  intro k
  by_contra hn
  push Not at hn
  exact safety_sound M S HS _ hn start hstart (hacc k)


theorem local_weighted_law_vanishes {K : Type*} [CommRing K]
    (w : Nat → K) (lam : Frame → K) (zeta : K) (phi : Frame → K)
    (hlow : ∀ s < 10, w s = 0)
    (H : ∀ f s r, f.lo ≤ 1 → f.hi ≤ 1 → s ≤ 18 → r ≤ 1 → (s+r)/10 = f.hi →
      w (outerSum f s r) - lam f * w s = phi f - zeta * phi (innerFrame f s r)) :
    w 15 = 0 ∧ w 16 = 0 := by
  have h3 := H (initial 0) 1 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h15 := H (initial 0) 7 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 := H (initial 0) 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h16 := H (initial 0) 7 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num [initial, outerSum, innerFrame, hlow 1 (by omega), hlow 3 (by omega),
    hlow 4 (by omega), hlow 7 (by omega)] at h3 h4 h15 h16
  constructor
  · linear_combination h15 - h3
  · linear_combination h16 - h4

end AutomatonCertificate

namespace AutomatonCertificate.Finite

deriving instance DecidableEq for Frame

def frame (i : Fin 44) : Frame :=
  ⟨i.val/22, (i.val/11)%2, if i.val%11=0 then none else some (i.val%11-1)⟩

def relation {Q : Type*} (allowed : Q → Fin 44 → Q → Prop)
    (qi : Q) (f : Frame) (qo : Q) : Prop :=
  ∃ i, frame i = f ∧ allowed qi i qo

instance relationDecidable {Q : Type*} (allowed : Q → Fin 44 → Q → Prop)
    [∀ qi i qo, Decidable (allowed qi i qo)] (qi : Q) (f : Frame) (qo : Q) :
    Decidable (relation allowed qi f qo) := by unfold relation; infer_instance

def end0 {Q : Type*} (M : Machine Q) (q : Q) (e : Option Nat) : Prop :=
  match e with
  | none => M.even q
  | some d => M.odd q d

def end1 {Q : Type*} (M : Machine Q) (q : Q) (v : Nat) (e : Option Nat) : Prop :=
  match e with
  | none => M.odd q v
  | some d => M.even (M.next q (v+d))

instance end0Decidable {Q : Type*} (M : Machine Q)
    [∀ q, Decidable (M.even q)] [∀ q d, Decidable (M.odd q d)]
    (q : Q) (e : Option Nat) : Decidable (end0 M q e) :=
  match e with
  | none => inferInstanceAs (Decidable (M.even q))
  | some d => inferInstanceAs (Decidable (M.odd q d))

instance end1Decidable {Q : Type*} (M : Machine Q)
    [∀ q, Decidable (M.even q)] [∀ q d, Decidable (M.odd q d)]
    (q : Q) (v : Nat) (e : Option Nat) : Decidable (end1 M q v e) :=
  match e with
  | none => inferInstanceAs (Decidable (M.odd q v))
  | some d => inferInstanceAs (Decidable (M.even (M.next q (v+d))))

theorem end0_sound {Q : Type*} (M : Machine Q) (q : Q) (e : Option Nat) :
    end0 M q e ↔ recognizes M q e.toList := by cases e <;> simp [end0]

theorem end1_sound {Q : Type*} (M : Machine Q) (q : Q) (v : Nat) (e : Option Nat) :
    end1 M q v e ↔ recognizes M q ([v] ++ e.toList) := by
  cases e with
  | none => simp [end1]
  | some d =>
    change M.even (M.next q (v+d)) ↔ recognizes M q (wrap v [] d)
    rw [recognizes_wrap, recognizes_nil]

def Conditions {Q : Type*} (M : Machine Q) (allowed : Q → Fin 44 → Q → Prop) : Prop :=
  (∀ qi i qo, allowed qi i qo → (frame i).lo = (frame i).hi →
    M.even qi → end0 M qo (frame i).extra) ∧
  (∀ qi i qo (d : Fin 10), allowed qi i qo →
    (2*d.val+(frame i).lo)/10 = (frame i).hi → M.odd qi d.val →
    end1 M qo ((2*d.val+(frame i).lo)%10) (frame i).extra) ∧
  (∀ qi i qo (s : Fin 19) (r : Fin 2), allowed qi i qo →
    (s.val+r.val)/10 = (frame i).hi →
    relation allowed (M.next qi s.val) (innerFrame (frame i) s.val r.val)
      (M.next qo (outerSum (frame i) s.val r.val)))

theorem conditions_sound {Q : Type*} (M : Machine Q) (allowed : Q → Fin 44 → Q → Prop)
    (H : Conditions M allowed) : ProductCertificate M (relation allowed) := by
  constructor
  · intro qi f qo hr hc ha
    obtain ⟨i, rfl, hi⟩ := hr
    exact (end0_sound M qo _).mp (H.1 qi i qo hi hc ha)
  · intro qi f qo d hr hd hc ha
    obtain ⟨i, rfl, hi⟩ := hr
    exact (end1_sound M qo _ _).mp (H.2.1 qi i qo ⟨d, hd⟩ hi hc ha)
  · intro qi f qo s r hr hs hrr hc
    obtain ⟨i, rfl, hi⟩ := hr
    exact H.2.2 qi i qo ⟨s, by omega⟩ ⟨r, by omega⟩ hi hc

def trivialMachine : Machine (Fin 1) := ⟨fun _ _ => 0, fun _ => True, fun _ _ => True⟩
def trivialAllowed (_ : Fin 1) (_ : Fin 44) (_ : Fin 1) : Prop := True

instance (q : Fin 1) : Decidable (trivialMachine.even q) := isTrue True.intro
instance (q : Fin 1) (d : Nat) : Decidable (trivialMachine.odd q d) := isTrue True.intro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem trivial_conditions : Conditions trivialMachine trivialAllowed := by
  unfold Conditions trivialAllowed
  decide +kernel

#print axioms conditions_sound
#print axioms trivial_conditions
end AutomatonCertificate.Finite
