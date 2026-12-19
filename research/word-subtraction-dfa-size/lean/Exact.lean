import Period

namespace Subtraction
variable {n : ℕ} {P : ℕ → Prop}

theorem packLt (f : ℕ → Prop) (b k : ℕ) : pack f b k < 2^k := by
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    rw [pack,pow_succ]
    by_cases h : f (b+k) <;> simp [digit,h] <;> omega

theorem unpack {f : ℕ → Prop} {a b k : ℕ} (e : pack f a k = pack f b k)
    (i : ℕ) (hi : i < k) : f (a+i) ↔ f (b+i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have h1 := packLt f a k
    have h2 := packLt f b k
    rw [pack,pack] at e
    have top : f (a+k) ↔ f (b+k) := by
      by_cases u : f (a+k) <;> by_cases v : f (b+k) <;>
        simp [digit,u,v] at e ⊢ <;> omega
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hlt
    · exact top
    · rw [propext top] at e
      exact ih (Nat.add_right_cancel e) hlt

theorem frameEquality (hn : 0 < n) (hp : Play n P) (r : ℕ) :
    value n P r = value n P (r+2^n) := by
  have hm : value n P r ≡ value n P (r+2^n) [MOD 2^n] :=
    (valueMod hn hp r).trans ((show r ≡ r+2^n [MOD 2^n] from
      (Nat.add_mod_right r (2^n)).symm).trans (valueMod hn hp (r+2^n)).symm)
  unfold Nat.ModEq value at hm
  unfold value
  rwa [Nat.mod_eq_of_lt (packLt _ _ _),Nat.mod_eq_of_lt (packLt _ _ _)] at hm

theorem readEquality (hn : 0 < n) (hp : Play n P) (t : ℕ) :
    (cell P 88 t ↔ cell P 88 (t+2^n*n)) ∧ (input n P t ↔ input n P (t+2^n*n)) := by
  let i := t%n
  let r := t/n
  have hi := Nat.mod_lt t hn
  have e : t = r*n+i := by rw [Nat.mul_comm]; exact (Nat.div_add_mod t n).symm
  have e' : t+2^n*n = (r+2^n)*n+i := by rw [Nat.add_mul]; omega
  rw [e',e]
  exact ⟨(pulse hn hp _ _ hi).trans (pulse hn hp _ _ hi).symm,
    unpack (f := input n P) (frameEquality hn hp r) _ hi⟩

theorem carryEquality (hn : 0 < n) (hp : Play n P) (t : ℕ) :
    carry P t ↔ carry P (t+2^n*n) := by
  induction t with
  | zero =>
    have p : cell P 88 0 := by simpa using (pulse hn hp 0 0 hn).mpr rfl
    rw [carry,carry,← (readEquality hn hp 0).1]
    simp [p]
  | succ t ih =>
    rw [carry,carry,(readEquality hn hp _).1,past,past]
    rw [and_iff_right (show 1 ≤ t.succ by omega),
        and_iff_right (show 1 ≤ t.succ+2^n*n by omega),
        show t.succ+2^n*n-1=t+2^n*n by omega,Nat.succ_sub_one]
    rw [bothGate hn hp,bothGate hn hp,ih,(readEquality hn hp t).2]

theorem repeatCell (hn : 0 < n) (hp : Play n P) (t y : ℕ) (hy : y < 200)
    (ht : 41 ≤ 200*t+y) : cell P y t ↔ cell P y (t+2^n*n) := by
  have pulseEq := (readEquality hn hp t).1
  have inpEq := (readEquality hn hp t).2
  have carEq := carryEquality hn hp t
  have sub : ∀ u, cell P 69 u ↔ ¬cell P 88 u := by
    intro u
    have e : cell P 88 u ↔ ¬cell P 69 u := by
      simpa [wires,delay] using gate hn hp (y := 88) (by decide +kernel) u
    rw [e,not_not]
  by_cases a : y ∈ anchors
  · have f : ∀ u, cell P y u := fun u => (support hn hp _).2
      (by rwa [show (200*u+y)%200 = y by omega])
    exact iff_of_true (f _) (f _)
  by_cases h : y ∈ sites
  · simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at h
    simp [anchors] at a
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · omega
    · omega
    · omega
    · rw [initGate hn hp,initGate hn hp]
      omega
    · rw [sub,sub,pulseEq]
    · exact pulseEq
    · rw [carryGate hn hp,carryGate hn hp,carEq]
    · rw [inputGate hn hp,inputGate hn hp,inpEq]
    · rw [bothGate hn hp,bothGate hn hp,carEq,inpEq]
    · rw [neitherGate hn hp,neitherGate hn hp,carEq,inpEq]
    · rw [outputGate hn hp,outputGate hn hp,carEq,inpEq]
  · have f : ∀ u, ¬cell P y u := by
      intro u hu
      have s := (support hn hp _).1 hu
      rw [show (200*u+y)%200 = y by omega] at s
      contradiction
    exact iff_of_false (f _) (f _)

theorem exactPeriod (hn : 0 < n) (hp : Play n P) : Repeats P 41 (200*n*2^n) := by
  intro k hk
  have h := repeatCell hn hp (k/200) (k%200) (Nat.mod_lt _ (by decide)) (by omega)
  unfold cell at h
  rw [Nat.div_add_mod, Nat.mul_add, Nat.mul_comm (2^n) n, ← Nat.mul_assoc 200 n] at h
  convert h using 2
  omega

theorem exactStart (hn : 0 < n) (hp : Play n P) {h d : ℕ}
    (hd : 0 < d) (per : Repeats P h d) : 41 ≤ h := by
  obtain ⟨s,rfl⟩ := blockShift hn hp per
  by_contra! hh
  have p : cell P 40 0 := (initGate hn hp 0).mpr rfl
  have q := (per 40 (by omega)).mp p
  rw [add_comm] at q
  have := (initGate hn hp s).mp q
  omega

#print axioms exactPeriod
#print axioms exactStart
end Subtraction
