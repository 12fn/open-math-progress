import Pack

namespace Rainbow
set_option autoImplicit false
variable {k n w x y u p a i j : ℕ}

lemma addr_cons (s : ℕ → D k) (n w : ℕ) :
    addr w s (n+1) = w*(s 0).val + (k+3)*addr w (fun i => s (i+1)) n := by
  unfold addr off stepSize
  rw [Finset.sum_range_succ',Finset.mul_sum,add_comm]
  simp only [pow_zero,mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [pow_succ]; ring

lemma addr_inj {s b : ℕ → D k} (_hw : 0 < w) (e : addr w s n+i = addr w b n+j)
    (hi : i < w) (hj : j < w) : ∀ r < n, s r = b r := by
  have f (s : ℕ → D k) (m : ℕ) : addr w s m = w * addr 1 s m := by
    unfold addr off stepSize
    rw [Finset.mul_sum]
    simp [Nat.mul_assoc]
  rw [f s,f b] at e
  have l : addr 1 s n = addr 1 b n := by
    rcases lt_trichotomy (addr 1 s n) (addr 1 b n) with h|h|h
    · have := Nat.mul_le_mul_left w h
      rw [Nat.mul_succ] at this; omega
    · exact h
    · have := Nat.mul_le_mul_left w h
      rw [Nat.mul_succ] at this; omega
  clear e
  induction n generalizing s b with
  | zero => simp
  | succ n ih =>
    rw [addr_cons,addr_cons,one_mul,one_mul] at l
    have m := congrArg (· % (k+3)) l
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (s 0).isLt,Nat.mod_eq_of_lt (b 0).isLt] at m
    rw [m] at l
    rintro (_|r) hr
    · exact Fin.ext m
    exact ih (s := fun i => s (i+1)) (b := fun i => b (i+1))
      (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel l)) r (by omega)

lemma pos_inj {s b : State k} (e : pos w s+i = pos w b+j)
    (hi : i < w) (hj : j < w) : s = b := by
  funext r
  have h := addr_inj (s := dig s) (b := dig b) (n := 6) (by omega : 0 < w) e hi hj r.val r.isLt
  unfold dig at h
  rwa [show Fin.ofNat 6 r.val = r from Fin.ext (Nat.mod_eq_of_lt r.isLt)] at h

def allAt (k w m : ℕ) := spray (k+3) (stepSize k w) m 6
lemma allAt_bit (s : State k) (h : has x i) : has (allAt k w x) (pos w s+i) :=
  spray_bit h _ (dig s) 6

def skip (w : ℕ) (l : List (State k)) := joinBits l fun s => ones w <<< pos w s
lemma skip_ok {s : State k} {l : List (State k)} (hl : s ∉ l) (hi : i < w) :
    ¬ has (skip w l) (pos w s+i) := by
  induction l with
  | nil => simp [skip,joinBits,has]
  | cons b l ih =>
    rw [show skip w (b::l) = ((ones w <<< pos w b) ||| skip w l) from rfl,has_or]
    simp only [List.mem_cons,not_or] at hl
    refine fun e => e.elim (fun h => ?_) (ih hl.2)
    rw [has,Nat.testBit_shiftLeft] at h
    simp only [ones,Nat.shiftLeft_eq,one_mul,
      Nat.testBit_two_pow_sub_one,Bool.and_eq_true,decide_eq_true_eq] at h
    exact hl.1 (pos_inj (b := b) (s := s) (j := pos w s+i-pos w b) (by omega) hi h.2)

def subBits (x y : ℕ) := x &&& y = x
instance (x y : ℕ) : Decidable (subBits x y) := by unfold subBits; infer_instance
lemma sub_has (e : subBits x y) (h : has x i) : has y i :=
  ((has_and x y i).mp (by rw [e]; exact h)).2

def Guard (k w p x : ℕ) := subBits (allAt k w (1 <<< p)) x
instance (k w p x : ℕ) : Decidable (Guard k w p x) := by unfold Guard; infer_instance

open Classical in
noncomputable def level (w x : ℕ) (s : State k) :=
  if h : ∃ i, has x (pos w s+i) then Nat.find h else 0

lemma level_le (s : State k) (h : has x (pos w s+i)) : level w x s ≤ i := by
  classical
  rw [level,dif_pos (show ∃ j, has x (pos w s+j) from ⟨_,h⟩)]
  exact Nat.find_min' _ h

lemma level_spec (s : State k) (g : Guard k w p x) :
    has x (pos w s+level w x s) ∧ level w x s ≤ p := by
  classical
  have hp := sub_has g (allAt_bit s (i := p) (by simp [has,Nat.shiftLeft_eq]))
  refine ⟨?_,level_le s hp⟩
  rw [level,dif_pos (show ∃ j, has x (pos w s+j) from ⟨_,hp⟩)]
  exact Nat.find_spec (show ∃ j, has x (pos w s+j) from ⟨_,hp⟩)

def input (w p : ℕ) (l : List (State k)) (x : ℕ) :=
  (x ^^^ (x &&& skip w l)) &&& allAt k w (ones (p+1))

def Check (w p u a : ℕ) (l : List (State k)) (x y : ℕ) (c : D k) :=
  let z := push w u c (input w p l x)
  z &&& allAt k w (ones a) = 0 ∧ subBits (z >>> a) y
instance (w p u a : ℕ) (l : List (State k)) (x y : ℕ) (c : D k) :
    Decidable (Check w p u a l x y c) := by unfold Check; dsimp only; infer_instance

lemma bill_bound (s v : State k) : bill s v ≤ 12 := by
  have b (x : D k) : charge x ≤ 1 := by unfold charge wt; split <;> omega
  have c (i : Row) : cost (s i) (v (i+1)) ≤ 2 := Nat.add_le_add (b _) (b _)
  unfold bill
  rw [show (Finset.univ : Finset Row) = {0,1,2,3,4,5} by decide +kernel]
  simp at c ⊢
  have h0 := c 0; have h1 := c 1; have h2 := c 2; have h3 := c 3; have h4 := c 4; have h5 := c 5
  simp at h0 h1 h2 h3 h4 h5
  omega

def Bound (u a : ℕ) (l : List (State k)) (f g : State k → ℕ) :=
  ∀ s b m, s ∉ l → Edge s b m → g b + a ≤ f s + u*m

theorem check_sound {l : List (State k)} (hw : p+u*12 < w) (g : Guard k w p x)
    (ok : ∀ c, Check w p u a l x y c) : Bound u a l (level w x) (level w y) := by
  rintro s b _ hl ⟨v,e,rfl⟩
  obtain ⟨h,hp⟩ := level_spec s g
  have h₁ : has (input w p l x) (pos w s+level w x s) := by
    apply (has_and ..).mpr
    refine ⟨?_,allAt_bit _ (has_ones (by omega))⟩
    have hn := skip_ok hl (show level w x s < w by omega)
    simp only [has, Bool.not_eq_true] at hn h
    simp [has,Nat.testBit_xor,Nat.testBit_and,hn,h]
  have hb := Nat.mul_le_mul_left u (bill_bound b v)
  have hh := sweep_bit (u := u) e h₁ (by omega)
  obtain ⟨no,yes⟩ := ok (v 0)
  have le : a ≤ level w x s + u*bill b v := by
    by_contra! hn
    have bad := (has_and ..).mpr ⟨hh,allAt_bit b (has_ones hn)⟩
    rw [no] at bad; simp [has] at bad
  have h₂ := level_le b (w := w) (i := level w x s + u*bill b v - a)
    (sub_has yes (by rw [has,Nat.testBit_shiftRight,show a + (pos w b + (level w x s + u*bill b v - a)) =
      pos w b + (level w x s + u*bill b v) by omega]; exact hh))
  omega

def Low (w x : ℕ) (s : State k) (i : ℕ) := (x >>> pos w s) &&& ones i = 0
instance (w x : ℕ) (s : State k) (i : ℕ) : Decidable (Low w x s i) := by unfold Low; infer_instance
lemma low_sound {s : State k} (g : Guard k w p x) (h : Low w x s i) : i ≤ level w x s := by
  by_contra! hn
  have hh : has ((x >>> pos w s) &&& ones i) (level w x s) :=
    (has_and ..).mpr ⟨by rw [has,Nat.testBit_shiftRight]; exact (level_spec s g).1, has_ones hn⟩
  rw [h] at hh; simp [has] at hh
end Rainbow
