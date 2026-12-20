import Lower
namespace MM
set_option maxRecDepth 4000

def lhs (d : Nat) : Colour := Fin.ofNat 3 (left d)
def rhs (d : Nat) : Colour := Fin.ofNat 3 (right d)

theorem localCheck :
    ∀ c : Fin 81, ∀ d : Fin 8,
      (makeTable c.val >>> (d.val * 28)) % 268435456 + pack c.val (rhs d.val).val =
      bias + pack c.val (lhs d.val).val := by
  set_option maxHeartbeats 0 in decide +kernel

theorem changed : ∀ d : Fin 8, d.val ≠ 0 → lhs d.val ≠ rhs d.val := by decide +kernel

def decode (f : Nat → Colour) : List Nat → Nat → Word
  | [], _ => []
  | _::p, w => f (w%8) :: decode f p (w >>> 3)

@[simp] theorem decode_len (f p w) : (decode f p w).length = p.length := by
  induction p generalizing w <;> simp [decode, *]

def value (p : List Nat) (x : Word) : Nat :=
  total 0 p x + 16*total 1 p x + 256*total 2 p x + 4096*total 3 p x +
  65536*total 4 p x + 1048576*total 5 p x + 16777216*total 6 p x

theorem value_cons (p : List Nat) (x : Word) (c : Nat) (a : Colour) :
    value (c::p) (a::x) = pack c a.val + value p x := by
  simp only [value,total,pack]
  omega

theorem weight_eq {p : List Nat} (v : Valid p) (w : Nat) :
    weight (p.map makeTable) w + value p (decode rhs p w) =
      p.length*bias + value p (decode lhs p w) := by
  induction p generalizing w with
  | nil => rfl
  | cons c p ih =>
    have h := ih (fun x hx => v x (by simp [hx])) (w >>> 3)
    have e := localCheck ⟨c,v c (by simp)⟩ ⟨w%8, Nat.mod_lt _ (by decide)⟩
    have unroll : weight ((c::p).map makeTable) w =
        (makeTable c >>> (w % 8 * 28)) % 268435456 + weight (p.map makeTable) (w >>> 3) := rfl
    rw [unroll,decode,decode,value_cons,value_cons,List.length_cons,Nat.succ_mul]
    dsimp only at e
    omega

theorem total_le (j p x) : total j p x ≤ p.length := by
  induction p generalizing x with
  | nil => simp [total]
  | cons c p ih =>
    cases x with
    | nil => simp [total]
    | cons a x =>
      have := ih x
      simp only [total,List.length_cons,valAt]
      split <;> split <;> omega

-- Uniqueness of the seven base-16 digits, each in [0,7].
theorem unpack {p : List Nat} {x y} (len : p.length ≤ 7) (e : value p x = value p y) :
    ∀ j, j < 7 → total j p x = total j p y := by
  have digitEq (a b m n : Nat) (u : a ≤ 7) (v : b ≤ 7)
      (eq : a+16*m = b+16*n) : a=b ∧ m=n := by omega
  have lt (j z) := Nat.le_trans (total_le j p z) len
  unfold value at e
  have e' : total 0 p x + 16*(total 1 p x + 16*(total 2 p x + 16*(total 3 p x +
      16*(total 4 p x + 16*(total 5 p x + 16*total 6 p x))))) =
      total 0 p y + 16*(total 1 p y + 16*(total 2 p y + 16*(total 3 p y +
      16*(total 4 p y + 16*(total 5 p y + 16*total 6 p y))))) := by omega
  obtain ⟨h0,e1⟩ := digitEq _ _ _ _ (lt 0 x) (lt 0 y) e'
  obtain ⟨h1,e2⟩ := digitEq _ _ _ _ (lt 1 x) (lt 1 y) e1
  obtain ⟨h2,e3⟩ := digitEq _ _ _ _ (lt 2 x) (lt 2 y) e2
  obtain ⟨h3,e4⟩ := digitEq _ _ _ _ (lt 3 x) (lt 3 y) e3
  obtain ⟨h4,e5⟩ := digitEq _ _ _ _ (lt 4 x) (lt 4 y) e4
  obtain ⟨h5,h6⟩ := digitEq _ _ _ _ (lt 5 x) (lt 5 y) e5
  intro j hj
  have : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

theorem collision_sound {p : List Nat} {w : Nat} (ne : p ≠ []) (diff : w % 8 ≠ 0)
    (eq : weight (p.map makeTable) w = (p.map makeTable).length * bias) : Closed p := by
  intro s best
  have vp : Valid p := fun c hc => best.2.1 c (by simp [hc])
  have len := best.1
  rw [List.length_append] at len
  have v := weight_eq vp w
  rw [eq,List.length_map] at v
  have eqs := unpack (by omega : p.length ≤ 7) (Nat.add_left_cancel v)
  have same := good_suffix s p best.2.2.1 _ _ (decode_len _ _ _) (decode_len _ _ _) eqs
  cases p with
  | nil => exact ne rfl
  | cons c p =>
    simp only [decode,List.cons.injEq] at same
    exact changed ⟨w%8, Nat.mod_lt _ (by decide)⟩ diff same.1.symm

-- The stream is arbitrary. In particular, soundness does not rely on the
-- meaning of skip or on the certificate generator computing correct offsets.
theorem scan_sound {p : List Nat} {f : Nat → Nat → Bool}
    (step : ∀ i w, f i w = true → Closed (i::p))
    (lo w n : Nat) (h : scan f lo w n = true) : Region Closed p lo n := by
  induction n generalizing w with
  | zero => intro i hi he; omega
  | succ n ih =>
    change (f (lo+n) w && scan f lo (skip w) n) = true at h
    obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp h
    intro i hi he
    by_cases e : i = lo+n
    · rw [e]
      exact step _ _ a
    · exact ih (skip w) b i hi (by omega)

theorem check_sound (k : Nat) {p : List Nat} (ne : p ≠ []) {w}
    (h : check k p (p.map makeTable) w = true) : Closed p := by
  induction k generalizing p w with
  | zero => exact False.elim (Bool.false_ne_true h)
  | succ k ih =>
    change (if w%8 != 0 then weight (p.map makeTable) w == (p.map makeTable).length*bias
      else if w%16 == 8 then better p ((w >>> 4)%268435456)
      else if p.length < 7 then
        scan (fun i v => check k (i::p) (makeTable i::p.map makeTable) v)
          0 (w >>> 32) (p.headD 81)
      else false) = true at h
    split at h
    · exact collision_sound (w:=w) ne (bne_iff_ne.mp (by assumption)) (eq_of_beq h)
    split at h
    · exact better_sound h
    split at h
    · apply branch p (by assumption)
      exact scan_sound (fun i _ hv => ih (p:=i::p) (by simp) hv) _ _ _ h
    · contradiction

def rules : Rules where
  closed := Closed
  branch := branch
  checked p lo n w h :=
    scan_sound (p:=p)
      (f:=fun i v => check (7-p.length) (i::p) (makeTable i::p.map makeTable) v)
      (fun i _ hv => check_sound _ (p:=i::p) (by simp) hv) lo w n h

end MM
