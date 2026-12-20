import Heap

/-! Kernel replay on base-1024 digits. No fixed-width machine arithmetic. -/
namespace Cup.Fast

def digit (n i : ℕ) : ℕ := (n >>> (10*i)) % 1024

theorem dig (n i) : digit n i = n / 1024^i % 1024 := by
  rw [digit,Nat.shiftRight_eq_div_pow,pow_mul]; rfl

theorem weight (k i : ℕ) : k <<< (10*i) = 1024^i * k := by
  rw [Nat.shiftLeft_eq,pow_mul,mul_comm]; rfl

theorem add_digit (n i k j : ℕ) (h : digit n i + k < 1024) :
    digit (n+(k <<< (10*i))) j = if j = i then digit n j + k else digit n j := by
  rw [dig] at h
  rw [weight,dig,dig]
  rcases lt_trichotomy j i with e|e|e
  · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ i by omega)
    rw [if_neg (ne_of_lt e), hr, pow_add, pow_succ, mul_assoc, mul_assoc,
      Nat.add_mul_div_left _ _ (by positivity),Nat.add_mul_mod_self_left]
  · subst j
    rw [if_pos rfl, Nat.add_mul_div_left _ _ (by positivity),Nat.add_mod,
      Nat.mod_eq_of_lt (show k < 1024 by omega),Nat.mod_eq_of_lt h]
  · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j by omega)
    rw [if_neg (ne_of_gt e), hr, pow_add, pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity)]
    have eq : (n / 1024^i + k) / 1024 = n / 1024^i / 1024 := by omega
    rw [eq]

theorem clear_digit (n i j : ℕ) :
    digit (n - (digit n i <<< (10*i))) j = if j = i then 0 else digit n j := by
  let k := digit n i
  have hk : k < 1024 := Nat.mod_lt _ (by decide)
  have e : k <<< (10*i) ≤ n := by
    rw [weight]
    simp only [k,dig]
    exact le_trans (Nat.mul_le_mul_left _ (Nat.mod_le _ _)) (Nat.mul_div_le n _)
  have hi : digit (n - (k <<< (10*i))) i = 0 := by
    rw [dig,weight,Nat.sub_mul_div]
    simp only [k,dig]; omega
  by_cases he : j = i
  · subst j; exact (by simpa using hi)
  have f := add_digit (n - (k <<< (10*i))) i k j (by omega)
  rw [Nat.sub_add_cancel e,if_neg he] at f
  rw [if_neg he]; exact f.symm

def fits (H n : ℕ) (c : Config) := ∀ p, p.length ≤ H → c p = digit n (idx p)

def act (bound x y a b n : ℕ) : ℕ :=
  let k := digit n x
  let v := digit n y
  if x < bound && y < bound && k == a+b && k != 0 && v != 0 && k+v < 1024 && ds x y a b then
    n - (k <<< (10*x)) + (k <<< (10*y))
  else 0

theorem act_zero (bound x y a b) : act bound x y a b 0 = 0 := by
  simp [act,digit]

theorem act_ok {H n x y a b} {c : Config} (f : fits H n c)
    (h : act (2^(H+1)) x y a b n ≠ 0) :
    ∃ d, Reach H c d ∧ fits H (act (2^(H+1)) x y a b n) d := by
  simp only [act] at h ⊢
  split at h
  · rename_i he
    rw [if_pos he]
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at he
    obtain ⟨⟨⟨⟨⟨⟨hx,hy⟩,hs⟩,hk⟩,hv⟩,hkv⟩,hd⟩ := he
    have hh := hd
    simp only [ds,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hh
    obtain ⟨p,rfl⟩ := surj x (by intro e; simp [e] at hh)
    obtain ⟨q,rfl⟩ := surj y (by intro e; simp [e] at hh)
    have lim (v : V) (e : idx v < 2^(H+1)) : v.length ≤ H := by
      by_contra hn
      exact (not_lt.mpr ((Nat.pow_le_pow_right (by decide) (by omega : H+1 ≤ v.length)).trans
        (bounds v).1)) e
    have hp := lim p hx
    have hq := lim q hy
    have hdist := ds_sound p q a b hd
    have ne : q ≠ p := by
      rintro rfl
      rw [dist_self] at hdist
      omega
    refine ⟨_, Reach.single _ p q hp hq (by rwa [f p hp]) (by rwa [f q hq])
      (by rw [f p hp,hs,hdist]),?_⟩
    intro r hr
    rw [add_digit _ _ _ _ (by rw [clear_digit, if_neg (mt (@idx_inj _ _) ne)]; omega),clear_digit]
    simp only [idx_inj.eq_iff,move,f p hp,f q hq,f r hr]
    by_cases e : r = q
    · simp [e,ne,add_comm]
    · simp [e]
  · contradiction

/-- Sixteen bits for each endpoint and five for each distance to the fork. Zero pads a block. -/
def jump (bound e n : ℕ) : ℕ :=
  if e = 0 then n else act bound (e % 65536) (e >>> 16 % 65536) (e >>> 32 % 32) (e >>> 37) n

def go (bound : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, n => n
  | k+1, e, n => go bound k (e >>> 42) (jump bound (e % 4398046511104) n)

def via (bound : ℕ) : List ℕ → ℕ → ℕ
  | [], n => n
  | e::l, n => via bound l (go bound 24 e n)

theorem jump_zero (bound e) : jump bound e 0 = 0 := by simp [jump, act_zero]

theorem go_zero (bound k e) : go bound k e 0 = 0 := by
  induction k generalizing e <;> simp [go,jump_zero, *]

theorem via_zero (bound l) : via bound l 0 = 0 := by
  induction l <;> simp [via,go_zero, *]

theorem go_ok {H n k e} {c : Config} (f : fits H n c)
    (h : go (2^(H+1)) k e n ≠ 0) :
    ∃ d, Reach H c d ∧ fits H (go (2^(H+1)) k e n) d := by
  induction k generalizing c n e with
  | zero => exact ⟨_,Reach.refl' _,f⟩
  | succ k ih =>
    rw [go] at h ⊢
    unfold jump at h ⊢
    split at h
    · rename_i he; rw [if_pos he]; exact ih f h
    · rename_i he; rw [if_neg he]
      have ok : ∀ v, go (2^(H+1)) k (e >>> 42) v ≠ 0 → v ≠ 0 := by
        rintro _ hn rfl; exact hn (go_zero _ _ _)
      obtain ⟨d,rd,fd⟩ := act_ok f (ok _ h)
      obtain ⟨z,rz,fz⟩ := ih fd h
      exact ⟨z,rd.trans' rz,fz⟩

theorem via_ok {H n l} {c : Config} (f : fits H n c)
    (h : via (2^(H+1)) l n ≠ 0) :
    ∃ d, Reach H c d ∧ fits H (via (2^(H+1)) l n) d := by
  induction l generalizing c n with
  | nil => exact ⟨_,Reach.refl' _,f⟩
  | cons e l ih =>
    rw [via] at h ⊢
    have ok : ∀ v, via (2^(H+1)) l v ≠ 0 → v ≠ 0 := by
      rintro _ hn rfl; exact hn (via_zero _ _)
    obtain ⟨d,rd,fd⟩ := go_ok f (ok _ h)
    obtain ⟨z,rz,fz⟩ := ih fd h
    exact ⟨z,rd.trans' rz,fz⟩

end Cup.Fast
