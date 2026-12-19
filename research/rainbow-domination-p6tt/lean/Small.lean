import Bounds
open scoped Fin.CommRing
namespace Rainbow
set_option autoImplicit false
variable {k t w j n m i h : ℕ}
-- A cut in index order keeps the pending outer state and t inner states.
def index (t : ℕ) (a : D k) (s : ℕ → D k) := addr 1 s t + (k+3)^t*a.val

lemma index_lt (t : ℕ) (a : D k) (s : ℕ → D k) : index t a s < (k+3)^(t+1) := by
  have bd : addr 1 s t < (k+3)^t := by
    induction t with
    | zero => simp [addr,off]
    | succ t ih =>
      rw [addr,off,Finset.sum_range_succ,stepSize,one_mul,pow_succ]
      have m := Nat.mul_le_mul_left ((k+3)^t) (s t).isLt
      rw [Nat.mul_succ] at m
      unfold addr off at ih; omega
  have m := Nat.mul_le_mul_left ((k+3)^t) a.isLt
  rw [Nat.mul_succ] at m
  rw [index,pow_succ]; omega

def displacement (w t i : ℕ) (a c : D k) :=
  stepSize k w t*a.val + stepSize k w i*c.val
lemma index_eq (a : D k) (s : ℕ → D k) (hi : i < t) :
    w * index t a s = displacement w t i a (s i) + off (hole k w i) s t := by
  have e : w*addr 1 s t = addr w s t := by
    unfold addr off stepSize
    rw [Finset.mul_sum]; simp [Nat.mul_assoc]
  rw [index,Nat.mul_add,e,decomp s hi,displacement]; unfold stepSize; ring

def smallMask (k w t i len : ℕ) := spray (k+3) (hole k w i) (ones len) t

def advance (k t w m i x : ℕ) :=
  joinBits (List.finRange (k+3)) fun d =>
    joinBits (choices (k := k) d) fun (a,b,c) =>
      ((x >>> displacement w t i a c) &&& smallMask k w t i (w-m*cost b d))
        <<< (displacement w t i b d + m*cost b d)

lemma advance_bit {x : ℕ} {a b : D k} {s z : ℕ → D k} (hi : i < t)
    (e : Cell a b (s i) (z i)) (eq : ∀ r, r ≠ i → r < t → s r = z r)
    (hx : has x (w*index t a s+j)) (hj : j + m*cost b (z i) < w) :
    has (advance k t w m i x) (w*index t b z+(j + m*cost b (z i))) := by
  have same : off (hole k w i) s t = off (hole k w i) z t := by
    apply Finset.sum_congr rfl
    intro r hr
    by_cases g : r = i
    · simp [hole,g]
    rw [eq r g (Finset.mem_range.mp hr)]
  apply has_join _ (List.mem_finRange (z i))
  apply has_join _ (choice_mem e)
  apply move hx
  · rw [index_eq a s hi]; omega
  · rw [index_eq a s hi,add_assoc,Nat.add_sub_cancel_left]
    exact spray_bit (has_ones (by omega)) _ s t
  · rw [index_eq a s hi,index_eq b z hi,same]; ring

def scan (k t w m x : ℕ) : ℕ → ℕ
  | 0 => x
  | r+1 => advance k t w m (r%t) (scan k t w m x r)

-- A batch of m possible starting cuts. The additional inner index tracks
-- which starting cut we used. The other coordinate tracks weight.
def diag (w m start x : ℕ) := fan (x <<< (w*start)) (w+1) m
lemma diag_bit {start x r : ℕ} (hr : r < m) (h : has x i) :
    has (diag w m start x) (w*(start+r)+(r+i)) := by
  rw [show w*(start+r)+(r+i) = (w+1)*r+(w*start+i) by ring]
  exact fan_bit (shift h _) _ hr

def smallCheck (k t h m start : ℕ) :=
  let w := m*h
  let x := diag w m start (fan 1 m h)
  let y := diag w m start (1 <<< (m*(h-1)))
  scan k t w m x (6*t) &&& y = 0
instance (k t h m start : ℕ) : Decidable (smallCheck k t h m start) := by
  unfold smallCheck; dsimp only; infer_instance

theorem small_sound [NeZero t] (ht : t = 2 ∨ t = 3) (hm : m > 0)
    (check : ∀ z : Fin (((k+3)^(t+1)+m-1)/m), smallCheck k t h m (z.val*m))
    (g : Grid k (6*t) t w) : h ≤ w := by
  obtain ⟨u,v,hc,rfl⟩ := g
  let a (i : ℕ) := u (i : Fin (6*t))
  let z (i r : ℕ) := v ((i + ((r+t-i%t)%t) : ℕ) : Fin (6*t))
  let amount (i : ℕ) := cost (u ((i : Fin (6*t))+1)) (v ((i : Fin (6*t))+↑t))
  let pay (n : ℕ) := ∑ i ∈ Finset.range n, amount i
  have tot : pay (6*t) = ∑ i, cost (u (i+1)) (v (i+↑t)) := by
    unfold pay
    rw [← Fin.sum_univ_eq_sum_range]
    simp [amount]
  rw [← tot]
  by_contra! bad
  let N := 6*t
  let base := index t (a 0) (z 0)
  let r := base % m
  let start := base / m * m
  have er : base = start+r := by
    unfold start r; rw [Nat.mul_comm,Nat.div_add_mod]
  have hr : r < m := Nat.mod_lt _ hm
  have br : base/m < ((k+3)^(t+1)+m-1)/m := by
    rw [Nat.lt_div_iff_mul_lt hm]
    have hb : base < (k+3)^(t+1) := index_lt _ _ _
    unfold start at er; omega
  let W := m*h
  let x := diag W m start (fan 1 m h)
  let extra := h-1-pay N
  have hn : pay N < h := bad
  have init : has x (W*base+(r+m*extra)) := by
    rw [er]
    apply diag_bit hr
    simpa using fan_bit (a := extra) (q := h) (i := 0) (x := 1)
      (by decide) m (by unfold extra; omega)
  have state (i : ℕ) (hi : i ≤ N) :
      has (scan k t W m x i) (W*index t (a i) (z i) + (r+m*(extra+pay i))) := by
    induction i with
    | zero =>
      have e : pay 0 = 0 := by simp [pay]
      rw [e,add_zero]; exact init
    | succ i ih =>
      have p : pay (i+1) = pay i + amount i := Finset.sum_range_succ _ _
      have le : pay (i+1) ≤ pay N := by
        unfold pay
        conv_rhs => rw [← Nat.add_sub_of_le hi, Finset.sum_range_add]
        omega
      have l : z i (i%t) = v ↑i := by
        unfold z; rw [show i%t+t-i%t = t by omega,Nat.mod_self,add_zero]
      have b : z (i+1) (i%t) = v ((i : Fin (6*t)) + ↑t) := by
        unfold z
        rw [show i+1+((i%t+t-(i+1)%t)%t) = i+t by rcases ht with rfl|rfl <;> omega,
          Nat.cast_add]
      have e : Cell (a i) (a (i+1)) (z i (i%t)) (z (i+1) (i%t)) := by
        rw [l,b]; simp only [a,Nat.cast_add,Nat.cast_one]; exact hc _
      have c : cost (a (i+1)) (z (i+1) (i%t)) = amount i := by
        rw [b]; simp [a,amount]
      have eq (j : ℕ) (hj : j ≠ i%t) (lt : j < t) : z i j = z (i+1) j := by
        unfold z
        rw [show i+((j+t-i%t)%t) = i+1+((j+t-(i+1)%t)%t) by rcases ht with rfl|rfl <;> omega]
      have bnd : extra+pay i+amount i < h := by unfold extra; omega
      have mul := Nat.mul_le_mul_left m bnd
      rw [Nat.mul_succ,Nat.mul_add m (extra+pay i)] at mul
      rw [scan,p,← add_assoc extra,Nat.mul_add m (extra+pay i),← add_assoc r,← c]
      apply advance_bit (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne t))) e _ (ih (by omega))
      · rw [c]; unfold W; omega
      · exact eq
  have closes : index t (a N) (z N) = base := by
    have e : a N = a 0 := by simp [a,N]
    have f : z N = z 0 := by
      funext i
      unfold z N
      rw [Nat.mul_mod_left,Nat.cast_add,Fin.natCast_eq_zero.mpr (dvd_refl (6*t))]
      simp
    rw [e,f]
  have hh := state N le_rfl
  rw [closes, show extra+pay N = h-1 by unfold extra; omega,er] at hh
  have hit := (has_and ..).mpr ⟨hh,diag_bit (w := W) (start := start) hr
      (x := 1 <<< (m*(h-1))) (by simp [has,Nat.shiftLeft_eq])⟩
  have neg : scan k t W m x N &&& diag W m start (1 <<< (m*(h-1))) = 0 :=
    check ⟨base/m,br⟩
  rw [neg] at hit; simp [has] at hit
end Rainbow
