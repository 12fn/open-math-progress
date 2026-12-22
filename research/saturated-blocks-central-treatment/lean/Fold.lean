import Layout

/-! A change of coordinates in mirror pairs about a plot in the left half. -/

noncomputable section
namespace Centre
open Finset
variable {k : ℕ} {ρ : ℕ → ℝ}

/-- Nonnegativity of the Toeplitz quadratic form on a block. -/
def BlockPSD (ρ : ℕ → ℝ) (k : ℕ) :=
  ∀ z : Fin k → ℝ, 0 ≤ Q ρ z

def sameSide (ρ : ℕ → ℝ) (a b : ℕ) :=
  ρ (Nat.dist a b) - ρ a - ρ b + ρ 0

def across (ρ : ℕ → ℝ) (a b : ℕ) :=
  ρ (a+b) - ρ a - ρ b + ρ 0

lemma rectangle (hp : BlockPSD ρ k) (a b : ℕ) (hab : a+b < k) :
    0 ≤ sameSide ρ a b + across ρ a b := by
  let o : Fin k := ⟨0, by omega⟩
  let i : Fin k := ⟨a, by omega⟩
  let j : Fin k := ⟨b, by omega⟩
  let l : Fin k := ⟨a+b, hab⟩
  let z := fun t => diff o i t - diff j l t
  have form (f : Fin k → ℝ) : ∑ t, f t * z t = f o - f i - (f j - f l) := by
    simp only [z,diff,mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero,
      sum_ite_eq',mem_univ,if_true]
  have h := hp z
  have row (x : Fin k) : ∑ t, K ρ x t * z x * z t =
      (K ρ x o - K ρ x i - (K ρ x j - K ρ x l)) * z x := by
    rw [form (fun t => K ρ x t * z x)]
    ring
  unfold Q at h
  simp_rw [row] at h
  rw [form (fun x => K ρ x o - K ρ x i - (K ρ x j - K ρ x l))] at h
  simp only [K,o,i,j,l,Nat.dist_self,Nat.dist_zero_left,Nat.dist_zero_right,
    Nat.dist_comm b a] at h
  have e₁ : Nat.dist a (a+b) = b := by unfold Nat.dist; omega
  have e₂ : Nat.dist b (a+b) = a := by unfold Nat.dist; omega
  simp only [e₁,e₂,Nat.dist_comm (a+b) a,Nat.dist_comm (a+b) b] at h
  unfold sameSide across
  linarith only [h]

lemma parallel (hρ : Antitone ρ) (a b : ℕ) :
    0 ≤ sameSide ρ a b - across ρ a b := by
  unfold sameSide across
  linarith only [hρ (show Nat.dist a b ≤ a+b by unfold Nat.dist; omega)]

def G (ρ : ℕ → ℝ) (c i j : Fin k) :=
  K ρ i j - K ρ c j - (K ρ i c - K ρ c c)

lemma Gsymm (c i j : Fin k) : G ρ c i j = G ρ c j i := by
  unfold G K
  rw [Nat.dist_comm i.val j.val, Nat.dist_comm c.val j.val, Nat.dist_comm i.val c.val]
  ring

/-- Take absolute values in the sum and difference coordinates, giving
the nonnegative difference to the right. Fixed points just take absolute value. -/
def foldAt (m : Fin k) (x : Fin k → ℝ) (i : Fin k) :=
  (|x i + x (mir m i)| +
    if mir m i ≤ i then |x i - x (mir m i)| else -|x i - x (mir m i)|) / 2

lemma foldPair (m : Fin k) (x : Fin k → ℝ) (i : Fin k) (hi : mir m i ≤ i) :
    foldAt m x i + foldAt m x (mir m i) = |x i + x (mir m i)| ∧
    foldAt m x i - foldAt m x (mir m i) = |x i - x (mir m i)| := by
  rcases hi.eq_or_lt with h|h
  · simp only [foldAt,h,le_refl,if_true,sub_self,abs_zero,add_zero]
    exact ⟨by ring, trivial⟩
  simp only [foldAt,mir2,if_pos hi,if_neg (not_le_of_gt h),
    add_comm (x (mir m i)) (x i),abs_sub_comm (x (mir m i)) (x i)]
  constructor <;> ring

lemma foldFixed (m : Fin k) (x : Fin k → ℝ) (i : Fin k) (hi : mir m i = i) :
    foldAt m x i = |x i| := by
  simp only [foldAt,hi,le_refl,if_true,sub_self,abs_zero,add_zero,
    ← two_mul,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  ring

lemma foldSq (m : Fin k) (x : Fin k → ℝ) :
    ∑ i, (foldAt m x i)^2 = ∑ i, (x i)^2 := by
  have aux (i : Fin k) (hi : mir m i ≤ i) :
      (foldAt m x i)^2 + (foldAt m x (mir m i))^2 = (x i)^2 + (x (mir m i))^2 := by
    obtain ⟨a,b⟩ := foldPair m x i hi
    have p := congrArg (fun u => u^2) a
    have q := congrArg (fun u => u^2) b
    simp only [sq_abs] at p q
    linarith only [p,q]
  apply mul_left_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0)
  rw [← orbit m (fun i => (foldAt m x i)^2), ← orbit m (fun i => (x i)^2)]
  apply sum_congr rfl
  intro i _
  rcases le_total (mir m i) i with h|h
  · exact aux i h
  have t := aux (mir m i) (by rwa [mir2])
  rw [mir2] at t
  exact (add_comm ..).trans (t.trans (add_comm ..))

lemma foldSum (m : Fin k) (x : Fin k → ℝ) : 0 ≤ ∑ i, foldAt m x i := by
  have pos : 0 ≤ ∑ i, (foldAt m x i + foldAt m x (mir m i)) := by
    apply sum_nonneg
    intro i _
    rcases le_total (mir m i) i with h|h
    · rw [(foldPair m x i h).1]; exact abs_nonneg _
    have t := (foldPair m x (mir m i) (by rwa [mir2])).1
    rw [mir2] at t
    rw [add_comm,t]; exact abs_nonneg _
  rw [orbit m (foldAt m x)] at pos
  linarith only [pos]

def interaction (ρ : ℕ → ℝ) (c m : Fin k) (x : Fin k → ℝ) (i j : Fin k) :=
  G ρ c i j*x i*x j + G ρ c i (mir m j)*x i*x (mir m j) +
  (G ρ c (mir m i) j*x (mir m i)*x j +
   G ρ c (mir m i) (mir m j)*x (mir m i)*x (mir m j))

lemma interchange (c m : Fin k) (x : Fin k → ℝ) (i j : Fin k) :
    interaction ρ c m x i j = interaction ρ c m x j i := by
  unfold interaction
  rw [Gsymm c i j, Gsymm c i (mir m j), Gsymm c (mir m i) j,
    Gsymm c (mir m i) (mir m j)]
  ring

lemma interaction_sum (c m : Fin k) (x : Fin k → ℝ) :
    ∑ i, ∑ j, interaction ρ c m x i j = 2 * (2 * Q ρ (anchor c x)) := by
  rw [Qanchor]
  let g := fun i j => G ρ c i j*x i*x j
  have t (i : Fin k) : ∑ j, interaction ρ c m x i j =
      2 * ∑ j, g i j + 2 * ∑ j, g (mir m i) j := by
    rw [← orbit m (g i), ← orbit m (g (mir m i)), ← sum_add_distrib]; rfl
  simp_rw [t]
  exact orbit m (fun i => 2 * ∑ j, g i j) |>.trans (by rw [← mul_sum]; rfl)

lemma incProd {A u v : ℝ} (h : 0 ≤ A) : A * u * v ≤ A * |u| * |v| := by
  rw [mul_assoc, mul_assoc, ← abs_mul]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) h

lemma comparePairs (hρ : Antitone ρ) (hp : BlockPSD ρ k)
    (c m : Fin k) (hm : m.val = 2*c.val)
    (x : Fin k → ℝ) (i j : Fin k) (hi : mir m i ≤ i) (hj : mir m j ≤ j)
    (ti : i ≤ m) (tj : j ≤ m) :
    interaction ρ c m x i j ≤ interaction ρ c m (foldAt m x) i j := by
  have vi : (mir m i).val = m.val - i.val := by rw [mir, if_pos ti]
  have vj : (mir m j).val = m.val - j.val := by rw [mir, if_pos tj]
  let a := i.val - c.val
  let b := j.val - c.val
  let A := sameSide ρ a b
  let B := across ρ a b
  have aa : G ρ c i j = A := by
    have g : Nat.dist i.val j.val = Nat.dist a b := by unfold Nat.dist a b; omega
    have h : Nat.dist c.val j.val = b := by unfold Nat.dist b; omega
    have l : Nat.dist i.val c.val = a := by unfold Nat.dist a; omega
    unfold G K A sameSide
    rw [g,h,l,Nat.dist_self]; ring
  have ab : G ρ c i (mir m j) = B := by
    have g : Nat.dist i.val (mir m j).val = a+b := by unfold Nat.dist a b; omega
    have h : Nat.dist c.val (mir m j).val = b := by unfold Nat.dist b; omega
    have l : Nat.dist i.val c.val = a := by unfold Nat.dist a; omega
    unfold G K B across
    rw [g,h,l,Nat.dist_self]; ring
  have ba : G ρ c (mir m i) j = B := by
    have g : Nat.dist (mir m i).val j.val = a+b := by unfold Nat.dist a b; omega
    have h : Nat.dist c.val j.val = b := by unfold Nat.dist b; omega
    have l : Nat.dist (mir m i).val c.val = a := by unfold Nat.dist a; omega
    unfold G K B across
    rw [g,h,l,Nat.dist_self]; ring
  have bb : G ρ c (mir m i) (mir m j) = A := by
    have g : Nat.dist (mir m i).val (mir m j).val = Nat.dist a b := by
      unfold Nat.dist a b; omega
    have h : Nat.dist c.val (mir m j).val = b := by unfold Nat.dist b; omega
    have l : Nat.dist (mir m i).val c.val = a := by unfold Nat.dist a; omega
    unfold G K A sameSide
    rw [g,h,l,Nat.dist_self]; ring
  have form (y : Fin k → ℝ) : 2 * interaction ρ c m y i j =
      (A+B) * (y i+y (mir m i)) * (y j+y (mir m j)) +
      (A-B) * (y i-y (mir m i)) * (y j-y (mir m j)) := by
    unfold interaction; rw [aa,ab,ba,bb]; ring
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  rw [form, form, (foldPair m x i hi).1, (foldPair m x j hj).1,
    (foldPair m x i hi).2, (foldPair m x j hj).2]
  exact add_le_add (incProd (rectangle hp a b (by unfold a b; omega)))
    (incProd (parallel hρ a b))

lemma compareExtra (hρ : Antitone ρ) (hp : BlockPSD ρ k)
    (c m : Fin k) (hm : m.val = 2*c.val)
    (x : Fin k → ℝ) (i j : Fin k) (hi : mir m i ≤ i) (ti : i ≤ m) (tj : m < j) :
    interaction ρ c m x i j ≤ interaction ρ c m (foldAt m x) i j := by
  have vi : (mir m i).val = m.val - i.val := by rw [mir, if_pos ti]
  have vj : mir m j = j := if_neg (not_le_of_gt tj)
  let a := i.val - c.val
  let b := j.val - c.val
  let A := sameSide ρ a b
  let B := across ρ a b
  have aa : G ρ c i j = A := by
    have g : Nat.dist i.val j.val = Nat.dist a b := by unfold Nat.dist a b; omega
    have h : Nat.dist c.val j.val = b := by unfold Nat.dist b; omega
    have l : Nat.dist i.val c.val = a := by unfold Nat.dist a; omega
    unfold G K A sameSide
    rw [g,h,l,Nat.dist_self]; ring
  have ba : G ρ c (mir m i) j = B := by
    have g : Nat.dist (mir m i).val j.val = a+b := by unfold Nat.dist a b; omega
    have h : Nat.dist c.val j.val = b := by unfold Nat.dist b; omega
    have l : Nat.dist (mir m i).val c.val = a := by unfold Nat.dist a; omega
    unfold G K B across
    rw [g,h,l,Nat.dist_self]; ring
  have form (y : Fin k → ℝ) : interaction ρ c m y i j =
      (A+B) * (y i+y (mir m i)) * y j +
      (A-B) * (y i-y (mir m i)) * y j := by
    unfold interaction; rw [vj,aa,ba]; ring
  rw [form, form, (foldPair m x i hi).1, (foldPair m x i hi).2, foldFixed m x j vj]
  exact add_le_add (incProd (rectangle hp a b (by unfold a b; omega)))
    (incProd (parallel hρ a b))

lemma compareRight (hρ : Antitone ρ) (hp : BlockPSD ρ k)
    (c m : Fin k) (hm : m.val = 2*c.val)
    (x : Fin k → ℝ) (i j : Fin k) (hi : mir m i ≤ i) (hj : mir m j ≤ j) :
    interaction ρ c m x i j ≤ interaction ρ c m (foldAt m x) i j := by
  rcases le_or_gt i m with ti|ti <;> rcases le_or_gt j m with tj|tj
  · exact comparePairs hρ hp c m hm x i j hi hj ti tj
  · exact compareExtra hρ hp c m hm x i j hi ti tj
  · rw [interchange, interchange _ _ (foldAt m x)]
    exact compareExtra hρ hp c m hm x j i hj tj ti
  · have vi : mir m i = i := if_neg (not_le_of_gt ti)
    have vj : mir m j = j := if_neg (not_le_of_gt tj)
    have h : 0 ≤ G ρ c i j := by
      unfold G K
      rw [Nat.dist_self]
      rcases le_total i j with e|e
      · linarith only [hρ (show Nat.dist i.val j.val ≤ Nat.dist c.val j.val by
            unfold Nat.dist; omega), hρ (Nat.zero_le (Nat.dist i.val c.val))]
      · linarith only [hρ (show Nat.dist i.val j.val ≤ Nat.dist i.val c.val by
            unfold Nat.dist; omega), hρ (Nat.zero_le (Nat.dist c.val j.val))]
    unfold interaction
    rw [vi,vj,foldFixed m x i vi,foldFixed m x j vj]
    exact add_le_add (add_le_add (incProd h) (incProd h)) (add_le_add (incProd h) (incProd h))

theorem foldQ (hρ : Antitone ρ) (hp : BlockPSD ρ k)
    (c m : Fin k) (hm : m.val = 2*c.val) (x : Fin k → ℝ) :
    Q ρ (anchor c x) ≤ Q ρ (anchor c (foldAt m x)) := by
  have e (y : Fin k → ℝ) (i j : Fin k) :
      interaction ρ c m y (mir m i) j = interaction ρ c m y i j := by
    unfold interaction; rw [mir2,add_comm]
  have aux (i j : Fin k) (hj : mir m j ≤ j) :
      interaction ρ c m x i j ≤ interaction ρ c m (foldAt m x) i j := by
    rcases le_total (mir m i) i with h|h
    · exact compareRight hρ hp c m hm x i j h hj
    · rw [← e x i, ← e (foldAt m x) i]
      exact compareRight hρ hp c m hm x _ j (by rwa [mir2]) hj
  suffices ∑ i, ∑ j, interaction ρ c m x i j ≤
      ∑ i, ∑ j, interaction ρ c m (foldAt m x) i j by
    rw [interaction_sum,interaction_sum] at this
    linarith only [this]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rcases le_total (mir m j) j with h|h
  · exact aux i j h
  · rw [interchange,interchange _ _ (foldAt m x), ← e x j, ← e (foldAt m x) j,
        interchange,interchange _ _ (foldAt m x)]
    exact aux i _ (by rw [mir2]; exact h)

def LowerMiddle (c : Fin k) := Middle c ∧ 2*c.val < k

lemma foldStep (hρ : Antitone ρ) (hp : BlockPSD ρ k)
    (c : Fin k) (hc : 2*c.val < k) (z : Fin k → ℝ) (hz : ∑ i, z i = 0) :
    ∃ w : Fin k → ℝ, (∑ i, w i) = 0 ∧ w c ≤ 0 ∧ (∀ i, c < i → 0 ≤ w i) ∧
      Free c w = Free c z ∧ Q ρ z ≤ Q ρ w := by
  let m : Fin k := ⟨2*c.val, hc⟩
  have hm : m.val = 2*c.val := rfl
  let x := fun i => if i = c then (0 : ℝ) else z i
  have xc : x c = 0 := by simp [x]
  have t (i : Fin k) : x i = z i - if i = c then z i else 0 := by
    unfold x; split <;> simp
  have sx : ∑ i, x i = -z c := by
    simp only [t, sum_sub_distrib, hz, sum_ite_eq', mem_univ, if_true, zero_sub]
  have a : anchor c x = z := by
    funext i; unfold anchor; rw [sx]
    by_cases e : i = c <;> simp [x,e]
  have mc : mir m c = c := by
    rw [mir,if_pos (show c ≤ m by omega)]; ext; simp only; omega
  have fc : foldAt m x c = 0 := by rw [foldFixed m x c mc,xc,abs_zero]
  have eqFree (u : Fin k → ℝ) (hu : u c = 0) : Free c (anchor c u) = ∑ i, (u i)^2 := by
    rw [sqFree]
    apply sum_congr rfl
    intro i _
    by_cases e : i = c <;> simp [anchor,e,hu]
  refine ⟨anchor c (foldAt m x), ?_, ?_, ?_, ?_, ?_⟩
  · simp [anchor, sum_sub_distrib]
  · simpa [anchor,fc] using foldSum m x
  · intro i hi
    have h : mir m i ≤ i := by
      unfold mir; split
      · simp only [Fin.le_def]; omega
      · exact le_rfl
    rw [anchor,if_neg hi.ne',sub_zero,foldAt,if_pos h]
    positivity
  · rw [eqFree _ fc,foldSq,← eqFree x xc,a]
  · simpa only [a] using foldQ hρ hp c m hm x

end Centre
