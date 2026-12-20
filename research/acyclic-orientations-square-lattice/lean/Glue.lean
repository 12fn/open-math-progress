import Grid

namespace Grid
variable {m n k : ℕ}

def swap (a : AO m n 0 0) : AO n m 0 0 where
  h x y := a.v y x
  v x y := a.h y x
  inside := by simp
  zeroH x y d := a.zeroV y x (by tauto)
  zeroV x y d := a.zeroH y x (by tauto)
  acyclic := by
    obtain ⟨r,h,v⟩ := a.acyclic
    exact ⟨fun x y => r y x, fun x y i j => v y x j i, fun x y i j => h y x j i⟩
  rooted := by
    intro x y hx hy
    have w := a.rooted y x hy hx
    clear hx hy
    induction w with
    | root => exact .root
    | east i j e _ ih => exact .north j i e ih
    | west i j e _ ih => exact .south j i e ih
    | north i j e _ ih => exact .east j i e ih
    | south i j e _ ih => exact .west j i e ih

theorem symm (m n : ℕ) : a0 m n 0 0 = a0 n m 0 0 :=
  Nat.card_congr ⟨swap, swap, fun _ => rfl, fun _ => rfl⟩

def H (a : AO m n 0 0) (b : AO m k 0 0) : Array2 :=
  fun x y => if y ≤ n then a.h x y else b.h x (y-(n+1))

def V (a : AO m n 0 0) (b : AO m k 0 0) : Array2 :=
  fun x y => if y < n then a.v x y else if y = n then
    (if x ≤ m then 1 else 0) else b.v x (y-(n+1))

variable (a : AO m n 0 0) (b : AO m k 0 0)

theorem Htop (x y) : H a b x (n+1+y) = b.h x y := by
  simp [H, show ¬ n+1+y ≤ n by omega]

theorem Vtop (x y) : V a b x (n+1+y) = b.v x y := by
  simp [V, show ¬ n+1+y < n by omega, show ¬ n+1+y = n by omega]

theorem bottom (x y) (w : Reach m n 0 0 a.h a.v x y) :
    Reach m (n+1+k) 0 0 (H a b) (V a b) x y := by
  induction w with
  | root => exact .root
  | east i j e _ ih => exact .east i (by omega) (by simp [H,j,e]) ih
  | west i j e _ ih => exact .west i (by omega) (by simp [H,j,e]) ih
  | north i j e _ ih => exact .north i (by omega) (by simp [V,j,e]) ih
  | south i j e _ ih => exact .south i (by omega) (by simp [V,j,e]) ih

theorem top (x y) (w : Reach m k 0 0 b.h b.v x y) :
    Reach m (n+1+k) 0 0 (H a b) (V a b) x (n+1+y) := by
  induction w with
  | root =>
    exact .north (by omega) (by omega) (by simp [V])
      (bottom a b 0 n (a.rooted 0 n (by omega) le_rfl))
  | east i j e _ ih => exact .east i (by omega) (by rw [Htop,e]) ih
  | west i j e _ ih => exact .west i (by omega) (by rw [Htop,e]) ih
  | @north X Y i j e _ ih => exact .north (y:=n+1+Y) i (by omega) (by rw [Vtop,e]) ih
  | south i j e _ ih => exact .south i (by omega) (by rw [Vtop,e]) ih

theorem shift {i j z c : ℤ} (h : Step z i j) : Step z (i+c) (j+c) := by
  unfold Step at *
  omega

def stack : AO m (n+1+k) 0 0 where
  h := H a b
  v := V a b
  inside := by simp
  zeroH := by
    intro x y d
    unfold H
    split
    · exact a.zeroH _ _ (by omega)
    · exact b.zeroH _ _ (by omega)
  zeroV := by
    intro x y d
    unfold V
    split
    · exact a.zeroV _ _ (by omega)
    split
    · rw [if_neg (by omega)]
    · exact b.zeroV _ _ (by omega)
  acyclic := by
    obtain ⟨r,h,v⟩ := a.acyclic
    obtain ⟨p,f,g⟩ := b.acyclic
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.range (m+1))
      (fun x => r x n - p x 0) (by simp)
    let c := r i n - p i 0 + 1
    refine ⟨fun x y => if y ≤ n then r x y else p x (y-(n+1)) + c, ?_, ?_⟩
    · intro x y hx hy
      by_cases d : y ≤ n
      · simpa only [H, if_pos d] using h x y hx d
      · simp only [H, if_neg d]
        exact shift (f x _ hx (by omega))
    · intro x y hx hy
      rcases lt_trichotomy y n with d|d|d
      · simp only [V, if_pos d, if_pos d.le, if_pos (show y+1 ≤ n from d)]
        exact v x y hx d
      · subst y
        have u := hi x (Finset.mem_range.mpr (Nat.lt_succ_of_le hx))
        simp [V, hx, Step, c]
        omega
      · simp only [V, if_neg d.not_gt, if_neg d.ne', if_neg d.not_ge,
          if_neg (show ¬ y+1 ≤ n by omega), show y+1-(n+1) = (y-(n+1))+1 by omega]
        exact shift (g x _ hx (by omega))
  rooted := by
    intro x y hx hy
    by_cases d : y ≤ n
    · exact bottom a b x y (a.rooted x y hx d)
    · have u := top a b x (y-(n+1)) (b.rooted _ _ hx (by omega))
      rwa [show n+1+(y-(n+1)) = y by omega] at u

theorem super (m n k : ℕ) :
    a0 m n 0 0 * a0 m k 0 0 ≤ a0 m (n+1+k) 0 0 := by
  unfold a0
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective (fun z => stack z.1 z.2)
  rintro ⟨a,b⟩ ⟨f,g⟩ e
  have h : H a b = H f g := congrArg AO.h e
  have v : V a b = V f g := congrArg AO.v e
  apply Prod.ext
  · apply AO.ext
    · funext x y
      by_cases d : y ≤ n
      · simpa [H,d] using congrFun (congrFun h x) y
      · exact (a.zeroH x y (by omega)).trans (f.zeroH x y (by omega)).symm
    · funext x y
      by_cases d : y < n
      · simpa [V,d] using congrFun (congrFun v x) y
      · exact (a.zeroV x y (by omega)).trans (f.zeroV x y (by omega)).symm
  · apply AO.ext
    · funext x y
      simpa only [Htop] using congrFun (congrFun h x) (n+1+y)
    · funext x y
      simpa only [Vtop] using congrFun (congrFun v x) (n+1+y)

theorem positive (m n : ℕ) : 0 < a0 m n 0 0 := by
  have base : 0 < a0 0 0 0 0 := by
    apply Nat.card_pos_iff.mpr
    refine ⟨⟨⟨0,0,by simp, by simp, by simp, ⟨0, by simp⟩, ?_⟩⟩, inferInstance⟩
    intro x y hx hy
    have : x = 0 := by omega
    have : y = 0 := by omega
    subst x y
    exact .root
  have extend (u v) (e : 0 < a0 u 0 0 0) : 0 < a0 u v 0 0 := by
    induction v with
    | zero => exact e
    | succ v ih => exact lt_of_lt_of_le (Nat.mul_pos ih e) (super u v 0)
  apply extend
  rw [symm]
  exact extend 0 m base

#print axioms Grid.super
end Grid
