import Basic
open Finset
namespace OrdinalSched
variable {m : ℕ} {X : Input} {t : Schedule m}

def unitAt (j k : ℕ) : ℝ := if j ≤ k then 1 else 0
def rank (k : ℕ) : ℝ := k
def price (X : Input) (j : ℕ) := ev X (unitAt j)
def volume (X : Input) := ev X rank

theorem ordered (g : Good X) {a b : ℕ} (h : a ≤ b) : price X b ≤ price X a := by
  apply eval_mono g
  intro k
  unfold unitAt
  split_ifs <;> first | norm_num1; done | omega

theorem bulk (f : fits t X) : volume X ≤ m := by
  have h : rank = ∑ i, rc t i := by
    ext k
    simp [rc, rank, sum_apply, ← Nat.cast_sum, t.total]
  unfold volume
  rw [h, map_sum]
  simpa [load] using sum_le_sum (s := univ) (fun i _ => f i)

theorem single (g : Good X) (f : fits t X) {i : Fin m} {a u : ℕ}
    (h : u ≤ t.c i a) : (u : ℝ) * price X a ≤ 1 := by
  have h' : ev X ((u:ℝ) • unitAt a) ≤ load t X i := by
    apply eval_mono g
    intro k
    simp [unitAt, rc]
    split
    · rename_i e
      simpa using h.trans (t.mono i e)
    · simp
  rw [map_smul, smul_eq_mul] at h'
  exact h'.trans (f i)

theorem two (g : Good X) (f : fits t X) {i : Fin m} {a b u v : ℕ}
    (h : u ≤ t.c i a) (h' : u + v ≤ t.c i b) (hab : a ≤ b) :
    (u:ℝ)*price X a + (v:ℝ)*price X b ≤ 1 := by
  have e : ev X ((u:ℝ) • unitAt a + (v:ℝ) • unitAt b) ≤ load t X i := by
    apply eval_mono g
    intro k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitAt, rc]
    by_cases hb : b ≤ k
    · simp [hb, hab.trans hb, ← Nat.cast_add, h'.trans (t.mono i hb)]
    by_cases ha : a ≤ k
    · simp [ha,hb,h.trans (t.mono i ha)]
    · simp [ha,hb]
  simp only [map_add,map_smul,smul_eq_mul] at e
  exact e.trans (f i)

theorem pay (g : Good X) (f : fits t X) {a : ℕ} (h : 1 ≤ a) :
    price X a ≤ 1 := by
  obtain ⟨i,hi⟩ : ∃ i, 1 ≤ t.c i a := by
    by_contra! e
    have he (i) : t.c i a = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (e i))
    have := t.total a
    simp [he] at this
    omega
  simpa using single g f hi

theorem budget (w : Fin m → ℕ) {K : ℕ} (h : ∀ i, w i ≤ K) : ∑ i, w i ≤ m*K := by
  simpa using sum_le_sum (s := univ) (fun i _ => h i)

theorem pair (g : Good X) (f : fits t X) :
    price X m + price X (m+1) ≤ 1 := by
  by_contra! he
  have ord := ordered g (Nat.le_succ m)
  have h (i) : t.c i m ≤ 1 := by
    by_contra! e
    have := single g f (show 2 ≤ t.c i m by omega)
    norm_num at this
    linarith
  have allone (i) : t.c i m = 1 := by
    by_contra hn
    have e (j : Fin m) : t.c j m + (if i = j then 1 else 0) ≤ 1 := by
      split
      · subst j; have := h i; omega
      · exact h j
    have := sum_le_sum (s := univ) (fun j _ => e j)
    simp [sum_add_distrib,t.total] at this
  have h' (i) : t.c i (m+1) ≤ 1 := by
    by_contra! e
    have := two g f (le_of_eq (allone i).symm) (show 1+1 ≤ t.c i (m+1) by omega)
      (Nat.le_succ m)
    norm_num at this
    linarith
  have := sum_le_sum (s := univ) (fun i _ => h' i)
  simp [t.total] at this
end OrdinalSched
