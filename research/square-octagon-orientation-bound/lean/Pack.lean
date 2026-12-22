import Glue
namespace Oct
open Port
def origin : V := (0,0,N)
noncomputable def count (m n : ℕ) := a₀ m n origin

variable {m n a b : ℕ} {r : V}

theorem empty (h : m = 0 ∨ n = 0) (r : V) : 1 ≤ a₀ m n r := by
  have no (v) (i : inside m n v) : False := by unfold inside at i; omega
  have e (u v) (i : Edge m n u v) : False := no u (endpoints i).1
  apply Nat.card_pos_iff.mpr
  exact ⟨⟨⟨fun _ _ => 0, fun _ _ _ => rfl, fun u v i => (e u v i).elim,
    ⟨1,fun _ => 0,by decide,fun u v i => (e u v i).elim⟩,
    fun v i => (no v i).elim⟩⟩,inferInstance⟩

theorem root_eq (hr : inside m n r) : a₀ m n r = count m n := by
  have ho : inside m n origin := by simpa [origin,inside] using
    (show 0 < m ∧ 0 < n by unfold inside at hr; omega)
  have f (s q : V) (hq : inside m n q) : a₀ m n s ≤ a₀ m n q := by
    have p : inside (m+0) n q := hq
    exact le_trans (Nat.le_mul_of_pos_right _ (empty (Or.inl rfl : 0 = 0 ∨ n = 0) origin))
      (horiz (a := m) (c := 0) p)
  exact le_antisymm (f _ _ ho) (f _ _ hr)

theorem positive (m n : ℕ) : 1 ≤ count m n := by
  by_cases z : m = 0 ∨ n = 0
  · exact empty z origin
  let t : V → ℤ := fun v => match v.2.2 with
    | N => 0 | W => 1 | S => 2 | E => 3
  let f : Field := fun u v => if t u < t v then 1 else 0
  have h : Ranked m n f t := by
    intro u v e
    cases e <;> simp [f,t]
  obtain ⟨g,_⟩ := realize h (r := origin) (by dsimp [inside,origin]; omega)
  exact Nat.card_pos_iff.mpr ⟨⟨g⟩,inferInstance⟩

theorem pack1 (a m : ℕ) (_ha : 0 < a) (p : ℕ → ℕ) (pos : ∀ k, 1 ≤ p k)
    (add : ∀ k, p a * p k ≤ p (a+k)) :
    p a ^ (m/a) ≤ p m := by
  have h (j k : ℕ) : p a ^ j ≤ p (a*j+k) := by
    induction j with
    | zero => simpa using pos k
    | succ j ih =>
      rw [pow_succ', Nat.mul_succ, Nat.add_comm (a*j), Nat.add_assoc]
      exact le_trans (Nat.mul_le_mul_left _ ih) (add _)
  simpa only [Nat.div_add_mod] using h (m/a) (m%a)

theorem pack (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) (_hn : 0 < n) :
    count a b ^ ((m/a)*(n/b)) ≤ count m n := by
  have h := pack1 a m ha (fun k => count k b) (fun k => positive k b)
    (fun k => horiz (a := a) (c := k) (r := origin) (by dsimp [inside,origin]; omega))
  have v := pack1 b n hb (fun k => count m k) (fun k => positive m k)
    (fun k => vert (b := b) (d := k) (r := origin) (by dsimp [inside,origin]; omega))
  rw [pow_mul]
  exact le_trans (Nat.pow_le_pow_left h _) v
end Oct
