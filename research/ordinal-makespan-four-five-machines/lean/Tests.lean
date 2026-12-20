import Basic
open Finset
namespace OrdinalSched

variable {m : ℕ} {s : Schedule m}
theorem relabel (s : Schedule m) (start : ∀ i, s.c i m ≤ 1) :
    ∃ e : Fin m ≃ Fin m, ∀ i : Fin m, 1 ≤ s.c (e i) (i.val+1) := by
  have step (j : Fin m) : ∃ i, s.c i j < s.c i (j.val+1) := by
    by_contra! h
    have := sum_le_sum (s := univ) (fun i _ => h i)
    simp [s.total] at this
  choose g hg using step
  have ne (i j : Fin m) (lt : i.val < j.val) : g i ≠ g j := by
    intro h
    have hi := hg i
    rw [h] at hi
    have := hg j
    have := s.mono (g j) (show i.val + 1 ≤ j.val by omega)
    have := s.mono (g j) (show j.val + 1 ≤ m by omega)
    have := start (g j)
    omega
  have inj : Function.Injective g := by
    intro i j h
    have := mt (ne i j) (not_not.mpr h)
    have := mt (ne j i) (not_not.mpr h.symm)
    omega
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj), ?_⟩
  intro i
  change 1 ≤ s.c (g i) (i.val + 1)
  have := hg i
  omega

-- Four nested count vectors at the breakpoints. Repeated vectors allow
-- shorter certificates to use the same lemma.
theorem offline (a b c d : ℕ) (A B C D : Fin m → ℕ)
    (nested : ∀ i, A i ≤ B i ∧ B i ≤ C i ∧ C i ≤ D i)
    (sums : (∑ i, A i) = a ∧ (∑ i, B i) = b ∧ (∑ i, C i) = c ∧ (∑ i, D i) = d)
    (hm : 0 < m) :
    ∃ t : Schedule m, ∀ i, t.c i a ≤ A i ∧ t.c i b ≤ B i ∧
        t.c i c ≤ C i ∧ t.c i d ≤ D i := by
  let cap (i : Fin m) (k : ℕ) :=
    if k ≤ a then A i else if k ≤ b then B i else if k ≤ c then C i else
      if k ≤ d then D i else D i + k
  have inc (i) : Monotone (cap i) := by
    intro j k le
    have := nested i
    unfold cap
    split_ifs <;> omega
  have cov (k) : k ≤ ∑ i, cap i k := by
    by_cases ha : k ≤ a
    · simp [cap, ha, sums.1]
    by_cases hb : k ≤ b
    · simp [cap,ha,hb,sums.2.1]
    by_cases hc : k ≤ c
    · simp [cap,ha,hb,hc,sums.2.2.1]
    by_cases hd : k ≤ d
    · simp [cap,ha,hb,hc,hd,sums.2.2.2]
    simp [cap,ha,hb,hc,hd,sum_add_distrib]
    have : 1*k ≤ m*k := Nat.mul_le_mul_right k hm
    omega
  obtain ⟨t,h⟩ := build inc cov
  refine ⟨t, fun i => ?_⟩
  have := nested i
  have point := h i
  have ka := point a
  have kb := point b
  have kc := point c
  have kd := point d
  simp [cap] at ka kb kc kd
  split_ifs at * <;> omega

theorem test {r : ℝ} {P Q : ℕ} (ok : achieves s r) (sm : r < (P:ℝ) / Q)
    (hq : 0 < Q) (hm : 0 < m) (a b c d x y z w L : ℕ)
    (A B C D : Fin m → ℕ) (hl : 0 < L)
    (nested : ∀ i, A i ≤ B i ∧ B i ≤ C i ∧ C i ≤ D i)
    (sums : (∑ i, A i) = a ∧ (∑ i, B i) = b ∧ (∑ i, C i) = c ∧ (∑ i, D i) = d)
    (loads : ∀ i, x * A i + y * B i + z * C i + w * D i ≤ L) (j : Fin m) :
    Q * (x * s.c j a + y * s.c j b + z * s.c j c + w * s.c j d) < P * L := by
  obtain ⟨t,ht⟩ := offline a b c d A B C D nested sums hm
  let X : Input := [(a,(x:ℝ)/L),(b,(y:ℝ)/L),(c,(z:ℝ)/L),(d,(w:ℝ)/L)]
  have g : Good X := by
    intro v hv
    simp [X] at hv
    rcases hv with rfl|rfl|rfl|rfl <;> dsimp <;> positivity
  have e (u : Schedule m) (i) :
      load u X i = ((x:ℝ)*u.c i a + y*u.c i b + z*u.c i c + w*u.c i d) / L := by
    simp [load,ev,X,rc]
    ring
  have hl' : (0:ℝ) < L := by exact_mod_cast hl
  have hq' : (0:ℝ) < Q := by exact_mod_cast hq
  have f : fits t X := by
    intro i
    rw [e,div_le_iff₀ hl',one_mul]
    obtain ⟨h1,h2,h3,h4⟩ := ht i
    have h := le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
       (Nat.mul_le_mul_left x h1) (Nat.mul_le_mul_left y h2)) (Nat.mul_le_mul_left z h3))
       (Nat.mul_le_mul_left w h4)) (loads i)
    exact_mod_cast h
  have h := lt_of_le_of_lt (ok X g t f j) sm
  rw [e, div_lt_div_iff₀ hl' hq', mul_comm _ (Q:ℝ)] at h
  exact_mod_cast h
end OrdinalSched
