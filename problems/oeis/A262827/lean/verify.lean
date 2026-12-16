import Mathlib

namespace OMA.S_oeis_a262827

noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {x : ℕ × ℕ × ℕ × ℕ | x.1 ^ 2 + x.2.1 ^ 3 + x.2.2.1 ^ 4 + 2 * x.2.2.2 ^ 4 = n}

theorem universal_of_pos (hp : ∀ n, 0 < a n) (n : ℕ) :
    ∃ w x y z : ℕ, w^2 + x^3 + y^4 + 2*z^4 = n := by
  obtain ⟨⟨w, x, y, z⟩, he⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt (hp n) :
    Set.ncard {p : ℕ × ℕ × ℕ × ℕ |
      p.1 ^ 2 + p.2.1 ^ 3 + p.2.2.1 ^ 4 + 2 * p.2.2.2 ^ 4 = n} ≠ 0)
  exact ⟨w, x, y, z, he⟩

def Mixed (k n : ℕ) : Prop :=
  ∃ w x y z u p q : ℕ, 0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < u ∧ 0 < p ∧ 0 < q ∧
    w^2 + x^3 + y^4 + z^4 + u^4 + p^k + q^k = n

theorem split_three (v : ℕ) :
    2 * (7*v)^12 = (3*(7^2*v^3))^4 + (5*(7^2*v^3))^4 + (8*(7^2*v^3))^4 := by
  ring

theorem offsets (h : ℕ) :
    ∃ a b t v : ℕ, 0 < a ∧ 0 < b ∧ 0 < t ∧ 0 < v ∧
      (2*a)^(12*h+11) = a^(12*h+11) + t^12 ∧
      (2*b)^(12*h+11) = b^(12*h+11) + 2*(7*v)^12 := by
  have h2 : (1 : ℕ) < 2^(12*h+11) := one_lt_pow₀ (by decide) (by omega)
  obtain ⟨a, ha, e⟩ : ∃ a : ℕ, 0 < a ∧ 2^(12*h+11) = 1 + a := ⟨2^(12*h+11)-1, by omega, by omega⟩
  obtain ⟨b, hb, eb⟩ : ∃ b : ℕ, 0 < b ∧ b = 2^11*7^12*a := ⟨2^11*7^12*a, by positivity, rfl⟩
  refine ⟨a, b, a^(h+1), 2^10*7^10*a*b^h, ha, hb, by positivity, by positivity, ?_, ?_⟩
  · rw [mul_pow, e, add_mul, one_mul, ← pow_succ', ← pow_mul]
    rw [show 12*h+11+1 = (h+1)*12 by omega]
  · have aux : a*b^11 = 2*(7*(2^10*7^10*a))^12 := by rw [eb]; ring
    rw [mul_pow, e, add_mul, one_mul]
    apply congrArg (b^(12*h+11) + ·)
    rw [pow_add, mul_comm (b^(12*h)), ← mul_assoc, aux, mul_comm 12 h, pow_mul]
    ring

set_option maxHeartbeats 1600000 in
theorem fill_missing {k a b t v : ℕ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hv : 0 < v)
    (ea : (2*a)^k = a^k + t^12) (eb : (2*b)^k = b^k + 2*(7*v)^12)
    (w x y z : ℕ) (hn : 0 < w^2 + x^3 + y^4 + 2*z^4) :
    Mixed k (w^2 + x^3 + y^4 + 2*z^4 + (2*a)^k + (2*b)^k) := by
  rcases eq_zero_or_pos w with rfl | hw <;>
    rcases eq_zero_or_pos x with rfl | hx <;>
    rcases eq_zero_or_pos y with rfl | hy <;>
    rcases eq_zero_or_pos z with rfl | hz
  · simp at hn
  · refine ⟨(7*v)^6, t^4, (7*v)^3, z, z, a, b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try positivity
    rw [ea, eb]
    ring
  · refine ⟨(3*(7^2*v^3))^2, t^4, y, 5*(7^2*v^3), 8*(7^2*v^3), a, b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try positivity
    rw [ea, eb, split_three]
    ring
  · refine ⟨(7*v)^6, (7*v)^4, y, z, z, 2*a, b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try positivity
    rw [eb]
    ring
  · refine ⟨t^6, x, 3*(7^2*v^3), 5*(7^2*v^3), 8*(7^2*v^3), a, b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try positivity
    rw [ea, eb, split_three]
    ring
  · refine ⟨(7*v)^6, x, (7*v)^3, z, z, 2*a, b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try positivity
    rw [eb]
    ring
  · refine ⟨t^6, x, y, (7*v)^3, (7*v)^3, a, b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try positivity
    rw [ea, eb]
    ring
  · refine ⟨t^6, x, y, z, z, a, 2*b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try positivity
    rw [ea]
    ring
  · refine ⟨w, t^4, 3*(7^2*v^3), 5*(7^2*v^3), 8*(7^2*v^3), a, b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try positivity
    rw [ea, eb, split_three]
    ring
  · refine ⟨w, (7*v)^4, (7*v)^3, z, z, 2*a, b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try positivity
    rw [eb]
    ring
  · refine ⟨w, t^4, y, (7*v)^3, (7*v)^3, a, b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try positivity
    rw [ea, eb]
    ring
  · refine ⟨w, t^4, y, z, z, a, 2*b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try positivity
    rw [ea]
    ring
  · refine ⟨w, x, t^3, (7*v)^3, (7*v)^3, a, b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try positivity
    rw [ea, eb]
    ring
  · refine ⟨w, x, t^3, z, z, a, 2*b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try positivity
    rw [ea]
    ring
  · refine ⟨w, x, y, (7*v)^3, (7*v)^3, 2*a, b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try positivity
    rw [eb]
    ring
  · refine ⟨w, x, y, z, z, 2*a, 2*b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try positivity
    ring

theorem mixed_of_pos (hp : ∀ n, 0 < a n) (h : ℕ) :
    ∃ N : ℕ, ∀ n > N, Mixed (12*h+11) n := by
  obtain ⟨a, b, t, v, ha, hb, ht, hv, ea, eb⟩ := offsets h
  let C := (2*a)^(12*h+11) + (2*b)^(12*h+11)
  refine ⟨C, ?_⟩
  intro n hn
  obtain ⟨w, x, y, z, he⟩ := universal_of_pos hp (n - C)
  have hpos : 0 < w^2 + x^3 + y^4 + 2*z^4 := he.symm ▸ Nat.sub_pos_of_lt hn
  have hm := fill_missing ha hb ht hv ea eb w x y z hpos
  rw [he, Nat.add_assoc (n - C), Nat.sub_add_cancel hn.le] at hm
  exact hm

theorem mixed_23_of_target (H : ∀ n : ℕ,
    0 < a n ∧ (a n = 1 →
      n ∈ ({0, 14, 15, 21, 22, 23, 62, 71, 78, 87, 136, 216, 405, 437, 448, 477, 535, 583, 591,
      623, 671, 696, 885, 950, 1046, 1135, 1206, 1208, 1248, 1317, 2288, 2383, 2543, 3167,
      3717, 3974, 6847, 7918, 8328, 9096, 21935} : Finset ℕ))) :
    ∃ N : ℕ, ∀ n > N, Mixed 23 n :=
  mixed_of_pos (fun n => (H n).1) 1

end OMA.S_oeis_a262827
#print axioms OMA.S_oeis_a262827.mixed_23_of_target
