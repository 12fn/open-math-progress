import Mathlib
namespace OMA.S_oeis_a260418

/-- A260418(n): the number of `(x, y, z)`, `x ≥ 0`, `y, z ≥ 1`, with `12n + 5 = 4x^4 + 4y^2 + z^2`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (12 * n + 6) ×ˢ Finset.range (12 * n + 6) ×ˢ Finset.range (12 * n + 6)).filter
    fun t => 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 ∧ 12 * n + 5 = 4 * t.1 ^ 4 + 4 * t.2.1 ^ 2 + t.2.2 ^ 2).card

/-- Odd residues modulo 48 are fixed by raising to the fifth power. -/
lemma fifth_odd (x : ℕ) (hx : x % 2 = 1) : x ^ 5 ≡ x [MOD 48] := by
  have h : ∀ i : Fin 48, i.val % 2 = 1 → i.val ^ 5 ≡ i.val [MOD 48] := by decide
  have e : x % 48 ≡ x [MOD 48] := Nat.mod_modEq x 48
  exact (e.pow 5).symm.trans ((h ⟨x % 48, by omega⟩ (by dsimp; omega)).trans e)

lemma odd_power_inverse (x k : ℕ) (hx : x % 2 = 1) (hk : Odd k) :
    (x ^ k) ^ k ≡ x [MOD 48] := by
  have hi (j : ℕ) : x ^ (4 * j + 1) ≡ x [MOD 48] := by
    induction j with
    | zero => simp [Nat.ModEq]
    | succ j ih =>
      rw [show 4 * (j + 1) + 1 = 4 * j + 1 + 4 by omega, pow_add]
      exact (ih.mul_right (x ^ 4)).trans (by
        rw [show x * x ^ 4 = x ^ 5 by ring]
        exact fifth_odd x hx)
  obtain ⟨m, rfl⟩ := hk
  rw [← pow_mul, show (2 * m + 1) * (2 * m + 1) = 4 * (m*m + m) + 1 by ring]
  exact hi _

lemma choose48 (N k : ℕ) (hk : Odd k) :
    ∃ u v w : ℕ, 20 + (u^4 + v^4 + w^k) ≡ N [MOD 48] := by
  by_cases h : N % 2 = 0
  · have hp := odd_power_inverse (N + 11) k (by omega) hk
    refine ⟨1, 2, (N + 11)^k, ?_⟩
    unfold Nat.ModEq at *
    norm_num
    omega
  · have hp := odd_power_inverse (N + 44) k (by omega) hk
    refine ⟨2, 2, (N + 44)^k, ?_⟩
    unfold Nat.ModEq at *
    norm_num
    omega

set_option maxHeartbeats 1000000 in
lemma choose49 (N k : ℕ) (hk : Odd k) :
    ∃ u v w : ℕ, (u^4 + v^4 + w^k) ≡ N [MOD 7] ∧
      ¬ (u^4 + v^4 + w^k) ≡ N [MOD 49] := by
  have table : ∀ n : Fin 49, ∃ i j : Fin 5, ∃ s : Fin 2,
      (i.val^4 + j.val^4 + s.val) ≡ n.val [MOD 7] ∧
      ¬ (i.val^4 + j.val^4 + s.val) ≡ n.val [MOD 49] := by decide +kernel
  obtain ⟨i,j,s,h₇,h₄₉⟩ := table ⟨N % 49, by omega⟩
  have hs : s.val ^ k = s.val := by
    have hpos : k ≠ 0 := by obtain ⟨m, hm⟩ := hk; omega
    fin_cases s <;> simp [zero_pow hpos]
  refine ⟨i.val,j.val,s.val,?_⟩
  rw [hs]
  have he := Nat.mod_modEq N 49
  exact ⟨h₇.trans (he.of_dvd (by decide : 7 ∣ 49)), fun h => h₄₉ (h.trans he.symm)⟩

lemma lift_pair (a b : ℕ) : ∃ c : ℕ, 0 < c ∧ c ≤ 4704 ∧
    c ≡ a [MOD 48] ∧ c ≡ b [MOD 49] := by
  have co : Nat.Coprime 48 49 := by decide
  obtain ⟨c, ⟨h₁,h₂⟩, hc⟩ : ∃ c : ℕ, (c ≡ a [MOD 48] ∧ c ≡ b [MOD 49]) ∧ c < 48*49 :=
    ⟨_, (Nat.chineseRemainder co a b).property,
      Nat.chineseRemainder_lt_mul co a b (by decide) (by decide)⟩
  refine ⟨c + 2352, by omega, by omega, ?_, ?_⟩ <;> unfold Nat.ModEq at * <;> omega

lemma select_shifts (N k : ℕ) (hk : Odd k) (hN : 20 + 2*4704^4 + 4704^k ≤ N) :
    ∃ u v w n : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧
      N = 4 * (12*n + 5) + (u^4 + v^4 + w^k) ∧
      7 ∣ 4 * (12*n + 5) ∧ ¬ 49 ∣ 4 * (12*n + 5) := by
  obtain ⟨a,b,c,h⟩ := choose48 N k hk
  obtain ⟨d,e,f,h₇,h₄₉⟩ := choose49 N k hk
  obtain ⟨u,hu,bu,ua,ud⟩ := lift_pair a d
  obtain ⟨v,hv,bv,vb,ve⟩ := lift_pair b e
  obtain ⟨w,hw,bw,wc,wf⟩ := lift_pair c f
  have H := ((((ua.pow 4).add (vb.pow 4)).add (wc.pow k)).add_left 20).trans h
  have E := ((ud.pow 4).add (ve.pow 4)).add (wf.pow k)
  have E₇ := (E.of_dvd (by decide : 7 ∣ 49)).trans h₇
  have E₄₉ : ¬ (u^4 + v^4 + w^k) ≡ N [MOD 49] := fun g => h₄₉ (E.symm.trans g)
  have hle : 20 + (u^4 + v^4 + w^k) ≤ N := by
    have b₁ := Nat.pow_le_pow_left bu 4
    have b₂ := Nat.pow_le_pow_left bv 4
    have b₃ := Nat.pow_le_pow_left bw k
    omega
  obtain ⟨n,hn⟩ := (Nat.modEq_iff_exists_eq_add hle).mp H
  refine ⟨u,v,w,n,hu,hv,hw,by omega,?_⟩
  unfold Nat.ModEq at E₇ E₄₉
  omega

lemma seven_sq (a b : ℕ) (h : 7 ∣ a^2 + b^2) : 49 ∣ a^2 + b^2 := by
  have table : ∀ i j : Fin 7, 7 ∣ i.val^2 + j.val^2 → i.val = 0 ∧ j.val = 0 := by
    decide
  have he := ((Nat.mod_modEq a 7).pow 2).add ((Nat.mod_modEq b 7).pow 2)
  obtain ⟨ha,hb⟩ := table ⟨a%7, by omega⟩ ⟨b%7, by omega⟩
    ((he.dvd_iff (by decide : 7 ∣ 7)).mpr h)
  have da : 7 ∣ a := Nat.dvd_of_mod_eq_zero ha
  have db : 7 ∣ b := Nat.dvd_of_mod_eq_zero hb
  exact dvd_add (pow_dvd_pow_of_dvd da 2) (pow_dvd_pow_of_dvd db 2)

lemma extract_positive {n : ℕ} (h : 0 < a n) (hd : 7 ∣ 4 * (12*n + 5))
    (hnd : ¬ 49 ∣ 4 * (12*n + 5)) :
    ∃ A B C : ℕ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 4 * (12*n + 5) = A^2 + B^2 + C^4 := by
  unfold a at h
  obtain ⟨⟨x,y,z⟩,ht⟩ := Finset.card_pos.mp h
  obtain ⟨_,hy,hz,he⟩ := Finset.mem_filter.mp ht
  change 1 ≤ y at hy
  change 1 ≤ z at hz
  change 12*n + 5 = 4*x^4 + 4*y^2 + z^2 at he
  have e : 4 * (12*n + 5) = (4*y)^2 + (2*z)^2 + (2*x)^4 := by rw [he]; ring
  refine ⟨4*y,2*z,2*x,by omega,by omega,?_,e⟩
  by_contra! hx
  have hx' : x = 0 := by omega
  simp [hx'] at e
  rw [e] at hd hnd
  exact hnd (seven_sq _ _ hd)

/-- Positivity in A260418 implies the odd-exponent cases of the mixed Waring
problem in Friedlander and Wooley, Corollary 1.2, with an explicit threshold. -/
theorem odd_mixed_waring (h : ∀ n : ℕ, 0 < a n) (k : ℕ) (hk : Odd k)
    (N : ℕ) (hN : 20 + 2*4704^4 + 4704^k ≤ N) :
    ∃ A B C U V W : ℕ, 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < U ∧ 0 < V ∧ 0 < W ∧
      N = A^2 + B^2 + C^4 + U^4 + V^4 + W^k := by
  obtain ⟨u,v,w,n,hu,hv,hw,e,hd,hnd⟩ := select_shifts N k hk hN
  obtain ⟨A,B,C,hA,hB,hC,he⟩ := extract_positive (h n) hd hnd
  exact ⟨A,B,C,u,v,w,hA,hB,hC,hu,hv,hw,by rw [e,he]; ring⟩

end OMA.S_oeis_a260418
#print axioms OMA.S_oeis_a260418.odd_mixed_waring

