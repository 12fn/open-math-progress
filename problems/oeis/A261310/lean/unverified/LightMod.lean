import SevenSizes
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R P : ℕ} {l u v w : List ℕ} {A S : Finset ℕ}

theorem letters_cost (h : Word c l) : l.length ≤ distance l := by
  induction l generalizing c with
  | nil => simp
  | cons r l ih =>
    rw [List.length_cons,distance_cons]
    have := h.first
    have := ih h.next
    omega

theorem low_mod {M : ℕ} (hm : 0 < M) : shortLight M.divisors M M := by
  intro d w hw ha
  have ht := hw.under (d:=M) (fun r hr => (Nat.mem_divisors.mp (ha _ hr)).1) hm
  exact ⟨ht,hw.letters_cost.trans_lt ht⟩

theorem small_twice (n : ℕ) : 2*(n+1) ≤ 2^(n+1) := by
  rw [pow_succ',Nat.mul_le_mul_left_iff (by decide)]
  exact Nat.lt_two_pow_self

theorem modulus_length {M Q j : ℕ} (h : Word c l)
    (hl : ∀ x ∈ l, x ∣ M ∨ x ∈ S)
    (hs : S.card=j+1) (hm : 0 < M)
    (ha : ∀ x ∈ S, 2*S.card^2*M ≤ x)
    (hu : 10*S.card^2*M ≤ Q) :
    (l.length+1)^2 ≤ Q^(2^(j+1)) := by
  have hh := h.ladder_length (S:=M.divisors) (by
    intro x hx
    exact (hl _ hx).imp_left fun hd => Nat.mem_divisors.mpr ⟨hd,hm.ne'⟩)
    (low_mod hm) hm hs ha
  have hv : 2*M ≤ 10*S.card^2*M := by
    apply Nat.mul_le_mul_right
    rw [hs]
    have : 1 ≤ (j+1)^2 := Nat.one_le_pow 2 _ (by omega)
    omega
  have he : l.length+1 ≤ Q^(j+1) := by
    rw [pow_succ]
    exact hh.trans (Nat.mul_le_mul (Nat.pow_le_pow_left hu _) (hv.trans hu))
  apply (Nat.pow_le_pow_left he 2).trans
  rw [←pow_mul,mul_comm (j+1)]
  exact Nat.pow_le_pow_right (by omega) (small_twice j)


theorem modulus_dichotomy {M Q j : ℕ} (h : Word c l)
    (hl : ∀ x ∈ l, x ∣ M ∨ x ∈ S)
    (hs : S.card=j) (hm : 0 < M) (hf : ∀ x ∈ S, 0<x)
    (hu : 10*S.card^2*M ≤ Q) (hq : M ≤ Q) :
    (l.length+1)^2 ≤ Q^(2^j) ∨ distance l < Q^(2^j) := by
  induction j generalizing S M Q with
  | zero =>
    rw [card_eq_zero.mp hs] at hl
    exact Or.inr (by simpa using (h.under (d:=M) (by simpa using hl) hm).trans_le hq)
  | succ j ih =>
    by_cases ha : ∀ x ∈ S, 2*S.card^2*M ≤ x
    · exact Or.inl (h.modulus_length hl hs hm ha hu)
    push Not at ha
    obtain ⟨x,hx,hlt⟩ := ha
    have he : (S.erase x).card=j := by rw [card_erase_of_mem hx,hs];omega
    have hv : ∀ y ∈ l, y ∣ M*x ∨ y ∈ S.erase x := by
      intro y hy
      rcases hl y hy with hd|hs'
      · exact .inl (dvd_mul_of_dvd_left hd _)
      by_cases hh : y=x
      · subst y;exact .inl (dvd_mul_left x M)
      exact .inr (mem_erase.mpr ⟨hh,hs'⟩)
    have ht : x ≤ Q := hlt.le.trans ((Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by decide : 2 ≤ 10))).trans hu)
    have hw : 10*(S.erase x).card^2*(M*x) ≤ Q^2 := by
      rw [←mul_assoc,sq Q]
      exact Nat.mul_le_mul ((Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))).trans hu) ht
    rw [pow_succ' 2 j,pow_mul Q]
    exact ih hv he (Nat.mul_pos hm (hf x hx)) (fun z hz => hf _ (mem_erase.mp hz).2) hw
      (by rw [sq];exact Nat.mul_le_mul hq ht)

end ZeroSpacing.Word
