namespace A258802
open OMA.S_oeis_a258778 OMA.S_oeis_a258802

def Rep (p b : ℕ) : Prop := ∀ d ∈ Nat.digits b p, d = 1

theorem common_divisor {b d : ℕ} {l : List ℕ} (h : ∀ e ∈ l, e = d) :
    d ∣ Nat.ofDigits b l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [Nat.ofDigits_cons, h x (by simp)]
    exact dvd_add dvd_rfl (dvd_mul_of_dvd_right (ih (fun e he => h e (by simp [he]))) _)

theorem abs_or_rep {p b : ℕ} (hp : p.Prime) (hb : 2 ≤ b) (hl : b < p-1)
    (ha : IsAbsPrime b p) : GoodBase p b ∨ Rep p b := by
  by_cases h : ∃ u ∈ Nat.digits b p, ∃ v ∈ Nat.digits b p, u ≠ v
  · exact Or.inl ⟨hb,h,fun l hperm => ha l (List.mem_permutations.mpr hperm)⟩
  push Not at h
  right
  intro d hd
  have hdiv := common_divisor (b := b) (fun e he => h e he d hd)
  rw [Nat.ofDigits_digits] at hdiv
  have hdb := Nat.digits_lt_base hb hd
  exact (hp.eq_one_or_self_of_dvd d hdiv).resolve_right (by omega)

theorem ones_mod (b n : ℕ) :
    (Nat.ofDigits b (List.replicate n 1)) ≡ 0 [MOD b+1] ∨
    (Nat.ofDigits b (List.replicate n 1)) ≡ 1 [MOD b+1] := by
  induction n with
  | zero => exact Or.inl (Nat.ModEq.refl _)
  | succ n ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons]
    rcases ih with h|h
    · right
      simpa using (h.mul_left b).add_left 1
    · left
      have := (h.mul_left b).add_left 1
      rw [mul_one, add_comm 1 b] at this
      exact this.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)

theorem rep_divides {p b : ℕ} (hp : p.Prime) (hb : 2 ≤ b) (hl : b < p-1)
    (hr : Rep p b) : b*(b+1) ∣ p-1 := by
  have he : Nat.digits b p = List.replicate (Nat.digits b p).length 1 :=
    List.eq_replicate_iff.mpr ⟨rfl,hr⟩
  have hv := ones_mod b (Nat.digits b p).length
  rw [← he, Nat.ofDigits_digits] at hv
  have h1 : b+1 ∣ p-1 := by
    rcases hv with h|h
    · have := hp.eq_one_or_self_of_dvd _ (Nat.modEq_zero_iff_dvd.mp h)
      omega
    exact (Nat.modEq_iff_dvd' hp.one_lt.le).mp h.symm
  have h0 : b ∣ p-1 := by
    have hd := hr (p%b) (by rw [Nat.digits_def' hb hp.pos]; simp)
    apply (Nat.modEq_iff_dvd' hp.one_lt.le).mp
    exact (show p ≡ 1 [MOD b] by unfold Nat.ModEq; rw [hd, Nat.mod_eq_of_lt hb]).symm
  exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).mul_dvd_of_dvd_of_dvd h0 h1

theorem trivial_abs {p : ℕ} (h5 : 5 ≤ p) (hp : p.Prime) : IsAbsPrime (p-1) p := by
  intro l hl
  have hd := pair_digits (p := p) (b := p-1) (c := 1) (a := 1)
    (by omega) (by omega) (by decide) (by omega) (by omega)
  rw [hd, List.mem_permutations, List.perm_pair, or_self] at hl
  rw [hl, ← hd, Nat.ofDigits_digits]
  exact hp

theorem least_exists (H : ∀ n : ℕ, 2 < n → a n < pr n - 1)
    {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ b, 2 ≤ b ∧ b < p-1 ∧ IsAbsPrime b p := by
  let n := Nat.count Nat.Prime p + 1
  have he : pr n = p := by
    unfold pr n
    rw [Nat.add_sub_cancel, Nat.nth_count hp]
  have hn : 2 < n := by
    have hle : Nat.nth Nat.Prime 2 ≤ Nat.nth Nat.Prime (n-1) := by
      rw [Nat.nth_prime_two_eq_five]
      exact h5.trans_eq he.symm
    have := (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mp hle
    omega
  have hlt := H n hn
  unfold a at hlt
  rw [he] at hlt
  have hnemp : {b : ℕ | 2 ≤ b ∧ IsAbsPrime b p}.Nonempty :=
    ⟨p-1,by omega,trivial_abs h5 hp⟩
  have hm := Nat.sInf_mem hnemp
  exact ⟨_,hm.1,hlt,hm.2⟩

theorem split_iff :
    (∀ p : ℕ, p.Prime → ((∃ b : ℕ, GoodBase p b) ↔ 5 ≤ p)) ↔
      (∀ n : ℕ, 2 < n → a n < pr n - 1) ∧
      (∀ p b : ℕ, p.Prime → 2 ≤ b → b < p-1 → Rep p b →
        b*(b+1) ∣ p-1 → ∃ b', GoodBase p b') := by
  constructor
  · intro h
    refine ⟨exact_implication h,?_⟩
    intro p b hp hb hl _ _
    have h4 : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp)
    exact (h p hp).mpr (by omega)
  · rintro ⟨hh,hr⟩ p hp
    refine ⟨five_le_of_good hp,?_⟩
    intro h5
    obtain ⟨b,hb,hl,ha⟩ := least_exists hh hp h5
    rcases abs_or_rep hp hb hl ha with hg|he
    · exact ⟨b,hg⟩
    · exact hr p b hp hb hl he (rep_divides hp hb hl he)

end A258802
