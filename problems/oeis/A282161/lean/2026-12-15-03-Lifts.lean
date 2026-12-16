import Labels
namespace A282161.Sum
open Finset
open scoped NumberTheorySymbols

lemma avoid_two {p b : ℕ} (hp : p.Prime) (ho : p≠2) (h5 : p≠5)
    (h : p ∣ b^2+5) : ¬p ∣ 2*b := by
  intro e
  have h₂ := (hp.dvd_mul.mp e).resolve_left
    (fun h => ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  have h₅ := (Nat.dvd_add_right (dvd_pow h₂ (by decide : 2 ≠ 0))).mp h
  exact h5 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h₅)

lemma lift_one {p q b : ℕ} (hp : p.Prime) (ho : p≠2) (h5 : p≠5)
    (h : q ∣ b^2+5) (hd : p ∣ q) : ∃ a : ℕ, q*p ∣ a^2+5 := by
  have hne := avoid_two hp ho h5 (hd.trans h)
  obtain ⟨c,hc⟩ := h
  let : Fact p.Prime := ⟨hp⟩
  let x := ((-(c:ZMod p))/(↑(2*b:ℕ):ZMod p)).val
  have hdiv : p ∣ c+2*b*x := by
    have hb : (↑(2*b:ℕ):ZMod p) ≠ 0 := fun e => hne ((ZMod.natCast_eq_zero_iff _ p).mp e)
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    rw [Nat.cast_add,Nat.cast_mul (2*b),show (x:ZMod p)=_ from ZMod.natCast_zmod_val _,
      mul_div_cancel₀ _ hb,add_neg_cancel]
  refine ⟨b+q*x,?_⟩
  rw [show (b+q*x)^2+5=q*(c+2*b*x+q*x^2) by linear_combination hc]
  exact Nat.mul_dvd_mul_left _ (dvd_add hdiv (dvd_mul_of_dvd_left hd _))

lemma roots_two {p : ℕ} (hp : p.Prime) (ho : p≠2) (h5 : p≠5)
    (hc : chi p=1) (e : ℕ) :
    ∃ b c : ℕ, Fits (p^(e+1)) (1,b) ∧ Fits (p^(e+1)) (1,c) ∧ b ≠ c := by
  rw [chi,if_pos (hp.odd_of_ne_two ho)] at hc
  have hi : ¬Inert p := by intro h; have := h.2;omega
  have h : ∃ a : ℕ, p^(e+1) ∣ a^2+5 := by
    induction e with
    | zero => simpa using prime_root hp hi
    | succ e ih =>
      obtain ⟨a,ha⟩ := ih
      rw [pow_succ]
      exact lift_one hp ho h5 ha (dvd_pow_self _ (by omega))
  obtain ⟨a,ha⟩ := h
  let q := p^(e+1)
  let b := a%q
  have hq : p ∣ q := dvd_pow_self _ (by omega)
  have hb : q ∣ b^2+5 :=
    (((show b ≡ a [MOD q] by simp [b,Nat.ModEq]).pow 2).add_right 5 |>.dvd_iff (dvd_refl _)).mpr ha
  have hne := avoid_two hp ho h5 (hq.trans hb)
  have hb₀ : b ≠ 0 := by rintro h; simp [h] at hne
  have hbq : b<q := Nat.mod_lt _ (pow_pos hp.pos _)
  have hdiv : q ∣ (q-b)^2+5 := by
    have hh : (q-b)^2+5+q*(2*b)=q^2+(b^2+5) := by
      zify [hbq.le]
      ring
    exact (Nat.dvd_add_left (dvd_mul_right q (2*b))).mp
      (by rw [hh];exact dvd_add (dvd_pow_self _ (by decide)) hb)
  refine ⟨b,q-b,⟨by simp,q,by simp [q],hbq,hb⟩,⟨by simp,q,by simp [q],by dsimp;omega,hdiv⟩,?_⟩
  intro e
  exact hne ((by omega : 2*b=q).symm ▸ hq)

lemma nonnegative {p : ℕ} (hp : p.Prime) :
    0 ≤ (if p=2 then 0 else 1+chi p) := by
  split
  · exact le_rfl
  rename_i h
  rw [chi,if_pos (hp.odd_of_ne_two h)]
  rcases jacobiSym.trichotomy (-5) p with h|h|h <;> omega

lemma extra {p : ℕ} (hp : p.Prime) (h5 : p≠5) (e : ℕ) :
    (if p=2 then 0 else 1+chi p) ≤
      (((labels (p^(e+1))).filter (fun v => v.1=1)).card:ℤ) := by
  by_cases h : p=2
  · simp [h]
  rw [if_neg h]
  have hn : J(-5 | p) ≠ 0 := jacobiSym.ne_zero (by
    change Nat.gcd 5 p=1
    exact (Nat.coprime_primes (by decide : Nat.Prime 5) hp).mpr (Ne.symm h5))
  have hc : chi p=1 ∨ chi p= -1 := by
    rw [chi,if_pos (hp.odd_of_ne_two h)]
    exact (jacobiSym.trichotomy (-5) p).resolve_left hn
  rcases hc with hc|hc
  · obtain ⟨b,c,hb,hd,hne⟩ := roots_two hp h h5 hc e
    have hs : ({(1,b),(1,c)} : Finset Mark) ⊆ (labels (p^(e+1))).filter (fun v => v.1=1) := by
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl
      · exact mem_filter.mpr ⟨mem_labels.mpr hb,rfl⟩
      · exact mem_filter.mpr ⟨mem_labels.mpr hd,rfl⟩
    have := card_le_card hs
    rw [card_insert_of_notMem (by simp [hne]),card_singleton] at this
    omega
  · rw [hc];omega
end A282161.Sum
