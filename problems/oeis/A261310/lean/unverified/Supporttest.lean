import Intervals
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing


def bases (b n : ℕ) : Finset ℕ :=
  (events b n).biUnion fun i => (g i).primeFactors

def periodMass (S : Finset ℕ) (d : ℕ → ℕ) : ℕ :=
  ∏ p ∈ S, p^(Nat.log p (d p))

def singled (b n : ℕ) (d : ℕ → ℕ) : Finset ℕ :=
  (bases b n).biUnion fun p => (events b n).filter fun i => p^(Nat.log p (d p)+1) ∣ g i

def spans (b n : ℕ) (d : ℕ → ℕ) : Prop :=
  ∀ p ∈ bases b n, ∀ i ∈ events b n, ∀ j ∈ events b n,
    p ∣ g i → p ∣ g j → j ≤ i + d p

variable {b n : ℕ} {d : ℕ → ℕ}

theorem bases_prime {p : ℕ} (hp : p ∈ bases b n) : p.Prime ∧ p.Coprime 10 := by
  obtain ⟨i,_,h⟩ := mem_biUnion.mp hp
  obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp h
  have hx : (X i).Coprime 10 := by rw [X,add_comm,Nat.coprime_add_mul_left_left]; decide
  exact ⟨h1,hx.of_dvd_left (h2.trans (Nat.gcd_dvd_right _ _))⟩

theorem period_pos : 0 < periodMass (bases b n) d :=
  prod_pos fun _ hp => pow_pos (bases_prime hp).1.pos _

theorem period_coprime : (periodMass (bases b n) d).Coprime 10 :=
  Nat.Coprime.prod_left fun _ hp => (bases_prime hp).2.pow_left _

theorem singled_card (hs : spans b n d) : (singled b n d).card ≤ (bases b n).card := by
  apply card_biUnion_le.trans
  have h1 (p) (hp : p ∈ bases b n) :
      ((events b n).filter fun i => p^(Nat.log p (d p)+1) ∣ g i).card ≤ 1 := by
    let q := p^(Nat.log p (d p)+1)
    have hq : d p < q := Nat.lt_pow_succ_log_self (bases_prime hp).1.one_lt _
    have hv : p ∣ q := dvd_pow_self _ (by omega)
    rw [card_le_one]
    intro i hi j hj
    obtain ⟨hi,hpi⟩ := mem_filter.mp hi
    obtain ⟨hj,hpj⟩ := mem_filter.mp hj
    rcases lt_trichotomy i j with ha|ha|ha
    · have hle := hs p hp i hi j hj (hv.trans hpi) (hv.trans hpj)
      have ht : i+q ≤ j := spacing_dvd hpi hpj ha
      omega
    · exact ha
    · have hle := hs p hp j hj i hi (hv.trans hpj) (hv.trans hpi)
      have ht : j+q ≤ i := spacing_dvd hpj hpi ha
      omega
  simpa using sum_le_sum h1

theorem retained_dvd {i : ℕ} (hi : i ∈ events b n) (hh : i ∉ singled b n d) :
    g i ∣ periodMass (bases b n) d := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  by_cases he : k=0
  · simp [he]
  have hu : p ∈ bases b n := mem_biUnion.mpr ⟨i,hi,
    Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self _ he).trans hk,by have := (mem_events.mp hi).2; omega⟩⟩
  have hv : k ≤ Nat.log p (d p) := by
    by_contra! h
    exact hh (mem_biUnion.mpr ⟨p,hu,mem_filter.mpr ⟨hi,(pow_dvd_pow p h).trans hk⟩⟩)
  exact (pow_dvd_pow p hv).trans (dvd_prod_of_mem (fun p => p^(Nat.log p (d p))) hu)


namespace Cycle
variable (h : Cycle b n)
include h

theorem support_mass (hc : ¬(X n).Prime) :
    X b ≤ 2^(singled b n d).card *
      (10+22*B b+18*((singled b n d).card+1)*periodMass (bases b n) d) := by
  apply h.robust_multiple hc _ period_pos period_coprime
  intro i hi hi' he
  by_cases hg : 1 < g i
  · exact retained_dvd (mem_events.mpr ⟨⟨hi,hi'⟩,hg⟩) he
  rw [show g i = 1 by have := h.pos_g hi hi'; omega]
  exact one_dvd _

theorem support_product (hc : ¬(X n).Prime) (hs : spans b n d) {D s : ℕ} (hD : 1 ≤ D)
    (hd : ∀ p ∈ bases b n, d p ≤ D) (hs' : (bases b n).card ≤ s) :
    X b ≤ 2^s*(10+22*B b+18*(s+1)*D^s) := by
  have hv := (singled_card hs).trans hs'
  have hm : periodMass (bases b n) d ≤ D^s := by
    calc
      _ ≤ ∏ _p ∈ bases b n, D := prod_le_prod' fun p hp =>
        (Nat.pow_le_pow_right (bases_prime hp).1.pos
          (Nat.log_mono_right (b:=p) (hd p hp))).trans
            (Nat.pow_log_le_self p (by omega : D ≠ 0))
      _ ≤ _ := by rw [prod_const]; exact Nat.pow_le_pow_right hD hs'
  exact (h.support_mass (d:=d) hc).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hv)
      (Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hm) _))

theorem time_spans {r : ℕ}
    (hr : ∀ i ∈ events b n, ∃ q, 1 < q ∧ q ≤ r ∧ q ∣ g i) :
    spans b n (fun _ => 1+K b n*r) := by
  intro p _ i hi j hj _ _
  dsimp only
  obtain ⟨⟨h1,h2⟩,h3⟩ := mem_events.mp hi
  obtain ⟨⟨h4,h5⟩,h6⟩ := mem_events.mp hj
  by_cases hl : i ≤ j
  · have hv := h.elapsed (d:=r) h1 hl h5 h3 h6
      (fun t ht ht' hg => hr t (mem_events.mpr ⟨⟨by omega,by omega⟩,hg⟩))
    have hh : J j ≤ K b n+J i := by
      have := jmono (show b+1 ≤ i from h1)
      have := jmono h5.le
      unfold K
      omega
    have := Nat.mul_le_mul_right r hh
    rw [Nat.add_mul] at this
    omega
  · omega

theorem support_size (hc : ¬(X n).Prime) {r s : ℕ} (hs : (bases b n).card ≤ s)
    (hr : ∀ i ∈ events b n, ∃ q, 1 < q ∧ q ≤ r ∧ q ∣ g i) :
    X b ≤ 2^s*(10+22*B b+18*(s+1)*(1+K b n*r)^s) :=
  h.support_product hc (h.time_spans hr) (by omega) (fun _ _ => le_rfl) hs


theorem support_alt (hc : ¬(X n).Prime) {r s : ℕ} (hs : (bases b n).card ≤ s)
    (hr : ∀ i ∈ events b n, ∃ q, 1 < q ∧ q ≤ r ∧ q ∣ g i) :
    X b ≤ 23232*4^s ∨ X b ≤ 2^(s+1)*(10+18*(s+1)*(1+K b n*r)^s) := by
  have h0 := h.support_size hc hs hr
  by_cases he : X b ≤ 2^(s+1)*(10+18*(s+1)*(1+K b n*r)^s)
  · exact .inr he
  left
  rw [pow_succ, mul_right_comm] at he
  rw [add_right_comm,mul_add (2^s),← mul_assoc _ 22] at h0
  have hm : X b ≤ 44*2^s*B b := by
    rw [mul_comm 44, mul_assoc,mul_assoc] at *
    omega
  have hb : B b * B b ≤ 12*X b := (Nat.sqrt_le _).trans
    (by have := h.pos; unfold X; omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < X b by unfold X; omega)
  calc
    _ ≤ (44*2^s*B b)*(44*2^s*B b) := Nat.mul_le_mul hm hm
    _ = (44*2^s)^2*(B b*B b) := by ring
    _ ≤ (44*2^s)^2*(12*X b) := Nat.mul_le_mul_left _ hb
    _ = _ := by rw [mul_pow,← pow_mul,mul_comm s 2,pow_mul]; norm_num; ring

theorem eight_bases (hc : ¬(X n).Prime) (hb : N₁ ≤ b) (hk : K b n ≤ 10^6)
    (hr : ∀ i ∈ events b n, ∃ q, 1 < q ∧ q ≤ 100 ∧ q ∣ g i) :
    8 ≤ (bases b n).card := by
  by_contra! hv
  have hl : X N₁ ≤ X b := by unfold X; omega
  rcases h.support_alt hc (show (bases b n).card ≤ 7 by omega) hr with h1 | h1
  · exact not_le_of_gt (by decide +kernel : 23232*4^7 < X N₁) (hl.trans h1)
  have h2 : X N₁ ≤ 2^(7+1)*(10+18*(7+1)*(1+10^6*100)^7) := (hl.trans h1).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega) _)) _))
  exact (by decide +kernel : ¬ (X N₁ ≤ 2^(7+1)*(10+18*(7+1)*(1+10^6*100)^7))) h2

end Cycle
end ZeroSpacing

