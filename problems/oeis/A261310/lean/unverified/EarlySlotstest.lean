import FirstBound
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G A D : ℕ}

def PreClear (s p q A : ℕ) := ∀ i, s < i → i ≤ s+p+q → q ∣ X i →
    ∀ j, i < j → j ≤ i+p → p ∣ X j → ¬ p*A ∣ X j

theorem Cycle.after_event {a : ℕ} (h : Cycle b n) (hi : i ∈ events b n)
    (hp : a.Prime) (ha : a ∣ g i) : i ≤ prevJump b n i+a := by
  have hh := (h.wait_minFac hi).trans (Nat.minFac_le_of_dvd hp.one_lt ha)
  change i-prevJump b n i ≤ a at hh
  omega

theorem Cycle.linked {a : ℕ} (h : Cycle b n) (hi : i ∈ events b n) (hs : b ≤ s)
    (hj : s < prevJump b n i) (hp : a.Prime) (ha : a ∣ g i) :
    prevJump b n i ∈ events b n ∧ prevJump b n i < i ∧ ¬a ∣ g (prevJump b n i) := by
  obtain ⟨hl,hn⟩ := (mem_events.mp hi).1
  obtain ⟨hh,hc⟩ := h.previous_candidate hl hn.le
  have he := hh.resolve_left (by omega)
  exact ⟨he,(previousAt_bound _ hl).2,
    hp.coprime_iff_not_dvd.mp ((h.neighbors_coprime he hc).of_dvd_left ha)⟩

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem small_power (hi : i ∈ events b n) (hq : ¬q ∣ g i) (hr : ¬r ∣ g i)
    (hp : ¬p*p^k ∣ X i) : g i ≤ p^k := by
  apply Nat.le_of_dvd (pow_pos f.primes.1.1.pos k)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro x a hx hd
  by_cases he : a=0
  · simp [he]
  have hh := (dvd_pow_self _ he).trans hd
  rcases f.letter hi hx hh with h|h|h <;> subst x
  · apply pow_dvd_pow
    by_contra! ha
    apply hp
    rw [←pow_succ']
    exact ((pow_dvd_pow p ha).trans hd).trans (size_X i)
  · exact (hq hh).elim
  exact (hr hh).elim

theorem outside_bound (hs : b ≤ s) (hclear : PreClear s p q (p^k)) (ha : p^k ≤ q)
    (hi : i ∈ events b n) (hsi : s < i)
    (hf : ∀ j, s < j → j ≤ i → ¬ r ∣ g j) :
    (q ∣ g i → i ≤ s+p+q) ∧ (p ∣ g i → i ≤ s+2*p+q) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    let j := prevJump b n i
    have hj0 : j < i := (previousAt_bound _ (mem_events.mp hi).1.1).2
    constructor
    · intro hq
      have hq' : i ≤ j+q := f.chain.after_event hi f.primes.2.1.1 hq
      by_cases hj : j ≤ s
      · omega
      obtain ⟨he,_,hne⟩ := f.chain.linked hi hs (show s < j by omega) f.primes.2.1.1 hq
      have hr := hf j (by omega) hj0.le
      have hp : p ∣ g j := by
        have hd := Nat.minFac_dvd (g j)
        rcases f.least he with h|h|h <;> change (g j).minFac = _ at h <;> rw [h] at hd
        · exact hd
        · exact (hne hd).elim
        exact (hr hd).elim
      let u := prevJump b n j
      have hp' : j ≤ u+p := f.chain.after_event he f.primes.1.1 hp
      by_cases hu : u ≤ s
      · omega
      obtain ⟨hu',hu0,hu1⟩ := f.chain.linked he hs (show s < u by omega) f.primes.1.1 hp
      have hut : u < j := hu0
      have hur := hf u (by omega) (by omega)
      have huq : q ∣ g u := by
        have hd := Nat.minFac_dvd (g u)
        rcases f.least hu' with h|h|h <;> change (g u).minFac = _ at h <;> rw [h] at hd
        · exact (hu1 hd).elim
        · exact hd
        exact (hur hd).elim
      have hb := (ih u (by omega) hu' (by omega) (fun x hx hx' => hf x hx (by omega))).1 huq
      have hh := hclear u (by omega) hb (huq.trans (size_X u)) j hut hp' (hp.trans (size_X j))
      have hsmall : g j ≤ p^k := f.small_power he hne hr hh
      have hw : Nearest b n u j i := ⟨he,hi,rfl,rfl⟩
      have hd := f.chain.return_drift (show b < u by omega) (hut.trans hj0)
        (mem_events.mp hi).1.2.le f.primes.2.1.1.one_lt f.primes.2.1.2 huq hq
      rw [hw.intermediate f.chain] at hd
      omega
    intro hp
    have hp' : i ≤ j+p := f.chain.after_event hi f.primes.1.1 hp
    by_cases hj : j ≤ s
    · omega
    obtain ⟨he,_,hne⟩ := f.chain.linked hi hs (show s < j by omega) f.primes.1.1 hp
    have hr := hf j (by omega) hj0.le
    have hq : q ∣ g j := by
      have hd := Nat.minFac_dvd (g j)
      rcases f.least he with h|h|h <;> change (g j).minFac = _ at h <;> rw [h] at hd
      · exact (hne hd).elim
      · exact hd
      exact (hr hd).elim
    have := (ih j hj0 he (by omega) (fun x hx hx' => hf x hx (by omega))).1 hq
    omega
end TrioCycle
end ZeroSpacing

