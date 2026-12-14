import AvoidSquare
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {a M N F D : ℕ}

def Aligned (t a D : ℕ) := ∀ i, t < i → i ≤ t+D → ∀ k, a^k ∣ X i → a^k ∣ i-t

theorem aligned_power (hc : a.Coprime 10) (ht : a^s ∣ X t) (hs : D < a^s) :
    Aligned t a D := by
  intro i hi hj k hk
  rcases le_total k s with h|h
  · have he := (pow_dvd_pow a h).trans ht
    exact x_time_mod hi.le (hc.pow_left k) ((Nat.modEq_zero_iff_dvd.mpr he).trans
      (Nat.modEq_zero_iff_dvd.mpr hk).symm)
  have he := (pow_dvd_pow a h).trans hk
  have := slot_separation hi (hc.pow_left s) ht he
  omega

theorem aligned_clear (hc : a.Coprime 10) (ht : a ∣ X t)
    (hh : ∀ i, t < i → i ≤ t+D → ¬a^2 ∣ X i) : Aligned t a D := by
  intro i hi hj k hk
  have h : k ≤ 1 := by by_contra! hf;exact hh i hi hj ((pow_dvd_pow a hf).trans hk)
  have he := (pow_dvd_pow a h).trans (show a^1 ∣ X t by simpa using ht)
  exact x_time_mod hi.le (hc.pow_left k) ((Nat.modEq_zero_iff_dvd.mpr he).trans
    (Nat.modEq_zero_iff_dvd.mpr hk).symm)

theorem X_root (b : ℕ) (hm : 0 < M) (hc : M.Coprime 10) :
    ∃ t, b ≤ t ∧ t < b+M ∧ M ∣ X t := by
  obtain ⟨z,hz,hd⟩ := negative_residue hm hc (X b)
  exact ⟨b+z,by omega,by omega,by rwa [show X (b+z)=10*z+X b by unfold X;omega]⟩

theorem aligned_options (hc : a.Coprime 10) (hm : M ∣ X t)
    (hf : (∃ s, a^s ∣ M ∧ D < a^s) ∨ (∃ v, M=a*v ∧ a.Coprime v ∧ N ≤ a ∧ D ≤ F*a)) :
    ∃ E : Finset ℕ, E.card ≤ F ∧ ∀ i < N, i ∉ E → Aligned (t+M*i) a D := by
  rcases hf with ⟨s,hs,hb⟩|⟨v,hv,hv',hn,hf⟩
  · exact ⟨∅,by simp,fun i _ _ => aligned_power hc (hs.trans (X_add_multiple hm i)) hb⟩
  refine ⟨_,barred_card t F hc hv hv' hn,?_⟩
  intro i hi he
  have h : a ∣ X (t+M*i) := (show a ∣ M from ⟨v,hv⟩).trans (X_add_multiple hm i)
  exact aligned_clear hc h (fun s hs hb => no_square hc h hi he hs (by omega))

def Options (M N D a F : ℕ) :=
    (∃ s, a^s ∣ M ∧ D < a^s) ∨ (∃ v, M=a*v ∧ a.Coprime v ∧ N ≤ a ∧ D ≤ F*a)

theorem aligned_pair {G : ℕ} (b : ℕ) (hp : p.Coprime 10) (hq : q.Coprime 10)
    (hm : 0 < M) (hc : M.Coprime 10) (hn : F+G < N)
    (h1 : Options M N D p F) (h2 : Options M N D q G) :
    ∃ t, b ≤ t ∧ t < b+M*N ∧ M ∣ X t ∧ Aligned t p D ∧ Aligned t q D := by
  obtain ⟨t,ht,ht',htm⟩ := X_root b hm hc
  obtain ⟨E,he,he'⟩ := aligned_options hp htm h1
  obtain ⟨R,hr,hr'⟩ := aligned_options hq htm h2
  have hu : ¬range N ⊆ E ∪ R := by
    intro h
    have hh := (card_le_card h).trans (card_union_le _ _)
    rw [card_range] at hh
    omega
  obtain ⟨i,hi,hj⟩ := not_subset.mp hu
  rw [mem_range] at hi
  simp only [mem_union,not_or] at hj
  have hb := Nat.mul_le_mul_left M hi
  rw [Nat.mul_succ] at hb
  exact ⟨t+M*i,by omega,by omega,X_add_multiple htm i,he' i hi hj.1,hr' i hi hj.2⟩

end ZeroSpacing

