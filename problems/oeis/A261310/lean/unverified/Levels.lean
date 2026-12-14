import Ratio
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def crossLevel (b j : ℕ) := 6*X b+5*(j+1)
def reached (b t q : ℕ) (S : Finset ℕ) :=
  S.filter fun j => crossLevel b j + 5*q + 5 ≤ X t+5*a t+5*(a t%q)

theorem reached_step {b t q : ℕ} {S : Finset ℕ} (hq : 1 < q) (_hg : 1 < g t)
    (ha : a (t+1) + g t = a t)
    {j : ℕ} (hj : j ∈ reached b (t+1) q S) (hn : j ∉ reached b t (g t) S) :
    crossLevel b j = X t+5*a (t+1) := by
  obtain ⟨hm,hv⟩ := mem_filter.mp hj
  have hw : ¬crossLevel b j + 5*g t + 5 ≤ X t+5*a t+5*(a t%g t) :=
    fun h => hn (mem_filter.mpr ⟨hm,h⟩)
  have := Nat.mod_lt (a (t+1)) (by omega : 0 < q)
  unfold crossLevel X at *
  omega


def Charges (b : ℕ) (S : Finset ℕ) (W : ℕ → ℕ) : Prop :=
  ∀ j ∈ S, ∀ r : ℕ, 1 < r → r.Coprime 10 → r ∣ crossLevel b j → W j < r

theorem charges_step {b t q : ℕ} {S : Finset ℕ} {W : ℕ → ℕ}
    (hf : Charges b S W) (hq : 1 < q) (hg : 1 < g t) (ha : a (t+1)+g t = a t) :
    ∑ j ∈ reached b (t+1) q S, W j ≤ (∑ j ∈ reached b t (g t) S, W j) + (g t - 1) := by
  by_cases hs : reached b (t+1) q S ⊆ reached b t (g t) S
  · exact (sum_le_sum_of_subset hs).trans (Nat.le_add_right _ _)
  obtain ⟨j,hj,hn⟩ := not_subset.mp hs
  have he := reached_step hq hg ha hj hn
  have hs : reached b (t+1) q S ⊆ insert j (reached b t (g t) S) := by
    intro k hk
    rw [mem_insert]
    by_cases h' : k ∈ reached b t (g t) S
    · exact Or.inr h'
    have := reached_step hq hg ha hk h'
    left
    unfold crossLevel at this he
    omega
  have hd : g t ∣ X t := Nat.gcd_dvd_right _ _
  have hc : (X t).Coprime 10 := by rw [X,add_comm,Nat.coprime_add_mul_left_left];decide
  have hva : g t ∣ a (t+1) := by
    rw [show a (t+1) = a t-g t by omega]
    exact Nat.dvd_sub (Nat.gcd_dvd_left _ _) (dvd_refl _)
  have hw := hf j (mem_filter.mp hj).1 _ hg (hc.of_dvd_left hd)
    (by rw [he];exact dvd_add hd (dvd_mul_of_dvd_right hva _))
  apply (sum_le_sum_of_subset hs).trans
  rw [sum_insert hn]
  omega


namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem level_cost {S : Finset ℕ} {W : ℕ → ℕ} (hf : Charges b S W)
    {t : ℕ} (ht : b+1 ≤ t) (hn : t ≤ n) :
    ∀ q : ℕ, 1 < q → q ∣ C t →
    (∑ j ∈ reached b t q S, W j) + a t + (t-(b+1)) ≤ X b := by
  induction t,ht using Nat.le_induction with
  | base =>
    intro q hq hd
    have hr := reset h.pos h.start
    have he : reached b (b+1) q S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      have hv := (mem_filter.mp hj).2
      have := Nat.mod_lt (a (b+1)) (show 0 < q by omega)
      unfold crossLevel X at hv
      unfold X at hr
      omega
    rw [he,sum_empty,hr]
    omega
  | succ i hi ih =>
    intro q hq hd
    have ha := h.advance hi hn
    have hg := h.pos_g hi hn
    rcases eq_or_lt_of_le (show 1 ≤ g i from hg) with he|he
    · have hC : C (i+1)=C i := by unfold C X;omega
      rw [hC] at hd
      specialize ih (by omega) q hq hd
      have hnd : ¬ q ∣ a (i+1)+1 := by
        rw [show a (i+1)+1 = a i by omega]
        intro hv
        have hqd : q ∣ g i := Nat.dvd_gcd hv
          ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hv 10)).mpr hd)
        rw [← he] at hqd
        have := Nat.eq_one_of_dvd_one hqd
        omega
      have hm := dec_mod hq hnd
      rw [show a (i+1)+1 = a i by omega] at hm
      have hs : reached b (i+1) q S = reached b i q S := by
        have hev : X (i+1)+5*a (i+1)+5*(a (i+1)%q) = X i+5*a i+5*(a i%q) := by
          unfold X; omega
        unfold reached
        simp only [hev]
      rw [hs]
      omega
    · specialize ih (by omega) (g i) he (jump_coords.mp (dvd_refl (g i))).2
      have := charges_step hf hq he ha
      omega


end Cycle

def excessTime (b n : ℕ) := 2*T b n-X b-B b

theorem Cycle.crossing_cost {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime)
    {S : Finset ℕ} (hs : S ⊆ range (excessTime b n))
    {W : ℕ → ℕ} (hf : Charges b S W) :
    (∑ j ∈ S, W j) + T b n ≤ X b := by
  have hn : 1 < X n := by unfold X;omega
  have hp := (Nat.minFac_prime hn.ne').one_lt
  have he : C n = X n := by rw [C,h.stop,mul_zero,add_zero]
  have hq : (X n).minFac ≤ B b :=
    Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by omega) hc).trans
      (he ▸ h.candidate_cap h.lt le_rfl : X n ≤ 11*X b+10))
  have hv := h.level_cost hf h.lt le_rfl _ hp (by rw [he];exact Nat.minFac_dvd _)
  have hr : reached b n (X n).minFac S = S := by
    apply filter_true_of_mem
    intro j hj
    have hj' := mem_range.mp (hs hj)
    have := h.lt
    unfold excessTime T X at hj'
    unfold crossLevel X
    unfold X at hq
    omega
  rw [hr,h.stop,add_zero] at hv
  exact hv


theorem Cycle.no_cross_prime {b n j : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime)
    (hj : j < excessTime b n) : ¬(crossLevel b j).Prime := by
  intro hp
  have hf : Charges b {j} (fun _ => crossLevel b j - 1) := by
    intro i hi r hr _ hd
    obtain rfl := mem_singleton.mp hi
    have := (hp.dvd_iff_eq (by omega)).mp hd
    dsimp only
    omega
  have hv := h.crossing_cost hc (singleton_subset_iff.mpr (mem_range.mpr hj)) hf
  rw [sum_singleton] at hv
  unfold crossLevel X at hv
  omega

end ZeroSpacing
