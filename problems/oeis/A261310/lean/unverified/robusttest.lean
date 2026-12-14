import Audited
open OMA.S_oeis_a261310
namespace ZeroSpacing

inductive Reach (q : ℕ) : ℕ → ℕ → ℕ → Prop
  | start : Reach q q 0 0
  | step {c v m r d : ℕ} : Reach q c v m → Prior c v r d →
      Reach q (c+10*(r-1)) (v+d+r) (max m r)

theorem prior_scale {c v r d : ℕ} (hr : Prior c v r d) (ho : c%2 = 1) :
    3*r ≤ c+10*(r-1)-10*(v+d+r) := by
  have h1 := hr.nontriv
  have h2 := hr.room
  let y := c+10*(r-1)-10*(v+d+r)
  have hv : r ∣ c+10*(r-1) := by
    exact hr.exact_gcd.symm.dvd.trans (Nat.gcd_dvd_right _ _)
  have hw : r ∣ v+d+r := by
    exact hr.exact_gcd.symm.dvd.trans (Nat.gcd_dvd_left _ _)
  have hd : r ∣ y := Nat.dvd_sub hv (dvd_mul_of_dvd_right hw 10)
  have hy : y%2 = 1 := by unfold y; omega
  have hl : r < y := by unfold y; omega
  obtain ⟨k,hk⟩ := hd
  have hk3 : 3 ≤ k := by
    by_contra! h
    interval_cases k <;> omega
  change 3*r ≤ y
  rw [hk,mul_comm r]
  exact Nat.mul_le_mul_right r hk3

theorem Reach.bounds {q c v m : ℕ} (h : Reach q c v m) (hq : q%2 = 1) :
    c%2 = 1 ∧ q ≤ c ∧ c-10*v ≤ q ∧ 3*m ≤ q ∧ q+10*m ≤ c+10 := by
  induction h with
  | start => omega
  | @step c v m r d h hr ih =>
    have := prior_scale hr ih.1
    have := hr.measure
    have := hr.nontriv
    omega

theorem Touches.large_rest {q c v m : ℕ} (h : Touches c v) (a : Reach q c v m)
    (hq : q%2 = 1) :
    ∃ x y z, Reach q x y z ∧ x ≤ 12*y ∧ q ≤ 36*(y-z)+30 := by
  induction h generalizing m with
  | near hx =>
    have := a.bounds hq
    exact ⟨_,_,_,a,hx,by omega⟩
  | jump hp _ ih => exact ih (a.step hp)




open Finset
def kept (E : Finset ℕ) (b t : ℕ) :=
  ∑ i ∈ Ico (b+1) t, if 1 < g i ∧ i ∉ E then g i else 0
def ignored (E : Finset ℕ) (t : ℕ) := (E.filter (fun i => i < t)).card

theorem next_ignored (E : Finset ℕ) (t : ℕ) :
    ignored E (t+1) = ignored E t + if t ∈ E then 1 else 0 := by
  unfold ignored
  by_cases ht : t ∈ E
  · have he : E.filter (· < t+1) = insert t (E.filter (· < t)) := by
      ext i
      simp only [mem_filter,mem_insert]
      by_cases hi : i = t
      · subst i; simp [ht]
      · simp [hi, show i < t+1 ↔ i < t by omega]
    rw [he, card_insert_of_notMem (by simp), if_pos ht]
  · have he : E.filter (· < t+1) = E.filter (· < t) := by
      ext i
      by_cases hi : i = t
      · subst i; simp [ht]
      · simp only [mem_filter, show i < t+1 ↔ i < t by omega]
    rw [he, if_neg ht, Nat.add_zero]

theorem next_kept (E : Finset ℕ) {b t : ℕ} (ht : b < t) :
    kept E b (t+1) = kept E b t + if 1 < g t ∧ t ∉ E then g t else 0 := by
  unfold kept
  exact sum_Ico_succ_top ht _


namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

set_option maxHeartbeats 800000 in
theorem kept_bound (E : Finset ℕ) {t : ℕ} (ht : b+1 ≤ t) (hi : t ≤ n) :
    ∀ q, 1 < q → q ∣ C t →
      H t+22*B b+11*(a t%q+1) ≤
        2^ignored E t*(10+22*B b+12*kept E b t)+11*q := by
  induction t, ht using Nat.le_induction with
  | base =>
    intro q hq _
    have he : H (b+1) = 10 := by rw [H, reset h.pos h.start]; unfold X; omega
    have hm := Nat.mod_lt (a (b+1)) (by omega : 0 < q)
    have := Nat.le_mul_of_pos_left (10+22*B b+12*kept E b (b+1)) (Nat.two_pow_pos (ignored E (b+1)))
    omega
  | succ t ht ih =>
    specialize ih (by omega)
    have hs := h.advance ht hi
    have hh := h.hstep ht hi
    have hg := h.pos_g ht hi
    have hx : g t ∣ X t := Nat.gcd_dvd_right _ _
    have hv : g t ∣ a t := Nat.gcd_dvd_left _ _
    have hc : g t ∣ C t := dvd_add hx (dvd_mul_of_dvd_right hv 10)
    intro q hq hd
    have hrem := Nat.mod_lt (a (t+1)) (by omega : 0 < q)
    rw [next_kept E ht]
    by_cases hj : 1 < g t
    · by_cases he : t ∈ E
      · have hl : g t < C t := by unfold C X; omega
        have hn := Nat.not_prime_of_dvd_of_lt hc hj hl
        have hmin := (Nat.minFac_prime (show C t ≠ 1 by omega)).one_lt
        have hsq : (C t).minFac ≤ B b :=
          (Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hn)).trans
            (Nat.sqrt_le_sqrt (h.candidate_cap ht (by omega)))
        specialize ih _ hmin (Nat.minFac_dvd _)
        rw [next_ignored, if_pos he, if_neg (by simp [he] : ¬ (1 < g t ∧ t ∉ E)),
          Nat.add_zero (kept E b t),pow_succ', mul_assoc 2]
        omega
      · specialize ih _ hj hc
        rw [Nat.mod_eq_zero_of_dvd hv] at ih
        rw [next_ignored, if_neg he, Nat.add_zero (ignored E t), if_pos ⟨hj,he⟩]
        have := Nat.le_mul_of_pos_left (12*g t) (Nat.two_pow_pos (ignored E t))
        nlinarith only [this,ih,hrem,hh.1]
    · have hu : g t = 1 := by omega
      have eq : C (t+1) = C t := by unfold C X; omega
      rw [eq] at hd
      have hnd : ¬ q ∣ a t := by
        intro hqv
        have hX := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hqv 10)).mpr hd
        have hh : q ∣ g t := Nat.dvd_gcd hqv hX
        rw [hu] at hh
        have := Nat.eq_one_of_dvd_one hh
        omega
      rw [hu] at hs
      have hmod := dec_mod (u := a (t+1)) hq (hs.symm ▸ hnd)
      rw [hs] at hmod
      specialize ih q hq hd
      rw [if_neg (by simp [hj] : ¬ (1 < g t ∧ t ∉ E)), Nat.add_zero (kept E b t)]
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2)
        (show ignored E t ≤ ignored E (t+1) by rw [next_ignored]; omega)
      have := Nat.mul_le_mul_right (10+22*B b+12*kept E b t) hpow
      omega


theorem kept_necessary (hc : ¬ (X n).Prime) (E : Finset ℕ) :
    X b ≤ 2^E.card*(10+22*B b+12*kept E b n) := by
  have hmin := (Nat.minFac_prime (show X n ≠ 1 by unfold X; omega)).one_lt
  have ht : C n = X n := by simp [C,h.stop]
  have hcap := h.candidate_cap h.lt le_rfl
  rw [ht] at hcap
  have hsq : (X n).minFac ≤ B b :=
    (Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by unfold X; omega) hc)).trans
      (Nat.sqrt_le_sqrt hcap)
  have hh := h.kept_bound E h.lt le_rfl _ hmin (by rw [ht]; exact Nat.minFac_dvd _)
  have hl : X b ≤ H n := by have := h.lt; rw [H,h.stop]; unfold X; omega
  have hk : ignored E n ≤ E.card := card_filter_le _ _
  have := Nat.mul_le_mul_right (10+22*B b+12*kept E b n)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  omega
end Cycle

theorem of_small_remainder
    (h : ∀ n, N₁ < n → ¬ (X n).Prime →
      ∀ c v m, Reach (X n) c v m → 36*(v-m)+30 < X n) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  apply of_no_crossing
  intro n hn hc ht
  obtain ⟨c,v,m,hr,_,he⟩ := ht.large_rest (Reach.start) (by unfold X; omega)
  exact (not_le_of_gt (h n hn hc c v m hr)) he

theorem of_sparse_jumps
    (h : ∀ b n, N₁ ≤ b → Cycle b n → (X b).Prime →
      ∃ E : Finset ℕ, 2^E.card*(10+22*B b+12*kept E b n) < X b) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  intro n hn hz
  by_contra hc
  obtain ⟨b,m,hl,hh,hp,hbad,_⟩ := obstruction ⟨n,hn,hz,hc⟩
  obtain ⟨E,hE⟩ := h b m hl hh hp
  exact (not_le_of_gt hE) (hh.kept_necessary hbad E)
end ZeroSpacing
namespace ZeroSpacing.Cycle
open Finset
variable {b n : ℕ} (h : Cycle b n)
include h

set_option maxHeartbeats 800000 in
theorem robust_residue (E : Finset ℕ) {m : ℕ} (hm : 0 < m) (hc : m.Coprime 10)
    (hd : ∀ i, b < i → i < n → i ∉ E → g i ∣ m)
    {t : ℕ} (ht : b+1 ≤ t) (hi : t ≤ n) :
    ∃ z, 0 < z ∧ 10*z ≡ C t [MOD m] ∧
      2*kept E b t+3*z ≤ 3*(ignored E t+1)*m := by
  induction t, ht using Nat.le_induction with
  | base =>
    obtain ⟨z,hp,hz,hr⟩ := positive_residue hm hc (C (b+1))
    refine ⟨z,hp,hr,?_⟩
    rw [show kept E b (b+1)=0 by simp [kept]]
    nlinarith only [hz,Nat.zero_le (ignored E (b+1)*m)]
  | succ t ht ih =>
    obtain ⟨z,hp,hr,hb⟩ := ih (by omega)
    rw [next_kept E ht, next_ignored]
    by_cases he : t ∈ E
    · obtain ⟨y,hy,hle,hr'⟩ := positive_residue hm hc (C (t+1))
      refine ⟨y,hy,hr',?_⟩
      rw [if_pos he,if_neg (by simp [he] : ¬(1 < g t ∧ t ∉ E))]
      nlinarith only [hb,hle,hp]
    have hgm := hd t ht hi he
    have hdiv : g t ∣ C t := dvd_add (Nat.gcd_dvd_right _ _)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 10)
    have hgy := (hc.of_dvd_left hgm).dvd_of_dvd_mul_left ((hr.dvd_iff hgm).mpr hdiv)
    have hle := Nat.le_of_dvd hp hgy
    have hs := h.advance ht hi
    refine ⟨z+1-g t, by omega, ?_, ?_⟩
    · apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (10*g t))
      rw [show 10*(z+1-g t)+10*g t = 10*z+10 by omega,
          show C (t+1)+10*g t = C t+10 by unfold C X; omega]
      exact hr.add_right _
    · have h2 : g t ≠ 2 := by
        have hh : g t ∣ X t := Nat.gcd_dvd_right _ _
        intro hg
        rw [hg] at hh
        unfold X at hh
        omega
      have hg := h.pos_g ht hi
      rw [if_neg he,Nat.add_zero (ignored E t)]
      split <;> omega

theorem robust_multiple (hbad : ¬ (X n).Prime) (E : Finset ℕ) {m : ℕ} (hm : 0 < m)
    (hc : m.Coprime 10) (hd : ∀ i, b < i → i < n → i ∉ E → g i ∣ m) :
    X b ≤ 2^E.card*(10+22*B b+18*(E.card+1)*m) := by
  obtain ⟨z,hz,_,hbound⟩ := h.robust_residue E hm hc hd h.lt le_rfl
  have hk : ignored E n ≤ E.card := card_filter_le _ _
  apply (h.kept_necessary hbad E).trans
  apply Nat.mul_le_mul_left
  nlinarith only [hbound,hz,Nat.mul_le_mul_right m hk]
end ZeroSpacing.Cycle
#print axioms ZeroSpacing.Cycle.robust_multiple
