import Ledger
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}

noncomputable def logStep (l : ℕ) : ℝ := Real.log ((l:ℝ)+1) - Real.log (l:ℝ)

lemma logStep_pos (hl : 1 ≤ l) : 0 < logStep l :=
  sub_pos.mpr (Real.log_lt_log (by positivity) (by linarith))

lemma compressed_loss_bound (hu : u*p ≤ v) (hv : v ≤ q) (hpos : 0 < p)
    (h : q*v ≤ p^l) : (u^2)^(l+1) ≤ (q*v)^l := by
  have hx : u^2*p^2 ≤ q*v := by
    rw [← mul_pow]
    exact (Nat.pow_le_pow_left hu _).trans
      (by rw [pow_two]; exact Nat.mul_le_mul_right _ hv)
  have hb := Nat.pow_le_pow_left hx (l+1)
  rw [mul_pow,pow_succ (q*v)] at hb
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (pow_pos hpos 2) (l+1))
  apply hb.trans
  apply Nat.mul_le_mul_left
  rw [← pow_mul]
  exact h.trans (Nat.pow_le_pow_right hpos (by omega))

lemma prior_drop (hl : 1 ≤ l) (hp : p.Prime) (hq : q.Prime) (hv : 2 ≤ v)
    (hvq : v < q) (hd : p ∣ v) (hbound : q*v ≤ p^l)
    (hs : Shared p j) (hj : a (j+1) = q*v)
    (hn : a (j+1+1) < q) :
    logStep l ≤ loss (j+1) := by
  let u := a (j+1+1)
  have hj2 := hs.1
  have hj3 : 3 ≤ j+1 := by omega
  have hg : 1 < u := (by decide : 1 < 35).trans_le
    (a_odd_and_ge_35 (by omega : 2 ≤ j+1+1)).2
  have hnp : ¬(a (j+1)).Prime := by
    rw [hj]
    exact Nat.not_prime_mul hq.ne_one (by omega)
  have hm : 1 < a (j+1) := (by decide : 1 < 35).trans_le
    (a_odd_and_ge_35 (by omega : 2 ≤ j+1)).2
  unfold loss
  rw [adjusted_eq hnp]
  apply le_max_of_le_left
  apply height_gap hm (adjusted_ge (by omega)) hl
  rw [hj]
  by_cases hu : u.Prime
  · have hun : u ≠ p := by
      intro he
      have hd' : p ∣ a (j+1+1) := by change p ∣ u; rw [he]
      have hle := later_ge hs.1 (by omega : j+1 ≤ j+1+1) hp hs.2.2.1 hd'
      have hlg : q ≤ a (j+1) := by rw [hj]; exact Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hud := (prime_neighbors (by omega : 3 ≤ j+1+1) hu).1
    rw [Nat.add_sub_cancel,hj] at hud
    have hud' := (hu.dvd_mul.mp hud).resolve_left (fun hh =>
      (show u < q from hn).ne ((Nat.prime_dvd_prime_iff_eq hu hq).mp hh))
    have hup := Nat.le_of_dvd (by omega : 0 < v)
      (((Nat.coprime_primes hu hp).mpr hun).mul_dvd_of_dvd_of_dvd hud' hd)
    exact (Nat.pow_le_pow_left (adjusted_bounds (by omega : 3 ≤ j+1+1)).2 _).trans
      (compressed_loss_bound hup hvq.le hp.pos hbound)
  rw [adjusted_eq hu]
  have hqv : q ≤ v^l :=
    (Nat.le_mul_of_pos_right q (by omega : 0 < v)).trans
      (hbound.trans (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) hd) _))
  apply (Nat.pow_le_pow_left hn.le _).trans
  rw [pow_succ,mul_pow]
  exact Nat.mul_le_mul_left _ hqv


lemma prior_cost (hl : 2 ≤ l) (hB : 35 ≤ B)
    (hc : ∀ x ≥ B, x ≤ x^l ∧ Control x (x^l))
    (hp : q.Prime) (hbp : B^l < q) (hi : 3 ≤ i) (hai : a i = q)
    (ha : a (i-1) = q*d) (ha' : a (i+1) = q*c) (hcq : c < q)
    (hv : 2 ≤ v) (hvc : v < c) (hpp : (q*v-32).Prime) :
    q*v ≤ v^l ∧ (v ≠ d → ∃ k < i, a k = q*v ∧ logStep l ≤ loss k) := by
  have hq : 35 < q := hB.trans_lt ((hc B le_rfl).1.trans_lt hbp)
  obtain ⟨p,_,hpr,hd,hb,j,hs,hj⟩ := prior_multipliers hB hbp hq (fun x hx => (hc x hx).2)
    hp (by omega : 2 ≤ i) hai ha' hv hvc hpp
  refine ⟨hb.trans (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) hd) _),?_⟩
  intro hne
  have hj2 := hs.1
  have hlt : j+1 < i := by
    by_contra! hh
    have hlarge : q < a (j+1) := by rw [hj]; exact lt_mul_of_one_lt_right hp.pos hv
    have hne : i ≠ j+1 := fun he => hlarge.ne (hai.symm.trans (congrArg a he))
    have hle := later_ge (by omega : 2 ≤ i) (by omega : i+1 ≤ j+1) hp
      (by rw [hai]) (by rw [hj]; exact dvd_mul_right _ _)
    rw [ha',hj] at hle
    exact (Nat.mul_lt_mul_of_pos_left hvc hp.pos).not_ge hle
  have hlt' : j+1+1 < i := by
    by_contra! hh
    have he : j+1 = i-1 := by omega
    rw [he,ha] at hj
    exact hne (Nat.eq_of_mul_eq_mul_left hp.pos hj.symm)
  have hle := later_ge (by omega : 2 ≤ j+1) hlt hp
    (by rw [hj]; exact dvd_mul_right _ _) (by rw [hai])
  exact ⟨j+1,hlt,hj,prior_drop (by omega) hpr hp hv (hvc.trans hcq) hd hb hs hj
    ((lt_of_le_of_ne hle (a_ne_of_lt (by omega) hlt')).trans_eq hai)⟩


def earlierSet (q d c : ℕ) : Finset ℕ :=
  (Finset.range c).filter fun v => 2 ≤ v ∧ v ≠ d ∧ (q*v-32).Prime

lemma collect_prior (hp : q.Prime) (hcq : c < q)
    (h : ∀ v, 2 ≤ v → v < c → (q*v-32).Prime → v ≠ d →
      ∃ k < i, a k = q*v ∧ logStep l ≤ loss k) :
    ∃ S : Finset ℕ, S.card = (earlierSet q d c).card ∧
      ∀ k ∈ S, k < i ∧ q ∣ a k ∧ 0 < a k ∧ a k < q^2 ∧ logStep l ≤ loss k := by
  classical
  let T := earlierSet q d c
  have hs (v : ℕ) (hv : v ∈ T) : ∃ k < i, a k = q*v ∧ logStep l ≤ loss k := by
    obtain ⟨hm,hv2,hne,hp⟩ := Finset.mem_filter.mp hv
    exact h v hv2 (Finset.mem_range.mp hm) hp hne
  choose! f hf using hs
  refine ⟨T.image f,Finset.card_image_of_injOn ?_,?_⟩
  · intro v hv w hw he
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [← (hf v hv).2.1,← (hf w hw).2.1,he]
  intro k hk
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨hki,hkv,hkl⟩ := hf v hv
  obtain ⟨hm,hv2,_⟩ := Finset.mem_filter.mp hv
  rw [hkv,pow_two]
  exact ⟨hki,dvd_mul_right _ _,Nat.mul_pos hp.pos (by omega),
    Nat.mul_lt_mul_of_pos_left ((Finset.mem_range.mp hm).trans hcq) hp.pos,hkl⟩

