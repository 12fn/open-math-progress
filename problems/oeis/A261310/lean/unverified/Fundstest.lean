import Rtwo

namespace ZeroSpacing

theorem negative_residue {M : ℕ} (hm : 0 < M) (hc : M.Coprime 10) (c : ℕ) :
    ∃ z < M, M ∣ 10*z+c := by
  obtain ⟨y,_,_,hy⟩ := positive_residue hm hc (M-c%M)
  refine ⟨y%M, Nat.mod_lt _ hm, Nat.dvd_of_mod_eq_zero ?_⟩
  have h1 := ((Nat.mod_modEq y M).mul_left 10).trans hy
  have h2 := h1.add (Nat.mod_modEq c M).symm
  rw [Nat.sub_add_cancel (Nat.mod_lt _ hm).le] at h2
  exact h2.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl M))

theorem Prior.pay {c v r d M z : ℕ} (hr : Prior c v r d)
    (hc : M.Coprime 10) (hd : r ∣ M) (hz : M ∣ 10*z+c) :
    r ≤ z+1 ∧ M ∣ 10*(z+1-r)+(c+10*(r-1)) := by
  have hroom := hr.room
  have hv : r ∣ 10*(z+1) := by
    have := Nat.dvd_sub (hd.trans hz) hr.divisor
    rwa [show 10*z+c-(c-10)=10*(z+1) by omega] at this
  have hl := Nat.le_of_dvd (Nat.succ_pos z) ((hc.of_dvd_left hd).dvd_of_dvd_mul_left hv)
  have hn := hr.nontriv
  exact ⟨hl,by rw [show 10*(z+1-r)+(c+10*(r-1))=10*z+c by omega]; exact hz⟩

theorem TopTwo.cap {q c v m s : ℕ} (h : TopTwo q c v m s) (ho : q%2 = 1) :
    c ≤ 11*q := by
  have := (h.forget.bounds ho).2.2.1
  have := h.small
  omega

theorem TopTwo.composite {q c v m s : ℕ} (h : TopTwo q c v m s) (hn : ¬ q.Prime) :
    ¬ c.Prime := by
  cases h with
  | start => exact hn
  | step _ hr => exact hr.composite

theorem TopTwo.prime_bound {q c v m s : ℕ} (h : TopTwo q c v m s)
    (ho : q%2=1) (hn : ¬ q.Prime) :
    c.minFac ≤ (11*q).sqrt := by
  have hc := (h.forget.bounds ho).1
  exact (Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) (h.composite hn))).trans
    (Nat.sqrt_le_sqrt (h.cap ho))

theorem Prior.run_bound {c v r d : ℕ} (hr : Prior c v r d) :
    d < c.minFac ∧ (c+10*(r-1)).minFac ≤ r := by
  have h := hr.room
  have hn := hr.nontriv
  have hd := hr.clear_run c.minFac (Nat.minFac_prime (by omega : c ≠ 1)).one_lt (Nat.minFac_dvd _)
  have hv : r ∣ c+10*(r-1) := hr.exact_gcd.symm.dvd.trans (Nat.gcd_dvd_right _ _)
  exact ⟨by omega, Nat.minFac_le_of_dvd hn hv⟩


inductive Fund (q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | start : Fund q q 0 0 0 0 0 0 1 0
  | change {c v m s e S F M z L y : ℕ} :
    Fund q c v m s e S F M z → L.Coprime 10 → L ∣ 10*y+c → Fund q c v m s e S (F+y) L y
  | retain {c v m s e S F M z r d : ℕ} :
    Fund q c v m s e S F M z → Prior c v r d → r ∣ M →
    Fund q (c+10*(r-1)) (v+d+r) (max m r) (max s (min m r)) e S F M (z+1-r)
  | discard {c v m s e S F M z r d : ℕ} :
    Fund q c v m s e S F M z → Prior c v r d → e < 2 →
    Fund q (c+10*(r-1)) (v+d+r) (max m r) (max s (min m r)) (e+1) (S+r) F 1 0

namespace Fund
variable {q c v m s e S F M z : ℕ}

theorem top (h : Fund q c v m s e S F M z) : TopTwo q c v m s := by
  induction h with
  | start => exact .start
  | change _ _ _ ih => exact ih
  | retain _ hr _ ih | discard _ hr _ ih => exact .step ih hr

theorem bounds (h : Fund q c v m s e S F M z) :
    e ≤ 2 ∧ (e = 0 → S = 0) ∧ (e = 1 → S ≤ m) ∧ S ≤ m+s ∧
    M.Coprime 10 ∧ M ∣ 10*z+c := by
  induction h with
  | start => simp
  | change _ hl hy ih => exact ⟨ih.1,ih.2.1,ih.2.2.1,ih.2.2.2.1,hl,hy⟩
  | retain _ hr hd ih =>
    have h := ih.2.2.2.2
    exact ⟨ih.1,ih.2.1,by omega,by omega,h.1,(hr.pay h.1 hd h.2).2⟩
  | discard _ hr _ ih =>
    exact ⟨by omega,by omega,by omega,by omega,Nat.coprime_one_left _,one_dvd _⟩


theorem budget (h : Fund q c v m s e S F M z) (ho : q%2=1) (hn : ¬q.Prime) :
    2*v+2*c.minFac+5*z ≤ 2*S+5*F+2*(e+1)*(11*q).sqrt := by
  induction h with
  | start =>
    have := (TopTwo.start (q := q)).prime_bound ho hn
    omega
  | change _ _ _ ih => omega
  | @retain c v m s e S F M z r d h hr hd ih =>
    have hv := h.bounds.2.2.2.2
    have hl := (hr.pay hv.1 hd hv.2).1
    have hh := hr.run_bound
    have h3 : 3 ≤ r := by
      have hodd := (h.top.forget.bounds ho).1
      have hroom := hr.room
      have hn := hr.nontriv
      have hdiv := hr.divisor
      by_contra! hh
      rw [show r = 2 by omega] at hdiv
      omega
    omega
  | @discard c v m s e S F M z r d h hr he ih =>
    have hh := hr.run_bound
    have hnext := (h.top.step hr).prime_bound ho hn
    rw [Nat.mul_add 2 (e+1) 1, Nat.add_mul]
    omega

theorem necessary (h : Fund q c v m s e S F M z) (ho : q%2=1) (hn : ¬q.Prime)
    (hx : c ≤ 12*v) : q ≤ 250*F+300*(11*q).sqrt+2000 := by
  have h1 := h.top.large_rest ho hx
  have h2 := h.budget ho hn
  obtain ⟨he,_,_,hl,_⟩ := h.bounds
  have h3 := Nat.mul_le_mul_right (11*q).sqrt (show 2*(e+1) ≤ 6 by omega)
  omega

end Fund

open OMA.S_oeis_a261310

theorem of_budget
    (h : ∀ n, N₁ < n → ¬ (X n).Prime →
      ∀ c v m s, TopTwo (X n) c v m s →
        ∃ e S F M z, Fund (X n) c v m s e S F M z ∧
          250*F+300*(11*X n).sqrt+2000 < X n) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  apply of_no_crossing
  intro n hn hc ht
  obtain ⟨c,v,m,s,hr,hx,_⟩ := ht.two_jumps TopTwo.start (by unfold X; omega)
  obtain ⟨e,S,F,M,z,hf,hlt⟩ := h n hn hc c v m s hr
  exact (not_le_of_gt hlt) (hf.necessary (by unfold X; omega) hc hx)

end ZeroSpacing

#print axioms ZeroSpacing.of_budget
