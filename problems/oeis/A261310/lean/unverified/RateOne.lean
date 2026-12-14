import PrimeCases
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

variable {l : List ℕ}

theorem Records.displacement (hh : Records u v l) : distance l = drift u v := by
  induction hh with
  | start => simp [drift]
  | @idle v l hr hg ih =>
    rw [ih,drift,drift, sum_Ico_succ_top hr.le,hg];simp
  | @hit v l hr hg ih =>
    rw [distance_cons,ih,drift,drift,sum_Ico_succ_top hr.le,add_comm]

theorem rate_one_even (i : ℕ) : 2 ∣ rateLevel 1 1 i := by
  unfold rateLevel
  omega

namespace Cycle
variable (h : Cycle b n)
include h

theorem one_prime_word (hu : b < u) (hv : v ≤ n) (hl : Records u v l)
    (hf : ∀ i, u ≤ i → i < v → 1 < g i → fixedRate b n 1 1 i) :
    Word.PrimesOf l (rateLevel 1 1 (prevJump b n v)/2) (B b+1) := by
  let M := rateLevel 1 1 (prevJump b n v)
  obtain ⟨he,hd⟩ := h.rate_run hl hu hv hf
  rw [he] at hd
  have hx : ∀ r ∈ l, r.Prime ∧ r ≤ B b+1 ∧ r ∣ M/2 := by
    intro r hr
    obtain ⟨i,hi,hi',hg,rfl⟩ := hl.mem hr
    have hj : i ∈ events b n := mem_events.mpr ⟨⟨hu.trans_le hi,hi'.trans_le hv⟩,hg⟩
    have hr' := hf i hi hi' hg
    have hp := (h.detect_prime hj hr' (by decide) (by decide) (by decide)).2
    have h2 : (g i).Coprime 2 := (size_clean i).of_dvd_right (by decide)
    refine ⟨hp,?_,Nat.dvd_div_of_mul_dvd
      (h2.symm.mul_dvd_of_dvd_of_dvd (rate_one_even _) (hd _ hr))⟩
    have := h.wait_root hj
    unfold fixedRate at hr'
    omega
  exact ⟨fun r hr => (hx _ hr).1,fun r hr => (hx _ hr).2.1,fun r hr => (hx _ hr).2.2,
    by unfold rateLevel X;omega⟩



theorem one_drift (hu : b < u) (ht : u ≤ v) (hv : v ≤ n)
    (hf : ∀ i, u ≤ i → i < v → 1 < g i → fixedRate b n 1 1 i) :
    36*drift u v < 12*X b+10*T b n+156*(B b+1) := by
  obtain ⟨l,hr,hw⟩ := h.full_record hu ht hv
  have hd := hw.prime_barrier (h.one_prime_word hu hv hr hf)
  rw [hr.displacement] at hd
  have he := (h.previous_candidate (hu.trans_le ht) hv).2
  have ha := h.shift_candidate hu ht hv
  have hc := h.candidate_cap hu (ht.trans hv)
  have hj : prevJump b n v < v := (previousAt_bound (events b n) (hu.trans_le ht)).2
  change C (prevJump b n v+1) = C v at he
  unfold C X at he ha hc
  unfold rateLevel X at hd
  unfold X T;omega


theorem budget_drift : drift (b+1) n + T b n = X b := by
  have := h.shift_candidate (i:=b+1) (by omega) h.lt le_rfl
  rw [C,C,h.stop,reset h.pos h.start] at this
  have := h.lt
  unfold T X at *
  omega

theorem outside_one (hc : ¬(X n).Prime) (hu : b < u) (ht : u ≤ v) (hv : v ≤ n)
    (hf : ∀ i, u ≤ i → i < v → 1 < g i → fixedRate b n 1 1 i) :
    1000*drift u v < 473*X b ∧
    1000*drift u v+26*X b < 1000*drift (b+1) n ∧
    20*drift u v < 19*drift (b+1) n := by
  have hd := h.one_drift hu ht hv hf
  have ha := h.starts_after hc
  have hb : 13*1000000^2 ≤ X b := by unfold N₂ at ha;unfold X;omega
  have := sieve_sqrt_bound hb
  have := h.time501 hc
  have := h.budget_drift
  omega

end Cycle
end ZeroSpacing
