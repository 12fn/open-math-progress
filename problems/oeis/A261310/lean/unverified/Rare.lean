import JointThree
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem time_rare {m : ℕ}
    (hm : 7 ≤ m) (h1 : (highRatio b n (4*m)).card ≤ m^2) :
    X b < 2^(9*m+7) * (T b n + 1) := by
  have hs := max_le (Nat.sqrt_le_sqrt h1) (show 2 ≤ (m^2).sqrt by
    exact Nat.le_sqrt'.mpr (Nat.pow_le_pow_left (by omega) _))
  rw [Nat.sqrt_eq'] at hs
  have hk := kept_waits h.lt (4*m)
  have he : expense (highRatio b n (4*m)) b n ≤ 2^(4*m+1)*(T b n+1) := by
    change 20+11*T b n+_ ≤ _
    rw [pow_succ]
    have h3 : 20 ≤ (2:ℕ)^(4*m) := le_trans (by decide : 20 ≤ (2:ℕ)^5)
      (Nat.pow_le_pow_right (by decide) (by omega))
    linarith only [hk,Nat.mul_le_mul_right (T b n) h3,h3,Nat.zero_le (T b n)]
  apply (h.precise_drop (highRatio b n (4*m))).trans_le
  apply (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 5*(max (highRatio b n (4*m)).card.sqrt 2+1)+1 ≤ 5*(m+1)+1 by omega)) he).trans
  rw [← mul_assoc,←pow_add,show 5*(m+1)+1+(4*m+1)=9*m+7 by omega]


theorem count_rare {m j : ℕ} (hc : ¬(X n).Prime) 
    (hm : 7 ≤ m) 
    (hj : 9*m+j+10 ≤ Nat.log 2 (X b)/2) (he : (highRatio b n (4*m)).card ≤ m^2) : 2^j ≤ K b n+1 := by
  by_contra! hk
  have hs : 0 < B b := Nat.le_sqrt.mpr (by unfold X;omega : 1*1 ≤ 11*X b+10)
  have ht : T b n+1 ≤ 2^(j+(Nat.log 2 (X b)/2+3)) := by
    have h1 : T b n ≤ (K b n+1)*B b := h.time_bound hc
    rw [pow_add]
    apply le_trans _ (Nat.mul_le_mul (by omega : K b n+1+1 ≤ 2^j) (sqrt_log_cap h.pos))
    rw [Nat.succ_mul]
    omega
  have hv := (h.time_rare hm he).trans_le (Nat.mul_le_mul_left _ ht)
  rw [←pow_add] at hv
  have := log_from_power (by unfold X;omega) hv
  omega


theorem fifty (hc : ¬(X n).Prime) (hk : K b n+1 < 2^38) :
    50 ≤ (highRatio b n 28).card := by
  have hl := h.log_lower hc
  by_contra! hu
  exact not_lt_of_ge (h.count_rare hc (by decide : 7 ≤ 7)
    (by omega : 9*7+38+10 ≤ Nat.log 2 (X b)/2)
    (by simpa using (show (highRatio b n 28).card ≤ 49 by omega))) hk

end Cycle

def rareD (b m : ℕ) := 2^(Nat.log 2 (X b)/2-10*m-15)
def restrictedVolume (b n m : ℕ) := ∏ i ∈ highRatio b n (4*m), g i
def restrictedWait (b n m : ℕ) := ∏ i ∈ highRatio b n (4*m), gapTime b n i

theorem restricted_lower (b n m : ℕ) :
    2^(4*m*(highRatio b n (4*m)).card)*restrictedWait b n m ≤ restrictedVolume b n m := by
  have h1 := prod_le_prod' (s:=highRatio b n (4*m))
    (f:=fun i => 2^(4*m)*gapTime b n i) (g:=g) (fun _ hi => (mem_filter.mp hi).2)
  rw [prod_mul_distrib,prod_const,←pow_mul] at h1
  exact h1

theorem Cycle.rare_lower {b n m : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime)
    (hm : 7 ≤ m) (hl : Nat.log 2 (X b) < m^3)
    (hj : 10*m+41 ≤ Nat.log 2 (X b)/2) :
    rareD b m ^ K b n * ((X b)^4 * restrictedWait b n m) <
      (rareD b m+1)^K b n * restrictedVolume b n m := by
  let D := rareD b m
  let E := highRatio b n (4*m)
  have hd : 0 < D := by unfold D rareD; positivity
  have hw : 0 < restrictedWait b n m := prod_pos fun i hi => gapPos (mem_filter.mp hi).1
  have hv := restricted_lower b n m
  by_cases he : E.card ≤ m^2
  · let d := Nat.log 2 (X b)/2-10*m-15
    have hk := h.count_rare hc hm (by unfold d;omega :
      9*m+(d+(m+4)+1)+10 ≤ Nat.log 2 (X b)/2) he
    have h1 : 4*(Nat.log 2 (X b)+1) ≤ 2^(m+4) := by
      have hh : Nat.log 2 (X b)+1 ≤ 2^(m+2) := le_trans hl (cubic_ceiling hm)
      rw [show m+4=m+2+2 by omega,pow_add 2 (m+2)]
      omega
    have h2 : D*(4*(Nat.log 2 (X b)+1)) ≤ K b n := by
      apply le_trans (Nat.mul_le_mul_left (2^d) h1)
      rw [pow_succ,pow_add 2 d] at hk
      omega
    have hh := ratio_block hd _ h2
    have hp : (X b)^4 < 2^(4*(Nat.log 2 (X b)+1)) := by
      rw [mul_comm 4,pow_mul]
      exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) _) (by decide)
    calc
      _ = ((X b)^4*D^K b n)*restrictedWait b n m := by rw [←mul_assoc,mul_comm (rareD b m ^ _)]
      _ < (D+1)^K b n*restrictedWait b n m := Nat.mul_lt_mul_of_pos_right
        ((Nat.mul_lt_mul_of_pos_right hp (by positivity : 0 < D^K b n)).trans_le hh) hw
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ (by positivity)).trans hv)
  · have hs : 4*(Nat.log 2 (X b)+1) ≤ 4*m*(highRatio b n (4*m)).card := by
      apply le_trans (Nat.mul_le_mul_left 4 (show Nat.log 2 (X b)+1 ≤ m^3 from hl))
      rw [show 4*m^3=4*m*m^2 by ring]
      exact Nat.mul_le_mul_left _ (not_le.mp he).le
    have hp : (X b)^4 < 2^(4*m*(highRatio b n (4*m)).card) := by
      apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) hs)
      rw [mul_comm 4,pow_mul]
      exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) _) (by decide)
    exact (Nat.mul_lt_mul_of_pos_left ((Nat.mul_lt_mul_of_pos_right hp hw).trans_le hv)
      (by positivity : 0 < D^K b n)).trans_le
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _))


def rareBound (b n : ℕ) :=
  (rareD b (logScale b)+1)^K b n * restrictedVolume b n (logScale b) ≤
    rareD b (logScale b)^K b n * ((X b)^4 * restrictedWait b n (logScale b))

theorem Cycle.no_rare {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime) :
    ¬ rareBound b n := by
  have hh := h.log_lower hc
  exact not_le.mpr (h.rare_lower hc (by unfold logScale;omega : 7 ≤ logScale b)
    (stretch_scale hh).1 (by unfold logScale;omega))

theorem joint_obstruction (hb : ∃ n, 1 ≤ n ∧ a n = 0 ∧ ¬(X n).Prime) :
    ∃ b n, NarrowCycle b n ∧ ¬adjustedBound b n ∧ ¬rareBound b n ∧
      (2^38 ≤ K b n+1 ∨ 50 ≤ (highRatio b n 28).card) ∧ ¬(X n).Prime := by
  obtain ⟨b,n,hr,ha,hc⟩ := narrow_of_bad hb
  exact ⟨b,n,hr,ha,hr.chain.no_rare hc,
    or_iff_not_imp_left.mpr (fun hk => hr.chain.fifty hc (not_le.mp hk)),hc⟩

theorem of_rare (hf : ∀ b n, NarrowCycle b n → ¬adjustedBound b n → rareBound b n) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  intro n hn hz
  by_contra hc
  obtain ⟨b,t,hr,ha,hv,_⟩ := joint_obstruction ⟨n,hn,hz,hc⟩
  exact hv (hf b t hr ha)

theorem of_fifty (hf : ∀ b n, NarrowCycle b n → ¬adjustedBound b n → ¬rareBound b n →
    K b n+1 < 2^38 ∧ (highRatio b n 28).card < 50) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  intro n hn hz
  by_contra hc
  obtain ⟨b,t,hr,ha,hv,hk,_⟩ := joint_obstruction ⟨n,hn,hz,hc⟩
  obtain ⟨h1,h2⟩ := hf b t hr ha hv
  omega

end ZeroSpacing
