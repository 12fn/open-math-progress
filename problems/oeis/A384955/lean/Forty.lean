import Box
import HalfCheck

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

theorem twenty_bounds (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    let W := total (weight 20) ds
    16*total delta ds ≤ W ∧ 30*total threes ds ≤ W ∧ 98*total sevens ds ≤ W ∧
    12*total delta ds+12*total threes ds+3*total sevens ds ≤ W ∧ total charge ds ≤ W := by
  induction ds with
  | nil => simp [total]
  | cons d ds ih =>
    have hb := ih fun _ hx => hd _ (List.mem_cons_of_mem _ hx)
    have hc : 16*delta d ≤ weight 20 d ∧ 30*threes d ≤ weight 20 d ∧ 98*sevens d ≤ weight 20 d ∧
        12*delta d+12*threes d+3*sevens d ≤ weight 20 d ∧ charge d ≤ weight 20 d := by
      have := hd d List.mem_cons_self
      interval_cases d <;> decide +kernel
    simp only [total, List.sum_cons, List.map_cons] at hb ⊢
    omega

def chargeSweep (B : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, n => exceedsCharge 64 n B && chargeSweep B k (2*n)

theorem chargeSweep_sound {B k n j : ℕ} (hj : j < k) (hc : chargeSweep B k n = true) :
    B < decimalTotal charge (n*2^j) := by
  induction k generalizing j n with
  | zero => omega
  | succ k ih =>
    simp only [chargeSweep,Bool.and_eq_true] at hc
    cases j with
    | zero => simpa using exceedsCharge_sound _ _ _ hc.1
    | succ j =>
      simpa [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
        ih (n := 2*n) (j := j) (by omega) hc.2

def twentyRow (B u x v : ℕ) : Bool :=
  let lo := max (v+x) (3*x)
  let hi := min (B/16) ((B-12*v-3*x)/12)
  if v < 2*x || hi < lo then true else
    chargeSweep B (hi-lo+1) (u*2^(B/16-hi)*3^(B/30-v)*7^(B/98-x))

def twentyTable (B u : ℕ) : Prop :=
  ∀ x : Fin (B/98+1), ∀ v : Fin (B/30+1), twentyRow B u x.val v.val = true

theorem twentyTable_sound {B u h v x : ℕ} (hc : twentyTable B u)
    (hh : 16*h ≤ B) (hv : 30*v ≤ B) (hx : 98*x ≤ B)
    (hc' : 12*h+12*v+3*x ≤ B) (hvx : v+x ≤ h) (h3x : 3*x ≤ h) (h2x : 2*x ≤ v) :
    B < decimalTotal charge (u*2^(B/16-h)*3^(B/30-v)*7^(B/98-x)) := by
  let lo := max (v+x) (3*x)
  let hi := min (B/16) ((B-12*v-3*x)/12)
  have hlo : lo ≤ h := max_le hvx h3x
  have hhi : h ≤ hi := le_min (by omega) (by omega)
  have hhB : hi ≤ B/16 := min_le_left _ _
  have cell := hc ⟨x,by omega⟩ ⟨v,by omega⟩
  change (if v < 2*x || hi < lo then true else chargeSweep B (hi-lo+1)
    (u*2^(B/16-hi)*3^(B/30-v)*7^(B/98-x))) = true at cell
  simp only [decide_eq_false (by omega : ¬v < 2*x), decide_eq_false (by omega : ¬hi < lo),
    Bool.or_self,Bool.false_eq_true,if_false] at cell
  have q := chargeSweep_sound (j := hi-h) (by omega) cell
  convert q using 2
  rw [show B/16-h = (B/16-hi)+(hi-h) by omega, pow_add]
  ring

def tooDense (s : ℕ) := ∀ m t, 0 < m → decimalSum m = s →
    2*(Nat.digits 10 m).length ≤ 5*total nonzeroPlace (Nat.digits 10 m) →
    a (10^t*m) ≠ 10^t*m

theorem twentyElim (s c B u : ℕ) (hcap : 20*s+8*(s/4) ≤ 8*Nat.log 10 s.factorial+B+1)
    (he : u*(10^c*2^(B/16)*3^(B/30)*7^(B/98))=s.factorial) (hc : twentyTable B u) :
    tooDense s := by
  intro m t hm hs hr hn
  let n := 10^t*m
  let ds := Nat.digits 10 n
  have hsum : ds.sum = s := by simpa [ds,n,trailing_digits m t hm,decimalSum] using hs
  have hw := fixed_budget 20 m t (by unfold digitEstimate; decide +kernel) hm
    (by change 8*_ ≤ 20*total nonzeroPlace (Nat.digits 10 m); omega) hn
  change total (weight 20) (Nat.digits 10 m)+8*Nat.log 10 (decimalSum m).factorial <
    20*decimalSum m+8*(decimalSum m/4) at hw
  rw [hs] at hw
  have hb : total (weight 20) ds ≤ B := by
    change total (weight 20) (Nat.digits 10 (10^t*m)) ≤ B
    rw [total_shift (weight 20) (by decide +kernel)]
    omega
  let g := 10^c*2^(B/16)*3^(B/30)*7^(B/98)
  have hg : g ∣ s.factorial := ⟨u, by rw [← he]; exact Nat.mul_comm _ _⟩
  have hu : s.factorial/g = u := by rw [← he]; exact Nat.mul_div_cancel _ (by positivity)
  have hd : ∀ d ∈ ds, d < 10 := fun _ hx => Nat.digits_lt_base (by decide) hx
  obtain ⟨hH,hV,hX,hL,hQ⟩ := twenty_bounds ds hd
  have hf := fits_digits ds hd
  obtain ⟨_,_,_,_,h2x,h3x⟩ := signature_bounds ds hd
  have hfit := hf.2.1
  have hbad := twentyTable_sound hc (hH.trans hb) (hV.trans hb) (hX.trans hb) (hL.trans hb)
    hfit h3x h2x
  have eq := scaled_candidate n c (B/16) (B/30) (B/98) hn
    (by change total delta ds ≤ _; omega) (by change total threes ds ≤ _; omega)
    (by change total sevens ds ≤ _; omega) (by change g ∣ ds.sum.factorial; rwa [hsum])
  change 10^c*(ds.sum.factorial/g * 2^(B/16-total delta ds)*3^(B/30-total threes ds)*
    7^(B/98-total sevens ds)) = 10^(total fives ds)*n at eq
  rw [hsum,hu] at eq
  have h := congrArg (fun q => total charge (Nat.digits 10 q)) eq
  rw [total_shift charge rfl,total_shift charge rfl] at h
  exact hbad.not_ge (h.trans_le (hQ.trans hb))

set_option maxRecDepth 16000 in
theorem twentyTail {s : ℕ} (hs : 1530 ≤ s) : (5*s+1)/2+s/4 ≤ Nat.log 10 s.factorial := by
  apply (Nat.le_log_iff_pow_le (by decide) s.factorial_ne_zero).mpr
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases h : s < 1534
    · interval_cases s <;> decide +kernel
    · obtain ⟨u,rfl⟩ : ∃ u, s = u+4 := ⟨s-4, by omega⟩
      have hu : 1530 ≤ u := by omega
      have prev := ih u (by omega) hu
      rw [show (5*(u+4)+1)/2+(u+4)/4 = ((5*u+1)/2+u/4)+11 by
        rw [show 5*(u+4)+1 = 5*u+1+10*2 by ring, Nat.add_mul_div_right _ _ (by decide : 0 < 2),
          Nat.add_div_right _ (by decide : 0 < 4)]; omega, pow_add]
      calc
        _ ≤ u.factorial*10^11 := Nat.mul_le_mul_right _ prev
        _ ≤ u.factorial*((u+1)*(u+2)*(u+3)*(u+4)) := by
          apply Nat.mul_le_mul_left
          calc
            10^11 ≤ (1530+1)*(1530+2)*(1530+3)*(1530+4) := by decide
            _ ≤ _ := by gcongr
        _ = _ := by simp [Nat.factorial_succ,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

end OMA.DecimalMultinomial
