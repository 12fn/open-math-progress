import Envelope
namespace A270706.Sift
open Finset Real Filter
open ArithmeticFunction hiding log id
open scoped ArithmeticFunction
noncomputable section

lemma shrink_short {a b T t f F : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hT : 0 ≤ T) (ht : 0 ≤ 1-t) (hF : 1 ≤ F)
    (hb : |b-T| ≤ T*f) (he : 1+f ≤ (1-t)*(1+F)) :
    |a - T*(1-t)| ≤ T*(1-t)*F := by
  rw [abs_le]
  constructor
  · have := mul_le_mul_of_nonneg_left hF (mul_nonneg hT ht)
    linarith [mul_nonneg hT ht]
  · linarith [(abs_le.mp hb).2,mul_le_mul_of_nonneg_left he hT]

lemma shrink_long {a b T p f F : ℝ} (s : Finset ℕ) (g : ℕ → ℝ)
    (hT : 0 ≤ T) (hb : |b-T| ≤ T*f)
    (hg : ∀ i ∈ s, |g i - T/p| ≤ T/p*(3*f))
    (ha : a + ∑ j ∈ s, g j = b)
    (he : (1+3*((s.card:ℝ)/p))*f ≤ (1-(s.card:ℝ)/p)*F) :
    |a - T*(1-(s.card:ℝ)/p)| ≤ T*(1-(s.card:ℝ)/p)*F := by
  have h : |∑ i ∈ s, (g i-T/p)| ≤ (s.card:ℝ)*(T/p*(3*f)) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    simpa [nsmul_eq_mul] using sum_le_sum hg
  have h1 : a - T*(1-(s.card:ℝ)/p) = b-T-∑ i ∈ s, (g i-T/p) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← ha]
    ring
  rw [h1]
  refine (abs_sub ..).trans ((add_le_add hb h).trans ?_)
  convert mul_le_mul_of_nonneg_left he hT using 1 <;> ring
def sieved (n X B : ℕ) (A : ℝ) := ∀ M a : ℕ, 0 < M → M ≤ X →
    (∀ p ∈ small B, M.Coprime p) →
    |((survivors n X (small B) M a).card : ℝ) - (X:ℝ)/M * density n (small B)| ≤
      (X:ℝ)/M * density n (small B) * F A (W B) (1+log ((X:ℝ)/M))

lemma sieved_step {n X B : ℕ} {A : ℝ} (ha : 0 ≤ A) (ih : sieved n X B A)
    (hp7 : 100 ≤ B+1) (hlog : 4000 ≤ log (↑(B+1:ℕ))) :
    sieved n X (B+1) A := by
  intro M a hM hX hc
  have hn : 1 ≤ (X:ℝ)/M := by
    rw [le_div_iff₀ (by positivity : (0:ℝ)<M),one_mul]
    exact_mod_cast hX
  have hl : 0 < 1+log ((X:ℝ)/M) := by linarith [Real.log_nonneg hn]
  by_cases hi : Inert (B+1)
  · have he : small (B+1) = insert (B+1) (small B) := by
      ext q
      rw [small_spec,mem_insert,small_spec]
      by_cases h : q = B+1
      · subst q; exact iff_of_true ⟨le_rfl,hi,by omega⟩ (Or.inl rfl)
      · constructor
        · exact fun hq => Or.inr ⟨by have := hq.1;omega,hq.2⟩
        · exact fun hq => ⟨by have := (hq.resolve_left h).1;omega,(hq.resolve_left h).2⟩
    rw [he] at hc ⊢
    let p := B+1
    let s := small B
    have hp : p.Prime := hi.1
    have hmax (q : ℕ) (hq : q ∈ s) : q < p := Nat.lt_succ_iff.mpr (small_spec.mp hq).1
    have hne : p ∉ s := fun h => (lt_irrefl p) (hmax p h)
    have hco := hc p (mem_insert_self ..)
    have hcc : ∀ q ∈ s, M.Coprime q := fun q hq => hc q (mem_insert_of_mem hq)
    have hcp : ∀ q ∈ s, (M*p).Coprime q := by
      intro q hq
      exact Nat.coprime_mul_iff_left.mpr ⟨hcc q hq,
        (Nat.coprime_primes hp (small_spec.mp hq).2.1.1).mpr (hmax q hq).ne'⟩
    let N := (X:ℝ)/M
    let L := 1+log N
    let T := N*density n s
    let t := ((rootsAt n p).card:ℝ)/p
    have h7 : (100:ℝ) ≤ p := by exact_mod_cast hp7
    have hp0 : (0:ℝ) < p := by linarith
    have ht : 0 ≤ t := by unfold t; positivity
    have htp : t*p ≤ 4 := by
      unfold t
      rw [div_mul_cancel₀ _ hp0.ne']
      exact_mod_cast roots_bound hp (by unfold p;omega)
    have ht1 : 0 ≤ 1-t := by nlinarith
    have hn0 : 0 < N := by unfold N; linarith
    have hT : 0 ≤ T := mul_nonneg hn0.le (density_pos (small_admissible B) n).le
    have hrel := F_grow ha (W_pos B) hl h7 (growth hi hlog)
    have hfac := factor (F_pos ha (W_pos B) hl) ht htp h7 hrel
    have hmain : (X:ℝ)/M * density n (insert p s) = T*(1-t) := by
      unfold T t N density
      rw [prod_insert hne]
      ring
    rw [hmain]
    have hprev := ih M a hM hX hcc
    by_cases hshort : L ≤ 10*W p
    · have hF := F_short ha hl (W_pos p) hshort
      apply shrink_short (by positivity) _ hT ht1 hF hprev (hfac.2 hF)
      apply Nat.cast_le.mpr
      have := survivor_partition hco hp.pos n X a s
      change (survivors n X (insert p s) M a).card ≤ (survivors n X s M a).card
      omega
    · have hlarge : 10*log p < L := by linarith [(W_bds hp.pos).1]
      have hxl : M*p ≤ X := by
        have hpN : (p:ℝ) ≤ N := by
          apply (Real.log_le_log_iff hp0 hn0).mp
          dsimp [L] at hlarge
          change 4000 ≤ log p at hlog
          linarith
        unfold N at hpN
        rw [le_div_iff₀ (by positivity : (0:ℝ)<M),mul_comm] at hpN
        exact_mod_cast hpN
      let g := fun j => ((survivors n X s (M*p) (Nat.chineseRemainder hco a j).val).card : ℝ)
      refine shrink_long (rootsAt n p) g hT hprev ?_ ?_ hfac.1
      · intro j _
        have hj := ih (M*p) (Nat.chineseRemainder hco a j).val (Nat.mul_pos hM hp.pos) hxl hcp
        have e : (X:ℝ)/(M*p:ℕ)*density n (small B) = T/p := by
          unfold T N s; rw [Nat.cast_mul]; ring
        have el : 1+log ((X:ℝ)/(M*p:ℕ)) = L - log p := by
          rw [Nat.cast_mul,← div_div, Real.log_div hn0.ne' hp0.ne']
          exact (add_sub_assoc ..).symm
        rw [e,el] at hj
        exact hj.trans (mul_le_mul_of_nonneg_left
          (F_long ha (W_pos B) (Real.log_nonneg (by linarith)) hlarge) (div_nonneg hT hp0.le))
      · unfold g; exact_mod_cast survivor_partition hco hp.pos n X a s
  · have he : small (B+1) = small B := by
      ext q
      rw [small_spec,small_spec]
      by_cases h : q = B+1
      · simp [h,hi]
      · have : q ≤ B+1 ↔ q ≤ B := by omega
        rw [this]
    rw [he] at hc ⊢
    exact (ih M a hM hX hc).trans (mul_le_mul_of_nonneg_left
      (F_mono ha (W_pos B) hl (W_mono (Nat.le_succ B)))
      (mul_nonneg (by positivity) (density_pos (small_admissible _) n).le))

def accurate (B : ℕ) := ∀ n X M a : ℕ, 0 < M → M*B^14 ≤ X →
    (∀ p ∈ small B, M.Coprime p) →
    |((survivors n X (small B) M a).card : ℝ) - (X:ℝ)/M * density n (small B)| ≤
      (X:ℝ)/M * density n (small B) * (1/25)

lemma F_small {A : ℝ} (ha : 0 ≤ A) {B : ℕ} (hb : 0 < B)
    (hh : 16700 ≤ log B) (ha' : 100*A ≤ log B)
    {N : ℝ} (hn : (B:ℝ)^14 ≤ N) : F A (W B) (1+log N) ≤ 1/25 := by
  have h := Real.log_le_log (by positivity : 0 < (B:ℝ)^14) hn
  rw [Real.log_pow] at h
  push_cast at h
  have hl : 0 < 1+log N := by linarith
  have hw := (W_bds hb).2
  have h0 := W_pos B
  have hd : 0 < log B := by linarith
  have h1 : W B ≤ 101/100 * log B := by linarith
  have h2 : W B + A ≤ 102/100 * log B := by linarith
  rw [F,div_le_iff₀ (by positivity)]
  calc
    _ ≤ 10^10*(101/100*log B)^9*(102/100 * log B) := by gcongr
    _ ≤ (1/25)*(14*log B)^10 := by ring_nf;gcongr _ * ?_;norm_num
    _ ≤ _ := by gcongr; linarith

lemma sieve_large : ∀ᶠ B : ℕ in atTop, accurate B := by
  have hl : Tendsto (fun B : ℕ => log B) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨b,hb⟩ := eventually_atTop.mp ((eventually_ge_atTop 100).and
    (hl.eventually (eventually_ge_atTop 4000)))
  let A := (25:ℝ)^(small b).card
  have ha : 0 ≤ A := by unfold A;positivity
  have h (n X B : ℕ) (hB : b ≤ B) : sieved n X B A := by
    induction B, hB using Nat.le_induction with
    | base => exact fun _ _ hM hX hc => initial_sieve hM hX hc le_rfl
    | succ B hB ih =>
      have hh := hb (B+1) (by omega)
      exact sieved_step ha ih hh.1 hh.2
  filter_upwards [eventually_ge_atTop b,hl.eventually (eventually_ge_atTop 16700),
    hl.eventually (eventually_ge_atTop (100*A))] with B hB h1 h2
  intro n X M a hM hX hc
  have hpos : 0 < B := lt_of_lt_of_le (by decide : 0 < 100) (hb B hB).1
  have hM' := (Nat.le_mul_of_pos_right M (pow_pos hpos 14)).trans hX
  apply (h n X B hB M a hM hM' hc).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (density_pos (small_admissible _) n).le)
  apply F_small ha hpos h1 h2
  rw [le_div_iff₀ (by positivity : 0 < (M:ℝ)),mul_comm]
  exact_mod_cast hX

end
end A270706.Sift
