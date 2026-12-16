import Cdeficit
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction

lemma sqMass_bound {s : Finset ℕ} {N : ℕ} (hn : 0 < N) (h : ∀ p ∈ s, N < p) :
    sqMass s ≤ 1 / (N:ℝ) := by
  have hh : s ⊆ Icc (N+1) (s.sup id) := fun p hp =>
    mem_Icc.mpr ⟨h p hp,le_sup (f:=id) hp⟩
  unfold sqMass
  simp only [sq]
  refine (sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => by positivity)).trans ?_
  simpa using OMA.TotientPrimePairs.sum_inv_sq_Icc_le (X:=s.sup id)
    (Y:=N+1) (by omega)

lemma thin_family {T R : ℕ} (ht : 2 ≤ T) (hr : 0 < R) (hrt : R ≤ T)
    {B : ℕ → Finset ℕ} {a : ℕ → ℝ} (ha : ∀ i ∈ range (T^2), 0 ≤ a i ∧ a i ≤ 1)
    (hb : ∀ i ∈ range (T^2), ∀ p ∈ B i, T^10 < p) :
    ∃ D, Thinned (range (T^2)) (range (T^2)) B D a (1/(R:ℝ)^2) := by
  apply thin_family_aux (by positivity) ha _ _ (Subset.refl _)
  intro i hi
  refine (mul_le_mul_of_nonneg_left (sqMass_bound (N:=T^10) (by positivity) (hb i hi))
    (by positivity : (0:ℝ) ≤ 2 * (range (T^2)).card)).trans ?_
  rw [card_range,Nat.cast_pow,Nat.cast_pow,div_pow,one_pow,← pow_mul,
    ← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have ht' : (2:ℝ) ≤ T := by exact_mod_cast ht
  calc
    _ ≤ (T:ℝ) * T^2 * T^(2*2) := by gcongr
    _ = (T:ℝ)^7 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)

lemma scale_order : Monotone scale := fun p q hpq =>
  Nat.find_min' (find_scale p) ((Nat.mul_le_mul_left 2 hpq).trans (scale_le q))

structure Protected (w : ℕ → ℕ) (W : Finset ℕ) (T : ℕ) : Prop where
  prime : ∀ p ∈ W, Nat.Prime p
  big : ∀ p ∈ W, T^10 < p
  lt : ∀ p ∈ W, w p < p^2
  eq : ∀ p ∈ W, w p - carmichael (w p) = p
  top : ∀ p ∈ W, (w p).primeFactors.sup id ∉ W
  prior : ∀ p ∈ W, ∀ q ∈ (w p).primeFactors, q ∈ W → scale q < scale p

noncomputable def sliceAt (W : Finset ℕ) (R : ℕ) := W.filter (fun p => scale p = R)

noncomputable def choicesAt (w : ℕ → ℕ) (V S : Finset ℕ) :=
  V.filter (fun p => Disjoint (w p).primeFactors S)

def Stage (W : Finset ℕ) (R : ℕ) (S : Finset ℕ) :=
  Independent S ∧ S ⊆ W ∧ ∀ p ∈ S, scale p ≤ R

lemma Protected.extend {w : ℕ → ℕ} {W : Finset ℕ} {T : ℕ} (h : Protected w W T)
    (ht : 2 ≤ T) {R : ℕ} {S D : Finset ℕ} (hs : Stage W R S)
    (hd : D ⊆ choicesAt w (sliceAt W (R+1)) S) :
    Stage W (R+1) (S ∪ D) := by
  have hr (p : ℕ) (hp : p ∈ D) := mem_filter.mp (mem_filter.mp (hd hp)).1
  have hsub := union_subset hs.2.1 (show D ⊆ W from fun p hp => (hr p hp).1)
  refine ⟨?_,hsub,?_⟩
  · intro p hp
    have hw := hsub hp
    refine ⟨h.prime p hw,fun he => ?_⟩
    rcases mem_union.mp hp with hp|hp
    · obtain ⟨k,hk,hke,hkd⟩ := (hs.1 p hp).2 he
      refine ⟨k,hk,hke,disjoint_union_right.mpr ⟨hkd,disjoint_left.mpr ?_⟩⟩
      intro q hq hqd
      have h2 : 2 < p := lt_of_le_of_lt (ht.trans (Nat.le_self_pow (by decide) T)) (h.big p hw)
      have hle := (scale_order (witness_factor_lt (h.prime p hw) h2 hk hke hq).le).trans
        (hs.2.2 p hp)
      have := (hr q hqd).2
      omega
    · refine ⟨w p,h.lt p hw,h.eq p hw,disjoint_union_right.mpr
        ⟨(mem_filter.mp (hd hp)).2,disjoint_left.mpr ?_⟩⟩
      intro q hq hqd
      have hh := h.prior p hw q hq (hr q hqd).1
      rw [(hr p hp).2,(hr q hqd).2] at hh
      exact lt_irrefl _ hh
  · intro p hp
    rcases mem_union.mp hp with hp|hp
    · exact (hs.2.2 p hp).trans (Nat.le_succ _)
    · exact (hr p hp).2.le

#print axioms Protected.extend
#print axioms thin_family
