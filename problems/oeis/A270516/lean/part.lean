import salvage
namespace OMA.S_oeis_a270516
section Sieve

open Finset

def forbidden (n p : ℕ) := (range p).filter (fun x => 24*Q x ≡ 24*n+11 [MOD p])

lemma forbidden_mod {n p x : ℕ} (hp : 0 < p) :
    x % p ∈ forbidden n p ↔ 24*Q x ≡ 24*n+11 [MOD p] := by
  rw [forbidden,mem_filter,mem_range,and_iff_right (Nat.mod_lt x hp)]
  have h : x % p ≡ x [MOD p] := Nat.mod_mod _ _
  have ht := (Q_mod h).mul_left 24
  exact ⟨ht.symm.trans,ht.trans⟩

open Polynomial in
lemma forbidden_card (n : ℕ) {p : ℕ} (hp : p.Prime) (hb : 12 < p % 24) :
    (forbidden n p).card ≤ 4 := by
  have : Fact p.Prime := ⟨hp⟩
  have ht : 3 < p := by have := Nat.mod_le p 24; omega
  have hnd : ¬ p ∣ 24 := by
    rw [show 24 = 2^3 * 3 by decide,hp.dvd_mul]
    rintro (h|h)
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h)
      omega
    · have := Nat.le_of_dvd (by decide) h
      omega
  have h24 : (24 : ZMod p) ≠ 0 := by
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 24 p).mp hnd
  let F : Polynomial (ZMod p) :=
    C 24 * (X^3 * (X + C 1)) - C (24*(n : ZMod p)+11)
  have hdeg : F.natDegree = 4 := by
    unfold F
    rw [natDegree_sub_C,natDegree_C_mul h24,natDegree_mul (by simp) (X_add_C_ne_zero _),
      natDegree_X_pow,natDegree_X_add_C]
  have hnz : F ≠ 0 := by intro hh; simp [hh] at hdeg
  calc
    _ ≤ F.roots.toFinset.card := by
      refine card_le_card_of_injOn (fun x : ℕ => (x : ZMod p)) ?_ ?_
      · intro x hx
        have hu := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (mem_filter.mp hx).2
        change (x : ZMod p) ∈ F.roots.toFinset
        rw [Multiset.mem_toFinset,mem_roots hnz,IsRoot]
        unfold Q at hu
        push_cast at hu
        simp [F,hu]
      · intro x hx y hy hxy
        have hm := (ZMod.natCast_eq_natCast_iff x y p).mp hxy
        simpa only [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hx).1),
          Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hy).1)] using hm
    _ ≤ _ := F.roots.toFinset_card_le.trans ((card_roots' F).trans_eq hdeg)

lemma class_bounds (L a : ℕ) {M : ℕ} (hM : 0 < M) :
    let c := ((range L).filter (fun i => i ≡ a [MOD M])).card
    L / M ≤ c ∧ c ≤ L / M + 1 := by
  let S := (range L).filter (fun i => i ≡ a [MOD M])
  have hl : (range (L/M)).card ≤ S.card := by
    refine card_le_card_of_injOn (fun j => a%M + M*j) ?_ ?_
    · intro j hj
      have hlt := mem_range.mp hj
      have hb := Nat.mul_le_mul_left M (show j+1 ≤ L/M from hlt)
      have := Nat.div_add_mod L M
      have := Nat.mod_lt a hM
      rw [mul_add,mul_one] at hb
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),by simp [Nat.ModEq]⟩
    · intro i _ j _ he
      exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_left_cancel he)
  have hu : S.card ≤ (range (L/M+1)).card := by
    refine card_le_card_of_injOn (fun j => j / M) ?_ ?_
    · intro j hj
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (Nat.le_of_lt (mem_range.mp (mem_filter.mp hj).1))))
    · intro i hi j hj he
      have hmod : i%M = j%M :=
        (show i%M = a%M from (mem_filter.mp hi).2).trans (mem_filter.mp hj).2.symm
      have h1 := Nat.div_add_mod i M
      have h2 := Nat.div_add_mod j M
      change i/M = j/M at he
      rw [hmod,he] at h1
      exact h1.symm.trans h2
  rw [card_range] at hl hu
  exact ⟨hl,hu⟩

def survivors (n L : ℕ) (S : Finset ℕ) (M a : ℕ) :=
  (range L).filter fun i => i ≡ a [MOD M] ∧ ∀ p ∈ S, i % p ∉ forbidden n p

def density (n : ℕ) (S : Finset ℕ) : ℚ :=
  ∏ p ∈ S, (1 - (forbidden n p).card / (p : ℚ))
def cost (n : ℕ) (S : Finset ℕ) : ℚ :=
  ∏ p ∈ S, (1 + ((forbidden n p).card : ℚ))

lemma survivors_step (n L M a p : ℕ) (S : Finset ℕ) (hc : M.Coprime p) :
    ((survivors n L (insert p S) M a).card : ℚ) = (survivors n L S M a).card -
      ∑ b ∈ forbidden n p, ((survivors n L S (M*p) (Nat.chineseRemainder hc a b)).card : ℚ) := by
  let A := survivors n L S M a
  let B := forbidden n p
  have he : survivors n L (insert p S) M a = A.filter (fun i => i % p ∉ B) := by
    ext i
    simp [A,B,survivors,and_left_comm,and_comm]
  have hs (b : ℕ) (hb : b ∈ B) :
      survivors n L S (M*p) (Nat.chineseRemainder hc a b) = A.filter (fun i => i%p = b) := by
    let r : ℕ := Nat.chineseRemainder hc a b
    have hr : r ≡ a [MOD M] := (Nat.chineseRemainder hc a b).prop.1
    have hr' : r ≡ b [MOD p] := (Nat.chineseRemainder hc a b).prop.2
    have hb' : b < p := mem_range.mp (mem_filter.mp hb).1
    have he' (i : ℕ) : i ≡ r [MOD M*p] ↔ i ≡ a [MOD M] ∧ i%p = b := by
      rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
      have hh : r%p = b := (show r%p = b%p from hr').trans (Nat.mod_eq_of_lt hb')
      unfold Nat.ModEq at *
      rw [hr,hh]
    change survivors n L S (M*p) r = _
    ext i
    simp [survivors,A,he',and_assoc,and_left_comm,and_comm]
  rw [he,Finset.sum_congr (s₁ := B) (s₂ := B) rfl
    (g := fun b => ((A.filter fun i => i%p = b).card : ℚ))
    (fun b hb => congrArg (fun s : Finset ℕ => (s.card : ℚ)) (hs b hb))]
  simp_rw [← Finset.sum_boole]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_ite_eq]
  change _ = (A.card : ℚ) - _
  rw [eq_sub_iff_add_eq,← sum_add_distrib]
  trans ∑ _ ∈ A, (1 : ℚ)
  · apply Finset.sum_congr rfl
    intro i _
    by_cases h : i % p ∈ B <;> simp [h]
  · simp

lemma survivors_empty (n L a : ℕ) {M : ℕ} (hM : 0 < M) :
    |((survivors n L ∅ M a).card : ℚ) - L/M| ≤ 1 := by
  simp only [survivors,notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
  let c := ((range L).filter (fun i => i ≡ a [MOD M])).card
  have hc : L / M ≤ c ∧ c ≤ L / M + 1 := class_bounds L a hM
  have ht := Nat.div_add_mod L M
  have hl : L ≤ (c+1)*M := by
    have h := Nat.mul_le_mul_left M hc.1
    have := Nat.mod_lt L hM
    rw [mul_comm, mul_add,mul_one]
    omega
  have hu : c*M ≤ L+M := by
    have h := Nat.mul_le_mul_left M hc.2
    rw [mul_add,mul_one] at h
    rw [mul_comm]
    omega
  have hm : (0 : ℚ) < M := by positivity
  have h1 : (L : ℚ) ≤ (c+1 : ℚ)*M := by exact_mod_cast hl
  have h2 : (c : ℚ)*M ≤ L+(M : ℚ) := by exact_mod_cast hu
  change |(c : ℚ) - L/M| ≤ 1
  rw [abs_le]
  constructor
  · linarith [(div_le_iff₀ hm).mpr h1]
  · have h3 : (c : ℚ)-1 ≤ L/M := (le_div_iff₀ hm).mpr (by linarith)
    linarith
