import Product
namespace A282161
open Polynomial
open scoped NumberTheorySymbols

def Few (f : ℕ → ℂ) (B : ℕ) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (c z : ι → ℂ),
    s.card ≤ B ∧ ∀ i : ℕ, f i = ∑ j ∈ s, c j * z j ^ i

lemma exp_vanish {ι : Type} (s : Finset ι) (c z : ι → ℂ)
    (h : ∀ i < s.card, ∑ j ∈ s, c j * z j ^ i = 0) :
    ∀ i : ℕ, ∑ j ∈ s, c j * z j ^ i = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert a s ha ih =>
    let f (i : ℕ) := ∑ j ∈ insert a s, c j * z j ^ i
    let d (j : ι) := c j * (z j - z a)
    have hf (i : ℕ) : f (i+1) - z a*f i = ∑ j ∈ s, d j * z j ^ i := by
      unfold f d
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert ha]
      have he : c a*z a^(i+1) - z a*(c a*z a^i) = 0 := by ring
      rw [he,zero_add]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hd : ∀ i < s.card, ∑ j ∈ s, d j * z j ^ i = 0 := by
      intro i hi
      rw [← hf]
      unfold f
      rw [Finset.card_insert_of_notMem ha] at h
      rw [h _ (by omega),h _ (by omega),mul_zero,sub_zero]
    have h0 := ih d hd
    intro i
    change f i = 0
    induction i with
    | zero => exact h _ (by simp [ha])
    | succ i hi =>
      have hh := hf i
      rw [hi,mul_zero,sub_zero,h0] at hh
      exact hh

lemma Few.nonzero {f : ℕ → ℂ} {B : ℕ} (h : Few f B) (h' : ∃ i, f i ≠ 0) :
    ∃ i < B, f i ≠ 0 := by
  obtain ⟨ι,s,c,z,hc,he⟩ := h
  obtain ⟨i,hi⟩ := h'
  by_contra! hz
  exact hi ((he i).trans (exp_vanish s c z (fun j hj =>
    (he j).symm.trans (hz j (by omega))) i))

lemma Few.mul {f g : ℕ → ℂ} {a b : ℕ} (hf : Few f a) (hg : Few g b) :
    Few (fun i => f i * g i) (a*b) := by
  obtain ⟨ι,s,c,z,hs,hf⟩ := hf
  obtain ⟨κ,t,d,w,ht,hg⟩ := hg
  refine ⟨ι × κ, s ×ˢ t,fun p => c p.1*d p.2,fun p => z p.1*w p.2,
    by rw [Finset.card_product]; exact Nat.mul_le_mul hs ht,?_⟩
  intro i
  dsimp only
  rw [hf,hg,Finset.sum_mul_sum,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  dsimp
  rw [mul_pow]
  ring

lemma few_eval (P : ℂ[X]) (h : P.natDegree ≤ 4) (z : ℂ) :
    Few (fun i => P.eval (z^(1+90*i))) 5 := by
  refine ⟨ℕ,Finset.range 5,fun j => P.coeff j*z^j,fun j => z^(90*j),by simp,?_⟩
  intro i
  dsimp only
  rw [eval_eq_sum_range' (show P.natDegree < 5 by omega)]
  apply Finset.sum_congr rfl
  intro j _
  rw [← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
  ring_nf

lemma roots_indicator {p : ℕ} (hp : p.Prime) (a : ZMod p) :
    ∃ f : ℕ → ℂ, Few f 5 ∧ ∀ i : ℕ, f i ≠ 0 ↔ ((↑(1+90*i:ℕ) : ZMod p)^4 ≠ a) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let S := nthRootsFinset 4 a
  let z := Complex.exp (2 * ↑Real.pi * Complex.I / ↑p)
  have hz : IsPrimitiveRoot z p := Complex.isPrimitiveRoot_exp _ hp.ne_zero
  let P := ∏ x ∈ S, (X-C (z^x.val))
  have hdeg : P.natDegree ≤ 4 := by
    refine (natDegree_prod_le _ _).trans ?_
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    exact (@Multiset.toFinset_card_le _ (Classical.decEq _) _).trans (card_nthRoots 4 a)
  refine ⟨_,few_eval P hdeg z,?_⟩
  intro i
  have hinj (m : ℕ) (x : ZMod p) : z^m = z^x.val ↔ (m : ZMod p)=x := by
    have e : z^(m%p)=z^m := by
      conv_rhs => rw [← Nat.mod_add_div m p, pow_add, pow_mul, hz.pow_eq_one,one_pow,mul_one]
    rw [← e]
    constructor
    · intro he
      exact ZMod.val_injective p (by rw [ZMod.val_natCast]; exact hz.pow_inj (Nat.mod_lt _ hp.pos) x.val_lt he)
    · intro he
      rw [← he,ZMod.val_natCast]
  dsimp only [P]
  simp only [eval_prod,eval_sub,eval_X,eval_C,Finset.prod_ne_zero_iff,sub_ne_zero,ne_eq,
    hinj]
  constructor
  · intro h he
    exact h _ ((mem_nthRootsFinset (by decide : 0 < 4) a).mpr he) rfl
  · intro h x hx he
    exact h (by rw [he]; exact (mem_nthRootsFinset (by decide : 0 < 4) a).mp hx)

lemma few_indicator (s : Finset ℕ) (hs : ∀ p ∈ s, Inert p)
    (m n : ℕ) (hm : Root m) :
    ∃ f : ℕ → ℂ, Few f (5^s.card) ∧
      ∀ i : ℕ, f i ≠ 0 ↔ ∀ p ∈ s, ¬(m*(1+90*i)^4 ≡ 5*n [MOD p]) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1,⟨ℕ,{0},fun _ => 1,fun _ => 1,by simp,by simp⟩,by simp⟩
  | @insert p s hps ih =>
    have hp := hs p (Finset.mem_insert_self _ _)
    let : Fact p.Prime := ⟨hp.1⟩
    obtain ⟨f,hf,he⟩ := ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
    obtain ⟨g,hg,hg'⟩ := roots_indicator hp.1 ((↑(5*n:ℕ) : ZMod p)/m)
    rw [Finset.card_insert_of_notMem hps,pow_succ']
    refine ⟨_,hg.mul hf,?_⟩
    intro i
    have hm' : (m : ZMod p) ≠ 0 := fun e =>
      no_inert_root hm hp ((ZMod.natCast_eq_zero_iff _ _).mp e)
    rw [mul_ne_zero_iff,hg',he,Finset.forall_mem_insert]
    apply and_congr_left
    intro _
    rw [ne_eq,eq_div_iff hm',mul_comm,← ZMod.natCast_eq_natCast_iff]
    push_cast
    rfl

lemma finite_sieve (s : Finset ℕ) (hs : ∀ p ∈ s, Inert p)
    (m n : ℕ) (hm : Root m) :
    ∃ i < 5^s.card, ∀ p ∈ s, ¬(m*(1+90*i)^4 ≡ 5*n [MOD p]) := by
  obtain ⟨f,hf,he⟩ := few_indicator s hs m n hm
  suffices h : ∃ i, f i ≠ 0 by
    obtain ⟨i,hi,hfi⟩ := hf.nonzero h
    exact ⟨i,hi,(he i).mp hfi⟩
  have hmpos : 0 < ∏ p ∈ s, p := Finset.prod_pos fun p hp => (hs p hp).1.pos
  obtain ⟨c,hc,hpc⟩ := multiplier _ n hmpos
  obtain ⟨i,hi⟩ : ∃ i, c=1+90*i := ⟨c/90,by unfold Nat.ModEq at hc; omega⟩
  refine ⟨i,(he i).mpr ?_⟩
  intro p hp hcon
  have h := hs p hp
  have h5 : ¬p ∣ 5 := fun e => (by have := inert_large h; omega : ¬p ≤ 5)
    (Nat.le_of_dvd (by decide) e)
  rw [← hi] at hcon
  have heq := hcon.dvd_iff (dvd_refl p)
  have hcp := hpc p h (Finset.dvd_prod_of_mem (fun x => x) hp)
  rw [h.1.dvd_mul,or_iff_right (no_inert_root hm h),h.1.dvd_mul,or_iff_right h5] at heq
  by_cases hd : p ∣ n
  · exact hcp.mp (h.1.dvd_of_dvd_pow (heq.mpr hd)) hd
  exact hd (heq.mp (dvd_pow (hcp.mpr hd) (by decide)))

end A282161
