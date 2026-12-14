import CommonPattern
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

open scoped Classical in
noncomputable def desertSet (e A : ℕ) := (Finset.Ioc A (A^e)).filter
  (fun q => q.Prime ∧ Desert e q)

lemma mem_desertSet : q ∈ desertSet e A ↔
    A < q ∧ q ≤ A^e ∧ q.Prime ∧ Desert e q := by
  classical
  simp only [desertSet,Finset.mem_filter,Finset.mem_Ioc,and_assoc]

noncomputable def desertCount (l A : ℕ) := (desertSet (l^11) A).card

lemma exc_le_desert (hl : 2 ≤ l) (ha : 1 ≤ A) :
    excCount l A ≤ desertCount l A := by
  classical
  let := Fintype.ofFinite (Exceptions l A)
  have h2 : l*l ≤ l^11 := by
    rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by decide)
  have hbig : 2*(l+2)*(l*l) ≤ l^11 := by
    have hle : l+2 ≤ l*l := by nlinarith
    calc
      _ ≤ l*(l*l)*(l*l) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hl hle)
      _ = l^5 := by ring
      _ ≤ l^11 := Nat.pow_le_pow_right (by omega) (by decide)
  have hf (q : Exceptions l A) : q.val ∈ desertSet (l^11) A := by
    obtain ⟨hp,ht,hle,hd⟩ := q.property
    refine mem_desertSet.mpr ⟨(Nat.le_self_pow (by omega : l ≠ 0) _).trans_lt ht,
      hle.trans ?_,hp,fun c hc hcp => hd c hc
        ((Nat.pow_le_pow_right (by omega : 0 < c) hbig).trans hcp)⟩
    rw [← pow_mul]
    exact Nat.pow_le_pow_right ha h2
  let f (q : Exceptions l A) : ↥(desertSet (l^11) A) := ⟨q.val,hf q⟩
  have hi : Function.Injective f := fun _ _ he =>
    Subtype.ext (congrArg (fun x : ↥(desertSet (l^11) A) => x.val) he)
  simpa [excCount,desertCount,Nat.card_eq_fintype_card] using Fintype.card_le_of_injective f hi

lemma recorded_le_returns (hau : A ≤ U) (huv : U ≤ V) :
    Nat.card (Records A U V) ≤ Nat.card (Returns U V) := by
  classical
  have hh (x : Records A U V) : ∃ j : Returns U V,
      ∃ c ≤ A, 2 ≤ c ∧ a (j.val+1) = x.val*c := by
    obtain ⟨_,_,j,hj,hj1,hj2,hj3,hc⟩ := x.property
    exact ⟨⟨j,hj,hj1,hj2,hj3⟩,hc⟩
  choose f hf using hh
  have hinj : Function.Injective f := by
    intro x y he
    obtain ⟨c,_,_,hc⟩ := hf x
    obtain ⟨d,hd,hd2,hd'⟩ := hf y
    rw [he] at hc
    exact Subtype.ext (recorded_unique x.property.1 (by omega)
      (hd.trans_lt ((hau.trans huv).trans_lt x.property.2.1)) (hc.symm.trans hd') y.property.1)
  exact Nat.card_le_card_of_injective f hinj

noncomputable def budget (l A : ℕ) := desertCount l A + retCount l A

lemma Regime.depart_bound (h : Regime l B) (ha : B ≤ A)
    (P : Finset ℕ) (hp : ∀ q ∈ P,
      (A^l)^l < q ∧ q ≤ A^(l^11) ∧ q.Prime ∧ Departs A q) : P.card ≤ budget l A := by
  classical
  have hl := h.1
  obtain ⟨hu,hc⟩ := h.2.2.1 A ha
  have hv := (h.2.2.1 _ (ha.trans hu)).1
  have hm := recorded_le_returns hu hv
  by_contra! hno
  unfold budget retCount at hno
  have hcnt : desertCount l A+1 + Nat.card (Records A (A^l) ((A^l)^l)) ≤
      Fintype.card ↥P := by rw [Fintype.card_coe]; omega
  obtain ⟨S,hs,hh⟩ := depart_missing (pow_pos (by omega : 0 < l) 11)
    (h.2.1.trans ha) hu hv hc (fun q : ↥P => q.val) Subtype.val_injective
    (fun q => hp q.val q.property) hcnt
  have hle : S.card ≤ desertCount l A :=
    Finset.card_le_card (fun q hq => mem_desertSet.mpr (hh q hq))
  omega


lemma Few.add {f g : ℕ → ℕ} (hf : Few f) (hg : Few g) :
    Few (fun X => f X + g X) := by
  intro k hk
  obtain ⟨M,hm⟩ := hf (2*k) (by omega)
  obtain ⟨N,hn⟩ := hg (2*k) (by omega)
  refine ⟨max M (max N (2^(2*k)+1)),fun X hx => ?_⟩
  have hl : (max (f X) (g X))^(2*k) < X := by
    rcases le_total (f X) (g X) with h|h
    · rw [max_eq_right h]; exact hn X (by omega)
    rw [max_eq_left h]; exact hm X (by omega)
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul,mul_comm k 2,pow_two X]
  apply (Nat.pow_le_pow_left (show f X + g X ≤ 2*max (f X) (g X) by omega) _).trans_lt
  rw [mul_pow]
  exact Nat.mul_lt_mul_of_lt_of_le (by omega) hl.le (by omega)

lemma Few.power {f : ℕ → ℕ} (hf : Few f) (he : 1 ≤ e) :
    Few (fun X => f X ^ e) := by
  intro k hk
  obtain ⟨T,hT⟩ := hf (e*k) (Nat.mul_pos he hk)
  exact ⟨T,fun X hX => by rw [← pow_mul]; exact hT X hX⟩

lemma Few.const (d : ℕ) : Few (fun _ => d) :=
  fun k _ => ⟨d^k+1,fun _ h => h⟩

lemma Few.smaller {f g : ℕ → ℕ} (hf : Few f) (h : ∀ X ≥ 1, g X ≤ f X) : Few g := by
  intro k hk
  obtain ⟨M,hm⟩ := hf k hk
  exact ⟨max M 1,fun X hx => (Nat.pow_le_pow_left (h X (by omega)) _).trans_lt (hm X (by omega))⟩

lemma budget_few (hr : Regime l B) (hd : Few (desertCount l)) : Few (budget l) :=
  hd.add (few_returns (by have := hr.1; omega) hr.2.1 hr.2.2.1
    (hd.smaller (fun _ ha => exc_le_desert hr.1 ha)))

#print axioms budget_few
