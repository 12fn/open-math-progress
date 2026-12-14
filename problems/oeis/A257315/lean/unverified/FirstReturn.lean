import FirstTree
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

def Participates (r : ℕ) : Prop := ∃ i, Shared r i

lemma Participates.prime (h : Participates r) : r.Prime := by
  obtain ⟨_,hs⟩ := h
  exact hs.2.1

lemma Participates.debut (h : Participates r) : ∃ j, Debut r j := by
  obtain ⟨_,hs⟩ := h
  obtain ⟨j,_,hj⟩ := hs.debut
  exact ⟨j,hj⟩

lemma Hit.least (h : Hit X r) : ∃ d ≤ X, LeastMultiplier r d := by
  obtain ⟨c,hc,h2,z,hz,he⟩ := h
  have hpr : (r*c-32).Prime := by rwa [he,Nat.add_sub_cancel]
  have hex : ∃ c ≥ 2, (r*c-32).Prime := ⟨c,h2,hpr⟩
  exact ⟨Nat.find hex,(Nat.find_min' hex ⟨h2,hpr⟩).trans hc,
    (Nat.find_spec hex).1,(Nat.find_spec hex).2,fun d hd hd' => Nat.find_min' hex ⟨hd,hd'⟩⟩

lemma Hit.iff_prime : Hit X r ↔ ∃ c ≤ X, 2 ≤ c ∧ (r*c-32).Prime := by
  refine ⟨fun h => ?_,fun h => ?_⟩
  · obtain ⟨d,hd,hd2,hpr,_⟩ := h.least
    exact ⟨d,hd,hd2,hpr⟩
  obtain ⟨c,hc,h2,hpr⟩ := h
  exact ⟨c,hc,h2,r*c-32,hpr,by have := hpr.two_le; omega⟩

lemma Debut.drop (h : Debut r j) (hr : Regime l B) (hx : B ≤ X)
    (hrx : X^l < r) (hc : LeastMultiplier r c) (hcx : c ≤ X)
    (ha : AfterBirth r j u) : ReturnAt (X^l) (u-1) ∧ a u = r*c := by
  have hl := hr.1
  have hb := hr.2.1
  have hx' := Nat.le_self_pow (by omega : l ≠ 0) X
  have hle := Nat.pow_le_pow_left (max_le hx hcx) l
  have he := h.forced hr (by omega) hc (hle.trans_lt (hrx.trans (hc.strict h.prime))) ha
  have hj := h.shared.1
  have hu := ha.time.1
  have hh := (h.shared.after ha).1
  have h1 := (a_odd_and_ge_35 hh.1).2
  have h2 := hrx.trans_le (Nat.le_of_dvd (by omega) hh.2.2.1)
  have h3 := hr.at_divisor (by omega : 2 ≤ u) hc.1
    (by rw [he]; exact dvd_mul_left _ _ : c ∣ a u)
  refine ⟨⟨hh.1,h2,?_,?_⟩,he⟩
  · rw [Nat.sub_add_cancel (by omega),he]
    exact hrx.trans (hc.strict h.prime)
  rw [show u-1+2 = u+1 by omega]
  exact h3.trans hle

def EarlyHit (l X r : ℕ) : Prop := X^l < r ∧ Participates r ∧ Hit X r

lemma EarlyHit.ret (h : EarlyHit l X r) (hr : Regime l B) (hx : B ≤ X) :
    ∃ i, ReturnAt (X^l) i ∧ ∃ c ≤ X, LeastMultiplier r c ∧ a (i+1) = r*c := by
  obtain ⟨j,hj⟩ := h.2.1.debut
  obtain ⟨c,hc,hh⟩ := h.2.2.least
  obtain ⟨u,hu⟩ := after_exists r j
  obtain ⟨hret,he⟩ := hj.drop hr hx h.1 hh hc hu
  exact ⟨u-1,hret,c,hc,hh,by rw [Nat.sub_add_cancel (by have := hu.time; omega),he]⟩

#print axioms EarlyHit.ret

lemma return_separates (hj : ReturnAt X j) (hk : ReturnAt X k) (hjk : j < k)
    (hi : i < j) (hh : ∀ v, i < v → v ≤ k → X < a v) : False := by
  rcases (show j+1 ≤ k from hjk).eq_or_lt with he | hl
  · have hv := hk.2.2.1
    rw [← he] at hv
    exact hv.not_ge hj.2.2.2
  exact (hh (j+2) (by omega) hl).not_ge hj.2.2.2

lemma more_exits (hX : 35 ≤ X) (S : Finset ℕ)
    (h : ∀ j ∈ S, ReturnAt X j) : S.card < Nat.card (Exits X) := by
  classical
  have hex (j : ↥S) := return_exit hX (h j j.property)
  choose f hf using hex
  let g : ↥S → Exits X := fun j => ⟨f j,(hf j).1⟩
  have hg : Function.Injective g := by
    intro i j he
    have heq : f i = f j := congrArg Subtype.val he
    rcases lt_trichotomy i.val j.val with hl|he'|hl
    · exact (return_separates (h _ i.property) (h _ j.property) hl
        (by rw [← heq]; exact (hf i).2.1) (hf j).2.2).elim
    · exact Subtype.ext he'
    exact (return_separates (h _ j.property) (h _ i.property) hl
      (by rw [heq]; exact (hf j).2.1) (hf i).2.2).elim
  obtain ⟨m,hm,hafter⟩ := last_below hX
  have hns : ¬Function.Surjective g := by
    intro hs
    obtain ⟨i,hi⟩ := hs ⟨m,hm⟩
    have heq : f i = m := congrArg Subtype.val hi
    have hl := (hf i).2.1
    exact (hafter (i.val+2) (by omega)).not_ge (h i i.property).2.2.2
  let := Fintype.ofFinite (Exits X)
  rw [Nat.card_eq_fintype_card]
  simpa using Fintype.card_lt_of_injective_not_surjective g hg hns

noncomputable def exitNumber (l X : ℕ) := Nat.card (Exits (X^l))

theorem early_count (hr : Regime l B) (hx : B ≤ X)
    (P : Finset ℕ) (hp : ∀ p ∈ P, EarlyHit l X p) : P.card < exitNumber l X := by
  classical
  have hl := hr.1
  have hle := Nat.le_self_pow (by omega : l ≠ 0) X
  have he (p : ℕ) (h : p ∈ P) := (hp _ h).ret hr hx
  choose! f hf using he
  have hi : Set.InjOn f ↑P := by
    intro p h q hq hh
    obtain ⟨c,_,_,hc⟩ := (hf p h).2
    obtain ⟨d,hd,hd',he'⟩ := (hf q hq).2
    exact recorded_unique (hp p h).2.1.prime (by have := hd'.1; omega)
      (hd.trans_lt (hle.trans_lt (hp p h).1)) (by rw [← hc,← he',hh]) (hp q hq).2.1.prime
  rw [← Finset.card_image_of_injOn hi]
  apply more_exits ((hr.2.1.trans hx).trans hle)
  intro i hi
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hi
  exact (hf p hp).1

#print axioms early_count
