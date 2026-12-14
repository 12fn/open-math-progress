import Mathlib
namespace OMA.S_oeis_a249280
def revAdd (m : ℕ) : ℕ := m + Nat.ofDigits 10 (Nat.digits 10 m).reverse
def IsPandigital (m : ℕ) : Prop := ∀ d < 10, d ∈ Nat.digits 10 m
end OMA.S_oeis_a249280
open OMA.S_oeis_a249280

namespace ReverseAddPairs

def mirrorValue (L : List ℕ) : ℕ := Nat.ofDigits 10 L + Nat.ofDigits 10 L.reverse

lemma mirrorValue_outer (a b : ℕ) (L : List ℕ) :
    mirrorValue (a :: (L ++ [b])) = a + b + 10 * mirrorValue L + 10^(L.length+1) * (a+b) := by
  simp [mirrorValue, Nat.ofDigits_append, Nat.ofDigits_cons, pow_succ]

  ring

lemma pair_choice (d s : ℕ) (hd : d = 2 ∨ d = 3) (hs : s ≤ 18) :
    ∃ a < 10, ∃ b < 10, a ≠ d ∧ b ≠ d ∧ a+b=s ∧ (0<s → 0<b) := by
  have h : ∀ d : Fin 4, (d.val = 2 ∨ d.val = 3) →
      ∀ s : Fin 19, ∃ a : Fin 10, ∃ b : Fin 10,
        a.val ≠ d.val ∧ b.val ≠ d.val ∧ a.val+b.val=s.val ∧ (0<s.val → 0<b.val) := by
    decide +kernel
  obtain ⟨a,b,ha,hb,hab,hbp⟩ := h ⟨d,by omega⟩ hd ⟨s,by omega⟩
  exact ⟨a.val,a.isLt,b.val,b.isLt,ha,hb,hab,hbp⟩

lemma exists_missing_word (L : List ℕ) (digits : ∀ a ∈ L, a < 10) :
    ∃ d W, (d = 2 ∨ d = 3) ∧ W.length = L.length ∧
      (∀ a ∈ W, a < 10 ∧ a ≠ d) ∧ mirrorValue W = mirrorValue L ∧
      (∀ (hL : L ≠ []) (hW : W ≠ []), L.getLast hL ≠ 0 → W.getLast hW ≠ 0) := by
  induction L using List.bidirectionalRecOn with
  | H0 => exact ⟨2,[],Or.inl rfl,rfl,by simp,rfl,by simp⟩
  | H1 a =>
    by_cases ha : a = 2
    · refine ⟨3,[a],Or.inr rfl,rfl,?_,rfl,?_⟩
      · simp only [List.mem_singleton, forall_eq, ne_eq]
        exact ⟨digits a (by simp),by omega⟩
      · simp
    · refine ⟨2,[a],Or.inl rfl,rfl,?_,rfl,?_⟩
      · simpa using And.intro (digits a (by simp)) ha
      · simp
  | Hn a L b ih =>
    have da : a < 10 := digits a (by simp)
    have db : b < 10 := digits b (by simp)
    obtain ⟨d,W,hd,hlen,hW,hval,hlast⟩ := ih (fun x hx => digits x (by simp [hx]))
    obtain ⟨x,hx,y,hy,hxd,hyd,hxy,hyp⟩ := pair_choice d (a+b) hd (by omega)
    refine ⟨d,x :: (W ++ [y]),hd,by simp [hlen],?_,?_,?_⟩
    · intro z hz
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | hz | rfl
      · exact ⟨hx,hxd⟩
      · exact hW z hz
      · exact ⟨hy,hyd⟩
    · rw [mirrorValue_outer, mirrorValue_outer, hxy, hlen, hval]
    · intro hL hW h
      simp only [← List.cons_append, List.getLast_concat] at h ⊢
      exact (hyp (by omega)).ne'

lemma exists_missing_seed (n : ℕ) (hn : 0 < n) :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 10 m).length = (Nat.digits 10 n).length ∧
      revAdd m = revAdd n ∧ (2 ∉ Nat.digits 10 m ∨ 3 ∉ Nat.digits 10 m) := by
  obtain ⟨d,W,hd,hlen,hW,hval,hlast⟩ := exists_missing_word (Nat.digits 10 n)
    (fun a ha => Nat.digits_lt_base (by decide) ha)
  have hL : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne'
  have hWne : W ≠ [] := by
    intro h
    have h0 : (Nat.digits 10 n).length = 0 := by simpa [h] using hlen.symm
    exact hL (List.length_eq_zero_iff.mp h0)
  have hdigits : Nat.digits 10 (Nat.ofDigits 10 W) = W := by
    apply Nat.digits_ofDigits _ (by decide) _ (fun a ha => (hW a ha).1)
    intro h
    exact hlast hL h (Nat.getLast_digit_ne_zero 10 hn.ne')
  refine ⟨Nat.ofDigits 10 W,?_,by simpa [hdigits] using hlen,?_,?_⟩
  · apply Nat.pos_of_ne_zero
    apply Nat.digits_ne_nil_iff_ne_zero.mp
    rwa [hdigits]
  · unfold revAdd
    rw [hdigits]
    simpa only [mirrorValue, Nat.ofDigits_digits] using hval
  · rw [hdigits]
    rcases hd with rfl | rfl
    · exact Or.inl (fun h => (hW 2 h).2 rfl)
    · exact Or.inr (fun h => (hW 3 h).2 rfl)

lemma iterate_eq_of_first_eq {m n : ℕ} (h : revAdd m = revAdd n)
    {k : ℕ} (hk : 0 < k) : revAdd^[k] m = revAdd^[k] n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Function.iterate_succ_apply, h]

lemma uniform_iff_missing_two_or_three (c : ℕ) :
    (∀ n : ℕ, 0 < n → ∃ k < c, IsPandigital (revAdd^[k] n)) ↔
    (∀ n : ℕ, 0 < n → (2 ∉ Nat.digits 10 n ∨ 3 ∉ Nat.digits 10 n) →
      ∃ k < c, IsPandigital (revAdd^[k] n)) := by
  constructor
  · intro h n hn _
    exact h n hn
  · intro h n hn
    obtain ⟨m,hm,_,heq,hmiss⟩ := exists_missing_seed n hn
    obtain ⟨k,hk,hpan⟩ := h m hm hmiss
    have hkpos : 0 < k := by
      by_contra hk0
      have : k = 0 := by omega
      subst k
      simp only [Function.iterate_zero, id_eq] at hpan
      rcases hmiss with h2 | h3
      · exact h2 (hpan 2 (by decide))
      · exact h3 (hpan 3 (by decide))
    exact ⟨k,hk,by rwa [← iterate_eq_of_first_eq heq hkpos]⟩

end ReverseAddPairs
