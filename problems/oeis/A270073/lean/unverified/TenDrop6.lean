import TenTiny6
namespace FourSquareRefinement.TenSieve
variable {p q l m n k x y : ℕ}

lemma drop (h : MinimalFailure p m) (hp : p.Prime)
    (hq : eligible p q) (hm : 27*q≤ m) (ht : small q x y) :
    ∃ l, eligible p l ∧ l<q := by
  have : Fact p.Prime := ⟨hp⟩
  have ho : p%8=7 := by have := h.residual.prime_case hp;omega
  have hh : 7*q<p := by have := h.small;have := hq.1.pos;omega
  obtain ⟨l,hl,hd,hl',hs,k,hk⟩ := get_prime h hq hm ht
  by_cases hw : l%4=3
  · exact ⟨l,⟨hl,hw,divisor ht.1 hl hd,hs⟩,tiny hq.2.1 hw ht hk⟩
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨a,ha,hb,hg⟩ := QuarticEdge.by_split ho hh
    (show Sieve.Eligible p l from ⟨hl,ZMod.exists_sq_eq_neg_one_iff.mpr hw,hs⟩) hl'
  have := h.least.least a ha hg
  omega

theorem obstruction (h : MinimalFailure p m) (hp : p.Prime)
    (hq : eligible p q) (hm : 27*q≤ m) :
    ∃ l, eligible p l ∧ l≤q ∧ (∀ a, eligible p a → l≤a) ∧ ∀ x y, ¬small l x y := by
  classical
  have hh : ∃ l, eligible p l := ⟨q,hq⟩
  let l := Nat.find hh
  have hl : l≤q := Nat.find_min' hh hq
  have he := Nat.find_spec hh
  refine ⟨l,he,hl,fun _ ha => Nat.find_min' hh ha,?_⟩
  intro x y ht
  obtain ⟨a,ha,hh'⟩ := drop h hp he (by change 27*l≤ m;omega) ht
  exact Nat.find_min hh hh' ha
end FourSquareRefinement.TenSieve
