import UniformRoot
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

lemma neighbor_power (hp : 1 < p) (hk : 0 < K) (ht : (2*K + 2^L)^(2*k) < p)
    (hs : x^(2*k) < p) (he : y^(2*k*L) < p)
    (hr : r^(2*k) < p ∨ r ≤ K*(x+1))
    (hf : c ≤ r+(y+1)^L) : c^k < p := by
  have he' : (y^L)^(2*k) < p := by rwa [← pow_mul,mul_comm L]
  obtain ⟨u,hu,hr'⟩ : ∃ u, u^(2*k) < p ∧ r ≤ (2*K)*u := by
    rcases hr with hr|hr
    · exact ⟨r,hr,by simpa using Nat.mul_le_mul_right r (show 1 ≤ 2*K by omega)⟩
    refine ⟨max x 1,?_,?_⟩
    · rcases le_total x 1 with h|h
      · simpa [max_eq_right h] using hp
      rwa [max_eq_left h]
    rw [mul_comm 2 K,mul_assoc]
    exact hr.trans (Nat.mul_le_mul_left _ (by omega))
  let t := max u (max (y^L) 1)
  have h1 : u ≤ t := le_max_left _ _
  have h2 : max (y^L) 1 ≤ t := le_max_right _ _
  have h3 : t^(2*k) < p := by
    unfold t
    rcases le_total u (max (y^L) 1) with h|h
    · rw [max_eq_right h]
      rcases le_total (y^L) 1 with hy|hy
      · simpa [max_eq_right hy] using hp
      rwa [max_eq_left hy]
    rwa [max_eq_left h]
  have h4 : (y+1)^L ≤ 2^L*t := by
    have hv : (max y 1)^L ≤ t := by
      rcases le_total y 1 with h|h
      · rw [max_eq_right h,one_pow]
        omega
      rw [max_eq_left h]
      omega
    exact (Nat.pow_le_pow_left (show y+1 ≤ 2*max y 1 by omega) L).trans
      (by rw [mul_pow]; exact Nat.mul_le_mul_left _ hv)
  have hc : c ≤ (2*K+2^L)*t := by
    rw [add_mul]
    exact hf.trans (Nat.add_le_add (hr'.trans (Nat.mul_le_mul_left _ h1)) h4)
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul,mul_comm k 2,pow_two p]
  apply (Nat.pow_le_pow_left hc _).trans_lt
  rw [mul_pow]
  exact Nat.mul_lt_mul_of_lt_of_le ht h3.le (by omega)


def RootCases (l L b n k p : ℕ) : Prop :=
  (rootHits p).card^k < p ∨
  (∃ S : Finset ℕ, p ≤ S.card^(2*k) ∧ ∀ q ∈ S, CubicFriend l b p q) ∨
  (∃ E : Finset ℕ, p ≤ E.card^(2*k*L) ∧ ∀ s ∈ E, RareFactor b n L p s)

lemma RootConclusion.cases (h : RootConclusion l b n (2*k) p)
    (hl : 2 ≤ l) (hL : 1 ≤ L) (hm : ∀ x ≥ 35, Majorizes 3 x (x^L))
    (hb : 35 ≤ b) (hn : 2 ≤ n) (hp : (2*divisions l n + 2^L)^(2*k) < p) :
    RootCases l L b n k p := by
  classical
  obtain ⟨hr,h⟩ := h
  obtain ⟨E,hE,hf⟩ := collect_rare hL hm hr hb hn
  by_cases he : p ≤ E.card^(2*k*L)
  · exact Or.inr (Or.inr ⟨E,he,hE⟩)
  rcases h with hu|⟨S,hS,hu⟩
  · refine Or.inl (neighbor_power hr.1.one_lt (divisions_pos hl n) hp (x := 1) (by simpa using hr.1.one_lt) (lt_of_not_ge he)
      (Or.inl hu) hf)
  by_cases hs : p ≤ S.card^(2*k)
  · exact Or.inr (Or.inl ⟨S,hs,hS⟩)
  exact Or.inl (neighbor_power hr.1.one_lt (divisions_pos hl n) hp (lt_of_not_ge hs) (lt_of_not_ge he) (Or.inr hu) hf)

theorem uniform_root_cases (hnp : ¬Perm) :
    ∃ l ≥ 2, ∃ L ≥ 1, ∀ k ≥ 1, ∀ n ≥ 2, ∀ b ≥ 35, ∃ T, ∀ A ≥ T, ∃ p > A,
      p ≤ A^(rootWidth l (2*k)) ∧ RootReach b p ∧ RootCases l L b n k p := by
  obtain ⟨l,hl,h⟩ := uniform_root_obstruction hnp
  obtain ⟨L,hL,hm⟩ := polynomial_majorant
  refine ⟨l,hl,L,hL,fun k hk n hn b hb => ?_⟩
  obtain ⟨T,hT⟩ := h (2*k) (by omega) n hn b
  refine ⟨max T ((2*divisions l n + 2^L)^(2*k)),fun A ha => ?_⟩
  obtain ⟨p,hp,hu,hr⟩ := hT A (by omega)
  exact ⟨p,hp,hu,hr.1,hr.cases hl hL hm hb hn (by omega)⟩

theorem perm_of_sparse_neighbors
    (h : ∀ l ≥ 2, ∀ L ≥ 1, ∃ k ≥ 1, ∃ n ≥ 2, ∃ b ≥ 35, ∀ T, ∃ A ≥ T,
      ∀ p > A, p ≤ A^(rootWidth l (2*k)) → RootReach b p → ¬RootCases l L b n k p) :
    Perm := by
  by_contra hnp
  obtain ⟨l,hl,L,hL,hu⟩ := uniform_root_cases hnp
  obtain ⟨k,hk,n,hn,b,hb,hT⟩ := h l hl L hL
  obtain ⟨T,hA⟩ := hu k hk n hn b hb
  obtain ⟨A,ha,hp⟩ := hT T
  obtain ⟨p,hp',hl',hr,hc⟩ := hA A ha
  exact hp p hp' hl' hr hc

#print axioms uniform_root_cases
#print axioms perm_of_sparse_neighbors

