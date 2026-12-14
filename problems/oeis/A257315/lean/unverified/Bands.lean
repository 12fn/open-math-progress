import Network
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A b B U V W X Y Z q c l i j k m n e d r s t K C N p u v : ℕ}
variable {w : ℕ}

lemma spread_exponents (hl : 2 ≤ l) (hn : 1 ≤ N) (hs : N ≤ s)
    (hd : 4*N*(l^3+1) < d) :
    ∃ F : ℕ → ℕ, (∀ j < N, s*l^3 ≤ F j ∧ F j ≤ s*l^4) ∧
      ∀ j k, j < k → k < N → F j*(d+2) < F k*d := by
  let t := s/N
  have ht : 1 ≤ t := (Nat.le_div_iff_mul_le hn).mpr (by simpa using hs)
  have hNt : N*t ≤ s := Nat.mul_div_le s N
  have hbig : s ≤ 2*N*t := by
    have hm := Nat.mod_lt s hn
    have he : s%N + N*t = s := Nat.mod_add_div s N
    have hb := Nat.le_mul_of_pos_right N ht
    rw [mul_assoc]
    omega
  let F (j : ℕ) := s*l^3+j*t
  have hmax (j : ℕ) (hj : j < N) : F j ≤ s*(l^3+1) := by
    rw [mul_add,mul_one]
    exact Nat.add_le_add_left ((Nat.mul_le_mul_right t hj.le).trans hNt) _
  refine ⟨F,?_,?_⟩
  · intro j hj
    exact ⟨Nat.le_add_right _ _,(hmax j hj).trans (Nat.mul_le_mul_left _
      (Nat.pow_lt_pow_right (by omega : 1 < l) (by decide : 3 < 4)))⟩
  intro j k hjk hk
  have hsml : F j * 2 < t*d := by
    calc
      F j * 2 ≤ (2*N*t)*(l^3+1)*2 := Nat.mul_le_mul_right _
        ((hmax j (by omega)).trans (Nat.mul_le_mul_right _ hbig))
      _ = t*(4*N*(l^3+1)) := by ring
      _ < t*d := Nat.mul_lt_mul_of_pos_left hd ht
  have hadd : F j + t ≤ F k := by
    unfold F
    rw [add_assoc,← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hjk) _
  rw [mul_add]
  exact (Nat.add_lt_add_left hsml _).trans_le (by
    rw [← add_mul]
    exact Nat.mul_le_mul_right d hadd)


lemma slab_separate (hl : 2 ≤ l) (hsep : i*(d+2) < j*d)
    (hi : Slab d ((2^i)^(2*l)) p) (hj : Slab d ((2^j)^(2*l)) p) : False := by
  have hle := hj.2.2.trans (Nat.pow_le_pow_left hi.2.1 _)
  apply hle.not_gt
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul]
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  calc
    i * (2*l * (d+2)) = (i*(d+2))*(2*l) := by ring
    _ < (j*d)*(2*l) := Nat.mul_lt_mul_of_pos_right hsep (by omega)
    _ = j * (2*l * d) := by ring

lemma sum_invoices (hl : 2 ≤ l) (F : ℕ → ℕ)
    (hsep : ∀ j k, j < k → k < N → F j*(d+2) < F k*d)
    (hh : ∀ j < N, ∃ Q : Finset ℕ, r+1 ≤ n*Q.card ∧
      ∀ p ∈ Q, Invoice l d A ((2^(F j))^(2*l)) p) :
    N*(r+1) ≤ n*(l*retCount l A) := by
  classical
  have hex (k : ℕ) (hk : k ≤ N) : ∃ S : Finset ℕ, k*(r+1) ≤ n*S.card ∧
      ∀ p ∈ S, ∃ j < k, Invoice l d A ((2^(F j))^(2*l)) p := by
    induction k with
    | zero => exact ⟨∅,by simp,by simp⟩
    | succ k ih =>
      obtain ⟨S,hs,hS⟩ := ih (by omega)
      obtain ⟨Q,hq,hQ⟩ := hh k hk
      have hd : Disjoint S Q := by
        apply Finset.disjoint_left.mpr
        intro p hp hp'
        obtain ⟨j,hj,ht⟩ := hS p hp
        exact slab_separate hl (hsep j k hj hk) ht.1 (hQ p hp').1
      refine ⟨S ∪ Q,?_,?_⟩
      · rw [Finset.card_union_of_disjoint hd,Nat.succ_mul,mul_add n]
        exact Nat.add_le_add hs hq
      intro p hp
      rcases Finset.mem_union.mp hp with hp|hp
      · obtain ⟨j,hj,ht⟩ := hS p hp
        exact ⟨j,by omega,ht⟩
      exact ⟨k,by omega,hQ p hp⟩
  obtain ⟨S,hs,hS⟩ := hex N le_rfl
  apply hs.trans
  apply Nat.mul_le_mul_left
  apply invoice_bound
  intro p hp
  obtain ⟨_,_,ht⟩ := hS p hp
  exact ⟨ht.1.1,ht.2⟩


lemma invoice_impossible (hl : 2 ≤ l) (hd : 4*(n*l+1)*(l^3+1) < d)
    (h : ∀ A ≥ B, ∀ X, A^(l^3) ≤ X → X ≤ A^(l^4) →
      ∃ Q : Finset ℕ, retCount l X + 1 ≤ n*Q.card ∧
        ∀ p ∈ Q, Invoice l d A (X^(2*l)) p) : False := by
  classical
  let N := n*l+1
  let P (r : ℕ) := ∃ s ≥ max B N, retCount l (2^s) = r
  have hex : ∃ r, P r := ⟨_,_,le_rfl,rfl⟩
  obtain ⟨s,hs,he⟩ := Nat.find_spec hex
  let A := 2^s
  have ha : B ≤ A := (show B ≤ s by omega).trans Nat.lt_two_pow_self.le
  have hmin (j : ℕ) (hj : s ≤ j) : retCount l A ≤ retCount l (2^j) :=
    he.le.trans (Nat.find_min' hex ⟨j,hs.trans hj,rfl⟩)
  obtain ⟨F,hF,hgap⟩ := spread_exponents (s := s) (N := N) hl (by unfold N; omega) (by omega) hd
  have hq (j : ℕ) (hj : j < N) : ∃ Q : Finset ℕ, retCount l A + 1 ≤ n*Q.card ∧
      ∀ p ∈ Q, Invoice l d A ((2^(F j))^(2*l)) p := by
    obtain ⟨hlo,hhi⟩ := hF j hj
    have hlow : A^(l^3) ≤ 2^(F j) := by
      unfold A
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) hlo
    have hup : 2^(F j) ≤ A^(l^4) := by
      unfold A
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) hhi
    obtain ⟨Q,hc,hQ⟩ := h A ha _ hlow hup
    have hsj := (Nat.le_mul_of_pos_right s (pow_pos (by omega : 0 < l) 3)).trans hlo
    exact ⟨Q,(Nat.succ_le_succ (hmin _ hsj)).trans hc,hQ⟩
  have hab := sum_invoices hl F hgap hq
  unfold N at hab
  rw [← mul_assoc n l, add_mul,one_mul,mul_add,mul_one] at hab
  omega

#print axioms invoice_impossible


def Regime (l B : ℕ) : Prop :=
  2 ≤ l ∧ 35 ≤ B ∧ (∀ x ≥ B, x ≤ x^l ∧ Control x (x^l)) ∧
    (∀ x ≥ B, Control (x^(2*l)) ((x^l)^l))

lemma exists_regime (hn : ¬Perm) : ∃ l B, Regime l B := by
  obtain ⟨L,hL,hpow⟩ := polynomial_escape
  obtain ⟨B,hB⟩ := hpow hn
  let l := 2*L
  have hl : 2 ≤ l := by unfold l; omega
  refine ⟨l,max 35 B,hl,le_max_left _ _,?_,?_⟩
  · intro x h
    obtain ⟨h1,h2⟩ := hB x (by omega)
    have hle : x^L ≤ x^l := Nat.pow_le_pow_right (by omega) (by unfold l; omega)
    exact ⟨h1.trans hle,fun i hi q hp hd hq => (h2 i hi q hp hd hq).trans hle⟩
  intro x h
  have he : (x^l)^l = (x^(2*l))^L := by rw [← pow_mul,← pow_mul]; unfold l; ring
  rw [he]
  exact (hB _ ((show B ≤ x by omega).trans (Nat.le_self_pow (by omega) _))).2

lemma layout_at (hn : ¬Perm) (h : Regime l B)
    (hw : 1 ≤ w) (hwd : w ≤ d) (hd : 16*l ≤ d)
    (hg : 4*(n*l+1)*(l^3+1) < d) (hm : 3^n*d ≤ m)
    (ht : ¬ThinShared l m) (hr : ¬RichShared l m) : ManyLayouts l w n := by
  by_contra he
  obtain ⟨T,K,hlim,hb⟩ := limited_of_no_layout hn h.1 hw hwd hd hm h.2.2.1 h.2.2.2 ht hr he
  obtain ⟨D,_,hD⟩ := hlim.low_only hb hn ht
  exact invoice_impossible h.1 hg hD

theorem trail_alternatives (hn : ¬Perm) :
    ∃ l ≥ 2, (∃ m ≥ 16*l, ThinShared l m ∨ RichShared l m) ∨
      (∀ w ≥ 1, ∀ n : ℕ, ManyLayouts l w n) := by
  obtain ⟨l,B,h⟩ := exists_regime hn
  refine ⟨l,h.1,?_⟩
  by_cases hh : ∃ m ≥ 16*l, ThinShared l m ∨ RichShared l m
  · exact Or.inl hh
  right
  intro w hw n
  let d := w + 16*l + 4*(n*l+1)*(l^3+1) + 1
  have hwd : w ≤ d := by unfold d; omega
  have hd : 16*l ≤ d := by unfold d; omega
  have hg : 4*(n*l+1)*(l^3+1) < d := by unfold d; omega
  have hm := hd.trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 3^n))
  exact layout_at hn h hw hwd hd hg le_rfl (fun ht => hh ⟨_,hm,Or.inl ht⟩)
    (fun hr => hh ⟨_,hm,Or.inr hr⟩)

#print axioms trail_alternatives

