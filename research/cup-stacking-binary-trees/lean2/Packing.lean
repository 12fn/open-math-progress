import Cup.Cert

/-! Section 2 of grind3/proof.md. We record the rounding discrepancy at each cut
as an imbalance in the reserves for the remaining receivers. -/
namespace Cup
open Multiset

/-- Partition p among the receivers with starting loads r, filling each to w. -/
inductive Packed (w : ℕ) : Multiset ℕ → Multiset ℕ → Prop
  | nil : Packed w 0 0
  | put {p r} (s : Multiset ℕ) (x : ℕ) : x+s.sum = w → Packed w p r →
      Packed w (s+p) (x ::ₘ r)

lemma packetCut {p : Multiset ℕ} {P : ℕ} (hp : ∀ x ∈ p, x ≤ P) (d : ℕ) (hd : d ≤ p.sum) :
    ∃ a b : Multiset ℕ, p = a+b ∧ a.sum ≤ d ∧ d ≤ a.sum + P := by
  induction p using Multiset.induction_on generalizing d with
  | empty => exact ⟨0,0,by simp,by simp,by simp at hd;omega⟩
  | cons x p ih =>
    simp only [sum_cons] at hd
    rw [forall_mem_cons] at hp
    by_cases e : x ≤ d
    · obtain ⟨a,b,e1,e2,e3⟩ := ih hp.2 (d-x) (by omega)
      exact ⟨x ::ₘ a,b,by rw [e1,cons_add],by rw [sum_cons]; omega,by rw [sum_cons]; omega⟩
    · exact ⟨0,_,(zero_add _).symm,by simp,by rw [sum_zero];omega⟩

lemma reserve {p : Multiset ℕ} {u i j : ℕ}
    (hi : i ≤ p.count u) (hj : j ≤ p.count (u+1)) :
    ∃ s, p = replicate i u + replicate j (u+1) + s := by
  apply Multiset.le_iff_exists_add.mp
  rw [le_iff_count]
  intro a
  by_cases ha : a = u
  · subst a; simpa [Multiset.count_replicate]
  by_cases hb : a = u+1
  · subst a; simpa [Multiset.count_replicate]
  simp [Multiset.count_replicate,Ne.symm ha,Ne.symm hb]

private lemma packAux {w P u : ℕ} (hu : 0 < u) (hup : u+1 ≤ P)
    (r p : Multiset ℕ) (e : ℕ) (he : e ≤ P)
    (hp : ∀ x ∈ p, 0 < x ∧ x ≤ P)
    (hr : ∀ x ∈ r, x + 2*P*P ≤ w)
    (hm : p.sum + r.sum = r.card*w)
    (h1 : r.card*P + e ≤ p.count u) (h2 : r.card*P ≤ p.count (u+1) + e) :
    Packed w p r := by
  induction r using Multiset.induction_on generalizing p e with
  | empty =>
    suffices p = 0 by subst p; exact .nil
    simp at hm
    induction p using Multiset.induction_on with
    | empty => rfl
    | cons x s _ =>
      have := (hp x (mem_cons_self _ _)).1
      rw [sum_cons] at hm; omega
  | cons x r ih =>
    rw [forall_mem_cons] at hr
    rw [card_cons,sum_cons,add_mul,one_mul] at hm
    rw [card_cons,add_mul,one_mul] at h1 h2
    by_cases ez : r = 0
    · subst r
      simp only [card_zero,zero_mul,zero_add,sum_zero,add_zero] at hm
      simpa using Packed.put p x (by omega : x+p.sum = w) (Packed.nil (w := w))
    have hn : 1 ≤ r.card := by
      have : r.card ≠ 0 := by simpa using ez
      omega
    have nt := Nat.mul_le_mul_right P hn
    rw [one_mul] at nt
    let I := r.card*P+P+e
    let J := r.card*P+P-e
    have ei : J+e = r.card*P+P := by unfold J; omega
    obtain ⟨s,es⟩ := reserve (u := u) (i := I) (j := J) (p := p) h1 (by omega)
    let M := P*u + P*(u+1)
    have small : M+e ≤ 2*P*P := by
      unfold M
      nlinarith only [he, Nat.mul_le_mul_left P hup]
    have total : p.sum + e = s.sum + (r.card+1)*M := by
      rw [es,sum_add,sum_add,sum_replicate,sum_replicate,smul_eq_mul,smul_eq_mul]
      unfold M I
      nlinarith only [congrArg (· * u) ei,ei]
    have rest : r.sum + r.card*M ≤ r.card*w := by
      have b : r.sum ≤ r.card * (w-M) := by
        simpa using r.sum_le_card_nsmul (w-M) (fun a ha => by have := hr.2 a ha; omega)
      have : r.card * (w-M) + r.card*M = r.card*w := by
        rw [← mul_add, Nat.sub_add_cancel (by omega)]
      omega
    let d := w+e - (x+M)
    have ed : d+x+M = w+e := by unfold d; omega
    have hs : ∀ t ∈ s, 0 < t ∧ t ≤ P := by
      intro t ht; apply hp; rw [es]; simp [ht]
    obtain ⟨a,b,es',ea,eg⟩ := packetCut (p := s) (P := P) (fun t ht => (hs t ht).2)
      d (by rw [add_mul,one_mul] at total; omega)
    let f := d-a.sum
    have hf : f ≤ P := by unfold f; omega
    have ef : f+a.sum = d := by unfold f; omega
    let i := P+e-f
    let j := P+f-e
    have ii : i+f=P+e := by unfold i; omega
    have jj : j+e=P+f := by unfold j; omega
    let t := replicate i u + replicate j (u+1) + a
    let z := replicate (r.card*P+f) u + replicate (r.card*P-f) (u+1) + b
    have ts : x+t.sum=w := by
      unfold t
      rw [sum_add,sum_add,sum_replicate,sum_replicate,smul_eq_mul,smul_eq_mul]
      unfold M at ed
      nlinarith only [ed,ef,congrArg (· * u) ii,congrArg (· * u) jj,jj]
    have split : p = t+z := by
      rw [es,es',show I = i+(r.card*P+f) from by unfold I; omega,
        show J = j+(r.card*P-f) from by unfold J; omega,replicate_add,replicate_add (a := u+1)]
      unfold t z
      ac_rfl
    rw [split]
    refine .put _ _ ts (ih z f hf ?_ hr.2 ?_ ?_ ?_)
    · intro y hy; apply hp; rw [split]; simp [hy]
    · rw [split,sum_add] at hm; omega
    · unfold z; simp only [count_add,count_replicate_self]; omega
    · unfold z; simp only [count_add,count_replicate_self]; omega

theorem packetPacking {w P u : ℕ} {r p : Multiset ℕ} (hu : 0 < u) (hup : u+1 ≤ P)
    (hp : ∀ x ∈ p, 0 < x ∧ x ≤ P)
    (hr : ∀ x ∈ r, x + 2*P*P ≤ w)
    (hm : p.sum + r.sum = r.card*w)
    (h1 : r.card*P ≤ p.count u) (h2 : r.card*P ≤ p.count (u+1)) :
    Packed w p r :=
  packAux hu hup r p 0 (Nat.zero_le _) hp hr hm h1 h2

end Cup
