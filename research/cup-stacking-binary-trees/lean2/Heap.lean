import Replay

namespace Cup.Fast

def idx (p : V) : ℕ := p.foldl (fun n b => 2*n + b.toNat) 1

@[simp] theorem idx_nil : idx [] = 1 := rfl
@[simp] theorem idx_last (p : V) (b : Bool) : idx (p ++ [b]) = 2 * idx p + b.toNat := by
  simp [idx]

theorem bounds (p : V) : 2^p.length ≤ idx p ∧ idx p < 2^(p.length+1) := by
  induction p using List.reverseRecOn with
  | nil => decide
  | append_singleton p b ih =>
    simp only [List.length_append,List.length_cons,List.length_nil,idx_last,pow_succ]
    rw [pow_succ] at ih
    cases b <;> simp <;> omega

theorem idx_inj : Function.Injective idx := by
  intro p
  induction p using List.reverseRecOn with
  | nil =>
    intro q e
    have := (bounds q).1
    rw [← e,idx_nil] at this
    by_cases h : q.length = 0
    · exact (List.length_eq_zero_iff.mp h).symm
    · have : 1 < (2:ℕ)^q.length := one_lt_pow₀ (by decide) h
      omega
  | append_singleton p b ih =>
    intro q e
    induction q using List.reverseRecOn with
    | nil =>
      have := (bounds p).1
      have : 0 < (2:ℕ)^p.length := by positivity
      simp only [idx_last,idx_nil] at e
      omega
    | append_singleton q c _ =>
      simp only [idx_last] at e
      have en : idx p = idx q ∧ b = c := by
        cases b <;> cases c <;> simp at * <;> omega
      rw [ih en.1,en.2]

theorem surj (i : ℕ) (hi : i ≠ 0) : ∃ p, idx p = i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases h : i = 1
    · exact ⟨[],h.symm⟩
    obtain ⟨p,hp⟩ := ih (i/2) (by omega) (by omega)
    by_cases b : i%2 = 0
    · exact ⟨p++[false], by rw [idx_last,hp]; simp; omega⟩
    · exact ⟨p++[true], by rw [idx_last,hp]; simp; omega⟩

theorem idx_shift (p q : V) : idx (p++q) >>> q.length = idx p := by
  induction q using List.reverseRecOn with
  | nil => simp
  | append_singleton q b ih =>
    simp only [← List.append_assoc,List.length_append,List.length_cons,List.length_nil,idx_last]
    rw [add_comm _ 1,Nat.shiftRight_add,Nat.shiftRight_succ,Nat.shiftRight_zero]
    have e : (2 * idx (p++q) + b.toNat) / 2 = idx (p++q) := by cases b <;> simp <;> omega
    rwa [e]

theorem ancestor (p : V) (a : ℕ) (h : idx p >>> a ≠ 0) :
    ∃ r u : V, p = r++u ∧ u.length = a ∧ idx r = idx p >>> a := by
  have hl : a ≤ p.length := by
    by_contra hn
    have ht := (bounds p).2.trans_le (Nat.pow_le_pow_right (by decide) (by omega : p.length+1 ≤ a))
    exact h (Nat.shiftRight_eq_zero _ _ ht)
  refine ⟨p.take (p.length-a),p.drop (p.length-a),(List.take_append_drop _ _).symm,?_,?_⟩
  · rw [List.length_drop]; omega
  · have := idx_shift (p.take (p.length-a)) (p.drop (p.length-a))
    rw [List.take_append_drop,List.length_drop,show p.length-(p.length-a)=a by omega] at this
    exact this.symm

def ds (x y a b : ℕ) : Bool :=
  (x >>> a == y >>> b) && (x >>> a != 0) &&
  (a == 0 || b == 0 || x >>> (a-1) != y >>> (b-1))

theorem ds_sound (p q : V) (a b : ℕ) (h : ds (idx p) (idx q) a b = true) :
    dist p q = a+b := by
  simp only [ds,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at h
  obtain ⟨⟨he,hp⟩,hc⟩ := h
  obtain ⟨r,u,rfl,rfl,hr⟩ := ancestor p _ hp
  obtain ⟨s,v,rfl,rfl,hs⟩ := ancestor q b (by rwa [← he])
  have rs := idx_inj (hr.trans (he.trans hs.symm))
  subst s
  have strip : ∀ r : V, dist (r++u) (r++v) = dist u v := by
    intro t; induction t <;> simp_all only [List.nil_append,List.cons_append,dist_cons_same]
  rw [strip]
  match u,v with
  | [], _ | _, [] => simp
  | i::u, j::v =>
    have ne : i ≠ j := by
      rintro rfl
      simp only [List.length_cons,Nat.succ_ne_zero,or_self,false_or,Nat.add_sub_cancel] at hc
      apply hc
      simpa only [List.append_assoc,List.singleton_append] using
        (idx_shift (r++[i]) u).trans (idx_shift (r++[i]) v).symm
    simp [dist,ne]

end Cup.Fast
