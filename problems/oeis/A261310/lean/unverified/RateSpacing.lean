import DetectComposite
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R : ℕ} {l u v w : List ℕ} {S : Finset ℕ}

theorem stride_dvd (hh : ∀ x ∈ l, s ∣ x-1) : s ∣ distance l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [distance_cons]
    exact dvd_add (hh x (by simp)) (ih (fun t ht => hh t (by simp [ht])))

theorem stride_between (h : Word c (r::(u++t::l)))
    (hh : ∀ x ∈ r::u, s ∣ x-1) (hr : p ∣ r) (ht : p ∣ t) :
    s*p ≤ distance (r::u) := by
  obtain ⟨h₁,h₂⟩ := (show Word c ((r::u)++t::l) from h).split
  have he := h₁.positive (by simp)
  have h₀ := h₁
  cases h₁ with
  | link hrc hc hd hp _ =>
    cases h₂ with
    | link htc _ hd' _ _ =>
      have hv := Nat.dvd_sub (ht.trans hd') (hr.trans hd)
      rw [show c + 10 * distance (r :: u)-10-(c-10)=10*distance (r::u) by omega] at hv
      obtain ⟨e,heq⟩ := hh r (by simp)
      have hs := (divisor_linear (show r = 1+s*e by omega)).of_dvd_left hr
      apply Nat.le_of_dvd he
      exact hs.symm.mul_dvd_of_dvd_of_dvd (stride_dvd hh)
        ((hp.of_dvd_left hr).dvd_of_dvd_mul_left hv)


theorem stride_first (hr : r ∈ l) : ∃ u v, l=u++r::v ∧ r ∉ u := by
  induction l with
  | nil => simp at hr
  | cons x l ih =>
    by_cases he : x=r
    · exact ⟨[],l,by simp [he]⟩
    obtain ⟨u,v,h,h'⟩ := ih ((List.mem_cons.mp hr).resolve_left (Ne.symm he))
    exact ⟨x::u,v,by simp [h,Ne.symm he,h']⟩

theorem stride_count (h : Word c l) (hh : ∀ x ∈ l, s ∣ x-1) (r : ℕ) :
    s*r*l.count r ≤ distance l+s*r := by
  induction len : l.length using Nat.strong_induction_on generalizing c l with
  | h len ih =>
    cases l with
    | nil => simp
    | cons x l =>
      rw [List.length_cons] at len
      by_cases hx : x=r
      · subst x
        rw [List.count_cons_self,Nat.mul_succ]
        by_cases hm : r ∈ l
        · obtain ⟨u,v,rfl,hne⟩ := stride_first hm
          rw [List.length_append,List.length_cons] at len
          have h' : Word c ((r::u)++r::v) := h
          have hd := h.stride_between (p:=r) (s:=s)
            (fun x hx => hh x (by simp at hx ⊢; tauto)) (dvd_refl _) (dvd_refl _)
          have hv := ih (r::v).length (by simp;omega) h'.split.2
            (fun x hx => hh x (by simp at hx ⊢;tauto)) rfl
          rw [List.count_append,List.count_eq_zero_of_not_mem hne,zero_add,
            show r::(u++r::v)=(r::u)++r::v by rfl,show distance ((r::u)++r::v)=
              distance (r::u)+distance (r::v) by simp [distance,add_assoc]]
          omega
        rw [List.count_eq_zero_of_not_mem hm]
        simp
      rw [List.count_cons_of_ne hx,distance_cons]
      have := ih l.length (by omega) h.next (fun x hx => hh x (by simp [hx])) rfl
      omega

end ZeroSpacing.Word

