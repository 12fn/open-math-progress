import AvoidEleven
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R : ℕ} {l u v w : List ℕ} {S : Finset ℕ}

variable {M : ℕ}

theorem safe_continue (h : Word c l) (hl : ∀ x ∈ l, smallThree x ∨ keptLarge M x)
    (hz : M ∣ c+10*z) (hb : ¬blocked (c+10*z))
    (he : r ∣ c) (hq : r.Coprime 10) (hr : keptLarge M r) :
    distance l ≤ z+26 := by
  induction len : l.length using Nat.strong_induction_on generalizing l c z r with
  | h len ih =>
    rcases three_front hl with hs|⟨u,t,v,rfl,hu,ht⟩
    · have := h.three_bound hs;omega
    rw [List.length_append,List.length_cons] at len
    obtain ⟨h₁,h₂⟩ := h.split
    have hd' := h₂.previous_dvd
    cases h₂ with
    | link _ hc hd hp hv =>
      have ha := h₁.safe_pay hu hz hb hd hp ht he hq hr
      have he₁ : c+10*distance u+10*(z-distance u)=c+10*z := by omega
      have hz₁ : M ∣ c+10*distance u+10*(z-distance u) := by rwa [he₁]
      obtain ⟨h₃,h₄⟩ := can_pay hz₁ hc hd hp ht.2
      have he₂ : c+10*distance u+10*(t-1)+10*(z-distance u-(t-1))=c+10*z := by omega
      have hh := ih v.length (by omega) hv (fun x hx => hl x (by simp [hx])) h₄
        (by rw [he₂];exact hb) hd' hp ht rfl
      rw [show distance (u++t::v)=distance u+(t-1)+distance v by simp [distance,add_assoc]]
      omega

theorem barrier_eleven (h : Word c l) (hl : ∀ x ∈ l, smallThree x ∨ keptLarge M x)
    (hm : 0<M) (hp : M.Coprime 10) (hn : ¬11 ∣ M) :
    distance l < 5*M+52 := by
  rcases three_front hl with hs|⟨u,t,v,rfl,hu,ht⟩
  · have := h.three_bound hs;omega
  obtain ⟨h₁,h₂⟩ := h.split
  have hx := h₁.three_bound hu
  obtain ⟨z,hz,hm',hb⟩ := safe_residue hm hp hn (c+10*distance u)
  have hd' := h₂.previous_dvd
  cases h₂ with
  | link _ hc hd hp hv =>
    obtain ⟨h₃,h₄⟩ := can_pay hm' hc hd hp ht.2
    have hh := hv.safe_continue (fun x hx => hl x (by simp [hx])) h₄
      (by rwa [show c+10*distance u+10*(t-1)+10*(z-(t-1))=c+10*distance u+10*z by omega])
      hd' hp ht
    rw [show distance (u++t::v)=distance u+(t-1)+distance v by simp [distance,add_assoc]]
    omega

end ZeroSpacing.Word

