import BlockEleven
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R : ℕ} {l u v w : List ℕ} {S : Finset ℕ}

def pairLetters (p q x : ℕ) := x=p ∨ x=q

theorem pair_unique (h : Word c (q::l)) (hp : 1<p) (hq : p<q)
    (hl : ∀ r ∈ l, pairLetters p q r) : q ∉ l := by
  intro hm
  obtain ⟨u,v,rfl,hn⟩ := stride_first hm
  have he : ∀ r ∈ u, r=p := by
    intro r hr
    exact (hl r (by simp [hr])).resolve_right (by rintro rfl;contradiction)
  have hd := h.between
  have hh := h.next.split.1
  have ht := hh.only_one he (by omega)
  have hv := hh.not_one
  rw [distance_cons] at hd
  have ha := Nat.le_of_dvd (by omega : 0 < q-1+distance u) hd
  have hb := Nat.le_of_dvd (by omega : 0 < q-1+distance u-q) (Nat.dvd_sub hd (dvd_refl _))
  omega

theorem single_choice (h : Word c l) (hl : ∀ r ∈ l, r=p) :
    distance l = 0 ∨ distance l=p-1 := by
  cases l with
  | nil => simp
  | cons r l =>
    have hr := hl r (by simp)
    cases l with
    | nil => simp [hr]
    | cons t l => exact absurd (hr.trans (hl t (by simp)).symm) h.different

theorem pair_choice (h : Word c l) (hp : 1<p) (hq : p<q)
    (hl : ∀ r ∈ l, pairLetters p q r) :
    distance l < p ∨ ∃ x y, (x=0 ∨ x=p-1) ∧ (y=0 ∨ y=p-1) ∧
        distance l=x+(q-1)+y ∧ q ∣ c+10*x-10 ∧ 10 ≤ c+10*x := by
  by_cases hm : q∈l
  · obtain ⟨u,v,rfl,hn⟩ := stride_first hm
    obtain ⟨h₁,h₂⟩ := h.split
    have hv := h₂.pair_unique hp hq (fun r hr => hl r (by simp [hr]))
    right
    refine ⟨distance u,distance v,h₁.single_choice ?_,h₂.next.single_choice ?_,?_,?_⟩
    · intro r hr
      exact (hl r (by simp [hr])).resolve_right (by rintro rfl;contradiction)
    · intro r hr
      exact (hl r (by simp [hr])).resolve_right (by rintro rfl;contradiction)
    · simp [distance,add_assoc]
    cases h₂ with
    | link _ hc hd _ _ => exact ⟨hd,hc⟩
  left
  exact h.only_one (fun r hr => (hl r hr).resolve_right (by rintro rfl;contradiction)) (by omega)

theorem pair_bound (h : Word c l) (hp : 1<p) (hq : p<q)
    (hl : ∀ r ∈ l, pairLetters p q r) : distance l+3 ≤ q+2*p := by
  rcases h.pair_choice hp hq hl with hu|⟨x,y,hx,hy,he,_⟩ <;> omega


def forbiddenPair (p q : ℕ) : Finset ℕ :=
  {10*(p-1)%q,0,10*(p-3)%q,20*(p-2)%q}

theorem forbidden_count (p q : ℕ) : (forbiddenPair p q).card ≤ if p=3 then 2 else 4 := by
  split_ifs with hp
  · subst p
    have he : forbiddenPair 3 q={20%q,0} := by
      ext i
      change i ∈ ({20%q,0,0%q,20%q} : Finset ℕ) ↔ _
      simp;tauto
    rw [he]
    exact (card_insert_le _ _).trans (by simp)
  exact (card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
      (by simp)) _)) _)

theorem forbidden_of_eq {f B : ℕ} (he : B=f+(c+10*x-10)+q*e) (hd : q ∣ c+10*x-10) :
    B%q=f%q := by
  apply Eq.symm
  exact (Nat.modEq_iff_dvd' (by omega : f≤B)).mpr (by rw [he,Nat.add_assoc,Nat.add_sub_cancel_left]
                                                      exact dvd_add hd (dvd_mul_right _ _))

theorem pair_forbidden (h : Word c l) (hp : 3≤p) (hq : p<q)
    (hl : ∀ r ∈ l, pairLetters p q r) (hd : p≤distance l) (hz : z=0 ∨ z+1=distance l) :
    (c+10*z+10*(p-2))%q ∈ forbiddenPair p q := by
  rcases h.pair_choice (by omega : 1<p) hq hl with hu|⟨x,y,hx,hy,he,hh,hc⟩
  · omega
  simp only [forbiddenPair,mem_insert,mem_singleton]
  rcases hz with hz|hz
  · rcases hx with hx|hx
    · exact Or.inl (forbidden_of_eq (e:=0) (by omega) hh)
    right;left
    simpa using forbidden_of_eq (f:=0) (B:=c+10*z+10*(p-2)) (e:=0) (by omega) hh
  right;right
  rcases hy with hy|hy
  · left;exact forbidden_of_eq (e:=10) (by omega) hh
  right;exact forbidden_of_eq (e:=10) (by omega) hh

end ZeroSpacing.Word

