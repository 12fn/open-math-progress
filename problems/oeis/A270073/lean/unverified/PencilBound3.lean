import Pencil3
namespace FourSquareRefinement.Pencil
variable {n K q : ℕ} {a b u : ℤ}

lemma primary (ho : n%2=1) (hr : IsSquare (-3:ZMod n)) :
    ∃ a b : ℤ, (n:ℤ)=a^2+3*b^2 := by
  obtain ⟨a,b,c,x,y,ha,hb,hab,hac,hl,hd,he⟩ :=
    reducedOfRoot (by omega : 0<n) (by decide : (0:ℤ)<3) (by simpa)
  have ha' : a ≤ 2 := by nlinarith
  have hb' : b ≤ 1 := by omega
  have ht : (a=1 ∧ b=0 ∧ c=3) ∨ (a=2 ∧ b=1 ∧ c=2) := by
    interval_cases a <;> interval_cases b <;> norm_num at hd <;> omega
  rcases ht with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨x,y,by rw [he]; ring⟩
  have : (2:ℤ) ∣ n := ⟨x^2+x*y+y^2,by rw [he]; ring⟩
  omega

lemma ofSum {H : ℕ} (hn : (n:ℤ)=a^2+3*b^2) (hh : (H:ℤ)=a^2-2*b^2)
    (h : ∃ x y : ℕ, H=x^2+y^2) : Good n := by
  obtain ⟨c,x,he⟩ := (sumIff hh).mpr h
  exact reconstruct hn (hh.symm.trans he)

lemma ofHalf (hn : (n:ℤ)=4*u^2+3*b^2) (hk : (K:ℤ)=2*u^2-b^2)
    (h : ∃ x y : ℕ, K=x^2+y^2) : Good n := by
  obtain ⟨x,y,he⟩ := h
  have hsum : ∃ i j : ℕ, 2*K=i^2+j^2 := by
    rcases le_total x y with ht|ht
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
      exact ⟨2*x+k,k,by rw [he]; ring⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
    exact ⟨2*y+k,k,by rw [he]; ring⟩
  exact ofSum (a:=2*u) (b:=b) (by linarith) (by push_cast; linarith) hsum

lemma residue (hn : (n:ℤ)=4*u^2+3*b^2) (h₈ : n%8=7)
    (hk : (K:ℤ)=2*u^2-b^2) : K%8=1 := by
  have h := congrArg (fun t : ℤ => (t:ZMod 8)) hn
  have h' := congrArg (fun t : ℤ => (t:ZMod 8)) hk
  push_cast at h h'
  rw [← ZMod.natCast_mod n 8,h₈] at h
  have hh : ∀ i j : ZMod 8, (↑(7:ℕ):ZMod 8)=4*i^2+3*j^2 → 2*i^2-j^2=↑(1:ℕ) :=
    by decide +kernel
  exact (ZMod.natCast_eq_natCast_iff _ _ 8).mp (h'.trans (hh _ _ h))

end FourSquareRefinement.Pencil
