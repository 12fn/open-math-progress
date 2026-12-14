import Coupled
namespace FourSquareRefinement.TwentySix

lemma forms {n : ℕ} (hn : 0<n) (hr : IsSquare (-26:ZMod n)) :
    ∃ x y : ℤ, (n:ℤ)=I x y ∨ (n:ℤ)=H x y ∨ (n:ℤ)=J x y ∨ (n:ℤ)=K x y := by
  obtain ⟨a,b,c,u,v,ha,hb,hab,hac,hbound,hd,he⟩ :=
    reducedOfRoot (D:=26) hn (by decide) (by simpa)
  refine ⟨u,v,?_⟩
  rcases cases26 ha hb hab hac hbound hd with
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact .inl (by unfold I; linarith)
  · exact .inr (.inr (.inl (by unfold J; linarith)))
  · exact .inr (.inl (by unfold H; linarith))
  · exact .inr (.inr (.inr (by unfold K; linarith)))

lemma residues (x y : ℤ) :
    IsSquare ((I x y):ZMod 13) ∧ IsSquare ((H x y):ZMod 13) ∧
    ((J x y):ZMod 13) = 2*(x:ZMod 13)^2 ∧
    ((K x y):ZMod 13) = 2*(3*(x:ZMod 13)+9*y)^2 := by
  unfold I H J K
  push_cast
  refine ⟨⟨x,?_⟩,⟨4*x+10*y,?_⟩,?_,?_⟩
  · rw [show (26:ZMod 13)=0 by decide]; ring
  · have hh : ∀ x y : ZMod 13, 3*x^2+2*x*y+9*y^2=(4*x+10*y)*(4*x+10*y) := by decide
    exact hh _ _
  · rw [show (13:ZMod 13)=0 by decide]; ring
  have hk : ∀ x y : ZMod 13, 5*x^2+4*x*y+6*y^2=2*(3*x+9*y)^2 := by decide
  exact hk _ _

def Factor (d : ℕ) : Prop :=
  ∃ a b : ℤ, ((d:ℤ)=I a b ∧ Balanced a b) ∨ ((d:ℤ)=J a b ∧ Balanced (2*a) b)

theorem ofFactor {n d : ℕ} (hn : 0<n) (hr : IsSquare (-26:ZMod n))
    (hs : ¬ IsSquare (n:ZMod 13)) (hd : d ∣ n) (hf : Factor d) : Good n := by
  obtain ⟨k,hk⟩ := hd
  have hkd : k ∣ n := ⟨d,by rw [hk,mul_comm]⟩
  have hr' : IsSquare (-26:ZMod k) := by
    simpa only [map_neg,map_ofNat] using hr.map (ZMod.castHom hkd (ZMod k))
  obtain ⟨x,y,hxy⟩ := forms (Nat.pos_of_dvd_of_pos hkd hn) hr'
  obtain ⟨a,b,⟨he,hb⟩|⟨he,hb⟩⟩ := hf
  all_goals
    rw [← Int.cast_natCast, hk,Nat.cast_mul,he,Int.cast_mul] at hs
    rcases hxy with h|h|h|h <;> rw [h] at hs
  · exact (hs ((residues a b).1.mul (residues x y).1)).elim
  · exact (hs ((residues a b).1.mul (residues x y).2.1)).elim
  · exact ij (x:=x) (y:=y) hb (by rw [hk,Nat.cast_mul,he,h])
  · exact ik (x:=x) (y:=y) hb (by rw [hk,Nat.cast_mul,he,h])
  · exact ji (x:=x) (y:=y) hb (by rw [hk,Nat.cast_mul,he,h])
  · exact jh (x:=x) (y:=y) hb (by rw [hk,Nat.cast_mul,he,h])
  · rw [(residues a b).2.2.1,(residues x y).2.2.1] at hs
    exact (hs ⟨2*a*x,by ring⟩).elim
  · rw [(residues a b).2.2.1,(residues x y).2.2.2] at hs
    exact (hs ⟨2*a*(3*x+9*y),by ring⟩).elim

end FourSquareRefinement.TwentySix
