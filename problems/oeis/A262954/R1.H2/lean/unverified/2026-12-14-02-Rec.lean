import Orient
open OMA.S_oeis_a262954
namespace A262954.Twist
open DivSum Finset
variable {m p : ℕ} {a b : ℤ}

open scoped Classical
noncomputable section

def litPart (m : ℕ) (a b : ℤ) := reps 1 m ∩ act 1 a b ⁻¹' {z | bright z}

theorem litPart_size (h8 : p%8=1) (hm : m%8=1)
    (he : a^2+↑(1:ℕ)*b^2 = (p:ℤ)) :
    (litPart m a b).ncard + (oriented m).ncard * 2 =
      if bright (a,b) then 4*(oriented m).ncard else g 1 m := by
  have hs := lights_size (show m%2=1 by omega)
  split
  · rename_i hb
    have h : litPart m a b = lights m := by
      ext z
      refine and_congr_right fun hz => ?_
      change bright (act 1 a b z) ↔ bright z
      rw [bright_act h8 hm he hz,iff_true_left hb]
    rw [h]; omega
  · rename_i hb
    have h : litPart m a b = reps 1 m \ lights m := by
      ext z
      refine and_congr_right fun hz => ?_
      change bright (act 1 a b z) ↔ ¬(z ∈ reps 1 m ∧ bright z)
      rw [bright_act h8 hm he hz, and_iff_right hz]
      tauto
    rw [h, mul_comm,← hs]
    exact Set.ncard_diff_add_ncard_of_subset (fun _ h => h.1) (reps_fin (by decide) _)

theorem delta_act (hp : p.Prime) (h8 : p%8=1) (hm : m%8=1)
    (he : a^2+↑(1:ℕ)*b^2 = (p:ℤ)) (ha : ¬(p:ℤ) ∣ a) :
    delta (p*m) + (if p ∣ m then delta (m/p) else 0) =
      2*(if bright (a,b) then 1 else -1)*delta m := by
  have hf (v) : (litPart m a v).Finite := (reps_fin (by decide) _).subset fun _ h => h.1
  have he' : a^2+↑(1:ℕ)*(-b)^2 = (p:ℤ) := by rwa [neg_sq]
  have h := Set.ncard_union_add_ncard_inter (act 1 a b '' litPart m a b)
    (act 1 a (-b) '' litPart m a (-b)) ((hf b).image _) ((hf (-b)).image _)
  rw [Set.ncard_image_of_injective _ (act_inj hp.pos he),
    Set.ncard_image_of_injective _ (act_inj hp.pos he')] at h
  unfold litPart at h
  rw [Set.image_inter_preimage,Set.image_inter_preimage,
    ← Set.union_inter_distrib_right,← Set.inter_inter_distrib_right,
    split_union hp he ha,split_inter hp (by omega) he ha,light_common hp (by omega)] at h
  change (lights (p*m)).ncard + _ = (litPart m a b).ncard + (litPart m a (-b)).ncard at h
  have ho : (p*m)%2=1 := by rw [Nat.mul_mod,show p%2=1 by omega,show m%2=1 by omega]
  rw [lights_size ho] at h
  have h₁ := litPart_size h8 hm he
  have h₂ := litPart_size h8 hm he'
  rw [show bright (a,-b) ↔ bright (a,b) by simp [bright]] at h₂
  have h₃ := formula (.inl rfl) (show m%2=1 by omega)
  have h₄ := sigma_rec hp (by omega) (show m%2=1 by omega) 1
  simp [chi,valid,h8] at h₃ h₄
  unfold delta
  by_cases hd : p ∣ m
  · rw [if_pos hd,lights_size (odd_dvd (by omega : m%2=1) (Nat.div_dvd_of_dvd hd))] at h
    rw [if_pos hd] at h₄ ⊢
    split_ifs at * <;> omega
  · rw [if_neg hd] at h h₄ ⊢
    split_ifs at * <;> omega

end

end A262954.Twist
