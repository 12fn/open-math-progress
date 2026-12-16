import Ready
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

lemma JMinimum.ready_set (h : JMinimum l X) (hnp : ¬Perm) (hr : Regime l B)
    (hx : B ≤ X) (hj : joint 2 ≤ X) (m n : ℕ) :
    ∃ T : Finset ℕ, m*(jCount (X^l)+1) ≤ (n+1)*T.card ∧
      ∀ u ∈ T, joint u ≤ X^(l^(3+n+(m+1))) ∧ Ready hnp (X^(l^3)) n u ∧ joint u < joint (u+1) := by
  let V := X^(l^3)
  let Z := V^(l^n)
  have hl := hr.1
  have hv : X ≤ V := Nat.le_self_pow (by positivity : l^3 ≠ 0) X
  have hz : X ≤ Z := hv.trans (Nat.le_self_pow (by positivity : l^n ≠ 0) V)
  obtain ⟨S,hS,hp⟩ := sample_from (X := Z) (K := jCount (X^l))
    (fun Y hY => h Y (hz.trans hY)) hnp hr (hx.trans hz) (hj.trans hz) m
  have he : Z^l = (V^l)^(l^n) := by unfold Z; rw [← pow_mul,mul_comm,pow_mul]
  have he' : Z^(l^(m+1)) = X^(l^(3+n+(m+1))) := by
    unfold Z V
    rw [pow_add l (3+n),pow_add l 3,pow_mul X,pow_mul X]
  obtain ⟨T,hT,ht⟩ := repair_set hnp hr (hx.trans hv) (hj.trans hv) S (n := n)
    (W := X^(l^(3+n+(m+1)))) (by
      intro i hi
      obtain ⟨hh,hb,hup⟩ := hp i hi
      exact ⟨hh.1,he ▸ hh.2.1,hb.trans_eq he',hup⟩)
  exact ⟨T,hS.trans hT,ht⟩

lemma return_to_joint (hr : Regime l B) (hx : B ≤ X)
    (j : Returns (X^l) ((X^l)^l)) : JDown (X^l) j.val := by
  have hi := j.property.1
  have hq := joint_spec hi
  have hl := hr.1
  have hh := (hr.2.2.1 X hx).1
  have hlt : X^l < joint j.val := lt_of_not_ge fun hle =>
    j.property.2.2.1.not_ge ((hr.2.2.1 _ (hx.trans hh)).2 j.val hi _ hq.2.1 hq.2.2.1 hle)
  have hs := joint_spec (Nat.le_succ_of_le hi)
  have ha := (a_odd_and_ge_35 (Nat.le_succ_of_le hs.1)).2
  exact ⟨hi,hlt,(Nat.le_of_dvd ((by decide : 0 < 35).trans_le ha) hs.2.2.2).trans j.property.2.2.2⟩

lemma returns_le_joint (hnp : ¬Perm) (hr : Regime l B) (hx : B ≤ X) :
    retCount l X ≤ jCount (X^l) := by
  let S := {i | JDown (X^l) i}
  let : Finite S := (j_finite hnp _).to_subtype
  let f (j : Returns (X^l) ((X^l)^l)) : S := ⟨j.val,return_to_joint hr hx j⟩
  have hi : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun x : S => x.val) e)
  exact Nat.card_le_card_of_injective f hi

#print axioms JMinimum.ready_set
#print axioms returns_le_joint
