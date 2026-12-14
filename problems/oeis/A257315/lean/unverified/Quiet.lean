import JointPair
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

def FewDesertsNear (l U X : ℕ) : Prop :=
  ∀ A ≥ 1, X ≤ A^U → A ≤ X^U → (desertCount l A)^U < A

def LocalFew (l : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ k ≥ 1, ∃ U ≥ 1, ∃ T, ∀ X ≥ T, FewDesertsNear l U X → f X ^ k < X

lemma FewDesertsNear.shrink (h : FewDesertsNear l U X) (hx : 1 ≤ X) (hv : 1 ≤ V) (hvu : V ≤ U) :
    FewDesertsNear l V X := by
  intro A ha hlo hhi
  have hd := h A ha (hlo.trans (Nat.pow_le_pow_right ha hvu))
    (hhi.trans (Nat.pow_le_pow_right hx hvu))
  rcases Nat.eq_zero_or_pos (desertCount l A) with he|hp
  · rw [he,zero_pow (by omega : V ≠ 0)]; exact ha
  exact (Nat.pow_le_pow_right hp hvu).trans_lt hd

lemma FewDesertsNear.move (h : FewDesertsNear l (d*U) X) (hu : 1 ≤ U) (hd : 1 ≤ d)
    (_hx : 1 ≤ X) (h₁ : X ≤ Y^d) (h₂ : Y ≤ X^d) : FewDesertsNear l U Y := by
  intro A ha hlo hhi
  have h₃ : X ≤ A^(d*U) := by
    rw [mul_comm,pow_mul]; exact h₁.trans (Nat.pow_le_pow_left hlo _)
  have h₄ : A ≤ X^(d*U) := by rw [pow_mul]; exact hhi.trans (Nat.pow_le_pow_left h₂ _)
  have hd' := h A ha h₃ h₄
  rcases Nat.eq_zero_or_pos (desertCount l A) with he|hp
  · rw [he,zero_pow (by omega : U ≠ 0)]; exact ha
  exact (Nat.pow_le_pow_right hp (Nat.le_mul_of_pos_left U hd)).trans_lt hd'

lemma LocalFew.const (l d : ℕ) : LocalFew l (fun _ => d) :=
  fun k _ => ⟨1,le_rfl,d^k+1,fun _ hx _ => hx⟩

lemma LocalFew.add {f g : ℕ → ℕ} (hf : LocalFew l f) (hg : LocalFew l g) :
    LocalFew l (fun X => f X + g X) := by
  intro k hk
  obtain ⟨U,hu,M,hm⟩ := hf (2*k) (by omega)
  obtain ⟨V,hv,N,hn⟩ := hg (2*k) (by omega)
  refine ⟨max U V,by omega,max M (max N (2^(2*k)+1)),fun X hx hq => ?_⟩
  have hx1 : 1 ≤ X := (Nat.succ_pos _).trans_le ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  exact add_sparse_power hk (by omega) (hm X (by omega) (hq.shrink hx1 hu (by omega)))
    (hn X (by omega) (hq.shrink hx1 hv (by omega))) le_rfl

lemma LocalFew.power {f : ℕ → ℕ} (hf : LocalFew l f) (he : 1 ≤ e) :
    LocalFew l (fun X => f X ^ e) := by
  intro k hk
  obtain ⟨U,hu,T,hT⟩ := hf (e*k) (Nat.mul_pos he hk)
  exact ⟨U,hu,T,fun X hX hq => by rw [← pow_mul]; exact hT X hX hq⟩

lemma LocalFew.mul {f g : ℕ → ℕ} (hf : LocalFew l f) (hg : LocalFew l g) :
    LocalFew l (fun X => f X * g X) := by
  intro k hk
  obtain ⟨U,hu,T,hT⟩ := (hf.add hg).power (by decide : 1 ≤ 2) k hk
  refine ⟨U,hu,T,fun X hX hq => (Nat.pow_le_pow_left ?_ _).trans_lt (hT X hX hq)⟩
  change f X * g X ≤ (f X + g X)^2
  rw [pow_two]
  exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_left _ _)

lemma local_desert (l : ℕ) : LocalFew l (desertCount l) := by
  intro k hk
  refine ⟨k,hk,1,fun X hx hq => ?_⟩
  exact hq X hx (Nat.le_self_pow (by omega) _) (Nat.le_self_pow (by omega) _)

lemma return_size (l X : ℕ) : retCount l X ≤ X^l+1 := by
  let f (x : Returns (X^l) ((X^l)^l)) : Fin (X^l+1) :=
    ⟨a (x.val+2),Nat.lt_succ_of_le x.property.2.2.2⟩
  have hi : Function.Injective f := by
    intro x y h
    have he : x.val+2 = y.val+2 :=
      a_injOn (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (congrArg Fin.val h)
    exact Subtype.ext (Nat.add_right_cancel he)
  exact (Nat.card_le_card_of_injective f hi).trans_eq (by simp)

#print axioms return_size
