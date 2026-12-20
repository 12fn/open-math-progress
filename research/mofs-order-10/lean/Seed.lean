import Defs
import Mofs

namespace Lift
abbrev Labels := K × D

def Good {A L : Type} [Fintype A] (f : L → A → A → Bool) : Prop :=
  (∀ a i, ∑ j, s (f a i j) = 0) ∧
  (∀ a j, ∑ i, s (f a i j) = 0) ∧
  (∀ a c, a ≠ c → ∑ i, ∑ j, s (f a i j) * s (f c i j) = 0)

set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem seed : ∃ f : Labels → I → I → Bool, Good f := by
  have h : Good MOFS.witness := by
    unfold Good
    simp_rw [← acc_eq]
    decide +kernel
  let e : Labels ≃ Fin 39 := Fintype.equivOfCardEq (by simp [Labels,K,D])
  exact ⟨fun a => MOFS.witness (e a), fun a => h.1 (e a), fun a => h.2.1 (e a),
    fun a c ne => h.2.2 _ _ (e.injective.ne ne)⟩
end Lift
