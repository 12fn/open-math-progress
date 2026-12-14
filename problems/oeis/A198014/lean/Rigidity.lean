import Definitions
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem commuting_nat_pow {α β : Type*} (r : Equiv.Perm α) (s : Equiv.Perm β)
    (h : α → β) (hh : ∀ d, h (r d) = s (h d)) (n : ℕ) (d : α) :
    h ((r^n) d) = (s^n) (h d) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,hh,ih]

theorem commuting_sameCycle {α β : Type*} [Finite α] (r : Equiv.Perm α) (s : Equiv.Perm β)
    (h : α → β) (hh : ∀ d, h (r d) = s (h d)) {d e : α} (hc : r.SameCycle d e) :
    s.SameCycle (h d) (h e) := by
  obtain ⟨n,rfl⟩ := hc.exists_nat_pow_eq
  rw [commuting_nat_pow r s h hh]
  exact (Equiv.Perm.SameCycle.refl s (h d)).pow_right

theorem map_ext_of_connected {M : MapData} {β : Type*} (f g : Fin M.size → β)
    (r : Equiv.Perm β) (s : β → β)
    (hfturn : ∀ d, f (M.turn d) = r (f d))
    (hgturn : ∀ d, g (M.turn d) = r (g d))
    (hfflip : ∀ d, f (M.flip d) = s (f d))
    (hgflip : ∀ d, g (M.flip d) = s (g d))
    (hc : ∀ d e, Relation.ReflTransGen (adjacent M) d e)
    (d : Fin M.size) (hd : f d = g d) : f = g := by
  have step {a b : Fin M.size} (hab : adjacent M a b) (ha : f a = g a) : f b = g b := by
    rcases hab with hab | rfl
    · obtain ⟨n,rfl⟩ := hab.exists_nat_pow_eq
      rw [commuting_nat_pow M.turn r f hfturn,commuting_nat_pow M.turn r g hgturn,ha]
    · rw [hfflip,hgflip,ha]
  funext e
  induction hc d e with
  | refl => exact hd
  | tail h hab ih => exact step hab ih

theorem oriented_map_ext {w : List ℕ} {M N : MapData} (hM : IsPatch w M)
    (f g : Fin M.size ≃ Fin N.size)
    (hfturn : ∀ d, f (M.turn d) = N.turn (f d))
    (hgturn : ∀ d, g (M.turn d) = N.turn (g d))
    (hfflip : ∀ d, f (M.flip d) = N.flip (f d))
    (hgflip : ∀ d, g (M.flip d) = N.flip (g d))
    (d : Fin M.size) (hd : f d = g d) : f = g := by
  apply Equiv.ext
  exact congrFun (map_ext_of_connected f g N.turn N.flip hfturn hgturn hfflip hgflip hM.2.2.2.1 d hd)

end OMA.A198014Work
