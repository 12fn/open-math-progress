import Definitions
namespace OMA.A198014Work

theorem sameCycle_iff_color {α β : Type*} [Finite α] (r : Equiv.Perm α)
    (color : α → β) (root : β → α) (steps : α → ℕ)
    (hc : ∀ a, color (r a) = color a)
    (hs : ∀ a, (r ^ steps a) a = root (color a)) (a b : α) :
    r.SameCycle a b ↔ color a = color b := by
  have hp : ∀ n a, color ((r ^ n) a) = color a := by
    intro n
    induction n with
    | zero => intro a; rfl
    | succ n ih =>
      intro a
      rw [pow_succ', Equiv.Perm.mul_apply, hc, ih]
  have hr (a : α) : r.SameCycle a (root (color a)) := by
    rw [← hs a]
    exact (Equiv.Perm.SameCycle.refl r a).pow_right
  constructor
  · intro h
    obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
    exact (hp n a).symm
  · intro h
    exact (hr a).trans (by simpa [h] using (hr b).symm)

open OMA.S_oeis_a198014

theorem orbit_eq_color_fiber {n m : ℕ} (r : Equiv.Perm (Fin n))
    (color : Fin n → Fin m) (hc : ∀ a b, r.SameCycle a b ↔ color a = color b)
    (a : Fin n) : orbit r a = Finset.univ.filter (fun d => color d = color a) := by
  ext d
  rw [orbit,Finset.mem_filter,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and,hc]
  exact eq_comm

theorem orbits_eq_color_image {n m : ℕ} (r : Equiv.Perm (Fin n))
    (color : Fin n → Fin m) (hc : ∀ a b, r.SameCycle a b ↔ color a = color b)
    (hs : Function.Surjective color) :
    orbits r = Finset.univ.image (fun i : Fin m => Finset.univ.filter (fun d => color d = i)) := by
  have ho (a : Fin n) : orbit r a = Finset.univ.filter (fun d => color d = color a) := by
    ext d
    simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and, hc]
    exact eq_comm
  ext F
  simp only [orbits,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨color a,(ho a).symm⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨a,ha⟩ := hs i
    exact ⟨a,by rw [ho,ha]⟩

theorem card_orbits_eq_of_color {n m : ℕ} (r : Equiv.Perm (Fin n))
    (color : Fin n → Fin m) (hc : ∀ a b, r.SameCycle a b ↔ color a = color b)
    (hs : Function.Surjective color) : (orbits r).card = m := by
  rw [orbits_eq_color_image r color hc hs]
  have hi : Function.Injective (fun i : Fin m => Finset.univ.filter (fun d => color d = i)) := by
    intro i j hij
    obtain ⟨a,ha⟩ := hs i
    have hm : a ∈ Finset.univ.filter (fun d => color d = i) := by simp [ha]
    dsimp only at hij
    rw [hij] at hm
    simpa [ha] using hm
  rw [Finset.card_image_of_injective _ hi]
  simp

end OMA.A198014Work
