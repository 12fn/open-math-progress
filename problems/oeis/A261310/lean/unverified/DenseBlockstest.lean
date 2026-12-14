import DenseMark
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Density
open ZeroSpacing.Trio (Code stamp moduli low letters distance_cat timely_part timely_after
  first_cut near_cut no_r nearby incoming)
variable {A S : Finset ℕ} {b n p r x y c t z v m d u : ℕ} {l w : List ℕ}

theorem mass_cut (l : List ℕ) (u v : ℕ) :
    mass v l = mass v (l.take u) + mass v (l.drop u) := by
  have hh : mass v (l.take u ++ l.drop u) = mass v (l.take u) + mass v (l.drop u) := by
    simp [mass]
  rwa [List.take_append_drop] at hh

theorem distance_min (l : List ℕ) (v : ℕ) : min (distance l) v ≤ mass v l := by
  induction l with
  | nil => simp [distance]
  | cons x l ih =>
    rw [mass_cons,distance_cons]
    omega

theorem Frame.block_mass (f : Frame S r) (h : Word c l) (ht : timely t l = true)
    (ha : letters S r l) (hl : L ≤ l.length) (hv : U*r ≤ v) : U*r ≤ 10*mass v l := by
  have := f.enough_distance h ht ha hl
  have := distance_min l v
  omega

theorem Frame.blocks (f : Frame S r) (h : Word c l) (ht : timely t l = true)
    (ha : letters S r l) (hl : m*L ≤ l.length) (hv : U*r ≤ v) :
    m*(U*r) ≤ 10*mass v l := by
  induction m generalizing c t l with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul] at hl ⊢
    have ht' : timely t (l.take L ++ l.drop L) = true := by rwa [List.take_append_drop]
    obtain ⟨t',ht''⟩ := timely_after ht'
    have hm := f.block_mass (h.cut L).1 (timely_part ht')
      (fun x hx => ha x (List.take_subset _ _ hx)) (by simp;omega) hv
    have hh := ih (h.cut L).2 ht'' (fun x hx => ha x (List.drop_subset _ _ hx))
      (by rw [List.length_drop];exact Nat.le_sub_of_add_le hl)
    rw [mass_cut l L]
    omega

theorem Frame.sparse (f : Frame S r) (h : Word c l) (ht : timely t l = true)
    (ha : letters S r l) (hl : N ≤ l.length) :
    610^2*(2*(N*r)) < mass (N*r) l := by
  have := f.blocks (m:=2^29) (v:=N*r) h ht ha ((by decide : 2^29*L ≤ N).trans hl)
    (Nat.mul_le_mul_right _ (by decide : U ≤ N))
  have := f.top.pos
  unfold N U at *
  omega

end ZeroSpacing.Density


