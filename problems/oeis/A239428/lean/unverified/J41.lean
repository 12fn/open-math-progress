import J40
namespace A239428.Cyclic
open OMA.S_oeis_a239428 Finset ZMod AddChar
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset (ZMod P)} {L T : Finset ℕ} {a b m n k r d : ℕ}

omit [NeZero P] in
theorem Realized.mono {t : ZMod P} (ht : Realized k t) (h : k ≤ n) :
    Realized n t := by
  obtain ⟨x,hx,hu,he⟩ := ht
  exact ⟨x,hx.grow h,hu.trans (Nat.mul_le_mul_right _ h),he⟩

def lengthBound (d : ℕ) := expense d (32*d)

theorem diameter (hp : 7 ≤ P) (ha : ∀ t ∈ A, Realized 1 t) (hd : P ≤ 2^d*A.card)
    (t : ZMod P) : Realized (lengthBound d) t := by
  have hA : A.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left ((NeZero.pos _).trans_le hd))
  obtain ⟨L,hL,M,hs⟩ := separators hp hA hd
  have hl : Fintype.card L ≤ 32*d := by simpa using hL
  have he := (mix_cost ha M d).finish t (mix_everywhere hs hl hA hd t)
  exact he.mono (by unfold lengthBound expense;gcongr)

def residues (P : ℕ) := (good 0 P).image (fun x : ℕ => (x:ZMod P))

omit [NeZero P] in
theorem available (t) (ht : t ∈ residues P) : Realized 1 t := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hx,hg⟩ := mem_filter.mp hx
  exact ⟨x,single_pack hg,by simpa using (mem_Ioc.mp hx).2,rfl⟩

omit [NeZero P] in
theorem reduced_inj (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (hx' : x ≤ P) (hy' : y ≤ P)
    (he : (x:ZMod P) = y) : x = y := by
  have h : ((x-1:ℕ):ZMod P) = ((y-1:ℕ):ZMod P) := by
    rw [Nat.cast_sub hx,Nat.cast_sub hy,he]
  have ht := congrArg ZMod.val h
  rw [val_natCast_of_lt (by omega),val_natCast_of_lt (by omega)] at ht
  omega

theorem card_residues (P : ℕ) [NeZero P] : (residues P).card = (good 0 P).card := by
  apply card_image_of_injOn
  intro x hx y hy h
  obtain ⟨hx,hx'⟩ := mem_Ioc.mp (mem_filter.mp hx).1
  obtain ⟨hy,hy'⟩ := mem_Ioc.mp (mem_filter.mp hy).1
  exact reduced_inj x y hx hy hx' hy' h

end
end A239428.Cyclic
