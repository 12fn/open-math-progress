import JointTest
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

def permitted (c n : ℕ) := {i ∈ range 56 | safe c n i}

theorem seven_safe (hd : 7 ∣ d) (hi : 8*i^4 ≡ 8*n+1 [MOD d]) (c : ℕ) :
    safe c n i := by
  right
  intro t h
  have he := (hi.of_dvd hd).trans (((h.of_dvd (by decide : 7∣56)).mul_left 8).add_right 1)
  rw [show 8*(i^4+8*t^2)+1 = 8*i^4 + (64*t^2+1) by ring] at he
  have hv : 0 ≡ 64*t^2+1 [MOD 7] :=
    by simpa using he
  have ha : ∀ k : Fin 7, ¬0 ≡ 64*k.val^2+1 [MOD 7] := by decide
  have hb : t ≡ t%7 [MOD 7] := (show t%7 ≡ t [MOD 7] from Nat.mod_mod _ _).symm
  exact ha ⟨t%7,by omega⟩ (hv.trans (((hb.pow 2).mul_left 64).add_right 1))

theorem unrestricted (h : c=2 ∨ 7∣d) (n : ℕ) :
    (sites c n d).card = 56*(blocked n d).card := by
  let P (i : ℕ) := 8*i^4 ≡ 8*n+1 [MOD d]
  have he : sites c n d = (range (56*d)).filter P := by
    ext i
    rw [sites,mem_filter,mem_filter]
    exact and_congr_right fun _ => ⟨And.right,fun hi =>
      ⟨h.elim (fun hh => Or.inl hh) (fun hd => seven_safe hd hi _),hi⟩⟩
  have hl (k : ℕ) : #{i ∈ range (k*d) | P i} = k * (blocked n d).card := by
    induction k with
    | zero => simp
    | succ k ih =>
      have ht (i : ℕ) : P (k*d+i) ↔ P i := by
        have hm : k*d+i ≡ i [MOD d] := by rw [add_comm]; exact Nat.add_mul_mod_self_right ..
        have hv := (hm.pow 4).mul_left 8
        exact ⟨hv.symm.trans,hv.trans⟩
      rw [Nat.succ_mul k d,Finset.card_filter,sum_range_add]
      simp only [ht]
      rw [← Finset.card_filter,← Finset.card_filter,ih,Nat.succ_mul k (blocked n d).card]
      rfl
  rw [he,hl]

set_option maxRecDepth 8000 in
theorem projected (hd : 0<d) (hc : Nat.Coprime 56 d) (c n : ℕ) :
    (sites c n d).card = (permitted c n).card*(blocked n d).card := by
  let f (i : ℕ) := (i%56,i%d)
  have hi : Set.InjOn f (range (56*d)) := by
    intro i hi j hj h
    exact ((Nat.modEq_and_modEq_iff_modEq_mul (a:=i) (b:=j) hc).mp (Prod.mk.inj h)).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have hm : Set.MapsTo f (range (56*d)) (↑(range 56 ×ˢ range d) : Set (ℕ × ℕ)) := by
    intro i _
    change (i%56,i%d) ∈ range 56 ×ˢ range d
    rw [mem_product,mem_range,mem_range]
    exact ⟨Nat.mod_lt i (by decide),Nat.mod_lt i hd⟩
  have hs := surjOn_of_injOn_of_card_le _ hm hi (by simp)
  have he (i) (h : i ∈ range (56*d)) :
      f i ∈ permitted c n ×ˢ blocked n d ↔ i ∈ sites c n d := by
    have h₁ := (show i%56 ≡ i [MOD 56] from Nat.mod_mod _ _).pow 4
    have h₂ := ((show i%d ≡ i [MOD d] from Nat.mod_mod _ _).pow 4).mul_left 8
    have hh : safe c n (i%56) ↔ safe c n i := by
      unfold safe
      exact or_congr_right <| forall_congr' fun t => not_congr
        ⟨fun g => g.trans (h₁.add_right _),fun g => g.trans (h₁.symm.add_right _)⟩
    unfold f
    rw [mem_product,permitted,blocked,sites,mem_filter,mem_filter,mem_filter,
      and_iff_right h,and_iff_right (mem_range.mpr (by omega : i%56<56)),
      and_iff_right (mem_range.mpr (Nat.mod_lt i hd)),hh]
    exact and_congr_right fun _ => ⟨h₂.symm.trans,h₂.trans⟩
  rw [← card_product]
  apply card_bij (fun i _ => f i)
  · exact fun i h => (he i (mem_filter.mp h).1).mpr h
  · exact fun i h j h' => @hi i (mem_filter.mp h).1 j (mem_filter.mp h').1
  · intro p hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    have ht : p ∈ range 56 ×ˢ range d := by
      rw [mem_product]
      exact ⟨(mem_filter.mp h₁).1,(mem_filter.mp h₂).1⟩
    obtain ⟨i,hi,hfi⟩ := @hs p (Finset.mem_coe.mpr ht)
    subst p
    exact ⟨i,(he i hi).mp hp,rfl⟩

end
end A262954.Wide
