import TrioOffsets
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Trio
variable {S : Finset ℕ} {p r x y c t z v : ℕ} {l w u : List ℕ}


theorem incoming (h : Word c (x::l)) :
    10 ≤ c ∧ x ∣ c-10 ∧ x.Coprime 10 ∧ x ∣ c+10*(x-1) := by
  cases h with
  | link hx hc hd hp _ =>
    refine ⟨hc,hd,hp,?_⟩
    rw [show c+10*(x-1)=(c-10)+10*x by omega]
    exact dvd_add hd (dvd_mul_left _ _)

theorem Frame.mark (f : Frame S r) (h : Word c l) (hl : l.length ≤ 6)
    (hs : ∀ z ∈ l, usesPrimes S z) (hc : r ∣ c) (hd : r ∣ c+10*distance l-10)
    (ht : 10 ≤ c) (hp : r.Coprime 10) :
    ∃ k ∈ codes S, ∃ x, c-10 ≤ x ∧ x ≤ c+10*distance l ∧ stamp r k x := by
  obtain ⟨u,z,w,rfl,hz,hh⟩ := near_cut (f.large_letter h hl hs hc hd ht hp) hl
  unfold low at hz
  push Not at hz
  obtain ⟨q,hq,hqz⟩ := hz
  have hv := incoming h.split.2
  rw [distance_cat,distance_cons] at hd ⊢
  rcases hh with ⟨hu,ha⟩ | ⟨hw,hb⟩
  · have he := f.offset h hs (List.subset_append_left u _) (by simp) hu (by simpa using ha)
    refine ⟨((q,distance u),true),mem_product.mpr ⟨mem_product.mpr ⟨hq,he⟩,mem_univ _⟩,
      c+10*distance u-10,by omega,by omega,hqz.trans hv.2.1,?_⟩
    change c+10*distance u-10+10 ≡ 10*distance u [MOD r]
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' (by omega),show c+10*distance u-10+10-10*distance u=c by omega]
    exact hc
  · have he := f.offset (u:=w) h hs (by intro a ha;simp [ha]) (by simp;omega) hw (by simpa using hb)
    refine ⟨((q,distance w),false),mem_product.mpr ⟨mem_product.mpr ⟨hq,he⟩,mem_univ _⟩,
      c+10*distance u+10*(z-1),by omega,by omega,hqz.trans hv.2.2.2,?_⟩
    change c+10*distance u+10*(z-1)+10*distance w ≡ 10 [MOD r]
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' (by omega)]
    rwa [show c+10*distance u+10*(z-1)+10*distance w-10 =
      c+10*(distance u+(z-1+distance w))-10 by omega]


theorem Frame.fourteen (f : Frame S r) (h : Word c l) (ht : timely t l = true)
    (ha : letters S r l) (hl : 14 ≤ l.length) :
    ∃ k ∈ codes S, ∃ x, c ≤ x ∧ x < c+10*distance l ∧ stamp r k x := by
  obtain ⟨a,x,b,rfl,hx,ha',_⟩ := f.find_r h ht ha (by omega)
  have hw := h.split.2
  obtain ⟨t',ht'⟩ := timely_after ht
  have hv : 7 ≤ b.length := by simp only [List.length_append,List.length_cons] at hl;omega
  obtain ⟨w,y,d,rfl,hy,hw',hs⟩ := f.find_r hw.next (Word.clock_next ht')
    (fun z hz => ha z (by simp [hz])) hv
  have hu := hw.next.split
  obtain ⟨hc,_,hp,hq⟩ := incoming hw
  have hd := hy.trans (incoming hu.2).2.1
  have h1 := hw.first
  have h2 := hu.2.first
  obtain ⟨k,hk,v,hv,hv',he⟩ := f.mark hu.1 hw' hs (hx.trans hq) hd
    (by omega) (hp.of_dvd_left hx)
  simp only [distance_cat,distance_cons]
  exact ⟨k,hk,v,by omega,by omega,he⟩

theorem Frame.rule (f : Frame S r) : stampRule S r := by
  intro c t l h ht ha hl
  exact f.fourteen (h.cut 14).1 (timely_part (w:=l.drop 14) (t:=t)
    (by rwa [List.take_append_drop])) (fun x hx => ha _ (List.take_subset _ _ hx)) (by simp [hl])

theorem Frame.capped (f : Frame S r) (h : Word c l) (ht : timely t l = true)
    (ha : letters S r l) (hb : ∀ x ∈ l, x ≤ H^2*r) : l.length < L := by
  by_contra! hh
  have he : (l.take L).length = L := by simp [hh]
  have hd : 10*distance (l.take L) ≤ U*r := by
    have hu := Word.distance_size (l:=l.take L) (fun x hx => hb x (List.take_subset _ _ hx))
    rw [he] at hu
    exact (Nat.mul_le_mul_left _ hu).trans (by unfold L H U;omega)
  have hs := f.stamp_length f.rule (h.cut L).1 (timely_part (w:=l.drop L) (t:=t)
    (by rwa [List.take_append_drop])) (fun x hx => ha _ (List.take_subset _ _ hx)) hd
    (codes S) (fun _ hk _ _ _ _ => hk)
  have := f.code_count
  unfold L at *
  omega

end ZeroSpacing.Trio

