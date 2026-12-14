import DenseOffset
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Density
open ZeroSpacing.Trio (Code stamp moduli low letters distance_cat timely_part timely_after
  first_cut near_cut no_r nearby incoming)
variable {A S : Finset ℕ} {b n p r x y c t z v m d : ℕ} {u l w : List ℕ}
theorem Frame.mark (f : Frame S r) (h : Word c l) (hl : l.length ≤ 6)
    (hs : ∀ z ∈ l, usesPrimes S z) (hc : r ∣ c) (hd : r ∣ c+10*distance l-10)
    (ht : 10 ≤ c) (hp : r.Coprime 10) :
    ∃ k ∈ codes S r, ∃ x, c-10 ≤ x ∧ x ≤ c+10*distance l ∧ stamp r k x := by

  obtain ⟨a,ha,hu⟩ := f.large_letter h hl hc hd ht hp
  by_cases hh' : 2 ≤ l.length
  case neg =>
    obtain ⟨u,w,rfl⟩ := List.append_of_mem ha
    rw [List.length_append,List.length_cons] at hh'
    have he : u=[] := List.length_eq_zero_iff.mp (by omega)
    subst u
    rw [List.nil_append] at h
    have hs' := hs a ha
    obtain ⟨d,hd',hdx,hb⟩ := cover h.first hs' (Subset.refl S) f.few
      (by decide : U+1 ≤ 2^45)
    have hk : d ∈ (pairs S 45).filter (fun d => U < d ∧ Nat.Coprime r d) :=
      mem_filter.mpr ⟨hd',by omega,
        (f.top.coprime_iff_not_dvd.mpr (f.other hs')).of_dvd_right hdx⟩
    refine ⟨((d,0),true),mem_union_right _
      (mem_image.mpr ⟨d,hk,rfl⟩),c-10,le_rfl,by omega,hdx.trans (incoming h).2.1,?_⟩
    change c-10+10 ≡ 10*0 [MOD r]
    rw [Nat.sub_add_cancel ht,mul_zero,Nat.modEq_zero_iff_dvd]
    exact hc
  have hb := f.pure_big h hh' hs ha hu
  obtain ⟨u,z,w,rfl,hz,hh⟩ := near_cut (l:=l) (P:=fun x => ¬low S U x) ⟨a,ha,hb⟩ hl
  unfold low at hz
  push Not at hz
  obtain ⟨q,hq,hqz⟩ := hz
  have hv := incoming h.split.2
  rw [distance_cat,distance_cons] at hd ⊢
  rcases hh with ⟨hu,ha⟩ | ⟨hw,hb⟩
  · have he := f.offset h hs (List.subset_append_left u _) (by simp) hu (by simpa using ha)
    refine ⟨((q,distance u),true),mem_union_left _ (mem_product.mpr ⟨mem_product.mpr ⟨hq,he⟩,mem_univ _⟩),
      c+10*distance u-10,by omega,by omega,hqz.trans hv.2.1,?_⟩
    change c+10*distance u-10+10 ≡ 10*distance u [MOD r]
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' (by omega),show c+10*distance u-10+10-10*distance u=c by omega]
    exact hc
  · have he := f.offset (u:=w) h hs (by intro a ha;simp [ha]) (by simp;omega) hw (by simpa using hb)
    refine ⟨((q,distance w),false),mem_union_left _ (mem_product.mpr ⟨mem_product.mpr ⟨hq,he⟩,mem_univ _⟩),
      c+10*distance u+10*(z-1),by omega,by omega,hqz.trans hv.2.2.2,?_⟩
    change c+10*distance u+10*(z-1)+10*distance w ≡ 10 [MOD r]
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' (by omega)]
    rwa [show c+10*distance u+10*(z-1)+10*distance w-10 =
      c+10*(distance u+(z-1+distance w))-10 by omega]


theorem Frame.fourteen (f : Frame S r) (h : Word c l) (ht : timely t l = true)
    (ha : letters S r l) (hl : 14 ≤ l.length) :
    ∃ k ∈ codes S r, ∃ x, c ≤ x ∧ x < c+10*distance l ∧ stamp r k x := by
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


theorem Frame.enough_distance (f : Frame S r) (h : Word c l) (ht : timely t l = true)
    (ha : letters S r l) (hl : L ≤ l.length) : U*r < 10*distance l := by
  by_contra! hd
  have hs := f.stamp_length f.rule h ht ha hd (codes S r) (fun _ hk _ _ _ _ => hk)
  have := f.code_count
  unfold L at *
  omega

end ZeroSpacing.Density


