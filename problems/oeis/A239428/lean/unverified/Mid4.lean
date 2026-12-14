import Prefix4

namespace A239428.Coarse
open OMA.S_oeis_a239428 Finset
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r L Y H D C : ℕ}

def offsets (b L Y : ℕ) := (range L).filter fun x => (b+1+x).Prime ∧ Y < b+1+x

theorem missed {p : ℕ} (hp : p.Prime) (hu : p ≤ Y) :
    (Sift.support (offsets b L Y) p).card+1 ≤ p := by
  let a := (p-(b+1)%p)%p
  have ha : a < p := Nat.mod_lt _ hp.pos
  have he : a ∉ Sift.support (offsets b L Y) p := by
    intro h
    obtain ⟨x,hx,hx'⟩ := mem_image.mp h
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hx
    apply not_prime_of_dvd_of_lt _ hp.two_le (hu.trans_lt h₂) h₁
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,hx']
    unfold a
    rw [Nat.add_mod_mod,Nat.add_sub_of_le (Nat.mod_lt _ hp.pos).le,Nat.mod_self]
  have hs : insert a (Sift.support (offsets b L Y) p) ⊆ range p := by
    intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact mem_range.mpr ha
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (Nat.mod_lt _ hp.pos)
  simpa [card_insert_of_notMem he] using card_le_card hs

theorem shift_sieve (hy : 8 ≤ Y) (hl : Y^40 ≤ L) (b : ℕ) :
    (offsets b L Y).card * (Triple.base 8 * log Y) ≤ 4*L*(8*(1+10*log 8)) := by
  have h := Translates.general_bound (K:=8) (s:=1) (P:=Sift.primes 8 Y) (by decide)
    hy (by decide) (by decide) Subset.rfl (by norm_num) (by simpa using hl : (Y^1)^40 ≤ L)
    (show offsets b L Y ⊆ range L from filter_subset ..)
    (fun _ hp => missed (Sift.prime_info.mp hp).1 (Sift.prime_info.mp hp).2.2)
  simpa using h

end
end A239428.Coarse

namespace A239428.Coarse
open OMA.S_oeis_a239428 Finset
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r L Y H D C : ℕ}

theorem base_eight : Triple.base 8 = 8/35 := by
  rw [Triple.base,show Nat.primesLE 8 = {2,3,5,7} by decide]
  norm_num [Triple.unitFactor]

theorem dyadic_sieve (hk : 3 ≤ k) (hl : (2^k)^40 ≤ L) (b : ℕ) :
    (offsets b L (2^k)).card * k ≤ 5000*L := by
  have hs := shift_sieve ((Nat.pow_le_pow_right (by decide : 0 < 2) hk) : 8 ≤ 2^k) hl b
  have he : log 8 = 3*log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow]
    norm_num
  rw [base_eight,he,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hs
  have ha := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (show 0 ≤ ((offsets b L (2^k)).card:ℝ)*k by positivity)
  have hb := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) L)
  have ht : ((offsets b L (2^k)).card:ℝ) * k ≤ 5000*L := by
    linarith only [ha,hb,hs,Nat.cast_nonneg (α:=ℝ) L]
  exact_mod_cast ht

theorem pi_sub (b L Y : ℕ) :
    primeCounting (b+L) ≤ primeCounting b + (Y+(offsets b L Y).card) := by
  have hs : (b+L).primesLE ⊆ b.primesLE ∪ (Ioc 0 Y ∪
      (offsets b L Y).image (fun x => b+1+x)) := by
    intro p hp
    obtain ⟨hu,hp⟩ := mem_primesLE.mp hp
    rcases le_or_gt p b with h|h
    · exact mem_union_left _ (mem_primesLE.mpr ⟨h,hp⟩)
    apply mem_union_right
    rcases le_or_gt p Y with h'|h'
    · exact mem_union_left _ (mem_Ioc.mpr ⟨hp.pos,h'⟩)
    refine mem_union_right _ (mem_image.mpr ⟨p-(b+1),?_,by omega⟩)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [Nat.add_sub_of_le h],by omega⟩
  rw [← primesLE_card_eq_primeCounting,← primesLE_card_eq_primeCounting]
  refine (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add_left ?_ _))
  refine (card_union_le ..).trans (Nat.add_le_add ?_ card_image_le)
  simp

end
end A239428.Coarse

namespace A239428.Coarse
open OMA.S_oeis_a239428 Finset
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r L Y H D C : ℕ}

def width (k : ℕ) := (2^k)^80

theorem enough_power (k : ℕ) : k ≤ (2^k)^40 :=
  (Nat.lt_two_pow_self).le.trans (Nat.le_self_pow (by decide) _)

theorem raw (hk : 3 ≤ k) (hl : (2^k)^40 ≤ L) (b : ℕ) :
    (primeCounting (b+L)-primeCounting b)*k ≤ 5001*L := by
  have hs := dyadic_sieve hk hl b
  have hy : 2^k*k ≤ L := by
    have ht : k ≤ 2^k := Nat.lt_two_pow_self.le
    refine (Nat.mul_le_mul_left _ ht).trans ?_
    rw [← pow_two]
    exact (Nat.pow_le_pow_right (by positivity) (by decide : 2 ≤ 40)).trans hl
  have ht := Nat.mul_le_mul_right k (Nat.sub_le_iff_le_add'.mpr (pi_sub b L (2^k)))
  rw [Nat.add_mul] at ht
  omega

theorem raw_pad (hk : 3 ≤ k) (L b : ℕ) :
    (primeCounting (b+L)-primeCounting b)*k ≤ 5001*(L+(2^k)^40) := by
  refine le_trans ?_ (raw hk (Nat.le_add_left _ _) b)
  exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (monotone_primeCounting (by omega)) _)

theorem increase (h : b ≤ x) (hu : x ≤ b+H) :
    intervalCount x ≤ intervalCount b + (primeCounting (2*b+2*H)-primeCounting (2*b)) := by
  have h₁ := monotone_primeCounting h
  have h₂ := monotone_primeCounting (show 2*x ≤ 2*b+2*H by omega)
  unfold intervalCount
  omega

end
end A239428.Coarse

namespace A239428.Coarse
open OMA.S_oeis_a239428 Finset
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r L Y H D C : ℕ}

def height (n : ℕ) := primeCounting (intervalCount n)

theorem local_upper (hk : 3 ≤ k) (h : b ≤ x) (hu : x ≤ b+width k) :
    (height x-height b)*k^2 ≤ 51000000*width k := by
  let u := primeCounting (2*b+2*width k)-primeCounting (2*b)
  have hp : (2^k)^40 ≤ width k := Nat.pow_le_pow_right (by positivity) (by decide)
  have ha : u*k ≤ 5001*(2*width k) := raw hk (by omega) _
  have hb : (height x-height b)*k ≤ 5001*(u+(2^k)^40) :=
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right
      (monotone_primeCounting (increase h hu)) _)).trans (raw_pad hk u _)
  have hc : (2^k)^40*k ≤ width k := by
    apply (Nat.mul_le_mul_left _ (enough_power k)).trans
    rw [← pow_add]
    exact le_rfl
  rw [sq,← mul_assoc]
  have ht := Nat.mul_le_mul_right k hb
  rw [mul_assoc 5001,add_mul] at ht
  omega

theorem positive (h : b ≤ x) (hi : height b < height x) :
    ∃ y ∈ Ioc b x, (intervalCount y).Prime := by
  have hh := levels h (le_refl x)
  have he : 0 < (good b x).card := by unfold height at hi;omega
  obtain ⟨y,hy⟩ := card_pos.mp he
  exact ⟨y,mem_filter.mp hy⟩

def near (H t j : ℕ) := ∃ x, Cyclic.Pack t x ∧ j*H ≤ x+t*H ∧ x ≤ j*H+t*H

theorem plus (h : near H t j) (h' : near H m n) : near H (t+m) (j+n) := by
  obtain ⟨x,hx,ha,hb⟩ := h
  obtain ⟨y,hy,hc,hd⟩ := h'
  refine ⟨x+y,hx.join hy,?_⟩
  simp only [add_mul]
  omega

theorem origin (H t : ℕ) : near H t 0 := ⟨0,Cyclic.empty_pack t,by simp⟩

theorem base1 (H : ℕ) : near H 1 1 := ⟨0,Cyclic.empty_pack 1,by simp⟩

def blocks (H t r : ℕ) := (Ioc 0 r).filter (near H t)

theorem mem_prefix : j ∈ blocks H t r ↔ 0 < j ∧ j ≤ r ∧ near H t j := by
  simp [blocks,and_assoc]

end
end A239428.Coarse

namespace A239428.Coarse
open OMA.S_oeis_a239428 Finset
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r L Y H D C : ℕ}

theorem extend (H t r : ℕ) : blocks H t r ⊆ blocks H t (r+1) :=
  filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.le_succ r))

theorem new_mark (hr : r*H ≤ x) (hu : x ≤ (r+1)*H)
    (hc : height (r*H) < height x) :
    (blocks H 1 r).card+1 ≤ (blocks H 1 (r+1)).card := by
  obtain ⟨y,hy,hp⟩ := positive hr hc
  have he := mem_Ioc.mp hy
  have h : r+1 ∈ blocks H 1 (r+1) := by
    refine mem_prefix.mpr ⟨by omega,le_rfl,y,Cyclic.single_pack hp,?_⟩
    rw [Nat.succ_mul,one_mul]
    rw [Nat.succ_mul] at hu
    omega
  have hn : r+1 ∉ blocks H 1 r := fun hi => (Nat.not_succ_le_self r) (mem_prefix.mp hi).2.1
  simpa only [card_insert_of_notMem hn] using card_le_card (insert_subset h (extend H 1 r))

theorem maximum (hk : 3 ≤ k) (h : x ≤ r*width k) :
    height x * k^2 ≤ 51000000*width k*(blocks (width k) 1 r).card := by
  induction r generalizing x with
  | zero =>
    have : x = 0 := by simpa using h
    rw [this,show height 0 = 0 by decide]
    simp
  | succ r ih =>
    have hh := Nat.mul_le_mul_left (51000000*width k) (card_le_card (extend (width k) 1 r))
    rcases le_or_gt x (r*width k) with hl|hl
    · exact (ih hl).trans hh
    have ht := ih (le_refl (r*width k))
    rcases le_or_gt (height x) (height (r*width k)) with hd|hd
    · exact (Nat.mul_le_mul_right _ hd).trans (ht.trans hh)
    have hm := Nat.mul_le_mul_left (51000000*width k) (new_mark hl.le h hd)
    rw [Nat.mul_succ] at hm
    rw [Nat.succ_mul] at h
    have he := local_upper hk hl.le h
    rw [Nat.sub_mul] at he
    omega

end
end A239428.Coarse

namespace A239428.Coarse
open OMA.S_oeis_a239428 Finset
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r L Y H D C : ℕ}

theorem width_eq (k : ℕ) : width k = 2^(k*80) := (pow_mul ..).symm

theorem height_lower (hn : 2^23 ≤ n) :
    ∃ x ≤ n, n ≤ 25*(order n+2)^2*height x := by
  have h := Explicit.make_band hn
  refine ⟨Explicit.endpoint n,Explicit.endpoint_le n,h.prime_gap.trans (Nat.mul_le_mul_left _ ?_)⟩
  exact (Nat.sub_le ..).trans (Nat.monotone_primeCounting h.lower_properties.2.1)

theorem width_large (hk : 3 ≤ k) : 2^23 ≤ width k := by
  rw [width_eq]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem scale_bound (hr : r ≤ width k ^ 3) : order (r*width k) ≤ 320*k := by
  have h := Nat.mul_le_mul_right (width k) hr
  rw [← pow_succ,width_eq,← pow_mul,show k*80*(3+1) = 320*k by omega] at h
  unfold order
  rw [width_eq]
  exact (Nat.log_mono_right h).trans (Nat.log_pow (by decide : 1 < 2) _).le

def loss : ℕ := 25*322^2*51000000

theorem marked (hk : 3 ≤ k) (hr : r ≤ width k ^ 3) :
    r ≤ loss*(blocks (width k) 1 r).card := by
  rcases Nat.eq_zero_or_pos r with h|h
  · simp [h]
  have hn := (width_large hk).trans (Nat.le_mul_of_pos_left (width k) h)
  obtain ⟨x,hx,ht⟩ := height_lower hn
  have hi : order (r*width k)+2 ≤ 322*k := by have := scale_bound hr;omega
  have hu := maximum hk hx
  apply le_of_mul_le_mul_right _ (show 0 < width k from by unfold width;positivity)
  calc
    _ ≤ _ := ht
    _ ≤ 25*(322*k)^2*height x := by gcongr
    _ = 25*322^2*(height x*k^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hu
    _ = loss*(blocks (width k) 1 r).card*width k := by unfold loss;ring

end
end A239428.Coarse

namespace A239428.Coarse
open OMA.S_oeis_a239428 Finset
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r L Y H D C : ℕ}

theorem last_gap (k n : ℕ) :
    ((blocks H k n).card = 0 ∧ (blocks H 1 n).card ≤ (blocks H (k+1) n).card) ∨
    ∃ t < n, (blocks H k n).card = (blocks H k t).card+1 ∧
      (blocks H (k+1) t).card+1+(blocks H 1 (n-(t+1))).card ≤ (blocks H (k+1) n).card := by
  rcases (blocks H k n).eq_empty_or_nonempty with he|he
  · refine Or.inl ⟨by simp [he],card_le_card ?_⟩
    intro x hx
    obtain ⟨hx,hx',hp⟩ := mem_prefix.mp hx
    exact mem_prefix.mpr ⟨hx,hx',by simpa using plus (origin H k) hp⟩
  let z := (blocks H k n).max' he
  obtain ⟨hz,hzn,hp⟩ := mem_prefix.mp ((blocks H k n).max'_mem he)
  let t := z-1
  have he' : z=t+1 := by unfold t;omega
  have ha (j) : z ∉ blocks H j t := fun h => by
    have := (mem_prefix.mp h).2.1
    omega
  have hf : blocks H k n = insert z (blocks H k t) := by
    ext x
    rw [mem_insert]
    constructor
    · intro h
      have hx : x ≤ z := le_max' _ _ h
      obtain ⟨hl,_,hp⟩ := mem_prefix.mp h
      rcases lt_or_eq_of_le hx with h | h
      · exact Or.inr (mem_prefix.mpr ⟨hl,by omega,hp⟩)
      · exact Or.inl h
    · rw [mem_prefix,mem_prefix]
      rintro (rfl|⟨h,hu,hp⟩) <;> exact ⟨by omega,by omega,hp⟩
  refine Or.inr ⟨t,by omega,by rw [hf,card_insert_of_notMem (ha k)],?_⟩
  let L := insert z (blocks H (k+1) t)
  let R := (blocks H 1 (n-(t+1))).image (z+·)
  have hdis : Disjoint L R := by
    rw [disjoint_left]
    intro i hi hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    have hx' := (mem_prefix.mp hx).1
    rcases mem_insert.mp hi with h|h
    · omega
    · have := (mem_prefix.mp h).2.1
      omega
  have hsub : L ∪ R ⊆ blocks H (k+1) n := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · rcases mem_insert.mp h with rfl|h
      · exact mem_prefix.mpr ⟨hz,hzn,by simpa using plus hp (origin H 1)⟩
      obtain ⟨h,h',hh⟩ := mem_prefix.mp h
      exact mem_prefix.mpr ⟨h,by omega,hh⟩
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨hx,hx',hh⟩ := mem_prefix.mp hx
      exact mem_prefix.mpr ⟨by omega, by omega,plus hp hh⟩
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdis] at hcard
  unfold L R at hcard
  rw [card_insert_of_notMem (ha _),card_image_of_injective _ (add_right_injective z)] at hcard
  exact hcard


theorem fill {k n : ℕ} (hn : n < 2*(blocks H k n).card) : near H (k+k) n := by
  by_contra h
  let A := blocks H k n
  have he : A ⊆ Ioc 0 n := filter_subset ..
  have ht : A.card ≤ (Ioc 0 n \ A).card := by
    apply card_le_card_of_injOn (fun x => n-x)
    · intro x hx
      obtain ⟨hx,hx',hp⟩ := mem_prefix.mp hx
      have hl : x < n := by
        rcases lt_or_eq_of_le hx' with hl|rfl
        · exact hl
        · exact (h (by simpa using plus hp (origin H k))).elim
      exact mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨by dsimp;omega,by dsimp;omega⟩,fun hh =>
        h (by simpa [Nat.add_sub_of_le hx'] using plus hp (mem_prefix.mp hh).2.2)⟩
    · intro x hx y hy he'
      have h₁ := (mem_prefix.mp hx).2.1
      have h₂ := (mem_prefix.mp hy).2.1
      dsimp at he'
      omega
  rw [card_sdiff_of_subset he,Nat.card_Ioc] at ht
  unfold A at ht
  omega


end
end A239428.Coarse

namespace A239428.Coarse
open OMA.S_oeis_a239428 Finset
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r L Y H D C : ℕ}

theorem grow (h : near H t j) (ht : t ≤ m) : near H m j := by
  obtain ⟨x,hx,ha,hb⟩ := h
  have := Nat.mul_le_mul_right H ht
  exact ⟨x,hx.grow ht,by omega⟩

theorem more (hk : 3 ≤ k) (hr : r ≤ width k ^ 3) (t : ℕ) :
    r + loss*(blocks (width k) t r).card ≤
    loss*(blocks (width k) (t+1) r).card + (blocks (width k) t r).card := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rcases last_gap (H:=width k) t r with h|⟨u,hu,h₁,h₂⟩
    · have he := (marked hk hr).trans (Nat.mul_le_mul_left _ h.2)
      rw [h.1,mul_zero,add_zero,add_zero]
      exact he
    have hh := marked hk (show r-(u+1) ≤ width k ^ 3 by omega)
    have h₃ := Nat.mul_le_mul_left loss h₂
    rw [mul_add,mul_add,mul_one] at h₃
    rw [h₁,Nat.mul_succ]
    have h₄ := ih u hu (by omega)
    omega

theorem many (hk : 3 ≤ k) (hr : r ≤ width k ^ 3) (t : ℕ) :
    near (width k) (t+t) r ∨ t*r ≤ 2*loss*(blocks (width k) t r).card := by
  induction t with
  | zero => simp
  | succ t ih =>
    rcases ih with h|h
    · exact Or.inl (grow h (by omega))
    rcases lt_or_ge r (2*(blocks (width k) t r).card) with h'|h'
    · exact Or.inl (grow (fill h') (by omega))
    right
    have hh := more hk hr t
    rw [Nat.succ_mul]
    rw [mul_assoc] at h ⊢
    omega

def cost := loss+1+(loss+1)

theorem bounded (hk : 3 ≤ k) (hr : r ≤ width k ^ 3) : near (width k) cost r := by
  rcases Nat.eq_zero_or_pos r with h|h
  · rw [h]; exact origin ..
  rcases many hk hr (loss+1) with he|he
  · exact he
  apply fill
  by_contra! ht
  have hm := Nat.mul_le_mul_left loss ht
  rw [Nat.succ_mul] at he
  rw [mul_left_comm] at hm
  rw [mul_assoc] at he
  omega

end
end A239428.Coarse

namespace A239428.Coarse
open OMA.S_oeis_a239428 Finset
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r L Y H D C : ℕ}

open A239428.Basis (defect defect_spec defect_le)

theorem accumulate (hm : 53 ≤ m) (hx : Cyclic.Pack t x) :
    defect (m+x) ≤ defect m + t := by
  obtain ⟨y,hy,hy',ha,he⟩ := defect_spec hm
  obtain ⟨j,hj,hh⟩ := hx
  refine le_trans (b := defect m+j) (defect_le ⟨y,hy,by omega,ha,?_⟩)
    (Nat.add_le_add_left hj _)
  rw [show m+x-y=m-y+x by omega]
  exact Basis.append he hh

theorem step_down (hk : 3 ≤ k) (hn : 53 ≤ n) (hu : n ≤ width k ^ 4) :
    ∃ m, 53 ≤ m ∧ m ≤ n ∧ m ≤ 2^50*width k ∧ Cyclic.Pack cost (n-m) := by
  let H := width k
  have hp : 0 < H := by unfold H width;positivity
  let q := (n-53)/H
  have hq : q ≤ H^3 := Nat.le_of_mul_le_mul_right (by
    rw [← pow_succ]
    exact (Nat.div_mul_le_self (n-53) H).trans (by exact (Nat.sub_le ..).trans hu)) hp
  have ha : q*H ≤ n-53 := Nat.div_mul_le_self ..
  have hb : n-53 < q*H+H := by
    rw [← Nat.succ_mul]
    exact (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have hc : 2*cost+54 ≤ 2^50 := by decide
  have hd := Nat.mul_le_mul_right H hc
  rw [add_mul,mul_assoc] at hd
  rcases le_or_gt cost q with h|h
  · obtain ⟨x,hx,h₁,h₂⟩ := bounded hk ((Nat.sub_le q cost).trans hq)
    change (q-cost)*H ≤ x+cost*H at h₁
    change x ≤ (q-cost)*H+cost*H at h₂
    rw [Nat.sub_mul] at h₁ h₂
    have := Nat.mul_le_mul_right H h
    refine ⟨n-x,by omega,by omega,by omega,?_⟩
    rwa [show n-(n-x)=x by omega]
  · have := Nat.mul_le_mul_right H h.le
    exact ⟨n,hn,le_rfl,by omega,by rw [Nat.sub_self]; exact Cyclic.empty_pack _⟩

end
end A239428.Coarse

namespace A239428.Coarse
open OMA.S_oeis_a239428 Finset
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r L Y H D C : ℕ}

open A239428.Basis (defect)

theorem halve (hn : 480 ≤ order n) :
    ∃ m, 53 ≤ m ∧ 2*order m ≤ order n+100 ∧ defect n ≤ defect m+cost := by
  let k := order n/160
  have hk : 3 ≤ k := by unfold k;omega
  have hu : n ≤ width k ^ 4 := by
    rw [width_eq,← pow_mul]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
      (Nat.pow_le_pow_right (by decide) (by unfold k order at *;omega))
  have hh : 53 ≤ n := by
    by_contra! h
    have ht : order n ≤ order 53 := Nat.log_mono_right h.le
    rw [show order 53 = 5 by decide] at ht
    omega
  obtain ⟨m,hm,hm',h₁,h₂⟩ := step_down hk hh hu
  rw [width_eq,← pow_add] at h₁
  have ht : order m ≤ 50+k*80 := (Nat.log_mono_right h₁).trans
    (Nat.log_pow (by decide : 1 < 2) _).le
  refine ⟨m,hm,by unfold k at ht;omega,?_⟩
  have he := accumulate hm h₂
  rwa [Nat.add_sub_of_le hm'] at he

set_option exponentiation.threshold 600 in
theorem initial (hn : order n < 480) : defect n ≤ 2048 := by
  by_cases hh : 53 ≤ n
  · have ht : n < 2^480 := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
      (Nat.pow_le_pow_right (by decide) hn)
    apply Explicit.defect_cap hh
    exact (Nat.mul_le_mul_left _ (show n-53 ≤ 2^480 by omega)).trans (by decide +kernel)
  simp [defect,hh]

theorem iterate (h : order n ≤ 100+379*2^j) :
    defect n ≤ 2048+cost*j := by
  induction j generalizing n with
  | zero =>
    rw [pow_zero,mul_one] at h
    exact (initial (by omega)).trans (Nat.le_add_right _ _)
  | succ j ih =>
    rcases lt_or_ge (order n) 480 with hn|hn
    · exact (initial hn).trans (Nat.le_add_right _ _)
    obtain ⟨m,_,hm,hd⟩ := halve hn
    rw [pow_succ,← mul_assoc] at h
    have he := ih (n:=m) (by omega)
    rw [Nat.mul_succ]
    omega

theorem double_log (n : ℕ) :
    defect n ≤ 2048+cost*(order (order n)+1) := by
  have ht : order n < 2^(order (order n)+1) := Nat.lt_pow_succ_log_self (by decide) _
  exact iterate (by omega)

end
end A239428.Coarse

namespace A239428.Spread
open OMA.S_oeis_a239428 Finset Sift
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C : ℕ} {A U : Finset ℕ}

def shifts (X d : ℕ) := X.primesLE.filter fun x => (x+d).Prime

def large (X Y d : ℕ) := (shifts X d).filter (Y < ·)

def keep (Y d : ℕ) := primes 8 Y \ d.primeFactors

theorem noncollision (hd : 0 < d) (hp : p ∈ keep Y d) :
    (support (large X Y d) p).card + 2 ≤ p := by
  obtain ⟨hp,h⟩ := mem_sdiff.mp hp
  obtain ⟨hp,_,hu⟩ := prime_info.mp hp
  have h₀ : d%p ≠ 0 := fun he => h (Nat.mem_primeFactors.mpr
    ⟨hp,Nat.dvd_iff_mod_eq_zero.mpr he,hd.ne'⟩)
  have h₁ := Nat.mod_lt d hp.pos
  refine support_two hp.pos (show p-d%p < p by omega) (by omega) ?_
  intro x hx
  obtain ⟨hh,hx⟩ := mem_filter.mp hx
  obtain ⟨hx',ha⟩ := mem_filter.mp hh
  have hb := (Nat.mem_primesLE.mp hx').2
  constructor
  · intro he
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_iff_mod_eq_zero.mpr he) hp.two_le
      (hu.trans_lt hx) hb
  · intro he
    apply Nat.not_prime_of_dvd_of_lt _ hp.two_le (show p < x+d by omega) ha
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,he,Nat.sub_add_cancel h₁.le,Nat.mod_self]

theorem reciprocal (hp : 8 < p) : 1 ≤ euler p * (1+8/(p:ℝ)) := by
  have ht : (8:ℝ)<p := by exact_mod_cast hp
  rw [euler]
  field_simp
  nlinarith only [ht,mul_lt_mul_of_pos_left ht (show 0 < (p:ℝ) by linarith)]

theorem omitted (d Y : ℕ) :
    1 ≤ dropFactor 8 Y (keep Y d) * Collision.weight 8 Y d := by
  have h : primes 8 Y \ keep Y d = primes 8 Y ∩ d.primeFactors := by
    ext x
    simp [keep]
  rw [dropFactor,h,Collision.weight,← prod_mul_distrib]
  exact one_le_prod fun p hp => reciprocal (prime_info.mp (mem_inter.mp hp).1).2.1

end
end A239428.Spread

namespace A239428.Spread
open OMA.S_oeis_a239428 Finset Sift
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C : ℕ} {A U : Finset ℕ}

theorem reciprocal_bound (hy : 8 ≤ Y) (hx : Y^40 ≤ X) (hd : 0 < d) :
    (large X Y d).card * (factor 8 * log Y ^ 2) ≤ 8*X*Collision.weight 8 Y d := by
  have hs : large X Y d ⊆ range (X+1) := by
    intro x h
    exact mem_range.mpr (Nat.lt_succ_of_le
      (mem_primesLE.mp (mem_filter.mp (mem_filter.mp h).1).1).1)
  have hg := sieve_subset (by decide : 8 ≤ 8) hy
    (show keep Y d ⊆ primes 8 Y from sdiff_subset)
    (hx.trans (Nat.le_succ X)) hs (fun p hp => noncollision hd hp)
  have hp : 0 < X := lt_of_lt_of_le (by positivity) hx
  have hw := (Collision.positive 8 Y d).le
  have hb := mul_le_mul_of_nonneg_left (omitted d Y)
    (show 0 ≤ ((large X Y d).card:ℝ)*(factor 8 * log Y ^ 2) from
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (factor_pos _).le (sq_nonneg _)))
  have ht := mul_le_mul_of_nonneg_right hg hw
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hp
  push_cast at ht
  linarith only [ht,hb,mul_le_mul_of_nonneg_right hx' hw]

theorem pair_price (hk : 3 ≤ k) (hx : (2^k)^40 ≤ X) (hd : 0 < d) :
    ((large X (2^k) d).card:ℝ)*k^2 ≤ 800*X*Collision.weight 8 (2^k) d := by
  have hh := reciprocal_bound (Nat.pow_le_pow_right (by decide : 0 < 2) hk : 8 ≤ 2^k) hx hd
  rw [← Triple.base_sq,Coarse.base_eight,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hh
  have hu : (k:ℝ)/2 ≤ (k:ℝ)*log 2 := by
    linarith only [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) k),
      Nat.cast_nonneg (α:=ℝ) k]
  have hv := pow_le_pow_left₀ (by positivity) hu 2
  have hw : (k:ℝ)^2 ≤ 100*((8/35)^2 * ((k:ℝ)*log 2)^2) := by
    linarith only [hv,sq_nonneg (k:ℝ)]
  linarith only [hh,mul_le_mul_of_nonneg_left hw
    (Nat.cast_nonneg (α:=ℝ) (large X (2^k) d).card)]

end
end A239428.Spread

namespace A239428.Spread
open OMA.S_oeis_a239428 Finset Sift
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C : ℕ} {A U : Finset ℕ}

theorem mean_price (hk : 3 ≤ k) (hx : (2^k)^40 ≤ X) (w : ℕ) :
    (∑ j ∈ range w, (large X (2^k) (j+1)).card)*k^2 ≤ 2400*X*w := by
  have ht := sum_le_sum (s:=range w) fun j _ => pair_price hk hx (Nat.succ_pos j)
  rw [← sum_mul,← mul_sum] at ht
  have hu := Collision.mean (by decide : 1 ≤ 8)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hk : 8 ≤ 2^k) w
  have hv := ht.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [show (800:ℝ)*X*(w*3)=2400*X*w by ring] at hv
  exact_mod_cast hv

theorem padding (hx : (2^k)^40 ≤ X) : 2^k*k^2 ≤ X := by
  have ht : k ≤ 2^k := Nat.lt_two_pow_self.le
  calc
    _ ≤ 2^k*(2^k)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
    _ = (2^k)^3 := (pow_succ' ..).symm
    _ ≤ _ := (Nat.pow_le_pow_right (by positivity) (by decide : 3 ≤ 40)).trans hx

theorem split_shift (X d Y : ℕ) :
    (shifts X d).card ≤ Y+(large X Y d).card := by
  have h : shifts X d ⊆ Ioc 0 Y ∪ large X Y d := by
    intro x hx
    have hp := (mem_primesLE.mp (mem_filter.mp hx).1).2
    rcases le_or_gt x Y with ht|ht
    · exact mem_union_left _ (mem_Ioc.mpr ⟨hp.pos,ht⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,ht⟩)
  simpa using (card_le_card h).trans (card_union_le ..)

theorem mean (hk : 3 ≤ k) (hx : (2^k)^40 ≤ X) (w : ℕ) :
    (∑ j ∈ range w, (shifts X (j+1)).card)*k^2 ≤ 2401*X*w := by
  have hs := sum_le_sum (s:=range w) fun j _ => split_shift X (j+1) (2^k)
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul] at hs
  have ht := Nat.mul_le_mul_right (k^2) hs
  rw [add_mul,mul_assoc] at ht
  linarith only [ht,Nat.mul_le_mul_left w (padding hx),mean_price hk hx w]

end
end A239428.Spread

namespace A239428.Spread
open OMA.S_oeis_a239428 Finset Sift
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C : ℕ} {A U : Finset ℕ}

abbrev Quad := (ℕ × ℕ) × (ℕ × ℕ)

def off (X w : ℕ) : Finset Quad :=
  (range w).biUnion fun i =>
    (shifts X (i+1) ×ˢ range w).image fun z => ((z.1,z.1+(i+1)),(z.2+(i+1),z.2))

def rev (z : Quad) : Quad := (z.1.swap,z.2.swap)

theorem off_card (X w : ℕ) :
    (off X w).card ≤ (∑ i ∈ range w, (shifts X (i+1)).card)*w := by
  unfold off
  apply card_biUnion_le.trans
  rw [sum_mul]
  exact sum_le_sum fun _ _ => card_image_le.trans (by rw [card_product,card_range])

theorem in_off {a b c d : ℕ} (ha : a ∈ X.primesLE) (hb : b ∈ X.primesLE)
    (hc : c ∈ range w) (hd : d ∈ range w) (he : a+c=b+d) (hh : a < b) :
    ((a,b),(c,d)) ∈ off X w := by
  have ht := mem_range.mp hc
  refine mem_biUnion.mpr ⟨b-a-1,mem_range.mpr (by omega),?_⟩
  refine mem_image.mpr ⟨(a,d),mem_product.mpr ⟨mem_filter.mpr ⟨ha,?_⟩,hd⟩,?_⟩
  · change (a+(b-a-1+1)).Prime
    rw [show a+(b-a-1+1)=b by omega]
    exact (mem_primesLE.mp hb).2
  · simp only [Prod.mk.injEq,true_and,and_true]
    omega

theorem energy (hs : A ⊆ X.primesLE) (w : ℕ) :
    A.addEnergy (range w) ≤
      (primeCounting X+2*∑ j ∈ range w, (shifts X (j+1)).card)*w := by
  let B := (X.primesLE ×ˢ range w).image fun z => ((z.1,z.1),(z.2,z.2))
  unfold Finset.addEnergy
  apply le_trans (b:=(B ∪ (off X w ∪ (off X w).image rev)).card)
  · apply card_le_card
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ ht
    simp only [mem_filter,mem_product] at ht
    obtain ⟨⟨⟨ha,hb⟩,hc,hd⟩,he⟩ := ht
    rcases lt_trichotomy a b with h|rfl|h
    · exact mem_union_right _ (mem_union_left _ (in_off (hs ha) (hs hb) hc hd he h))
    · have : c=d := by omega
      subst d
      exact mem_union_left _ (mem_image.mpr ⟨(a,c),mem_product.mpr ⟨hs ha,hc⟩,rfl⟩)
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr
        ⟨((b,a),(d,c)),in_off (hs hb) (hs ha) hd hc he.symm h,rfl⟩))
  · rw [add_mul,mul_assoc,two_mul]
    refine (card_union_le ..).trans (Nat.add_le_add ?_ ((card_union_le ..).trans
      (Nat.add_le_add (off_card X w) (card_image_le.trans (off_card X w)))))
    exact card_image_le.trans (by rw [card_product,card_range,primesLE_card_eq_primeCounting])

end
end A239428.Spread

namespace A239428.Spread
open OMA.S_oeis_a239428 Finset Sift
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C : ℕ} {A U : Finset ℕ}

theorem count_bound (_hk : 3 ≤ k) (hx : (2^k)^40 ≤ X) :
    primeCounting X*k ≤ 3*X := by
  have h := (Nat.mul_le_mul_left (2^k) (show k ≤ k^2 from Nat.le_self_pow
    (by decide) _)).trans (padding hx)
  linarith only [h,pi_upper X k]

theorem energy_bound (hk : 3 ≤ k) (hx : (2^k)^40 ≤ X) (hs : A ⊆ X.primesLE)
    (hw : k ≤ w) : A.addEnergy (range w)*k^2 ≤ 5000*X*w^2 := by
  have ht := (Nat.mul_le_mul_right k (count_bound hk hx)).trans (Nat.mul_le_mul_left _ hw)
  have hh := mean hk hx w
  have he := Nat.mul_le_mul_right (k^2) (energy hs w)
  linarith only [he,Nat.mul_le_mul_right w ht,Nat.mul_le_mul_right w hh,
    Nat.zero_le (X*w^2)]

theorem spread (hk : 3 ≤ k) (hx : (2^k)^40 ≤ X) (hw : k ≤ w)
    (hs : A ⊆ X.primesLE) (hu : ∀ p ∈ A, ∀ i < w, p+i ∈ U) :
    A.card^2*k^2 ≤ 5000*X*U.card := by
  have ht := card_sq_le_card_mul_addEnergy A (range w) U
  rw [filter_eq_self.mpr (by
    intro z hz
    obtain ⟨hp,hi⟩ := mem_product.mp hz
    exact hu _ hp _ (mem_range.mp hi)),card_product,card_range,mul_pow] at ht
  apply le_of_mul_le_mul_right _ (show 0 < w^2 from pow_pos (by omega) _)
  calc
    _ = (A.card^2*w^2)*k^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ ht
    _ = U.card * (A.addEnergy (range w)*k^2) := mul_assoc ..
    _ ≤ _ := Nat.mul_le_mul_left _ (energy_bound hk hx hs hw)
    _ = _ := by ring

end
end A239428.Spread

namespace A239428.Spread
open OMA.S_oeis_a239428 Finset Sift
open Coarse
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C : ℕ} {A U : Finset ℕ}

def events (H j : ℕ) := (2*(j*H)).primesLE \ (2*((j-1)*H)).primesLE

def entries (H r : ℕ) := (blocks H 1 r).biUnion (events H)

theorem event_info : p ∈ events H j ↔
    2*((j-1)*H) < p ∧ p ≤ 2*(j*H) ∧ p.Prime := by
  rw [events,mem_sdiff,mem_primesLE,mem_primesLE]
  grind

theorem event_disjoint (h : j < t) : Disjoint (events H j) (events H t) := by
  apply disjoint_left.mpr
  intro p hp hp'
  have ha := (event_info.mp hp).2.1
  have hb := (event_info.mp hp').1
  have := Nat.mul_le_mul_right H (show j ≤ t-1 by omega)
  omega

theorem entries_card (H r : ℕ) :
    (entries H r).card = ∑ j ∈ blocks H 1 r, (events H j).card := by
  apply card_biUnion
  intro i _ j _ h
  rcases lt_or_gt_of_ne h with h|h
  · exact event_disjoint h
  exact (event_disjoint h).symm

theorem entries_sub (H r : ℕ) : entries H r ⊆ (2*(r*H)).primesLE := by
  intro p hp
  obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
  have h := (mem_prefix.mp hj).2.1
  have he := (event_info.mp hp).2
  exact mem_primesLE.mpr ⟨he.1.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right H h)),he.2⟩

theorem events_card (H j : ℕ) :
    (events H (j+1)).card = primeCounting (2*(j*H)+2*H) - primeCounting (2*(j*H)) := by
  rw [events,Nat.add_sub_cancel,Nat.succ_mul j H,mul_add 2]
  have h : (2*(j*H)).primesLE ⊆ (2*(j*H)+2*H).primesLE := by
    intro p hp
    obtain ⟨hp,h⟩ := mem_primesLE.mp hp
    exact mem_primesLE.mpr ⟨by omega,h⟩
  rw [card_sdiff_of_subset h,primesLE_card_eq_primeCounting,primesLE_card_eq_primeCounting]

end
end A239428.Spread

namespace A239428.Spread
open OMA.S_oeis_a239428 Finset Sift
open Coarse
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C : ℕ} {A U : Finset ℕ}

def neighborhoods (H r : ℕ) :=
  (blocks H 1 r).biUnion fun j => Ioc (2*((j-1)*H)) (2*((j-1)*H)+3*H)

theorem neighborhood_card (H r : ℕ) :
    (neighborhoods H r).card ≤ (blocks H 1 r).card * (3*H) := by
  unfold neighborhoods
  apply card_biUnion_le.trans
  simp

theorem covered (hp : p ∈ entries H r) (hi : x < H) :
    p+x ∈ neighborhoods H r := by
  obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
  have ht := event_info.mp hp
  have he : j*H = (j-1)*H+H := by
    rw [← Nat.succ_mul (j-1),show (j-1).succ=j by have := (mem_prefix.mp hj).1; omega]
  exact mem_biUnion.mpr ⟨j,hj,mem_Ioc.mpr (by omega)⟩

theorem entries_bound (hk : 3 ≤ k) (hx : (2^k)^40 ≤ r*H) (hh : k ≤ H) :
    (k*(entries H r).card)^2 ≤ 30000*(r*H)*(H*(blocks H 1 r).card) := by
  have ht := spread hk (show (2^k)^40 ≤ 2*(r*H) by omega) hh
    (entries_sub H r) (fun _ hp _ hi => covered hp hi)
  rw [mul_pow,mul_comm (k^2)]
  apply ht.trans
  refine (Nat.mul_le_mul_left _ (neighborhood_card H r)).trans ?_
  exact le_of_eq (by ring)

def windows (H r w : ℕ) :=
  (blocks H 1 r).biUnion fun j =>
    Ioc (intervalCount ((j-1)*H)) (intervalCount ((j-1)*H)+(events H j).card+w)

theorem window_card (H r w : ℕ) :
    (windows H r w).card ≤ (entries H r).card + (blocks H 1 r).card*w := by
  unfold windows
  apply card_biUnion_le.trans
  simp only [Nat.card_Ioc,add_assoc,Nat.add_sub_cancel_left,sum_add_distrib,entries_card,
    sum_const,smul_eq_mul]
  exact le_rfl

end
end A239428.Spread

namespace A239428.Spread
open OMA.S_oeis_a239428 Finset Sift
open Coarse
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C : ℕ} {A U : Finset ℕ}

theorem level_cover (hx : x ≤ r*H) (hp : p ∈ (intervalCount x).primesLE)
    (hi : y < w) : p+y ∈ windows H r w := by
  induction r generalizing x with
  | zero =>
    rw [zero_mul] at hx
    have : x=0 := by omega
    rw [this,show intervalCount 0 = 0 by decide] at hp
    rw [show (0:ℕ).primesLE = ∅ by decide] at hp
    simp at hp
  | succ r ih =>
    have hu : windows H r w ⊆ windows H (r+1) w := by
      intro z hz
      obtain ⟨j,hj,h⟩ := mem_biUnion.mp hz
      exact mem_biUnion.mpr ⟨j,extend H 1 r hj,h⟩
    rcases le_or_gt x (r*H) with h|h
    · exact hu (ih h hp)
    obtain ⟨he,hp⟩ := mem_primesLE.mp hp
    rcases le_or_gt p (intervalCount (r*H)) with hl|hl
    · exact hu (ih le_rfl (mem_primesLE.mpr ⟨hl,hp⟩))
    obtain ⟨z,hz,he'⟩ := cross h.le hl he
    rw [Nat.succ_mul r H] at hx
    have hm : r+1 ∈ blocks H 1 (r+1) := by
      apply mem_prefix.mpr
      have hh := mem_Ioc.mp hz
      refine ⟨by omega,le_rfl,z,Cyclic.single_pack (he'.symm ▸ hp),?_⟩
      rw [Nat.succ_mul r H,one_mul]
      omega
    refine mem_biUnion.mpr ⟨r+1,hm,?_⟩
    rw [Nat.add_sub_cancel,events_card]
    have ht := increase h.le hx
    exact mem_Ioc.mpr (by omega)

def ceiling (N k : ℕ) := primeCounting (2*N) + (2^k)^40

theorem ceiling_bound (hk : 3 ≤ k) (hx : (2^k)^80 ≤ N) : ceiling N k*k ≤ 7*N := by
  have hh : (2^k)^40 ≤ N := (Nat.pow_le_pow_right (by positivity) (by decide : 40 ≤ 80)).trans hx
  have hm : (2^k)^40*k ≤ N := by
    apply (Nat.mul_le_mul_left _ (enough_power k)).trans
    rw [← pow_add]
    exact hx
  have ht := count_bound hk (show (2^k)^40 ≤ 2*N by omega)
  rw [ceiling,add_mul]
  omega

end
end A239428.Spread

namespace A239428.Spread
open OMA.S_oeis_a239428 Finset Sift
open Coarse
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C : ℕ} {A U : Finset ℕ}

theorem height_spread (hk : 3 ≤ k) (hx : x ≤ r*H) (hh : k^2 ≤ H) :
    (height x)^2*k^2 ≤ 5000*ceiling (r*H) k *
      ((entries H r).card+(blocks H 1 r).card*(H/k)) := by
  have hs : (intervalCount x).primesLE ⊆ (ceiling (r*H) k).primesLE := by
    intro p hp
    obtain ⟨he,hp⟩ := mem_primesLE.mp hp
    apply mem_primesLE.mpr
    exact ⟨he.trans ((Nat.sub_le _ _).trans
      ((Nat.monotone_primeCounting (Nat.mul_le_mul_left 2 hx)).trans (Nat.le_add_right ..))),hp⟩
  have hw : k ≤ H/k := (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [← sq])
  have he := spread hk (Nat.le_add_left _ _) hw hs
    (fun _ hp _ hi => level_cover hx hp hi)
  rw [primesLE_card_eq_primeCounting] at he
  exact he.trans (Nat.mul_le_mul_left _ (window_card ..))

theorem height_bound (hk : 3 ≤ k) (hn : (2^k)^80 ≤ r*H)
    (hx : x ≤ r*H) (hh : k^2 ≤ H) :
    (height x*k^2)^2 ≤ 35000*(r*H) *
      (k*(entries H r).card+H*(blocks H 1 r).card) := by
  let U := (entries H r).card+(blocks H 1 r).card*(H/k)
  have hu : k*U ≤ k*(entries H r).card+H*(blocks H 1 r).card := by
    rw [show k*U = k*(entries H r).card+k*(H/k)*(blocks H 1 r).card by unfold U;ring]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_div_le H k)) _
  calc
    _ = height x ^ 2 * k^2 * k^2 := by ring
    _ ≤ 5000 * ceiling (r*H) k * U * k^2 :=
      Nat.mul_le_mul_right _ (height_spread hk hx hh)
    _ = 5000 * (ceiling (r*H) k*k) * (k*U) := by ring
    _ ≤ 5000 * (7*(r*H)) * (k*(entries H r).card+H*(blocks H 1 r).card) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (ceiling_bound hk hn)) hu
    _ = _ := by ring

end
end A239428.Spread

namespace A239428.Spread
open OMA.S_oeis_a239428 Finset Sift
open Coarse
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C : ℕ} {A U : Finset ℕ}

def toll : ℕ := 35000*310000^2

theorem cover_mass (hk : 3 ≤ k) (hn : (2^k)^80 ≤ r*H)
    (hl : order (r*H)+2 ≤ 110*k) (hh : k^2 ≤ H) :
    r*H ≤ toll*(k*(entries H r).card+H*(blocks H 1 r).card) := by
  have hu : 2^23 ≤ r*H := (width_large hk).trans hn
  obtain ⟨x,hx,he⟩ := height_lower hu
  have h : r*H ≤ 310000*(height x*k^2) := by
    apply he.trans
    calc
      _ ≤ 25*(110*k)^2*height x := by gcongr
      _ = 302500*(height x*k^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  apply le_of_mul_le_mul_left _ (show 0 < r*H by omega)
  calc
    _ ≤ (310000*(height x*k^2))^2 := by rw [← sq];gcongr
    _ = 310000^2*(height x*k^2)^2 := mul_pow ..
    _ ≤ _ := Nat.mul_le_mul_left _ (height_bound hk hn hx hh)
    _ = _ := by unfold toll;ring

theorem combine (hn : 0 < N) (ha : N ≤ toll*(x+y)) (hb : x^2 ≤ 30000*N*y) :
    N ≤ 2^124*y := by
  rcases le_or_gt x y with h|h
  · exact ha.trans ((Nat.mul_le_mul_left _ (Nat.add_le_add_right h y)).trans
      (by rw [← two_mul,← mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)))
  have hh : N ≤ 2*toll*x := by
    apply ha.trans
    rw [mul_comm 2, mul_assoc, two_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left h.le _)
  apply le_of_mul_le_mul_left _ hn
  calc
    _ ≤ (2*toll*x)^2 := by rw [← sq];gcongr
    _ = (2*toll)^2*x^2 := mul_pow ..
    _ ≤ _ := Nat.mul_le_mul_left _ hb
    _ = N*((2*toll)^2*30000*y) := by ring
    _ ≤ N*(2^124*y) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))

theorem density (hn : 2^240 ≤ r*H) (hh : (order (r*H)/80)^2 ≤ H) :
    r ≤ 2^124*(blocks H 1 r).card := by
  let k := order (r*H)/80
  have hk : 3 ≤ k := by
    have : 240 ≤ order (r*H) := Nat.le_log_of_pow_le (by decide) hn
    unfold k;omega
  have hp : 0 < r*H := by omega
  have hu : (2^k)^80 ≤ r*H := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)).trans
      (Nat.pow_log_le_self 2 hp.ne')
  have hm := cover_mass hk hu (by unfold k at *;omega) hh
  have he := entries_bound hk ((Nat.pow_le_pow_right (by positivity)
    (by decide : 40 ≤ 80)).trans hu) ((Nat.le_self_pow (by decide) k).trans hh)
  have ht := combine hp hm he
  rw [mul_left_comm,mul_comm H] at ht
  exact Nat.le_of_mul_le_mul_right ht (Nat.pos_of_mul_pos_left hp)

end
end A239428.Spread

namespace A239428.Spread
open OMA.S_oeis_a239428 Finset Sift
open Coarse
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C : ℕ} {A U : Finset ℕ}

def budget : ℕ := 2^124

theorem marked_all (hk : 2^116 ≤ H) (hr : r ≤ N) (hn : (order (N*H)/80)^2 ≤ H) :
    r ≤ budget*(blocks H 1 r).card := by
  rcases le_or_gt (2^240) (r*H) with h|h
  · apply density h
    exact (Nat.pow_le_pow_left (Nat.div_le_div_right
      (Nat.log_mono_right (Nat.mul_le_mul_right H hr))) _).trans hn
  rcases Nat.eq_zero_or_pos r with ht|ht
  · simp [ht]
  have hp : 0 < (blocks H 1 r).card :=
    card_pos.mpr ⟨1,mem_prefix.mpr ⟨by decide,ht,base1 H⟩⟩
  have hx := (Nat.mul_le_mul_left r hk).trans h.le
  apply le_trans _ (Nat.le_mul_of_pos_right budget hp)
  unfold budget
  omega

theorem more (hk : 2^116 ≤ H) (hr : r ≤ N) (hn : (order (N*H)/80)^2 ≤ H) (t : ℕ) :
    r + budget*(blocks H t r).card ≤
    budget*(blocks H (t+1) r).card + (blocks H t r).card := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rcases last_gap (H:=H) t r with h|⟨u,hu,h₁,h₂⟩
    · have he := (marked_all hk hr hn).trans (Nat.mul_le_mul_left _ h.2)
      rw [h.1,mul_zero,add_zero,add_zero]
      exact he
    have hh := marked_all hk (show r-(u+1) ≤ N by omega) hn
    have h₃ := Nat.mul_le_mul_left budget h₂
    rw [mul_add,mul_add,mul_one] at h₃
    rw [h₁,Nat.mul_succ]
    have h₄ := ih u hu (by omega)
    omega

theorem many (hk : 2^116 ≤ H) (hr : r ≤ N) (hn : (order (N*H)/80)^2 ≤ H) (t : ℕ) :
    near H (t+t) r ∨ t*r ≤ 2*budget*(blocks H t r).card := by
  induction t with
  | zero => simp
  | succ t ih =>
    rcases ih with h|h
    · exact Or.inl (grow h (by omega))
    rcases lt_or_ge r (2*(blocks H t r).card) with h'|h'
    · exact Or.inl (grow (fill h') (by omega))
    right
    have hh := more hk hr hn t
    rw [Nat.succ_mul]
    rw [mul_assoc] at h ⊢
    omega

def cost := budget+1+(budget+1)

theorem bounded (hk : 2^116 ≤ H) (hr : r ≤ N) (hn : (order (N*H)/80)^2 ≤ H) : near H cost r := by
  rcases Nat.eq_zero_or_pos r with h|h
  · rw [h]; exact origin ..
  rcases many hk hr hn (budget+1) with he|he
  · exact he
  apply fill
  by_contra! ht
  have hm := Nat.mul_le_mul_left budget ht
  rw [Nat.succ_mul] at he
  rw [mul_left_comm] at hm
  rw [mul_assoc] at he
  omega

end
end A239428.Spread

namespace A239428.Spread
open OMA.S_oeis_a239428 Finset Sift
open Coarse
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C : ℕ} {A U : Finset ℕ}

theorem step_down (hn : 53 ≤ n) (hk : 2^116 ≤ H) (hu : (order n/80)^2 ≤ H) :
    ∃ m, 53 ≤ m ∧ m ≤ n ∧ m ≤ 2^127*H ∧ Cyclic.Pack cost (n-m) := by
  have hp : 0 < H := by omega
  let q := (n-53)/H
  have ha : q*H ≤ n-53 := Nat.div_mul_le_self ..
  have hb : n-53 < q*H+H := by
    rw [← Nat.succ_mul]
    exact (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have hc : 2*cost+54 ≤ 2^127 := by decide
  have hd := Nat.mul_le_mul_right H hc
  rw [add_mul,mul_assoc] at hd
  rcases le_or_gt cost q with h|h
  · have hq : (order (q*H)/80)^2 ≤ H :=
      (Nat.pow_le_pow_left (Nat.div_le_div_right (Nat.log_mono_right (ha.trans (Nat.sub_le ..)))) _).trans hu
    obtain ⟨x,hx,h₁,h₂⟩ := bounded hk (Nat.sub_le q cost) hq
    change (q-cost)*H ≤ x+cost*H at h₁
    change x ≤ (q-cost)*H+cost*H at h₂
    rw [Nat.sub_mul] at h₁ h₂
    have := Nat.mul_le_mul_right H h
    refine ⟨n-x,by omega,by omega,by omega,?_⟩
    rwa [show n-(n-x)=x by omega]
  · have := Nat.mul_le_mul_right H h.le
    exact ⟨n,hn,le_rfl,by omega,by rw [Nat.sub_self]; exact Cyclic.empty_pack _⟩

open A239428.Basis (defect)

theorem reduce (hn : 53 ≤ n) :
    ∃ m, 53 ≤ m ∧ m ≤ n ∧ m ≤ 2^127*(2^116+(order n)^2) ∧
      defect n ≤ defect m+cost := by
  have hu : (order n/80)^2 ≤ 2^116+(order n)^2 :=
    (Nat.pow_le_pow_left (Nat.div_le_self _ _) _).trans (Nat.le_add_left ..)
  obtain ⟨m,hm,hm',h₁,h₂⟩ := step_down hn (Nat.le_add_right ..) hu
  exact ⟨m,hm,hm',h₁,by simpa only [Nat.add_sub_of_le hm'] using accumulate hm h₂⟩

end
end A239428.Spread

namespace A239428.Spread
open OMA.S_oeis_a239428 Finset Sift
open Coarse
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C : ℕ} {A U : Finset ℕ}

open A239428.Basis (defect)

def tower : ℕ → ℕ
  | 0 => 2^150
  | j+1 => 2^(tower j)

theorem tower_large (j : ℕ) : 2^150 ≤ tower j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [tower]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem shrink (hn : n ≤ (tower (j+1))^3) :
    2^127*(2^116+(order n)^2) ≤ (tower j)^3 := by
  rw [tower,← pow_mul] at hn
  have ht : order n ≤ tower j*3 := (Nat.log_mono_right hn).trans
    (Nat.log_pow (by decide : 1 < 2) _).le
  have hh := tower_large j
  have hm : 2^116 ≤ tower j^2 := (show 2^116 ≤ tower j by omega).trans (Nat.le_self_pow (by decide) _)
  calc
    _ ≤ 2^127*(tower j^2 + (tower j*3)^2) := by gcongr
    _ = 2^127*10 * tower j^2 := by ring
    _ ≤ tower j * tower j^2 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := (pow_succ' ..).symm

set_option exponentiation.threshold 600 in
theorem iterated (hn : n ≤ (tower j)^3) : defect n ≤ 2048+cost*j := by
  induction j generalizing n with
  | zero =>
    rw [tower,← pow_mul] at hn
    have ht : order n ≤ 150*3 := (Nat.log_mono_right hn).trans
      (Nat.log_pow (by decide : 1 < 2) _).le
    exact (Coarse.initial (by omega)).trans (Nat.le_add_right ..)
  | succ j ih =>
    by_cases h : 53 ≤ n
    · obtain ⟨m,_,_,hm,he⟩ := reduce h
      rw [Nat.mul_succ,← add_assoc]
      exact he.trans (Nat.add_le_add_right (ih (hm.trans (shrink hn))) _)
    simp [defect,h]

end
end A239428.Spread

namespace A239428.Partial
open OMA.S_oeis_a239428 Finset Sift
open Coarse Spread Frequency Filter
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M : ℕ} {A U : Finset ℕ}

def entries (H : ℕ) (A : Finset ℕ) := A.biUnion (events H)

theorem entries_card (H : ℕ) (A : Finset ℕ) :
    (entries H A).card = ∑ j ∈ A, (events H j).card := by
  apply card_biUnion
  intro i _ j _ h
  rcases lt_or_gt_of_ne h with h|h
  · exact event_disjoint h
  exact (event_disjoint h).symm

theorem entries_sub (hs : ∀ j ∈ A, j*H ≤ N) : entries H A ⊆ (2*N).primesLE := by
  intro p hp
  obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
  have h := hs j hj
  have he := (event_info.mp hp).2
  exact mem_primesLE.mpr ⟨he.1.trans (Nat.mul_le_mul_left _ h),he.2⟩

def neighborhoods (H : ℕ) (A : Finset ℕ) :=
  A.biUnion fun j => Ioc (2*((j-1)*H)) (2*((j-1)*H)+3*H)

theorem neighborhood_card (H : ℕ) (A : Finset ℕ) :
    (neighborhoods H A).card ≤ A.card * (3*H) := by
  unfold neighborhoods
  apply card_biUnion_le.trans
  simp

theorem covered (hs : ∀ j ∈ A, 0 < j) (hp : p ∈ entries H A) (hi : x < H) :
    p+x ∈ neighborhoods H A := by
  obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
  have ht := event_info.mp hp
  have he : j*H = (j-1)*H+H := by
    rw [← Nat.succ_mul (j-1),show (j-1).succ=j by have := hs j hj; omega]
  exact mem_biUnion.mpr ⟨j,hj,mem_Ioc.mpr (by omega)⟩

theorem entries_bound (hs : ∀ j ∈ A, 0 < j ∧ j*H ≤ N) (hk : 3 ≤ k) (hx : (2^k)^40 ≤ N) (hh : k ≤ H) :
    (k*(entries H A).card)^2 ≤ 30000*(N)*(H*A.card) := by
  have ht := spread hk (show (2^k)^40 ≤ 2*(N) by omega) hh
    (entries_sub (fun _ h => (hs _ h).2)) (fun _ hp _ hi => covered (fun _ h => (hs _ h).1) hp hi)
  rw [mul_pow,mul_comm (k^2)]
  apply ht.trans
  refine (Nat.mul_le_mul_left _ (neighborhood_card H A)).trans ?_
  exact le_of_eq (by ring)

def windows (H : ℕ) (A : Finset ℕ) (w : ℕ) :=
  A.biUnion fun j =>
    Ioc (intervalCount ((j-1)*H)) (intervalCount ((j-1)*H)+(events H j).card+w)

theorem window_card (H : ℕ) (A : Finset ℕ) (w : ℕ) :
    (windows H A w).card ≤ (entries H A).card + A.card*w := by
  unfold windows
  apply card_biUnion_le.trans
  simp only [Nat.card_Ioc,add_assoc,Nat.add_sub_cancel_left,sum_add_distrib,entries_card,
    sum_const,smul_eq_mul]
  exact le_rfl


end
end A239428.Partial

namespace A239428.Partial
open OMA.S_oeis_a239428 Finset Sift
open Coarse Spread Frequency Filter
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M : ℕ} {A U : Finset ℕ}

theorem distribute (hk : 3 ≤ k) (hn : (2^k)^80 ≤ N) (hh : k^2 ≤ H)
    (hs : ∀ j ∈ A, 0 < j ∧ j*H ≤ N)
    (hu : U ⊆ (ceiling N k).primesLE)
    (hw : ∀ p ∈ U, ∀ i < H/k, p+i ∈ windows H A (H/k))
    (hm : N ≤ 310000*(U.card*k^2)) :
    N ≤ 2^124*(H*A.card) := by
  have ha : k ≤ H/k := (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [← sq])
  have he := spread hk (Nat.le_add_left _ _) ha hu hw
  let V := (entries H A).card+A.card*(H/k)
  have ht : U.card^2 * k^2 ≤ 5000*ceiling N k * V :=
    he.trans (Nat.mul_le_mul_left _ (window_card ..))
  have hv : k*V ≤ k*(entries H A).card+H*A.card := by
    rw [show k*V = k*(entries H A).card+k*(H/k)*A.card by unfold V;ring]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_div_le H k)) _
  have hp : 0 < N := lt_of_lt_of_le (by positivity) hn
  apply Spread.combine hp _ (entries_bound hs hk ((Nat.pow_le_pow_right (by positivity)
      (by decide : 40 ≤ 80)).trans hn) ((Nat.le_self_pow (by decide) k).trans hh))
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ (310000*(U.card*k^2))^2 := by rw [← sq];gcongr
    _ = 310000^2*(U.card^2 * k^2) * k^2 := by ring
    _ ≤ 310000^2*(5000*ceiling N k*V)*k^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht)
    _ = 310000^2*5000*(ceiling N k*k)*(k*V) := by ring
    _ ≤ 310000^2*5000*(7*N)*(k*(entries H A).card+H*A.card) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (ceiling_bound hk hn)) hv
    _ = _ := by unfold toll;ring

end
end A239428.Partial

namespace A239428.Partial
open OMA.S_oeis_a239428 Finset Sift
open Coarse Spread Frequency Filter
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M : ℕ} {A U : Finset ℕ}

def missed (N L : ℕ) := ((intervalCount (2*N)).primesLE \ (intervalCount N).primesLE) \
    (short N L).image intervalCount

def cells (N H L : ℕ) := (Icc 1 (2*N)).filter fun j =>
    j*H ≤ 2*N ∧ ∃ x ∈ long N L, (j-1)*H < x ∧ x ≤ j*H

theorem cells_info (hj : j ∈ cells N H L) : 0 < j ∧ j*H ≤ 2*N :=
  ⟨(mem_Icc.mp (mem_filter.mp hj).1).1,(mem_filter.mp hj).2.1⟩

theorem missed_info (hp : p ∈ missed N L) :
    p.Prime ∧ intervalCount N < p ∧ p ≤ intervalCount (2*N) ∧
      ∀ x ∈ short N L, intervalCount x ≠ p := by
  obtain ⟨hp,hm⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hp,hl⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨he,hp⟩ := Nat.mem_primesLE.mp hp
  exact ⟨hp,lt_of_not_ge (fun h => hl (Nat.mem_primesLE.mpr ⟨h,hp⟩)),he,fun x hx hu => hm (mem_image.mpr ⟨x,hx,hu⟩)⟩

theorem missed_card (N L : ℕ) :
    height (2*N) ≤ height N + (short N L).card + (missed N L).card := by
  have hs : (intervalCount (2*N)).primesLE ⊆
      ((intervalCount N).primesLE ∪ (short N L).image intervalCount) ∪ missed N L := by
    intro p hp
    by_cases h : p ∈ (intervalCount N).primesLE
    · exact mem_union_left _ (mem_union_left _ h)
    by_cases ht : p ∈ (short N L).image intervalCount
    · exact mem_union_left _ (mem_union_right _ ht)
    exact mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hp,h⟩,ht⟩)
  rw [height,height,← primesLE_card_eq_primeCounting,← primesLE_card_eq_primeCounting]
  exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add_right
    ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _)) _))

theorem missed_sub : missed N L ⊆ (ceiling (2*N) k).primesLE := by
  intro p hp
  obtain ⟨hp,_,hu,_⟩ := missed_info hp
  exact mem_primesLE.mpr ⟨hu.trans ((Nat.sub_le _ _).trans (Nat.le_add_right ..)),hp⟩

theorem cross_blocks (h : r ≤ t) (hb : intervalCount (r*H) < p)
    (ht : p ≤ intervalCount (t*H)) :
    ∃ j, r ≤ j ∧ j < t ∧ intervalCount (j*H) < p ∧ p ≤ intervalCount ((j+1)*H) := by
  induction t, h using Nat.le_induction with
  | base => omega
  | succ t h ih =>
    rcases lt_or_ge (intervalCount (t*H)) p with he|he
    · exact ⟨t,h,by omega,he,ht⟩
    obtain ⟨j,h₁,h₂,h₃⟩ := ih he
    exact ⟨j,h₁,by omega,h₃⟩

end
end A239428.Partial

namespace A239428.Partial
open OMA.S_oeis_a239428 Finset Sift
open Coarse Spread Frequency Filter
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M : ℕ} {A U : Finset ℕ}

theorem covers (hh : 0 < H) (hd : H ∣ N) (hp : p ∈ missed N L)
    (hi : y < w) : p+y ∈ windows H (cells N H L) w := by
  obtain ⟨hp,hl,hu,hn⟩ := missed_info hp
  obtain ⟨r,hr⟩ := hd
  have he : r*H=N := by rw [hr,mul_comm]
  have ht : 2*r*H=2*N := by rw [mul_assoc,he]
  obtain ⟨j,hj,hj',h₁,h₂⟩ := cross_blocks (by omega : r ≤ 2*r)
    (by rwa [he] : intervalCount (r*H) < p)
    (by rwa [ht] : p ≤ intervalCount (2*r*H))
  have hx : j*H ≤ (j+1)*H := Nat.mul_le_mul_right H (Nat.le_succ _)
  have ha : N ≤ j*H := he.ge.trans (Nat.mul_le_mul_right _ hj)
  have hb : (j+1)*H ≤ 2*N := (Nat.mul_le_mul_right H hj').trans ht.le
  obtain ⟨x,hx',he',hc⟩ := Edge.first_in_level hx h₁ h₂
  obtain ⟨hx₁,hx₂⟩ := mem_Ioc.mp hx'
  have hm : x ∈ enters N := mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,he'.symm ▸ hp⟩,hc.trans he'.symm⟩
  have hn' : x ∈ long N L := Finset.mem_sdiff.mpr ⟨hm,fun h => hn _ h he'⟩
  have hjc : j+1 ∈ cells N H L := by
    have := Nat.le_mul_of_pos_right (j+1) hh
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hb,x,hn',by simpa using hx₁, hx₂⟩
  refine mem_biUnion.mpr ⟨j+1,hjc,?_⟩
  rw [Nat.add_sub_cancel,events_card]
  have he'' := increase hx₁.le (by rw [← Nat.succ_mul j H];exact hx₂)
  exact mem_Ioc.mpr (by omega)

theorem many_cells (hk : 8 ≤ k) (hn : (2^k)^80 ≤ N)
    (ho : order N ≤ 90*k) (hh : k^2 ≤ H) (hd : H ∣ N)
    (hm : N ≤ 16*(order N)^2*(missed N L).card) :
    2*N ≤ 2^124*(H*(cells N H L).card) := by
  have hp : 0 < H := lt_of_lt_of_le (by positivity) hh
  apply distribute (k:=k) (U:=missed N L) (by omega) (by omega) hh
    (fun _ h => cells_info h) missed_sub (fun _ h _ hi => covers hp hd h hi)
  have ht := hm.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16
    (Nat.pow_le_pow_left ho 2)))
  linarith only [ht,Nat.zero_le (k^2*(missed N L).card)]

end
end A239428.Partial

namespace A239428.Partial
open OMA.S_oeis_a239428 Finset Sift
open Coarse Spread Frequency Filter
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M : ℕ} {A U : Finset ℕ}

def offsets (H L z : ℕ) := (good (H/4) H).filter fun y => y ≤ z ∧ z ≤ y+L

theorem offset_le (H L z : ℕ) : (offsets H L z).card ≤ L+1 := by
  apply le_trans (b:=(range (L+1)).card) _ (by rw [card_range])
  apply card_le_card_of_injOn (fun y => z-y)
  · intro y hy
    obtain ⟨_,hy,h'⟩ := mem_filter.mp hy
    exact mem_range.mpr (by dsimp; omega)
  · intro y hy x hx he
    have ha := (mem_filter.mp hy).2.1
    have hb := (mem_filter.mp hx).2.1
    dsimp at he
    omega

theorem offset_sum (H L : ℕ) :
    (good (H/4) H).card*(L+1) ≤ ∑ z ∈ Ioc 0 (H+L), (offsets H L z).card := by
  let A := good (H/4) H ×ˢ range (L+1)
  have hm : Set.MapsTo (fun p : ℕ × ℕ => p.1+p.2) ↑A ↑(Ioc 0 (H+L)) := by
    rintro ⟨y,i⟩ h
    obtain ⟨hy,hi⟩ := mem_product.mp h
    have he := mem_Ioc.mp (mem_filter.mp hy).1
    have := mem_range.mp hi
    exact mem_Ioc.mpr (by dsimp at *;omega)
  rw [← card_range (L+1),← card_product,card_eq_sum_card_fiberwise hm]
  apply sum_le_sum
  intro z _
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨y,i⟩ h
    obtain ⟨h,he⟩ := mem_filter.mp h
    obtain ⟨hy,hi⟩ := mem_product.mp h
    have := mem_range.mp hi
    exact mem_filter.mpr ⟨hy,by dsimp at *;omega⟩
  · rintro ⟨a,b⟩ ha ⟨c,d⟩ hb he
    have h₁ := (mem_filter.mp ha).2
    have h₂ := (mem_filter.mp hb).2
    simp only at he h₁ h₂
    exact Prod.ext he (by dsimp;omega)

def useful (H L M : ℕ) := (Ioc 0 (H+L)).filter fun z => M ≤ (offsets H L z).card

theorem useful_count (hl : L ≤ H) (h : 4*H*M ≤ (good (H/4) H).card*(L+1)) :
    (good (H/4) H).card ≤ 2*(useful H L M).card := by
  let I := Ioc 0 (H+L)
  have he : ∑ z ∈ I, (offsets H L z).card ≤
      I.card*M + (useful H L M).card*(L+1) := by
    rw [← smul_eq_mul,← sum_const,← smul_eq_mul (useful H L M).card,
      ← sum_const,useful,sum_filter]
    unfold I
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro z _
    split
    · exact (offset_le ..).trans (Nat.le_add_left ..)
    · omega
  have ht := (offset_sum H L).trans he
  rw [show I.card=H+L by simp [I]] at ht
  apply le_of_mul_le_mul_right _ (Nat.succ_pos L)
  linarith only [h,ht,Nat.mul_le_mul_right M hl]

end
end A239428.Partial

namespace A239428.Partial
open OMA.S_oeis_a239428 Finset Sift
open Coarse Spread Frequency Filter
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M : ℕ} {A U : Finset ℕ}

def rich (N M : ℕ) := (Ioc N (6*N)).filter fun t => M ≤ a t

theorem from_offsets (hn : 0 < N) (hh : H ≤ N) (hx : x ∈ long N L)
    (z : ℕ) : (offsets H L z).card ≤ a (x+z) := by
  obtain ⟨hx',_,hp,_⟩ := enter_info hn (Finset.mem_sdiff.mp hx).1
  apply card_le_card
  intro y hy
  obtain ⟨hy,hz,hz'⟩ := mem_filter.mp hy
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  have := mem_Ioc.mp hy
  refine mem_filter.mpr ⟨mem_Icc.mpr (by omega),hy',?_⟩
  rwa [show x+z-y=x+(z-y) by omega,stays hn hx _ (by omega)]

theorem at_long (hn : 0 < N) (hh : H ≤ N) (hl : L ≤ H) (hx : x ∈ long N L)
    (hz : z ∈ useful H L M) : x+z ∈ rich N M := by
  obtain ⟨hx',hx'',_⟩ := enter_info hn (Finset.mem_sdiff.mp hx).1
  obtain ⟨hz,ht⟩ := mem_filter.mp hz
  have := mem_Ioc.mp hz
  exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega),ht.trans (from_offsets hn hh hx _)⟩

theorem band (hh : 0 < H) (hl : L ≤ H)
    (hx : (j-1)*H < x ∧ x ≤ j*H) (hz : z ∈ useful H L M) :
    j ≤ (x+z)/H+1 ∧ (x+z)/H+1-j < 4 := by
  have hu := mem_Ioc.mp (mem_filter.mp hz).1
  have h₁ : j-1 ≤ (x+z)/H := (Nat.le_div_iff_mul_le hh).mpr (by omega)
  have h₂ : (x+z)/H < j+3 := (Nat.div_lt_iff_lt_mul hh).mpr (by rw [add_mul];omega)
  omega

theorem from_cells (hn : 0 < N) (hh : H ≤ N) (hp : 0 < H) (hl : L ≤ H) :
    (cells N H L).card*(useful H L M).card ≤ (rich N M).card*4 := by
  have he (j) (hj : j ∈ cells N H L) : ∃ x, x ∈ long N L ∧ (j-1)*H < x ∧ x ≤ j*H :=
    (mem_filter.mp hj).2.2
  choose! f hf using he
  rw [← card_product,← card_range 4,← card_product]
  apply card_le_card_of_injOn (fun p => (f p.1+p.2,(f p.1+p.2)/H+1-p.1))
  · rintro ⟨j,z⟩ h
    obtain ⟨hj,hz⟩ := mem_product.mp h
    exact mem_product.mpr ⟨at_long hn hh hl (hf j hj).1 hz,
      mem_range.mpr (band hp hl (hf j hj).2 hz).2⟩
  · rintro ⟨j,z⟩ h ⟨i,y⟩ h' he
    obtain ⟨hj,hz⟩ := mem_product.mp h
    obtain ⟨hi,hy⟩ := mem_product.mp h'
    have ha := (band hp hl (hf j hj).2 hz).1
    have hb := (band hp hl (hf i hi).2 hy).1
    simp only [Prod.mk.injEq] at he
    dsimp only at ha hb
    rw [he.1] at ha
    have he' := he.2
    rw [he.1] at he'
    have : i=j := by omega
    subst i
    exact Prod.ext rfl (by dsimp;omega)

end
end A239428.Partial

namespace A239428.Partial
open OMA.S_oeis_a239428 Finset Sift
open Coarse Spread Frequency Filter
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M : ℕ} {A U : Finset ℕ}

theorem abundance (hh : 2^23 ≤ H) (hl : L ≤ H) (hm : 100*(order H+2)^2*M ≤ L) :
    H ≤ 50*(order H+2)^2*(useful H L M).card := by
  have ht := Explicit.quarter hh
  have he : 4*H*M ≤ (good (H/4) H).card*(L+1) := by
    linarith only [Nat.mul_le_mul_left (4*M) ht,Nat.mul_le_mul_left (good (H/4) H).card hm,
      Nat.zero_le (good (H/4) H).card]
  apply ht.trans
  linarith only [Nat.mul_le_mul_left (25*(order H+2)^2) (useful_count hl he)]

theorem rich_long (hk : 8 ≤ k) (hn : (2^k)^80 ≤ N)
    (ho : order N ≤ 90*k) (hh : k^2 ≤ H) (hd : H ∣ N)
    (hm : N ≤ 16*(order N)^2*(missed N L).card)
    (ht : 2^23 ≤ H) (hl : L ≤ H) (he : 100*(order H+2)^2*M ≤ L) :
    N ≤ 2^131*(order H+2)^2*(rich N M).card := by
  have hu := many_cells hk hn ho hh hd hm
  have hv := abundance ht hl he
  have hp : 0 < N := lt_of_lt_of_le (by positivity) hn
  have hx := from_cells (M:=M) hp (Nat.le_of_dvd hp hd) (by omega) hl
  linarith only [hu,Nat.mul_le_mul_left (2^124*(cells N H L).card) hv,
    Nat.mul_le_mul_left (2^124*50*(order H+2)^2) hx,
    Nat.zero_le ((order H+2)^2*(rich N M).card)]

theorem dichotomy :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ,
      N ≤ 16*(order N)^2*(short N L).card ∨ N ≤ 16*(order N)^2*(missed N L).card := by
  filter_upwards [Short.level_difference (by decide : 0 < 1),eventually_gt_atTop 1,
    Triple.order_tends.eventually (eventually_ge_atTop 1)] with N hm hn hk
  simp only [one_mul,show 1+1=2 by rfl] at hm
  have he := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have hh := Real.log_le_log (by positivity : (0:ℝ)<N)
    (show (N:ℝ) ≤ ↑(2^(order N+1) : ℕ) by exact_mod_cast he.le)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_add_one] at hh
  have h₁ : (1:ℝ) ≤ order N := by exact_mod_cast hk
  have hu : log N ≤ 2*(order N:ℝ) := by
    linarith only [hh,h₁,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (show 0 ≤ (order N:ℝ)+1 by positivity)]
  intro L
  have ht := pow_le_pow_left₀ (Real.log_natCast_nonneg _) hu 2
  have ha := Nat.cast_le (α:=ℝ) |>.mpr (missed_card N L)
  unfold height at ha
  push_cast at ha
  have hs : (N:ℝ) ≤ 8*(order N:ℝ)^2*((short N L).card+(missed N L).card) := by
    linarith only [hm,mul_le_mul_of_nonneg_right ha (sq_nonneg (log N)),
      mul_le_mul_of_nonneg_left ht (show 0 ≤ ((short N L).card:ℝ)+(missed N L).card by positivity)]
  have hr : N ≤ 8*(order N)^2*((short N L).card+(missed N L).card) := by exact_mod_cast hs
  by_contra! h
  linarith

end
end A239428.Partial

namespace A239428.Partial
open OMA.S_oeis_a239428 Finset Sift
open Coarse Spread Frequency Filter
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M : ℕ} {A U : Finset ℕ}

theorem weight_upper (hk : 1 ≤ k) :
    Frequency.weight k ≤ 100*((order k:ℝ)+1) := by
  have hx := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
  have hy : Triple.large k ≤ 2^(order k+9) := by
    unfold Triple.large
    rw [show order k+9=8+(order k+1) by omega,pow_add]
    exact Nat.mul_le_mul_left 256 hx.le
  have hh := Real.log_le_log (show (0:ℝ)<Triple.large k by unfold Triple.large;positivity)
    (show (Triple.large k:ℝ) ≤ ↑(2^(order k+9) : ℕ) by exact_mod_cast hy)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_add,Nat.cast_ofNat] at hh
  unfold Frequency.weight
  linarith only [hh,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (show 0 ≤ (order k:ℝ)+9 by positivity),Nat.cast_nonneg (α:=ℝ) (order k)]

theorem coefficient : Frequency.coef * 100^4 ≤ 2^120 := by
  norm_num [Frequency.coef,Coarse.base_eight]

theorem targets_sub (hm : 4096*(order N)^4*M ≤ N) (hk : 0 < order N) :
    targets N ⊆ rich N M := by
  intro t ht
  obtain ⟨ht,hn⟩ := mem_filter.mp ht
  have hh := mem_Ioc.mp ht
  exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega),Nat.le_of_mul_le_mul_left (hm.trans hn) (by positivity)⟩

theorem rich_short (hk : 1600 ≤ order N) (hh : L ≤ order N)
    (hm : 4096*(order N)^4*M ≤ N)
    (hc : N ≤ 16*(order N)^2*(short N L).card) :
    N ≤ 2^120*(rich N M).card*L^2*(order (order N)+1)^4 := by
  have hs := Frequency.squeeze hk hh hc
  have hg := Frequency.coef_pos
  have ht := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (targets_sub hm (by omega)))
  have hu := weight_upper (k:=order N) (by omega)
  have hw := Frequency.weight_ge (order N)
  have ha : (N:ℝ) ≤ 2^120*(rich N M).card*L^2*((order (order N):ℝ)+1)^4 := by
    calc
      _ ≤ _ := hs
      _ ≤ Frequency.coef*(rich N M).card*L^2*(100*((order (order N):ℝ)+1))^4 := by
        have : 0 ≤ Frequency.weight (order N) := by linarith
        gcongr
      _ = (Frequency.coef*100^4)*((rich N M).card*L^2*((order (order N):ℝ)+1)^4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right coefficient (by positivity)
      _ = _ := by ring
  exact_mod_cast ha

end
end A239428.Partial

namespace A239428.Partial
open OMA.S_oeis_a239428 Finset Sift
open Coarse Spread Frequency Filter
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M : ℕ} {A U : Finset ℕ}

open Translates (rank pow_rank rank_pos)

def size (l : ℕ) := 2^(2*order l)
def length (l M : ℕ) := 400*(rank l)^2*M

variable {l : ℕ}

theorem parameters (hm : 0 < M) (hl : length l M ≤ l) :
    M ≤ l ∧ 12+5*rank l ≤ l := by
  have ht := rank_pos l
  have h₁ := Nat.le_mul_of_pos_right (400*(rank l)^2) hm
  have h₂ : rank l ≤ rank l ^ 2 := Nat.le_self_pow (by decide) _
  have h₃ := Nat.le_mul_of_pos_left M (show 0 < 400*(rank l)^2 by positivity)
  unfold length at hl
  omega

theorem target_threshold (hm : 0 < M) (hl : length l M ≤ l) :
    4096*l^4*M ≤ 2^l := by
  have ht := parameters hm hl
  calc
    _ ≤ 2^12*l^4*l := Nat.mul_le_mul_left _ ht.1
    _ = 2^12*l^5 := by ring
    _ ≤ 2^12*(2^rank l)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (pow_rank l) _)
    _ = 2^(12+5*rank l) := by rw [← pow_mul,← pow_add,mul_comm (rank l)]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) ht.2

theorem size_bounds (hl : 4096 ≤ l) (hm : 0 < M) (hc : length l M ≤ l) :
    2^23 ≤ size l ∧ l ≤ size l ∧ (l/80)^2 ≤ size l ∧ size l ∣ 2^l ∧
    100*(order (size l)+2)^2*M ≤ length l M := by
  have ht : 12 ≤ order l := Nat.le_log_of_pow_le (by decide) hl
  have hu := (parameters hm hc).2
  unfold rank at hu
  have he : size l = (2^(order l))^2 := by
    rw [size,mul_comm, pow_mul]
  have hv := Nat.lt_pow_succ_log_self (by decide : 1 < 2) l
  change l < 2^(order l+1) at hv
  rw [pow_succ] at hv
  refine ⟨Nat.pow_le_pow_right (by decide) (by omega : 23 ≤ 2*order l),?_,?_,
    pow_dvd_pow _ (by omega : 2*order l ≤ l),?_⟩
  · exact (pow_rank l).trans (Nat.pow_le_pow_right (by decide)
      (by unfold rank;omega : rank l ≤ 2*order l))
  · rw [he]
    exact Nat.pow_le_pow_left (by omega) _
  · rw [show order (size l) = 2*order l from Nat.log_pow (by decide : 1 < 2) _]
    unfold length rank
    exact le_of_eq (by ring)

end
end A239428.Partial

namespace A239428.Partial
open OMA.S_oeis_a239428 Finset Sift
open Coarse Spread Frequency Filter
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M : ℕ} {A U : Finset ℕ}

open Translates (rank pow_rank rank_pos)

variable {l : ℕ}

theorem long_bound (hl : 4096 ≤ l) (hn : N = 2^l) (hm : 0 < M)
    (hc : length l M ≤ l) (ht : N ≤ 16*(order N)^2*(missed N (length l M)).card) :
    N ≤ 2^133*(rank l)^2*(rich N M).card := by
  have he : order N = l := hn ▸ Nat.log_pow (by decide : 1 < 2) l
  have hk : 8 ≤ l/80 := by omega
  have hx : (2^(l/80))^80 ≤ N := by
    rw [hn,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self ..)
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := size_bounds hl hm hc
  have hh := rich_long hk hx (by omega) h₃ (hn.symm ▸ h₄) ht h₁ (hc.trans h₂) h₅
  rw [show order (size l) = 2*order l from Nat.log_pow (by decide : 1 < 2) _] at hh
  apply hh.trans
  unfold rank
  exact le_of_eq (by ring)

theorem frequency :
    ∀ᶠ l : ℕ in atTop, ∀ M > 0, length l M ≤ l →
      2^l ≤ 2^138*(rank l)^8*M^2*(rich (2^l) M).card := by
  have hp : Tendsto (fun l : ℕ => 2^l) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [hp.eventually dichotomy,eventually_ge_atTop 4096] with l ht hl
  intro M hm hc
  have he : order (2^l) = l := Nat.log_pow (by decide : 1 < 2) _
  rcases ht (length l M) with h|h
  · have hh := rich_short (by omega : 1600 ≤ order (2^l)) (by rwa [he] : length l M ≤ _)
      (by rw [he];exact target_threshold hm hc : 4096*(order (2^l))^4*M ≤ 2^l) h
    rw [he,length,show order l+1 = rank l from rfl] at hh
    apply hh.trans
    calc
      _ = (2^120*400^2)*(rank l)^8*M^2*(rich (2^l) M).card := by ring
      _ ≤ _ := by gcongr;decide
  · apply (long_bound hl rfl hm hc h).trans
    have hu : 2^133*(rank l)^2 ≤ 2^138*(rank l)^8 := by
      have := rank_pos l
      gcongr <;> decide
    exact Nat.mul_le_mul_right _ (hu.trans (Nat.le_mul_of_pos_right _ (by positivity)))

end
end A239428.Partial

namespace A239428.Partial
open OMA.S_oeis_a239428 Finset Sift
open Coarse Spread Frequency Filter
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M : ℕ} {A U : Finset ℕ}

def goodTotals (X M : ℕ) := (Ioc X (3*X)).filter fun n => M ≤ a n

def Select (f : ℕ → ℕ) (H N : ℕ) :=
  ∀ j ∈ cells N H 0, f j ∈ enters N ∧ (j-1)*H < f j ∧ f j ≤ j*H

theorem selection (H N : ℕ) : ∃ f, Select f H N := by
  have he (j) (hj : j ∈ cells N H 0) :
      ∃ x, x ∈ enters N ∧ (j-1)*H < x ∧ x ≤ j*H := by
    obtain ⟨x,hx,h⟩ := (mem_filter.mp hj).2.2
    exact ⟨x,(Finset.mem_sdiff.mp hx).1,h⟩
  choose! f hf using he
  exact ⟨f,hf⟩

variable {f : ℕ → ℕ}

theorem Select.strict (hf : Select f H N) (hi : j ∈ cells N H 0)
    (ht : t ∈ cells N H 0) (h : j < t) : f j < f t :=
  ((hf _ hi).2.2.trans (Nat.mul_le_mul_right H (show j ≤ t-1 by omega))).trans_lt
    (hf _ ht).2.1

theorem Select.inj (hf : Select f H N) (hi : j ∈ cells N H 0)
    (ht : t ∈ cells N H 0) (h : f j=f t) : j=t := by
  rcases lt_trichotomy j t with h₁|h₁|h₁
  · exact ((hf.strict hi ht h₁).ne h).elim
  · exact h₁
  exact ((hf.strict ht hi h₁).ne h.symm).elim

def bin (f : ℕ → ℕ) (N H Y t : ℕ) :=
  (cells N H 0 ×ˢ good (Y/4) Y).filter fun z => f z.1 + z.2 = t

theorem Select.one (hf : Select f H N) (hn : 0 < N) (hu : Y ≤ N) (t : ℕ) :
    (bin f N H Y t).card ≤ a t := by
  apply card_le_card_of_injOn Prod.snd
  · rintro ⟨j,y⟩ h
    obtain ⟨h,he⟩ := mem_filter.mp h
    obtain ⟨hj,hy⟩ := mem_product.mp h
    obtain ⟨hy,hg⟩ := mem_filter.mp hy
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hy
    obtain ⟨ha,_,hb,_⟩ := enter_info hn (hf _ hj).1
    change f j+y=t at he
    dsimp only at ha hb h₁ h₂
    refine mem_filter.mpr ⟨mem_Icc.mpr (by dsimp;omega),hg,?_⟩
    change (intervalCount (t-y)).Prime
    rwa [show t-y=f j by omega]
  · rintro ⟨j,y⟩ h ⟨i,z⟩ h' he
    obtain ⟨h,ha⟩ := mem_filter.mp h
    obtain ⟨h',hb⟩ := mem_filter.mp h'
    simp only at he ha hb
    exact Prod.ext (hf.inj (mem_product.mp h).1 (mem_product.mp h').1 (show f j=f i by omega)) he

end
end A239428.Partial

namespace A239428.Partial
open OMA.S_oeis_a239428 Finset Sift
open Coarse Spread Frequency Filter
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M : ℕ} {A U : Finset ℕ}

variable {f : ℕ → ℕ}

theorem separate {a b : ℕ} (ha : a < H) (hb : b < H) (he : j*H+a=t*H+b) :
    j=t ∧ a=b := by
  have hx : j=t := by
    rcases lt_trichotomy j t with h|h|h
    · have := Nat.mul_le_mul_right H h
      rw [Nat.succ_mul] at this
      omega
    · exact h
    have := Nat.mul_le_mul_right H h
    rw [Nat.succ_mul] at this
    omega
  subst t
  omega

theorem Select.bound (hf : Select f H N) (hp : 0 < H) (hy : H ≤ Y) (t : ℕ) :
    (bin f N H Y t).card*H ≤ 3*Y := by
  conv => lhs; rhs; rw [← card_range H]
  rw [← card_product]
  apply le_trans (b:=(Icc (t-Y) (t+2*H-1)).card)
  · apply card_le_card_of_injOn (fun p => p.1.1*H+p.2)
    · rintro ⟨⟨j,y⟩,i⟩ h
      obtain ⟨h,hi⟩ := mem_product.mp h
      have ht := mem_range.mp hi
      obtain ⟨h,he⟩ := mem_filter.mp h
      obtain ⟨hj,hy⟩ := mem_product.mp h
      have ha := (hf _ hj).2
      have hb := (mem_Ioc.mp (mem_filter.mp hy).1).2
      have hc : 0 < j := (cells_info hj).1
      have hd : j*H = (j-1)*H+H := by
        rw [← Nat.succ_mul (j-1),show (j-1).succ=j by omega]
      apply mem_Icc.mpr
      dsimp only at he ha hb ht ⊢
      omega
    · rintro ⟨⟨j,y⟩,i⟩ hj ⟨⟨j',y'⟩,i'⟩ hj' he
      obtain ⟨hj,hi⟩ := mem_product.mp hj
      obtain ⟨hj',hi'⟩ := mem_product.mp hj'
      have ha := (mem_filter.mp hj).2
      have hb := (mem_filter.mp hj').2
      simp only at he ha hb
      obtain ⟨h₁,h₂⟩ := separate (mem_range.mp hi) (mem_range.mp hi') he
      change j=j' at h₁
      subst j'
      exact Prod.ext (Prod.ext rfl (by dsimp;omega)) h₂
  · rw [Nat.card_Icc]
    omega

theorem Select.total (hf : Select f H N) (hn : 0 < N) (hx : N ≤ X)
    (hx' : X ≤ N+Y/4) (hy : Y ≤ N) :
    (cells N H 0).card*(good (Y/4) Y).card =
      ∑ t ∈ Ioc X (3*X), (bin f N H Y t).card := by
  have hm : Set.MapsTo (fun p : ℕ × ℕ => f p.1+p.2) ↑(cells N H 0 ×ˢ good (Y/4) Y)
      ↑(Ioc X (3*X)) := by
    rintro ⟨j,y⟩ h
    obtain ⟨hj,hy⟩ := mem_product.mp h
    obtain ⟨h₁,h₂,_,_⟩ := enter_info hn (hf _ hj).1
    have hh := mem_Ioc.mp (mem_filter.mp hy).1
    apply mem_Ioc.mpr
    dsimp only at h₁ h₂ hh ⊢
    omega
  rw [← card_product,card_eq_sum_card_fiberwise hm]
  rfl

end
end A239428.Partial

namespace A239428.Partial
open OMA.S_oeis_a239428 Finset Sift
open Coarse Spread Frequency Filter
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M : ℕ} {A U : Finset ℕ}

theorem count_total (hn : 0 < N) (hx : N ≤ X)
    (hx' : X ≤ N+Y/4) (hy : Y ≤ N) (hh : H ≤ Y) (hp : 0 < H) (M : ℕ) :
    (cells N H 0).card*(good (Y/4) Y).card*H ≤
      (goodTotals X M).card*(3*Y) + 2*X*(M*H) := by
  obtain ⟨f,hf⟩ := selection H N
  have he : 2*X = (Ioc X (3*X)).card := by rw [Nat.card_Ioc];omega
  rw [hf.total hn hx hx' hy,sum_mul,he,← smul_eq_mul (Ioc X (3*X)).card,← sum_const,
    ← smul_eq_mul (goodTotals X M).card,← sum_const,goodTotals,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro t _
  split
  · exact (hf.bound hp hh t).trans (Nat.le_add_right ..)
  · rename_i ht
    rw [zero_add]
    exact Nat.mul_le_mul_right _ ((hf.one hn hy t).trans (le_of_not_ge ht))

theorem lower_total (hc : X ≤ 2^124*(H*(cells N H 0).card)) (hy : 2^23 ≤ Y) :
    X*Y ≤ 2^129*(order Y+2)^2*((cells N H 0).card*(good (Y/4) Y).card*H) := by
  calc
    _ ≤ _ := Nat.mul_le_mul hc (Explicit.quarter hy)
    _ = (2^124*25)*(order Y+2)^2*((cells N H 0).card*(good (Y/4) Y).card*H) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

theorem high_count (hn : 0 < N) (hx : N ≤ X)
    (hx' : X ≤ N+Y/4) (hy : Y ≤ N) (hh : H ≤ Y) (hp : 0 < H)
    (hc : X ≤ 2^124*(H*(cells N H 0).card)) (hl : 2^23 ≤ Y)
    (hu : 2^132*(order Y+2)^2*M*H ≤ Y) :
    X ≤ 2^132*(order Y+2)^2*(goodTotals X M).card := by
  have h₁ := (lower_total hc hl).trans (Nat.mul_le_mul_left _
    (count_total hn hx hx' hy hh hp M))
  apply le_of_mul_le_mul_right _ (show 0 < Y by omega)
  linarith only [h₁,Nat.mul_le_mul_left X hu,Nat.zero_le (X*Y)]

end
end A239428.Partial

namespace A239428.Partial
open OMA.S_oeis_a239428 Finset Sift
open Coarse Spread Frequency Filter
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M : ℕ} {A U : Finset ℕ}

theorem unremoved :
    ∀ᶠ N : ℕ in atTop, N ≤ 16*(order N)^2*(missed N 0).card := by
  filter_upwards [dichotomy,eventually_gt_atTop 0] with N h hn
  rcases h 0 with h|h
  · have he : short N 0 = ∅ := by
      ext
      simp [short]
    rw [he,card_empty,mul_zero] at h
    omega
  exact h

theorem grid (hN : 640 ≤ order N)
    (hm : N ≤ 16*(order N)^2*(missed N 0).card)
    (hh : (order N)^2 ≤ H) (hd : H ∣ N) :
    2*N ≤ 2^124*(H*(cells N H 0).card) := by
  have hp : N ≠ 0 := fun h => by simp [h,order] at hN
  let k := order N/80
  have hk : 8 ≤ k := by unfold k;omega
  have hx : (2^k)^80 ≤ N := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self ..)).trans
      (Nat.pow_log_le_self 2 hp)
  exact many_cells hk hx (by unfold k;omega)
    ((Nat.pow_le_pow_left (Nat.div_le_self _ _) 2).trans hh) hd hm

theorem lower_family :
    ∀ᶠ X : ℕ in atTop, ∀ M Y : ℕ, 0 < M → 2^23 ≤ Y → 2*Y ≤ X →
      2^132*(order Y+2)^2*M*(order X)^2 ≤ Y →
      X ≤ 2^132*(order Y+2)^2*(goodTotals X M).card := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (unremoved.and
    (Triple.order_tends.eventually (eventually_ge_atTop 640)))
  filter_upwards [eventually_ge_atTop (2*B),
    Triple.order_tends.eventually (eventually_ge_atTop 1)] with X hX hx
  intro M Y hm hy hy' ht
  let H := (order X)^2
  let N := X/H*H
  have hp : 0 < H := by unfold H;positivity
  have h : 4*H ≤ Y := by
    apply le_trans _ ht
    apply Nat.mul_le_mul_right
    have hd : 1 ≤ (order Y+2)^2 := by exact Nat.one_le_pow _ _ (by omega)
    exact le_trans (by decide : 4 ≤ 2^132)
      ((Nat.le_mul_of_pos_right _ hd).trans (Nat.le_mul_of_pos_right _ hm))
  have hu : N ≤ X := Nat.div_mul_le_self X H
  have hv : X < N+H := by
    unfold N
    rw [← Nat.succ_mul]
    exact (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  obtain ⟨hc,he⟩ := hB N (by omega)
  have hg := grid he hc (Nat.pow_le_pow_left (Nat.log_mono_right hu) 2) (dvd_mul_left H _)
  exact high_count (by omega : 0 < N) hu (by omega) (by omega) (by omega)
    hp ((show X ≤ 2*N by omega).trans hg) hy ht

end
end A239428.Partial

namespace A239428.Partial
open OMA.S_oeis_a239428 Finset Sift
open Coarse Spread Frequency Filter
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M : ℕ} {A U : Finset ℕ}

def exponent (X M : ℕ) := 200+4*(order M+order (order X))

theorem exp_lower (M X : ℕ) :
    2^132*(exponent X M+2)^2*M*(order X)^2 ≤ 2^exponent X M := by
  let u := order M+order (order X)
  have hs : exponent X M+2 ≤ 2^(8+u) := by
    have : u+1 ≤ 2^u := Nat.lt_two_pow_self
    rw [pow_add]
    change 200+4*u+2 ≤ 256*2^u
    omega
  have hm : M ≤ 2^(order M+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).le
  have hx : order X ≤ 2^(order (order X)+1) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  calc
    _ ≤ 2^132*(2^(8+u))^2*2^(order M+1)*(2^(order (order X)+1))^2 := by gcongr
    _ = 2^(132+(8+u)*2+(order M+1)+(order (order X)+1)*2) := by
      rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold exponent u;omega)

def scale (X M : ℕ) := min (order X-1) (exponent X M)

theorem exp_at_scale (hx : 24 ≤ order X)
    (hm : 2^134*(order X+1)^4*M ≤ X) :
    2^132*(scale X M+2)^2*M*(order X)^2 ≤ 2^scale X M := by
  unfold scale
  rcases le_total (exponent X M) (order X-1) with he|he
  · rw [min_eq_right he]
    exact exp_lower M X
  rw [min_eq_left he,show order X-1+2=order X+1 by omega]
  have ht : X < 2^(order X+1) := Nat.lt_pow_succ_log_self (by decide) _
  apply le_of_mul_le_mul_left _ (by decide : 0 < 4)
  calc
    _ ≤ 4*(2^132*(order X+1)^2*M*(order X+1)^2) := by gcongr;omega
    _ = 2^134*(order X+1)^4*M := by ring
    _ ≤ X := hm
    _ ≤ 2^(order X+1) := ht.le
    _ = _ := by rw [show order X+1=2+(order X-1) by omega,pow_add]; rfl

end
end A239428.Partial

namespace A239428.Partial
open OMA.S_oeis_a239428 Finset Sift
open Coarse Spread Frequency Filter
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M : ℕ} {A U : Finset ℕ}

theorem binary :
    ∀ᶠ X : ℕ in atTop, ∀ M > 0, 2^134*(order X+1)^4*M ≤ X →
      X ≤ 2^148*(1+order M+order (order X))^2*(goodTotals X M).card := by
  filter_upwards [lower_family,Triple.order_tends.eventually (eventually_ge_atTop 24),
    eventually_gt_atTop 0] with X ht hx hn
  intro M hM hm
  have h₁ : 23 ≤ scale X M := by unfold scale exponent;omega
  have h₂ : 2*2^scale X M ≤ X := by
    rw [← pow_succ']
    apply le_trans _ (Nat.pow_log_le_self 2 hn.ne')
    exact Nat.pow_le_pow_right (by decide) (by change scale X M+1 ≤ order X;unfold scale;omega)
  have h₃ : order (2^scale X M) = scale X M := Nat.log_pow (by decide : 1 < 2) _
  have he := ht M (2^scale X M) hM (Nat.pow_le_pow_right (by decide) h₁) h₂
    (by rw [h₃]; exact exp_at_scale hx hm)
  rw [h₃] at he
  refine he.trans (Nat.mul_le_mul_right _ ?_)
  have hu : scale X M+2 ≤ 256*(1+order M+order (order X)) := by
    unfold scale exponent
    omega
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2)).trans (le_of_eq (by ring))

theorem fixed (hm : 0 < M) :
    ∀ᶠ X : ℕ in atTop,
      X ≤ 2^150*(order (order X)+1)^2*(goodTotals X M).card := by
  have he : ∀ t ≥ 200, 2^134*(t+1)^4*t ≤ 2^t := by
    intro t ht
    induction t,ht using Nat.le_induction with
    | base => decide
    | succ t ht ih =>
      have ha : (t+1+1)^4*(t+1) ≤ 2*((t+1)^4*t) := by
        obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ht
        ring_nf
        gcongr <;> first | decide | omega
      rw [pow_succ 2 t]
      linarith only [Nat.mul_le_mul_left (2^134) ha,ih]
  filter_upwards [binary,Triple.order_tends.eventually (eventually_ge_atTop 200),
    Triple.order_tends.eventually (eventually_ge_atTop M),eventually_gt_atTop 0] with X ht hx hM hn
  have hu := (Nat.mul_le_mul_left (2^134*(order X+1)^4) hM).trans
    ((he _ hx).trans (Nat.pow_log_le_self 2 hn.ne'))
  refine (ht M hm hu).trans (Nat.mul_le_mul_right _ ?_)
  have ha : order M ≤ order (order X) := Nat.log_mono_right hM
  have hb : 1+order M+order (order X) ≤ 2*(order (order X)+1) := by omega
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 2)).trans (le_of_eq (by ring))

end
end A239428.Partial

namespace A239428.Asymmetric
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q : ℕ} {A U : Finset ℕ}

theorem select_rect {T U E : Finset ℕ} {s F : ℕ} {R : ℕ → Finset ℕ}
    (hh : ∀ t ∈ T, R t ⊆ E ∧ E.card*b ≤ 4*F*(R t).card ∧ 2*s ≤ (R t).card)
    (hu : U.card < s) (hs : s ≤ E.card) (he : 0 < E.card) :
    ∃ x ∈ E \ U, b*T.card ≤ 8*F*(retain T R x).card := by
  let D := E \ U
  have hd : D.Nonempty := by
    apply card_pos.mp
    have := le_card_sdiff U E
    unfold D
    omega
  have h₁ (t) (ht : t ∈ T) : E.card*b ≤ 8*F*(R t ∩ D).card := by
    obtain ⟨hr,hh,hh'⟩ := hh t ht
    have h₂ : R t \ U ⊆ R t ∩ D := by
      intro i hi
      obtain ⟨hi,h'⟩ := mem_sdiff.mp hi
      exact mem_inter.mpr ⟨hi,mem_sdiff.mpr ⟨hr hi,h'⟩⟩
    have h₃ := (le_card_sdiff U (R t)).trans (card_le_card h₂)
    have h₄ : (R t).card ≤ 2*(R t ∩ D).card := by omega
    linarith only [hh,Nat.mul_le_mul_left F h₄]
  obtain ⟨x,hx,hm⟩ := exists_max_image D (fun i => (retain T R i).card) hd
  have ht := sum_le_sum h₁
  rw [sum_const,smul_eq_mul,← mul_sum,← incident] at ht
  have hv := sum_le_card_nsmul D _ _ hm
  rw [smul_eq_mul] at hv
  have ha := hv.trans (Nat.mul_le_mul_right _ (show D.card ≤ E.card from card_le_card sdiff_subset))
  refine ⟨x,hx,Nat.le_of_mul_le_mul_left ?_ he⟩
  linarith only [ht,Nat.mul_le_mul_left (8*F) ha]

theorem commonRect {T E : Finset ℕ} {s F : ℕ} {R : ℕ → Finset ℕ}
    (hh : ∀ t ∈ T, R t ⊆ E ∧ E.card*b ≤ 4*F*(R t).card ∧ 2*s ≤ (R t).card)
    (hs : s ≤ E.card) (he : 0 < E.card) (j : ℕ) (hj : j ≤ s) :
    ∃ U ⊆ E, U.card = j ∧ ∃ V ⊆ T, (∀ t ∈ V, U ⊆ R t) ∧
      b^j*T.card ≤ (8*F)^j * V.card := by
  induction j with
  | zero => exact ⟨∅,empty_subset _,rfl,T,Subset.rfl,fun _ _ => empty_subset _,by simp⟩
  | succ j ih =>
    obtain ⟨U,hu,hc,V,hv,ha,hb⟩ := ih (by omega)
    obtain ⟨x,hx,ht⟩ := select_rect (T := V) (R := R) (fun t h => hh t (hv h))
      (by omega : U.card < s) hs he
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    refine ⟨insert x U,insert_subset hx hu,by rw [card_insert_of_notMem hx',hc],
      retain V R x,(filter_subset ..).trans hv,?_,?_⟩
    · intro t h
      obtain ⟨ht,h'⟩ := mem_filter.mp h
      exact insert_subset h' (ha t ht)
    · rw [pow_succ,pow_succ]
      linarith only [Nat.mul_le_mul_left b hb,Nat.mul_le_mul_left ((8*F)^j) ht]

theorem prune_rect {T E : Finset ℕ} {s : ℕ} {R : ℕ → Finset ℕ}
    (hr : ∀ t ∈ T, R t ⊆ E)
    (hm : E.card*b ≤ 2*∑ t ∈ T, (R t).card)
    (hs : 8*T.card*s ≤ E.card*b) (he : 0 < E.card) (hb : 0 < b) :
    ∃ V ⊆ T, b ≤ 4*V.card ∧
      ∀ t ∈ V, R t ⊆ E ∧ E.card*b ≤ 4*T.card*(R t).card ∧ 2*s ≤ (R t).card := by
  let V := T.filter fun t => E.card*b ≤ 4*T.card*(R t).card
  have h₀ : 0 < T.card := by
    by_contra! h
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero h),sum_empty,mul_zero] at hm
    exact (by positivity : 0 < E.card*b).not_ge hm
  have hh (t) (ht : t ∈ T) :
      4*T.card*(R t).card ≤ (if E.card*b ≤ 4*T.card*(R t).card then
        4*T.card*E.card else 0) + E.card*b := by
    split
    · exact le_add_right (Nat.mul_le_mul_left _ (card_le_card (hr _ ht)))
    · omega
  have hg := sum_le_sum hh
  rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hg
  change _ ≤ V.card*(4*T.card*E.card)+T.card*(E.card*b) at hg
  refine ⟨V,filter_subset ..,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < T.card*E.card by positivity)
    linarith only [hg,Nat.mul_le_mul_left (2*T.card) hm]
  intro t ht
  obtain ⟨ht,hc⟩ := mem_filter.mp ht
  refine ⟨hr t ht,hc,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*T.card by positivity)
  linarith only [hs,hc]

theorem rectangle {T E : Finset ℕ} {s : ℕ} {R : ℕ → Finset ℕ}
    (hr : ∀ t ∈ T, R t ⊆ E)
    (hm : E.card*b ≤ 2*∑ t ∈ T, (R t).card)
    (hs : 8*T.card*s ≤ E.card*b) (he : 0 < E.card) (hb : 0 < b) :
    ∃ U ⊆ E, U.card = s ∧ ∃ V ⊆ T, (∀ t ∈ V, U ⊆ R t) ∧
      b^(s+1) ≤ 4*(8*T.card)^s * V.card := by
  obtain ⟨L,hl,hc,hh⟩ := prune_rect hr hm hs he hb
  have hs' : s ≤ E.card := by
    obtain ⟨t,ht⟩ := card_pos.mp (by omega : 0 < L.card)
    obtain ⟨h,_,h'⟩ := hh t ht
    have := card_le_card h
    omega
  obtain ⟨U,hu,h₀,V,hv,ha,hb⟩ := commonRect hh hs' he s le_rfl
  refine ⟨U,hu,h₀,V,hv.trans hl,ha,?_⟩
  rw [pow_succ]
  linarith only [hb,Nat.mul_le_mul_left (b^s) hc]

end
end A239428.Asymmetric

namespace A239428.Asymmetric
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q : ℕ} {A U : Finset ℕ}

theorem divisor_max {N : ℕ} {U : Finset ℕ} (hu : ∀ x ∈ U, x ≤ 2*N) :
    (divisors U).card ≤ U.card^2 * Nat.log 2 (2*N) := by
  have hh (z) (h : z ∈ U ×ˢ U) : (z.1-z.2).primeFactors.card ≤ Nat.log 2 (2*N) := by
    have he := hu _ (mem_product.mp h).1
    rcases Nat.eq_zero_or_pos (z.1-z.2) with hz|hz
    · simp [hz]
    exact (primes_card_log hz).trans (Nat.log_mono_right (by omega))
  have ht := sum_le_card_nsmul (U ×ˢ U) _ _ hh
  rw [smul_eq_mul,card_product,← sq] at ht
  exact le_trans card_biUnion_le ht

theorem many_residues {K Y N : ℕ} {U V : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hy' : Y ≤ N) (hs : 1 ≤ U.card) (hd : 2*U.card ≤ K)
    (hc : 8*(U.card^2 * Nat.log 2 (2*N)) ≤ K)
    (hx : (Y^U.card)^40 ≤ 8*N) (hu : ∀ x ∈ U, x ≤ 2*N) (hv : V ⊆ Ioc N (3*N))
    (h : ∀ t ∈ V, ∀ x ∈ U, t-x ∈ enters N) :
    V.card * (base 8 * log Y)^U.card ≤
      32*N * (8*(1+10*log K))^U.card := by
  let P := primes K Y \ divisors U
  have hp : P ⊆ primes K Y := sdiff_subset
  have hc' : 1/2 ≤ ∏ p ∈ primes K Y \ P, Triple.unitFactor p := by
    have hs' : primes K Y \ P ⊆ divisors U := by
      intro i hi
      obtain ⟨hi,h'⟩ := mem_sdiff.mp hi
      by_contra hn
      exact h' (mem_sdiff.mpr ⟨hi,hn⟩)
    apply Triple.removed hk
    exact (Nat.mul_le_mul_left 8 ((card_le_card hs').trans (divisor_max hu))).trans hc
  have hl : V ⊆ range (8*N) := by
    intro t ht
    have := mem_Ioc.mp (hv ht)
    exact mem_range.mpr (by omega)
  have hh := general_bound hk hy hs hd hp hc' hx hl
    (fun p h' => classes hk hy' (hp h') (mem_sdiff.mp h').2 h)
  rw [Nat.cast_mul,Nat.cast_ofNat,← mul_assoc (4:ℝ) 8,show (4:ℝ)*8=32 by norm_num] at hh
  exact hh

end
end A239428.Asymmetric

namespace A239428.Asymmetric
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q : ℕ} {A U : Finset ℕ}

def witnesses (A : Finset ℕ) (Y t : ℕ) := A.filter fun x => t-x ∈ enters Y

def hits (Y d M : ℕ) := (Ioc Y (3*Y)).filter fun t => M ≤ a (d+t)

def Chosen (A : Finset ℕ) (Y d : ℕ) :=
  ∀ x ∈ A, x ≤ Y ∧ 2*Y ≤ d+x ∧ (intervalCount (d+x)).Prime

theorem total (hy : 0 < Y) (hc : Chosen A Y d) :
    A.card*(enters Y).card ≤ ∑ t ∈ Ioc Y (3*Y), (witnesses A Y t).card := by
  have ht : Set.MapsTo (fun z : ℕ × ℕ => z.1+z.2) ↑(A ×ˢ enters Y) ↑(Ioc Y (3*Y)) := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,he⟩ := mem_product.mp h
    have hu : x ≤ Y := (hc x hx).1
    obtain ⟨hl,hr,_⟩ := enter_info hy he
    change x+y ∈ Ioc Y (3*Y)
    exact mem_Ioc.mpr (by dsimp at hl hr;omega)
  rw [← card_product,card_eq_sum_card_fiberwise ht]
  apply sum_le_sum
  intro t _
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨x,y⟩ h
    obtain ⟨h,he⟩ := mem_filter.mp h
    obtain ⟨hx,he'⟩ := mem_product.mp h
    change x+y=t at he
    exact mem_filter.mpr ⟨hx,by change t-x ∈ enters Y; rwa [show t-x=y by omega]⟩
  · rintro ⟨x,y⟩ h ⟨u,v⟩ h' he
    have h₁ : x+y=t := (mem_filter.mp h).2
    have h₂ : u+v=t := (mem_filter.mp h').2
    change x=u at he
    exact Prod.ext he (by dsimp;omega)

theorem point (hy : 0 < Y) (hc : Chosen A Y d) (t : ℕ) :
    (witnesses A Y t).card ≤ a (d+t) := by
  apply card_le_card_of_injOn (fun x => t-x)
  · intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hu,hl,hp⟩ := hc x hx
    obtain ⟨h₁,h₂,h₃,_⟩ := enter_info hy hx'
    refine mem_filter.mpr ⟨mem_Icc.mpr (by dsimp;omega),h₃,?_⟩
    dsimp
    rwa [show d+t-(t-x)=d+x by omega]
  · intro x hx y hy' he
    have ha := (enter_info hy (mem_filter.mp hx).2).1
    have hb := (enter_info hy (mem_filter.mp hy').2).1
    dsimp at he
    omega

theorem retained (hy : 0 < Y) (hc : Chosen A Y d) (M : ℕ) :
    A.card*(enters Y).card ≤ (∑ t ∈ hits Y d M, (witnesses A Y t).card) + 2*Y*M := by
  apply (total hy hc).trans
  have he : 2*Y=(Ioc Y (3*Y)).card := by rw [Nat.card_Ioc];omega
  rw [he,← smul_eq_mul (Ioc Y (3*Y)).card,← sum_const,hits,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro t _
  split
  · omega
  · have := point hy hc t
    omega

end
end A239428.Asymmetric

namespace A239428.Asymmetric
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q : ℕ} {A U : Finset ℕ}

def fee (Y M : ℕ) := 128*(order Y)^2*(M+rank (order Y))

def ratio (Y : ℕ) := 2^40 * order Y * rank (order Y)^2

theorem select_many (hy : 0 < Y)
    (he : Y ≤ 8*(order Y)^2*(enters Y).card)
    (hc : Chosen A Y d) (ha : fee Y M < A.card) :
    ∃ U ⊆ A, U.card = rank (order Y) ∧ ∃ V ⊆ hits Y d M,
      (∀ t ∈ V, U ⊆ witnesses A Y t) ∧
      (enters Y).card^(rank (order Y)+1) ≤
        4*(8*(hits Y d M).card)^rank (order Y)*V.card := by
  have hb : 0 < (enters Y).card := Nat.pos_of_mul_pos_left (hy.trans_le he)
  have hs := retained hy hc M
  have ht : (hits Y d M).card ≤ 2*Y :=
    (card_le_card (show hits Y d M ⊆ Ioc Y (3*Y) from filter_subset ..)).trans
      (by rw [Nat.card_Ioc];omega)
  unfold fee at ha
  apply rectangle (R:=witnesses A Y) (fun _ _ => filter_subset ..) _ _ (by omega) hb
  · linarith only [hs,Nat.mul_le_mul_right (enters Y).card ha.le,Nat.mul_le_mul_right M he,
      Nat.zero_le (Y*M),Nat.zero_le ((order Y)^2*rank (order Y)*(enters Y).card)]
  · linarith only [Nat.mul_le_mul_right (enters Y).card ha.le,
      Nat.mul_le_mul_right (rank (order Y)) ht,Nat.mul_le_mul_right (rank (order Y)) he,
      Nat.zero_le ((order Y)^2*M*(enters Y).card)]

theorem limit (hy : 0 < Y) (hk : 160*rank (order Y)^2 ≤ order Y)
    (he : Y ≤ 8*(order Y)^2*(enters Y).card)
    (hc : Chosen A Y d) (ha : fee Y M < A.card) :
    Y ≤ ratio Y*(hits Y d M).card := by
  obtain ⟨U,hu,h₀,V,hv,h,h₁⟩ := select_many hy he hc ha
  obtain ⟨hz,hz',hx⟩ := scale_window hy hk
  obtain ⟨h₃,h₄,h₅⟩ := allowed_size hy hk
  have h₂ := many_residues h₃ hz hz' (by rw [h₀];exact rank_pos _)
    (by rwa [h₀]) (by rwa [h₀]) (by rwa [h₀])
    (fun x hx => ((hc _ (hu hx)).1.trans (by omega : Y ≤ 2*Y)))
    (hv.trans (filter_subset ..)) (fun t ht x hx => (mem_filter.mp (h t ht hx)).2)
  rw [h₀] at h₂
  have ht := compression hy hk he h₁ (scale_logs hk).2 h₂
  rw [Coarse.base_eight] at ht
  have hh : (Y:ℝ) ≤ 2^40*order Y*(rank (order Y):ℝ)^2*(hits Y d M).card := by
    linarith only [ht,show 0 ≤ (Y:ℝ) by positivity]
  unfold ratio
  exact_mod_cast hh

end
end A239428.Asymmetric

namespace A239428.Asymmetric
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q : ℕ} {A U : Finset ℕ}

def batch (N H J q : ℕ) := (cells N H 0).filter fun j => (j-1)/J=q

def values (f : ℕ → ℕ) (N H J q : ℕ) :=
  (batch N H J q).image (fun j => f j-q*(J*H))

variable {f : ℕ → ℕ}

theorem batch_info (hj : 0 < J) (ht : j ∈ batch N H J q) :
    q*J < j ∧ j ≤ q*J+J := by
  obtain ⟨ht,he⟩ := mem_filter.mp ht
  have hx : 0 < j := (cells_info ht).1
  have h₁ : q*J ≤ j-1 := (Nat.le_div_iff_mul_le hj).mp he.ge
  have h₂ : j-1 < (q+1)*J := (Nat.div_lt_iff_lt_mul hj).mp (by omega)
  rw [Nat.succ_mul] at h₂
  omega

theorem batch_le (hj : 0 < J) : (batch N H J q).card ≤ J := by
  refine (card_le_card (t:=Ioc (q*J) (q*J+J)) ?_).trans (by simp)
  exact fun _ h => mem_Ioc.mpr (batch_info hj h)

theorem location (hf : Select f H N) (hj : 0 < J) (ht : j ∈ batch N H J q) :
    q*(J*H) < f j ∧ f j ≤ q*(J*H)+J*H := by
  have hb := batch_info hj ht
  have h := (hf _ (mem_filter.mp ht).1).2
  have ha := Nat.mul_le_mul_right H (show q*J ≤ j-1 by omega)
  have hc := Nat.mul_le_mul_right H hb.2
  rw [add_mul,mul_assoc] at hc
  rw [mul_assoc] at ha
  omega

theorem values_card (hf : Select f H N) (hj : 0 < J) :
    (values f N H J q).card = (batch N H J q).card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  have ha := location hf hj hx
  have hb := location hf hj hy
  dsimp at he
  exact hf.inj (mem_filter.mp hx).1 (mem_filter.mp hy).1 (by omega)

theorem selected (hf : Select f H N) (hj : 0 < J) (hn : 0 < N) (hu : 2*(J*H) ≤ N) (q : ℕ) :
    Chosen (values f N H J q) (J*H) (q*(J*H)) := by
  intro y hy
  obtain ⟨j,hj',rfl⟩ := mem_image.mp hy
  have h := location hf hj hj'
  obtain ⟨ha,_,hb,_⟩ := enter_info hn (hf j (mem_filter.mp hj').1).1
  rw [Nat.add_sub_of_le h.1.le]
  exact ⟨by omega,by omega,hb⟩

end
end A239428.Asymmetric

namespace A239428.Asymmetric
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q : ℕ} {A U : Finset ℕ}

def groups (N Y : ℕ) := (range (2*N/Y+1)).filter fun q => N ≤ q*Y+Y

theorem group_spec (hy : 0 < Y) :
    q ∈ groups N Y ↔ q*Y ≤ 2*N ∧ N ≤ q*Y+Y := by
  simp only [groups,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_div_iff_mul_le hy]

theorem group_count (hn : Y ≤ N) : (groups N Y).card*Y ≤ 3*N := by
  have hu : (groups N Y).card ≤ 2*N/Y+1 := (card_le_card (filter_subset ..)).trans
    (card_range ..).le
  apply (Nat.mul_le_mul_right _ hu).trans
  rw [Nat.succ_mul]
  have := Nat.div_mul_le_self (2*N) Y
  omega

theorem batch_total (hn : 0 < N) (hj : 0 < J) (hh : 0 < H) :
    (cells N H 0).card = ∑ q ∈ groups N (J*H), (batch N H J q).card := by
  obtain ⟨f,hf⟩ := selection H N
  have hm : Set.MapsTo (fun j => (j-1)/J) ↑(cells N H 0) ↑(groups N (J*H)) := by
    intro j hj'
    have ht : j ∈ batch N H J ((j-1)/J) := mem_filter.mpr ⟨hj',rfl⟩
    have he := location hf hj ht
    obtain ⟨ha,hb,_⟩ := enter_info hn (hf _ hj').1
    exact (group_spec (by positivity : 0 < J*H)).mpr (by dsimp;omega)
  exact card_eq_sum_card_fiberwise hm

theorem local_loss (hn : 0 < N) (hj : 0 < J) (hh : 0 < H) (hu : 2*(J*H) ≤ N)
    (hk : 160*rank (order (J*H))^2 ≤ order (J*H))
    (he : J*H ≤ 8*(order (J*H))^2*(enters (J*H)).card) (q M : ℕ) :
    (batch N H J q).card*H ≤ fee (J*H) M*H +
      ratio (J*H)*(hits (J*H) (q*(J*H)) M).card := by
  obtain ⟨f,hf⟩ := selection H N
  rcases le_or_gt (batch N H J q).card (fee (J*H) M) with h|h
  · exact (Nat.mul_le_mul_right H h).trans (Nat.le_add_right ..)
  rw [← values_card hf hj] at h
  have ht := limit (by positivity) hk he (selected hf hj hn hu q) h
  exact ((Nat.mul_le_mul_right H (batch_le hj)).trans ht).trans (Nat.le_add_left ..)

end
end A239428.Asymmetric

namespace A239428.Asymmetric
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q : ℕ} {A U : Finset ℕ}

theorem sum_hits (hy : 0 < Y) (hn : X ≤ N) (hu : 2*N+3*Y ≤ 3*X) :
    ∑ q ∈ groups N Y, (hits Y (q*Y) M).card ≤ (goodTotals X M).card*4 := by
  rw [← Finset.card_sigma,← card_range 4,← card_product]
  apply card_le_card_of_injOn (fun z => (z.1*Y+z.2,(z.1*Y+z.2)/Y-z.1))
  · rintro ⟨q,t⟩ h
    change Sigma.mk q t ∈ (groups N Y).sigma (fun q => hits Y (q*Y) M) at h
    rw [mem_sigma] at h
    obtain ⟨hq,ht⟩ := h
    have hh := (group_spec hy).mp hq
    obtain ⟨ht,hm⟩ := mem_filter.mp ht
    have he := mem_Ioc.mp ht
    dsimp only at hh he hm
    have ha : (q*Y+t)/Y < q+4 := (Nat.div_lt_iff_lt_mul hy).mpr (by rw [add_mul];omega)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr (by dsimp;omega),hm⟩,
      mem_range.mpr (by dsimp;omega)⟩
  · rintro ⟨q,t⟩ _ ⟨p,u⟩ _ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨he,he'⟩ := he
    have ha : q ≤ (q*Y+t)/Y := (Nat.le_div_iff_mul_le hy).mpr (by omega)
    have hb : p ≤ (p*Y+u)/Y := (Nat.le_div_iff_mul_le hy).mpr (by omega)
    rw [he] at ha he'
    have : p=q := by omega
    subst p
    rw [show u=t by omega]

theorem global_count (hj : 0 < J) (hh : 0 < H) (hu : 2*(J*H) ≤ N)
    (hk : 160*rank (order (J*H))^2 ≤ order (J*H))
    (he : J*H ≤ 8*(order (J*H))^2*(enters (J*H)).card)
    (hn : X ≤ N) (hx : 2*N+3*(J*H) ≤ 3*X)
    (hf : 2^128*fee (J*H) M*H ≤ J*H)
    (hc : 2*N ≤ 2^124*(H*(cells N H 0).card)) :
    X ≤ 2^126*ratio (J*H)*(goodTotals X M).card := by
  have hy : 0 < J*H := by positivity
  have hp : 0 < N := by omega
  have ht := sum_le_sum (s:=groups N (J*H)) fun q _ => local_loss hp hj hh hu hk he q M
  rw [← sum_mul,← batch_total hp hj hh,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at ht
  have hw := Nat.mul_le_mul_left (ratio (J*H)) (sum_hits (M:=M) hy hn hx)
  have hg := group_count (show J*H ≤ N by omega)
  have ha := Nat.mul_le_mul_left (groups N (J*H)).card hf
  linarith only [ht,hw,hg,ha,hc,hn,Nat.zero_le N]

end
end A239428.Asymmetric

namespace A239428.Asymmetric
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q : ℕ} {A U : Finset ℕ}

theorem pay (hy : 0 < Y) (hk : 160*rank (order Y)^2 ≤ order Y)
    (hs : 4 ≤ rank (order Y)) (hm : 0 < M) (hu : (H*M)^2 ≤ Y) :
    2^128*fee Y M*H ≤ Y := by
  let k := order Y
  let s := rank k
  have ha : M+s ≤ 2*s*M := by
    have hb := Nat.le_mul_of_pos_right s hm
    have hc := Nat.le_mul_of_pos_left M (rank_pos k)
    have h : M ≤ s*M := hc
    rw [mul_assoc]
    omega
  have he : 2^128*fee Y M*H ≤ 2^(136+3*s)*(H*M) := by
    calc
      _ ≤ 2^128*(128*k^2*(2*s*M))*H :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha))
      _ ≤ 2^128*(128*(2^s)^2*(2*2^s*M))*H := by
        have ht : k ≤ 2^s := pow_rank k
        have hh : s ≤ 2^s := Nat.lt_two_pow_self.le
        gcongr
      _ = _ := by rw [pow_add,mul_comm 3 s,pow_mul];ring
  have hh : (2^(136+3*s))^2 ≤ Y := by
    rw [← pow_mul]
    apply le_trans _ (Nat.pow_log_le_self 2 hy.ne')
    apply Nat.pow_le_pow_right (by decide)
    change (136+3*s)*2 ≤ k
    have hv : s ≤ s^2 := Nat.le_self_pow (by decide) _
    change 160*s^2 ≤ k at hk
    change 4 ≤ s at hs
    omega
  refine he.trans ?_
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
  rw [mul_pow,sq Y]
  exact Nat.mul_le_mul hh hu

theorem geometry (hx : 0 < X) (hh : 0 < H)
    (hy : H ≤ Y) (hu : 5*Y ≤ X) :
    ∃ N, X ≤ N ∧ 2*N+3*Y ≤ 3*X ∧ 2*Y ≤ N ∧
      H ∣ N ∧ order N ≤ order X+1 := by
  let N := X/H*H+H
  have hn : X < N := by
    unfold N
    rw [← Nat.succ_mul]
    exact (Nat.div_lt_iff_lt_mul hh).mp (Nat.lt_succ_self _)
  have hm : N ≤ X+H := Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  refine ⟨N,hn.le,by omega,by omega,dvd_add (dvd_mul_left ..) (dvd_refl _),?_⟩
  have hl : N ≤ X*2 := by omega
  exact (Nat.log_mono_right hl).trans (Nat.log_mul_base (by decide : 1 < 2) hx.ne').le

end
end A239428.Asymmetric

namespace A239428.Asymmetric
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q : ℕ} {A U : Finset ℕ}

theorem general :
    ∀ᶠ X : ℕ in atTop, ∀ H J M, 0 < M → (order X+1)^2 ≤ H →
      5*(J*H) ≤ X → (H*M)^2 ≤ J*H →
      X ≤ 2^126*ratio (J*H)*(goodTotals X M).card := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp
    (unremoved.and (Triple.order_tends.eventually (eventually_ge_atTop 640)))
  have hd : ∀ᶠ Y in atTop, 4 ≤ rank (order Y) := by
    filter_upwards [(Triple.order_tends.comp Triple.order_tends).eventually
      (eventually_ge_atTop 4)] with Y h
    exact h.trans (Nat.le_succ _)
  obtain ⟨C,hC⟩ := eventually_atTop.mp ((Triple.order_tends.eventually rank_small).and
    (Frequency.enough.and hd))
  filter_upwards [eventually_ge_atTop B,Triple.order_tends.eventually (eventually_ge_atTop C),
    eventually_gt_atTop 0] with X hx hX hX'
  intro H J M hm hh hu ht
  have h₀ : order X+1 ≤ H := (Nat.le_self_pow (by decide) _).trans hh
  have hp : 0 < H := by omega
  have hy : H ≤ J*H := (Nat.le_mul_of_pos_right H hm).trans
    ((Nat.le_self_pow (by decide) _).trans ht)
  have hJ : 0 < J := Nat.pos_of_mul_pos_right (hp.trans_le hy)
  obtain ⟨hk,he,hs⟩ := hC (J*H) (by omega)
  obtain ⟨N,hn,hx',hu',hd',ho⟩ := geometry hX' hp hy hu
  obtain ⟨hm',hh'⟩ := hB N (hx.trans hn)
  have hc := grid hh' hm' ((Nat.pow_le_pow_left ho 2).trans hh) hd'
  exact global_count hJ hp hu' hk he hn hx' (pay (by positivity) hk hs hm ht) hc

def reach (X M : ℕ) := ((order X+1)^2*M)^2

theorem at_reach :
    ∀ᶠ X : ℕ in atTop, ∀ M > 0, 5*reach X M ≤ X →
      X ≤ 2^126*ratio (reach X M)*(goodTotals X M).card := by
  filter_upwards [general] with X h
  intro M hm hu
  let H := (order X+1)^2
  have he : reach X M = (H*M^2)*H := by unfold H reach;ring
  rw [he] at hu ⊢
  exact h H (H*M^2) M hm le_rfl hu (by exact he.le)

end
end A239428.Asymmetric

namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

def neighbors (A B : Finset ℕ) (x : ℕ) :=
  A.filter fun z => z=x ∨ z-x ∈ B ∨ x-z ∈ B

def sparse (A B : Finset ℕ) (D : ℕ) := ∀ x ∈ A, (neighbors A B x).card ≤ D

theorem avoid (hh : sparse A B D) (hu : U ⊆ A) (hc : U.card < s) (hd : 0 < D) :
    ∃ V : Finset ℕ, V.card < s*D ∧
      ∀ x ∈ A, x ∉ V → x ∉ U ∧ ∀ y ∈ U, x-y ∉ B ∧ y-x ∉ B := by
  refine ⟨U.biUnion (neighbors A B),?_,?_⟩
  · refine card_biUnion_le.trans_lt ((sum_le_card_nsmul U _ _ (fun i hi => hh i (hu hi))).trans_lt ?_)
    rw [smul_eq_mul]
    exact Nat.mul_lt_mul_of_pos_right hc hd
  intro x hx ht
  have ha (y) (hy : y ∈ U) : ¬(x=y ∨ x-y ∈ B ∨ y-x ∈ B) :=
    fun he => ht (mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨hx,he⟩⟩)
  exact ⟨fun h => ha x h (Or.inl rfl),fun y hy =>
    ⟨fun h => ha y hy (.inr (.inl h)),fun h => ha y hy (.inr (.inr h))⟩⟩

theorem proceed {F : ℕ} {W : ℕ → Finset ℕ}
    (hh : ∀ t ∈ T, W t ⊆ E ∧ E.card*b ≤ 4*F*(W t).card ∧ 2*(s*D) ≤ (W t).card)
    (hs : s*D ≤ E.card) (he : 0 < E.card) (hB : 0 ∉ B) (hd : 0 < D) (hs' : sparse E B D)
    (j : ℕ) (hj : j ≤ s) :
    ∃ U ⊆ E, U.card = j ∧ clean B U ∧ ∃ V ⊆ T, (∀ t ∈ V, U ⊆ W t) ∧
      b^j*T.card ≤ (8*F)^j * V.card := by
  induction j with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp [Collision.clean],T,Subset.rfl,fun _ _ => empty_subset _,by simp⟩
  | succ j ih =>
    obtain ⟨U,hu,hc,hh',V,hv,ha,hb⟩ := ih (by omega)
    obtain ⟨Z,ht,hz⟩ := avoid hs' hu (by omega : U.card < s) hd
    obtain ⟨x,hx,ht⟩ := select_rect (T:=V) (R:=W) (fun t h => hh t (hv h)) ht hs he
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    obtain ⟨hne,hnew⟩ := hz x hx hx'
    refine ⟨insert x U,insert_subset hx hu,by rw [card_insert_of_notMem hne,hc],?_,
      retain V W x,(filter_subset ..).trans hv,?_,?_⟩
    · intro u h₁ v h₂
      rcases mem_insert.mp h₁ with rfl|huu <;> rcases mem_insert.mp h₂ with rfl|hvv
      · simpa using hB
      · exact (hnew v hvv).1
      · exact (hnew u huu).2
      exact hh' u huu v hvv
    · intro t h
      obtain ⟨ht,h'⟩ := mem_filter.mp h
      exact insert_subset h' (ha t ht)
    · rw [pow_succ,pow_succ]
      linarith only [Nat.mul_le_mul_left b hb,Nat.mul_le_mul_left ((8*F)^j) ht]

end
end A239428.Thin

namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

theorem tidy {K Y N : ℕ} {U V : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hy' : Y ≤ N) (hs : 1 ≤ U.card) (hd : 2*U.card ≤ K)
    (hc : ∀ D ⊆ primes K Y, D ⊆ divisors U → 1/2 ≤ ∏ p ∈ D, Triple.unitFactor p)
    (hx : (Y^U.card)^40 ≤ 8*N) (hv : V ⊆ Ioc N (3*N))
    (h : ∀ t ∈ V, ∀ x ∈ U, t-x ∈ enters N) :
    V.card * (base 8 * log Y)^U.card ≤
      32*N * (8*(1+10*log K))^U.card := by
  let P := primes K Y \ divisors U
  have hp : P ⊆ primes K Y := sdiff_subset
  have hc' : 1/2 ≤ ∏ p ∈ primes K Y \ P, Triple.unitFactor p := by
    have hs' : primes K Y \ P ⊆ divisors U := by
      intro i hi
      obtain ⟨hi,h'⟩ := mem_sdiff.mp hi
      by_contra hn
      exact h' (mem_sdiff.mpr ⟨hi,hn⟩)
    exact hc _ sdiff_subset hs'
  have hl : V ⊆ range (8*N) := by
    intro t ht
    have := mem_Ioc.mp (hv ht)
    exact mem_range.mpr (by omega)
  have hh := general_bound hk hy hs hd hp hc' hx hl
    (fun p h' => classes hk hy' (hp h') (mem_sdiff.mp h').2 h)
  rw [Nat.cast_mul,Nat.cast_ofNat,← mul_assoc (4:ℝ) 8,show (4:ℝ)*8=32 by norm_num] at hh
  exact hh

def blocked (Y : ℕ) :=
  Collision.bad (Collision.cutoff (rank (order Y))) (Translates.scale (order Y)) Y (rank (order Y))

def tax (Y D M : ℕ) := 128*(order Y)^2*(M+rank (order Y)*D)

def factor (Y : ℕ) := 2^40*order Y*rank (order Y)*rank (rank (order Y))

theorem gather (hy : 0 < Y)
    (he : Y ≤ 8*(order Y)^2*(enters Y).card)
    (hc : Chosen A Y d) (hd : 0 < D) (hsp : sparse A (blocked Y) D) (ha : tax Y D M < A.card) :
    ∃ U ⊆ A, U.card = rank (order Y) ∧ Collision.clean (blocked Y) U ∧ ∃ V ⊆ Asymmetric.hits Y d M,
      (∀ t ∈ V, U ⊆ witnesses A Y t) ∧
      (enters Y).card^(rank (order Y)+1) ≤
        4*(8*(Asymmetric.hits Y d M).card)^rank (order Y)*V.card := by
  have hb : 0 < (enters Y).card := Nat.pos_of_mul_pos_left (hy.trans_le he)
  have hs := retained hy hc M
  have ht : (Asymmetric.hits Y d M).card ≤ 2*Y :=
    (card_le_card (show Asymmetric.hits Y d M ⊆ Ioc Y (3*Y) from filter_subset ..)).trans
      (by rw [Nat.card_Ioc];omega)
  have hm : A.card*(enters Y).card ≤ 2*∑ t ∈ Asymmetric.hits Y d M, (witnesses A Y t).card := by
    unfold tax at ha
    linarith only [hs,Nat.mul_le_mul_right (enters Y).card ha.le,Nat.mul_le_mul_right M he,
      Nat.zero_le (Y*M),Nat.zero_le ((order Y)^2*rank (order Y)*D*(enters Y).card)]
  have hh : 8*(Asymmetric.hits Y d M).card*(rank (order Y)*D) ≤ A.card*(enters Y).card := by
    unfold tax at ha
    linarith only [Nat.mul_le_mul_right (enters Y).card ha.le,
      Nat.mul_le_mul_right (rank (order Y)*D) ht,Nat.mul_le_mul_right (rank (order Y)*D) he,
      Nat.zero_le ((order Y)^2*M*(enters Y).card)]
  have hp : 0 < A.card := by omega
  obtain ⟨L,hl,hc',hr⟩ := prune_rect (E:=A) (fun _ _ => filter_subset ..) hm hh hp hb
  have hh' : rank (order Y)*D ≤ A.card := by
    obtain ⟨t,ht⟩ := card_pos.mp (by omega : 0 < L.card)
    obtain ⟨h,_,h'⟩ := hr t ht
    have := card_le_card h
    omega
  have hzero : 0 ∉ blocked Y := by simp [blocked,Collision.bad]
  obtain ⟨U,hu,h₀,h₁,V,hv,h₂,h₃⟩ := proceed hr hh' hp hzero hd hsp _ le_rfl
  refine ⟨U,hu,h₀,h₁,V,hv.trans hl,h₂,?_⟩
  rw [pow_succ]
  linarith only [h₃,Nat.mul_le_mul_left ((enters Y).card^rank (order Y)) hc']


end
end A239428.Thin

namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

theorem clean_limit (hy : 0 < Y) (hk : 160*rank (order Y)^2 ≤ order Y)
    (he : Y ≤ 8*(order Y)^2*(enters Y).card)
    (hc : Chosen A Y d) (hd : 0 < D) (hsp : sparse A (blocked Y) D)
    (ha : tax Y D M < A.card) :
    Y ≤ factor Y*(Asymmetric.hits Y d M).card := by
  obtain ⟨U,hu,h₀,hc',V,hv,h,h₁⟩ := gather hy he hc hd hsp ha
  let s := rank (order Y)
  have hs : 1 ≤ s := rank_pos _
  obtain ⟨_,hz',hx⟩ := scale_window hy hk
  have hz := (Collision.parameters hk).2.1
  have h₃ : 8 ≤ Collision.cutoff s ∧ 2*s ≤ Collision.cutoff s := by
    unfold Collision.cutoff
    have := Nat.le_self_pow (by decide : 3 ≠ 0) s
    omega
  have h₂ := tidy h₃.1 hz hz' (by rw [h₀];exact rank_pos _)
    (by rw [h₀];exact h₃.2) (U:=U) (V:=V) (by
      intro T ht ht'
      refine Triple.removed_from_weight (fun _ hp => (prime_info.mp (ht hp)).1)
        (Collision.combined hs h₀ ht ht' ?_)
      intro x h₁ y h₂
      exact Collision.not_bad ((Nat.sub_le _ _).trans (hc x (hu h₁)).1) (hc' _ h₁ _ h₂))
    (by rwa [h₀]) (hv.trans (filter_subset ..))
    (fun t ht x hx => (mem_filter.mp (h t ht hx)).2)
  rw [h₀] at h₂
  have ht := compression hy hk he h₁ (Collision.cutoff_log hs) h₂
  rw [Coarse.base_eight] at ht
  unfold s at ht
  push_cast at ht
  have hh : (Y:ℝ) ≤ 2^40*order Y*rank (order Y)*rank (rank (order Y))*
      (Asymmetric.hits Y d M).card := by
    linarith only [ht,show 0 ≤ (Y:ℝ) by positivity]
  unfold factor
  exact_mod_cast hh

theorem blocked_size (hk : 160*rank (order Y)^2 ≤ order Y) :
    (blocked Y).card*(order Y)^16 ≤ 3*Y := by
  obtain ⟨ha,hb,_⟩ := Collision.parameters hk
  have ht := Collision.bad_count ha hb Y (rank (order Y))
  apply le_trans _ (ht.trans (le_of_eq (mul_comm ..)))
  rw [mul_comm 16,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (pow_rank _) _)

end
end A239428.Thin

namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

open Moment

theorem no_collision (hd : v < d) (hy : d ≤ Y) :
    Moment.rest (4*Y) Z (Moment.allowed (4*Y) Z d v) = 1 := by
  have he : primes (4*Y) Z \ Moment.allowed (4*Y) Z d v = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨hp,hq⟩ := mem_sdiff.mp hp
    have hl := (prime_info.mp hp).2.1
    apply hq
    refine mem_sdiff.mpr ⟨hp,?_⟩
    intro ha
    simp only [Moment.excluded,mem_union,mem_inter] at ha
    rcases ha with ((⟨_,h⟩|⟨_,h⟩)|⟨_,h⟩) <;>
      have := Nat.le_of_dvd (by omega) (Nat.mem_primeFactors.mp h).2.1 <;> omega
  rw [Moment.rest,he,prod_empty]

theorem base_lower (hy : 8 ≤ 4*Y) (hk : order Y = k) :
    1 ≤ 2000*((k:ℝ)+1)*base (4*Y) := by
  have hh := Sift.factor_lower hy
  rw [← Triple.base_sq,← Triple.base_sq,Coarse.base_eight] at hh
  have ht : 1+10*log (↑(4*Y:ℕ)) ≤ 100*((k:ℝ)+1) := by
    have hp : 0 < Y := by omega
    have h := Partial.weight_upper (show 1 ≤ Y by omega)
    rw [hk] at h
    refine le_trans ?_ h
    unfold Frequency.weight
    gcongr
    · unfold Triple.large;omega
  have hg := Triple.base_pos (4*Y)
  have hl := Real.log_natCast_nonneg (4*Y)
  have hb : (8:ℝ)/35 ≤ 4*(1+10*log (↑(4*Y:ℕ)))*base (4*Y) := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    linarith only [hh]
  linarith only [hb,mul_le_mul_of_nonneg_right ht hg.le]

theorem row_uniform (hg : Moment.Gate A N Z v) (hy : 8 ≤ 4*Y) (hz : 4*Y ≤ Z)
    (hn : Z^160 ≤ N) (hd : v < d) (hu : d ≤ Y) (hk : order Y = k)
    (hm : (H:ℝ) ≤ (1000*log Z)^2) :
    (Moment.rows A d).card*H^2 ≤ 2^90*N*(k+1)^4 := by
  have he := Moment.rows_le hg hy hz hn (by omega) hd
  rw [no_collision hd hu,mul_one] at he
  have ht := base_lower hy hk
  have hp := Real.log_natCast_nonneg Z
  have hl : (H:ℝ)^2 ≤ (2^21*((k:ℝ)+1))^4 * (base (4*Y)*log Z)^4 := by
    have hb : (1000:ℝ)*log Z ≤ 2^21*((k:ℝ)+1)*(base (4*Y)*log Z) := by
      linarith only [mul_le_mul_of_nonneg_right ht hp,hp]
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) hm 2).trans
      (by rw [← pow_mul];exact pow_le_pow_left₀ (by positivity) hb 4)
  have hf : ((Moment.rows A d).card:ℝ)*H^2 ≤ 2^90*N*((k:ℝ)+1)^4 := by
    linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (Moment.rows A d).card),
      mul_le_mul_of_nonneg_left he (show 0 ≤ (2^21*((k:ℝ)+1))^4 by positivity),
      show 0 ≤ (N:ℝ)*((k:ℝ)+1)^4 by positivity]
  exact_mod_cast hf

end
end A239428.Thin

namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

def losers (A B : Finset ℕ) (D : ℕ) := A.filter fun x => D < (neighbors A B x).card

theorem degree_sum (A B : Finset ℕ) (hz : 0 ∉ B) :
    (∑ x ∈ A, (neighbors A B x).card) ≤
      A.card+2*∑ d ∈ B, (Moment.rows A d).card := by
  let P := (A ×ˢ A).filter fun z => z.2=z.1 ∨ z.2-z.1 ∈ B ∨ z.1-z.2 ∈ B
  have he : P.card = ∑ x ∈ A, (neighbors A B x).card := by
    simp only [P,neighbors,card_eq_sum_ones,sum_filter,sum_product]
  rw [← he]
  let W := B.biUnion fun d => (Moment.rows A d).image (fun x => (x,x+d))
  have hs : P ⊆ A.image (fun x => (x,x)) ∪ (W ∪ W.image Prod.swap) := by
    rintro ⟨x,y⟩ h
    simp only [P,mem_filter,mem_product] at h
    obtain ⟨⟨hx,hy⟩,h⟩ := h
    by_cases e : x=y
    · subst y
      exact mem_union_left _ (mem_image.mpr ⟨x,hx,rfl⟩)
    apply mem_union_right
    rcases h with h|h|h
    · exact (e h.symm).elim
    · have ht : x ≤ y := by by_contra! h';exact hz (by rwa [Nat.sub_eq_zero_of_le h'.le] at h)
      exact mem_union_left _ (mem_biUnion.mpr ⟨_,h,mem_image.mpr
        ⟨x,mem_filter.mpr ⟨hx,by rwa [Nat.add_sub_of_le ht]⟩,by rw [Nat.add_sub_of_le ht]⟩⟩)
    · have ht : y ≤ x := by by_contra! h';exact hz (by rwa [Nat.sub_eq_zero_of_le h'.le] at h)
      exact mem_union_right _ (mem_image.mpr ⟨(y,x),mem_biUnion.mpr ⟨_,h,mem_image.mpr
        ⟨y,mem_filter.mpr ⟨hy,by rwa [Nat.add_sub_of_le ht]⟩,by rw [Nat.add_sub_of_le ht]⟩⟩,rfl⟩)
  have hw : W.card ≤ ∑ d ∈ B, (Moment.rows A d).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  rw [two_mul]
  exact (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le
    ((card_union_le ..).trans (Nat.add_le_add hw (card_image_le.trans hw)))))

theorem losers_bound (A : Finset ℕ) (hz : 0 ∉ B) (D : ℕ) :
    (losers A B D).card*(D+1) ≤ A.card+2*∑ d ∈ B, (Moment.rows A d).card := by
  apply le_trans _ (degree_sum A B hz)
  rw [← smul_eq_mul,← sum_const]
  exact (sum_le_sum (fun x hx => (mem_filter.mp hx).2 : ∀ x ∈ losers A B D,
    D+1 ≤ (neighbors A B x).card)).trans
      (sum_le_sum_of_subset (filter_subset ..))

end
end A239428.Thin

namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

structure Setup (N H Y k Z : ℕ) : Prop where
  wide : Y=H^4
  level : order Y=k
  ample : k^20 ≤ H
  big : 2^220 ≤ k
  hi : 4*Y ≤ Z
  lo : Z^160 ≤ N
  size : (H:ℝ) ≤ (1000*log Z)^2
  rank : 160*Translates.rank k^2 ≤ k

theorem Setup.basic (h : Setup N H Y k Z) :
    1 ≤ k ∧ k ≤ H ∧ H ≤ Y ∧ 8 ≤ Y ∧ Z ≤ N := by
  have ht := (Nat.le_self_pow (by decide : 20 ≠ 0) k).trans h.ample
  have hu := (Nat.le_self_pow (by decide : 4 ≠ 0) H).trans h.wide.ge
  have := h.big
  exact ⟨by omega,ht,hu,by omega,(Nat.le_self_pow (by decide : 160 ≠ 0) _).trans h.lo⟩

def allowance (H k : ℕ) := H^3/k^7+1

theorem Setup.pairs (h : Setup N H Y k Z) (g : Moment.Gate A N Z v) (hv : v ≤ 3*k^3) :
    (∑ d ∈ blocked Y, (Moment.rows A d).card)*H^2 ≤
      3*k^3*(2*N)*H^2+(blocked Y).card*(2^94*N*k^4) := by
  have hb : 0 ∉ blocked Y := by simp [blocked,Collision.bad]
  have hc : A.card ≤ 2*N := by
    have := card_le_card (g.small.trans (show good N (2*N) ⊆ Ioc N (2*N) from filter_subset ..))
    rw [Nat.card_Ioc] at this
    omega
  have hh (d) (hd : d ∈ blocked Y) :
      (Moment.rows A d).card*H^2 ≤
        (if d ≤ v then 2*N*H^2 else 0) + 2^94*N*k^4 := by
    split
    · exact (Nat.mul_le_mul_right _ ((card_le_card (filter_subset ..)).trans hc)).trans
        (Nat.le_add_right ..)
    · rename_i he
      have hu : d ≤ Y := by
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
        exact mem_range.mp (mem_filter.mp hi).1
      rw [zero_add]
      apply (row_uniform g (by have := h.basic;omega) h.hi h.lo (by omega : v < d) hu
        h.level h.size).trans
      calc
        _ ≤ 2^90*N*(2*k)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (by have := h.basic;omega) 4)
        _ = _ := by ring
  have ht := sum_le_sum hh
  rw [← sum_mul,sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at ht
  have hs : ((blocked Y).filter (· ≤ v)).card ≤ 3*k^3 := by
    have he : (blocked Y).filter (· ≤ v) ⊆ Ioc 0 v := by
      intro d hd
      obtain ⟨hd,hv⟩ := mem_filter.mp hd
      exact mem_Ioc.mpr ⟨Nat.pos_of_ne_zero (fun e => hb (e ▸ hd)),hv⟩
    exact (card_le_card he).trans (by simpa)
  apply ht.trans
  rw [mul_assoc (3*k^3)]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hs) _

end
end A239428.Thin

namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

theorem Setup.dropped (h : Setup N H Y k Z) (g : Moment.Gate A N Z v)
    (hv : v ≤ 3*k^3) :
    (losers A (blocked Y) (allowance H k)).card*H*k^5 ≤ 2^100*N := by
  obtain ⟨hk,hu,_,_,_⟩ := h.basic
  have hp : 0 < H := hk.trans hu
  have hb := blocked_size (Y:=Y) (by rw [h.level];exact h.rank)
  rw [h.level] at hb
  replace hb := hb.trans (Nat.mul_le_mul_left 3 h.wide.le)
  have hc : A.card ≤ 2*N := by
    have := card_le_card (g.small.trans (show good N (2*N) ⊆ Ioc N (2*N) from filter_subset ..))
    rw [Nat.card_Ioc] at this
    omega
  let D := allowance H k
  let T := (losers A (blocked Y) D).card
  have hd : H^3 ≤ (D+1)*k^7 := by
    have ht : H^3 < D*k^7 := (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
    rw [Nat.succ_mul];omega
  have hm : T*(D+1) ≤ 2*N+2*∑ d ∈ blocked Y, (Moment.rows A d).card :=
    (losers_bound A (by simp [blocked,Collision.bad]) D).trans (Nat.add_le_add_right hc _)
  have hh : T*(D+1)*H^2 ≤ 14*k^3*N*H^2+2^95*(blocked Y).card*N*k^4 := by
    linarith only [Nat.mul_le_mul_right (H^2) hm,h.pairs g hv,
      Nat.mul_le_mul_right (N*H^2) (show 1 ≤ k^3 by exact Nat.one_le_pow _ _ hk)]
  have hq : k^15 ≤ H^2 :=
    ((Nat.pow_le_pow_right hk (by decide : 15 ≤ 20)).trans h.ample).trans
      (Nat.le_self_pow (by decide) _)
  apply le_of_mul_le_mul_right _ (show 0 < H^4*k^4 by positivity)
  change T*H*k^5*(H^4*k^4) ≤ _
  linarith only [Nat.mul_le_mul_left (T*H^2*k^9) hd,
    Nat.mul_le_mul_right (k^16) hh,Nat.mul_le_mul_right (N*k^4) hb,
    Nat.mul_le_mul_right (H^2*N*k^4) hq,Nat.zero_le (N*H^4*k^4)]

end
end A239428.Thin

namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

def colors (k : ℕ) := Icc 1 (k^3) ×ˢ (univ : Finset Bool)

def layer (N : ℕ) (i : ℕ × Bool) := (enters N).filter (gateAt i.1 i.2)

def waste (N H Y k : ℕ) :=
  (colors k).biUnion fun i => losers (layer N i) (blocked Y) (allowance H k)

theorem colors_card (k : ℕ) : (colors k).card = 2*k^3 := by
  simp [colors,Nat.card_Icc,mul_comm]

theorem Setup.layer_gate (h : Setup N H Y k Z) {i : ℕ × Bool} (hi : i ∈ colors k) :
    Moment.Gate (layer N i) N Z (Moment.offset i.1 i.2) ∧
      Moment.offset i.1 i.2 ≤ 3*k^3 := by
  have hz := h.basic
  have hp : 1 ≤ N := by have := h.hi;omega
  obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp (mem_product.mp hi).1
  have he : 0 < Moment.offset i.1 i.2 ∧ Moment.offset i.1 i.2 ≤ 3*k^3 := by
    unfold Moment.offset;split <;> omega
  refine ⟨⟨fun x hx => (mem_filter.mp (mem_filter.mp hx).1).1,hz.2.2.2.2,he.1,?_⟩,he.2⟩
  intro x hx
  obtain ⟨hx,hg⟩ := mem_filter.mp hx
  obtain ⟨ha,_,_,hb⟩ := enter_info hp hx
  exact ⟨hb,Moment.affine (by omega) hg⟩

theorem Setup.waste_cost (h : Setup N H Y k Z) :
    2^130*(waste N H Y k).card*H ≤ N := by
  have ht (i) (hi : i ∈ colors k) :
      (losers (layer N i) (blocked Y) (allowance H k)).card*H*k^5 ≤ 2^100*N :=
    h.dropped (h.layer_gate hi).1 (h.layer_gate hi).2
  have he := sum_le_sum ht
  rw [← sum_mul,← sum_mul,sum_const,smul_eq_mul,colors_card] at he
  have ha : (waste N H Y k).card*H*k^5 ≤ 2*k^3*(2^100*N) :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ card_biUnion_le)).trans he
  have hb : 2^231 ≤ k^2 := (show 2^231 ≤ (2^220)^2 by decide).trans (Nat.pow_le_pow_left h.big _)
  apply le_of_mul_le_mul_right _ (show 0 < k^5 by have := h.big;positivity)
  linarith only [ha,Nat.mul_le_mul_right (N*k^3) hb]

end
end A239428.Thin

namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

def kept (f : ℕ → ℕ) (N H Y k : ℕ) := (cells N H 0).filter fun j =>
  f j ∈ short N (k^3) ∧ f j ∉ waste N H Y k

def tall (f : ℕ → ℕ) (N H k : ℕ) :=
  (cells N H 0).filter fun j => f j ∈ long N (k^3)

def piece (f : ℕ → ℕ) (N H J k q : ℕ) :=
  (kept f N H (J*H) k).filter fun j => (j-1)/J=q

def mono (f : ℕ → ℕ) (N H J k q : ℕ) (i : ℕ × Bool) :=
  (piece f N H J k q).filter fun j => f j ∈ layer N i

variable {f : ℕ → ℕ}

theorem split_grid (hf : Select f H N) (Y k : ℕ) :
    (cells N H 0).card ≤
      (tall f N H k).card+(waste N H Y k).card+(kept f N H Y k).card := by
  let W := (cells N H 0).filter fun j => f j ∈ waste N H Y k
  have hw : W.card ≤ (waste N H Y k).card :=
    card_le_card_of_injOn f (fun _ h => (mem_filter.mp h).2)
      (fun _ hx _ hy => hf.inj (mem_filter.mp hx).1 (mem_filter.mp hy).1)
  have hs : cells N H 0 ⊆ (tall f N H k ∪ W) ∪ kept f N H Y k := by
    intro j hj
    by_cases h : f j ∈ short N (k^3)
    · by_cases h' : f j ∈ waste N H Y k
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hj,h'⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨hj,h,h'⟩)
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
      ⟨hj,mem_sdiff.mpr ⟨(hf _ hj).1,h⟩⟩))
  exact (card_le_card hs).trans ((card_union_le ..).trans
    (Nat.add_le_add_right ((card_union_le ..).trans (Nat.add_le_add_left hw _)) _))

theorem piece_sub : piece f N H J k q ⊆ batch N H J q := by
  intro j h
  obtain ⟨hj,hq⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨(mem_filter.mp hj).1,hq⟩

theorem piece_sum (hf : Select f H N) (hn : 0 < N) (hj : 0 < J) (hh : 0 < H) (k : ℕ) :
    (kept f N H (J*H) k).card = ∑ q ∈ groups N (J*H), (piece f N H J k q).card := by
  have hm : Set.MapsTo (fun j => (j-1)/J) ↑(kept f N H (J*H) k) ↑(groups N (J*H)) := by
    intro j hj'
    have ht : j ∈ piece f N H J k ((j-1)/J) := mem_filter.mpr ⟨hj',rfl⟩
    have he := location hf hj (piece_sub ht)
    obtain ⟨ha,hb,_⟩ := enter_info hn (hf _ (mem_filter.mp hj').1).1
    exact (group_spec (by positivity : 0 < J*H)).mpr (by dsimp;omega)
  exact card_eq_sum_card_fiberwise hm

theorem pieces (f : ℕ → ℕ) (N H J k q : ℕ) :
    (piece f N H J k q).card ≤ ∑ i ∈ colors k, (mono f N H J k q i).card := by
  apply le_trans _ (card_biUnion_le (s:=colors k) (t:=mono f N H J k q))
  apply card_le_card
  intro j hj
  have he := (mem_filter.mp (mem_filter.mp hj).1).2.1
  simp only [short,mem_filter] at he
  obtain ⟨he,x,hx,b,hb⟩ := he
  exact mem_biUnion.mpr ⟨(x,b),mem_product.mpr ⟨hx,mem_univ _⟩,
    mem_filter.mpr ⟨hj,mem_filter.mpr ⟨he,hb⟩⟩⟩

end
end A239428.Thin

namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

def translated (f : ℕ → ℕ) (N H J k q : ℕ) (i : ℕ × Bool) :=
  (mono f N H J k q i).image (fun j => f j-q*(J*H))

variable {f : ℕ → ℕ} {i : ℕ × Bool}

theorem mono_sub : mono f N H J k q i ⊆ batch N H J q :=
  (filter_subset ..).trans piece_sub

theorem translated_sub : translated f N H J k q i ⊆ values f N H J q :=
  image_mono _ mono_sub

theorem translated_card (hf : Select f H N) (hj : 0 < J) :
    (translated f N H J k q i).card = (mono f N H J k q i).card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  have ha := location hf hj (mono_sub hx)
  have hb := location hf hj (mono_sub hy)
  dsimp at he
  exact hf.inj (mem_filter.mp (mono_sub hx)).1 (mem_filter.mp (mono_sub hy)).1 (by omega)

theorem translated_info (hf : Select f H N) (hj : 0 < J) (hi : i ∈ colors k)
    (hx : x ∈ translated f N H J k q i) :
    q*(J*H)+x ∈ layer N i ∧
    (neighbors (layer N i) (blocked (J*H)) (q*(J*H)+x)).card ≤ allowance H k := by
  obtain ⟨j,hj',rfl⟩ := mem_image.mp hx
  rw [Nat.add_sub_of_le (location hf hj (mono_sub hj')).1.le]
  obtain ⟨hj',he⟩ := mem_filter.mp hj'
  refine ⟨he,le_of_not_gt fun h => ?_⟩
  have hw := (mem_filter.mp (mem_filter.mp hj').1).2.2
  exact hw (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨he,h⟩⟩)

theorem translated_sparse (hf : Select f H N) (hj : 0 < J) (hi : i ∈ colors k) :
    sparse (translated f N H J k q i) (blocked (J*H)) (allowance H k) := by
  intro x hx
  apply le_trans _ (translated_info hf hj hi hx).2
  apply card_le_card_of_injOn (fun y => q*(J*H)+y)
  · intro y hy
    obtain ⟨hy,h⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨(translated_info hf hj hi hy).1,by simpa [Nat.add_sub_add_left] using h⟩
  exact fun _ _ _ _ h => Nat.add_left_cancel h

end
end A239428.Thin

namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

def expense (Y H k M : ℕ) := 2*k^3*tax Y (allowance H k) M

theorem Setup.afford (h : Setup N H Y k Z) (hm : M ≤ k) :
    2^130*expense Y H k M*H ≤ Y := by
  let D := allowance H k
  have hk := h.basic.1
  have hr : Translates.rank k ≤ k :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 160)).trans h.rank)
  have hd : 1 ≤ D := Nat.succ_pos _
  have hc : M+Translates.rank k*D ≤ 2*k*D := by
    have := Nat.le_mul_of_pos_right k hd
    have ha := Nat.mul_le_mul_right D hr
    rw [mul_assoc];omega
  have he : D*k^7 ≤ 2*H^3 := by
    unfold D allowance
    rw [Nat.succ_mul]
    have ht := Nat.div_mul_le_self (H^3) (k^7)
    have hu := ((Nat.pow_le_pow_right hk (by decide : 7 ≤ 20)).trans h.ample).trans
      (Nat.le_self_pow (by decide : 3 ≠ 0) H)
    omega
  unfold expense tax
  rw [h.level,h.wide]
  apply le_of_mul_le_mul_right _ (show 0 < k by omega)
  calc
    _ ≤ 2^130*(2*k^3*(128*k^2*(2*k*D)))*H*k := by
      unfold D at *
      gcongr
    _ = 2^139*(D*k^7)*H := by ring
    _ ≤ _ := Nat.mul_le_mul_right H (Nat.mul_le_mul_left _ he)
    _ = H^4*2^140 := by ring
    _ ≤ H^4*k := Nat.mul_le_mul_left _ (by have := h.big;omega)

variable {f : ℕ → ℕ}

theorem local_bound (h : Setup N H (J*H) k Z)
    (he : J*H ≤ 8*(order (J*H))^2*(enters (J*H)).card)
    (hf : Select f H N) (q M : ℕ) :
    (piece f N H J k q).card*H ≤ expense (J*H) H k M * H +
      factor (J*H)*(Asymmetric.hits (J*H) (q*(J*H)) M).card := by
  have hp := h.basic
  have hy : 0 < J*H := by omega
  have hj := Nat.pos_of_mul_pos_right hy
  have hu : 2*(J*H) ≤ N := by have := h.hi;omega
  by_cases hs : ∀ i ∈ colors k, (mono f N H J k q i).card ≤ tax (J*H) (allowance H k) M
  · have ht := (pieces f N H J k q).trans (sum_le_card_nsmul _ _ _ hs)
    rw [smul_eq_mul,colors_card] at ht
    exact (Nat.mul_le_mul_right H ht).trans (Nat.le_add_right ..)
  push Not at hs
  obtain ⟨i,hi,ht⟩ := hs
  rw [← translated_card hf hj] at ht
  have hc : Chosen (translated f N H J k q i) (J*H) (q*(J*H)) :=
    fun x hx => selected hf hj (by omega) hu q _ (translated_sub hx)
  have hh := clean_limit hy (by rw [h.level];exact h.rank) he hc (Nat.succ_pos _ : 0 < allowance H k)
    (translated_sparse hf hj hi) ht
  exact ((Nat.mul_le_mul_right H ((card_le_card piece_sub).trans (batch_le hj))).trans hh).trans
    (Nat.le_add_left ..)

end
end A239428.Thin

namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

variable {f : ℕ → ℕ}

theorem cost_kept (h : Setup N H (J*H) k Z)
    (he : J*H ≤ 8*(order (J*H))^2*(enters (J*H)).card)
    (hf : Select f H N) (hm : M ≤ k)
    (hn : X ≤ N) (hx : 2*N+3*(J*H) ≤ 3*X) :
    2^130*(kept f N H (J*H) k).card*H ≤
      3*N + 2^132*factor (J*H)*(goodTotals X M).card := by
  have hp := h.basic
  have hy : 0 < J*H := by omega
  have hj := Nat.pos_of_mul_pos_right hy
  have ht := sum_le_sum (s:=groups N (J*H)) fun q _ => local_bound h he hf q M
  rw [← sum_mul,← piece_sum hf (by have := h.hi;omega) hj (by omega),sum_add_distrib,sum_const,
    smul_eq_mul,← mul_sum] at ht
  have hw := Nat.mul_le_mul_left (factor (J*H)) (sum_hits (M:=M) hy hn hx)
  have hg := group_count (show J*H ≤ N by omega)
  have ha := Nat.mul_le_mul_left (groups N (J*H)).card (h.afford hm)
  linarith only [ht,hw,hg,ha]

theorem cases_grid (h : Setup N H (J*H) k Z)
    (he : J*H ≤ 8*(order (J*H))^2*(enters (J*H)).card)
    (hf : Select f H N) (hm : M ≤ k)
    (hn : X ≤ N) (hx : 2*N+3*(J*H) ≤ 3*X)
    (hc : 2*N ≤ 2^124*(H*(cells N H 0).card)) :
    X ≤ 2^132*factor (J*H)*(goodTotals X M).card ∨
    N ≤ 2^124*H*(tall f N H k).card := by
  have hw := h.waste_cost
  have ha := cost_kept h he hf hm hn hx
  by_cases ht : N ≤ 2^124*H*(tall f N H k).card
  · exact Or.inr ht
  left
  linarith only [ht,hn,ha,hw,hc,Nat.mul_le_mul_right H (split_grid hf (J*H) k)]

end
end A239428.Thin

namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

variable {f : ℕ → ℕ}

def covered (f : ℕ → ℕ) (N H R t : ℕ) :=
  (cells N H 0).filter fun j => f j ≤ t ∧ t < f j+R

def scores (f : ℕ → ℕ) (N H R X M : ℕ) :=
  (Ioc 0 (3*X)).filter fun t => M ≤ (covered f N H R t).card

theorem count_windows (hf : Select f H N) (hn : 0 < N) (hx : N ≤ X) (hr : R ≤ X) :
    (cells N H 0).card*R ≤ ∑ t ∈ Ioc 0 (3*X), (covered f N H R t).card := by
  have hm : Set.MapsTo (fun p : ℕ × ℕ => f p.1 + p.2) ↑(cells N H 0 ×ˢ range R)
      ↑(Ioc 0 (3*X)) := by
    rintro ⟨j,i⟩ h
    obtain ⟨hj,hi⟩ := mem_product.mp h
    obtain ⟨ha,hb,_⟩ := enter_info hn (hf _ hj).1
    have hc := mem_range.mp hi
    apply mem_Ioc.mpr
    dsimp only at ha hb hc ⊢
    omega
  conv => lhs;rhs;rw [← card_range R]
  rw [← card_product,card_eq_sum_card_fiberwise hm]
  apply sum_le_sum
  intro t _
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨j,i⟩ h
    obtain ⟨h,he⟩ := mem_filter.mp h
    obtain ⟨hj,hi⟩ := mem_product.mp h
    have ht := mem_range.mp hi
    exact mem_filter.mpr ⟨hj,by dsimp only at he ht ⊢;omega⟩
  · rintro ⟨j,i⟩ h ⟨a,b⟩ h' he
    have ha : f j+i=t := (mem_filter.mp h).2
    have hb : f a+b=t := (mem_filter.mp h').2
    change j=a at he
    subst a
    exact Prod.ext rfl (by dsimp;omega)

theorem covered_cap (hf : Select f H N) (hr : H ≤ R) (t : ℕ) :
    (covered f N H R t).card*H ≤ 3*R := by
  conv => lhs;rhs;rw [← card_range H]
  rw [← card_product]
  apply le_trans (b:=(Ioc (t-R) (t+2*H)).card)
  · apply card_le_card_of_injOn (fun p => p.1*H+p.2)
    · rintro ⟨j,i⟩ hp
      obtain ⟨hj,hi⟩ := mem_product.mp hp
      obtain ⟨hj,hj',ht⟩ := mem_filter.mp hj
      have he := (hf _ hj).2
      have hu : 0 < j := (cells_info hj).1
      have hh : j*H=(j-1)*H+H := by rw [← Nat.succ_mul (j-1),show (j-1).succ=j by omega]
      have hc := mem_range.mp hi
      apply mem_Ioc.mpr
      dsimp only at he hj' ht hc ⊢
      omega
    · rintro ⟨j,i⟩ h₁ ⟨a,b⟩ h₂ he
      obtain ⟨ha,hb⟩ := separate (mem_range.mp (mem_product.mp h₁).2)
        (mem_range.mp (mem_product.mp h₂).2) he
      exact Prod.ext ha hb
  rw [Nat.card_Ioc]
  omega

end
end A239428.Thin

namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

variable {f : ℕ → ℕ}

theorem score_mass (hf : Select f H N) (hn : 0 < N) (hx : N ≤ X) (hr : R ≤ X)
    (hw : H ≤ R) (hu : 0 < R) (hm : 2^130*M*H ≤ R)
    (hc : X ≤ 2^124*(H*(cells N H 0).card)) :
    X ≤ 2^127*(scores f N H R X M).card := by
  have h : (cells N H 0).card*R*H ≤
      (scores f N H R X M).card*(3*R)+3*X*(M*H) := by
    apply (Nat.mul_le_mul_right _ (count_windows hf hn hx hr)).trans
    have he : 3*X=(Ioc 0 (3*X)).card := by simp
    rw [sum_mul]
    conv => rhs;rhs;lhs;rw [he]
    rw [← smul_eq_mul (Ioc 0 (3*X)).card,← sum_const,
      ← smul_eq_mul (scores f N H R X M).card,← sum_const,scores,sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro t _
    split
    · exact (covered_cap hf hw t).trans (Nat.le_add_right ..)
    · rename_i ht
      rw [zero_add]
      exact Nat.mul_le_mul_right _ (le_of_not_ge ht)
  apply le_of_mul_le_mul_right _ hu
  linarith only [h,Nat.mul_le_mul_right R hc,Nat.mul_le_mul_right X hm,Nat.zero_le (X*R)]

theorem lift_window (hf : Select f H N) (hn : 0 < N) (hx : 2*N ≤ X)
    (hx' : 0 < X) (ha : x ∈ long X R) (t : ℕ) :
    (covered f N H R t).card ≤ a (x+t) := by
  obtain ⟨hp,_,hg,_⟩ := enter_info hx' (mem_sdiff.mp ha).1
  apply card_le_card_of_injOn f
  · intro j hj
    obtain ⟨hj,hl,hu⟩ := mem_filter.mp hj
    obtain ⟨h₁,h₂,h₃,_⟩ := enter_info hn (hf j hj).1
    refine mem_filter.mpr ⟨mem_Icc.mpr (by omega),h₃,?_⟩
    rwa [show x+t-f j = x+(t-f j) by omega,stays hx' ha _ (by omega)]
  exact fun _ hi _ hj => hf.inj (mem_filter.mp hi).1 (mem_filter.mp hj).1

theorem push_scores {g : ℕ → ℕ} {W : ℕ} (hf : Select f W n)
    (hg : Select g H N) (hn : 0 < n) (hu : 2*n ≤ N) (hx : X ≤ N)
    (hv : 2*N+3*H ≤ 3*X) (hh : 0 < H) :
    (tall g N H k).card*(scores f n W (k^3) H M).card ≤
      (goodTotals X M).card*5 := by
  rw [← card_product]
  conv => rhs;rhs;rw [← card_range 5]
  rw [← card_product]
  apply card_le_card_of_injOn (fun p => (g p.1+p.2,(g p.1+p.2)/H+1-p.1))
  · rintro ⟨j,t⟩ h
    obtain ⟨hj,ht⟩ := mem_product.mp h
    obtain ⟨hj,hl⟩ := mem_filter.mp hj
    obtain ⟨ht,hm⟩ := mem_filter.mp ht
    have hs := hm.trans (lift_window hf hn hu (by omega) hl _)
    have he := mem_Ioc.mp ht
    have hd := (hg _ hj).2.2
    obtain ⟨ha,hb,_⟩ := enter_info (by omega) (hg _ hj).1
    dsimp only at he hd ha hb hs
    have h₀ : (g j+t)/H < j+4 := (Nat.div_lt_iff_lt_mul hh).mpr (by rw [add_mul];omega)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr (by dsimp;omega),hs⟩,
      mem_range.mpr (by dsimp;omega)⟩
  · rintro ⟨j,t⟩ h ⟨i,u⟩ h' he
    have ha : (j-1)*H < g j := (hg _ (mem_filter.mp (mem_product.mp h).1).1).2.1
    have hb : (i-1)*H < g i := (hg _ (mem_filter.mp (mem_product.mp h').1).1).2.1
    have hl : j-1 ≤ (g j+t)/H := (Nat.le_div_iff_mul_le hh).mpr (by omega)
    have hr : i-1 ≤ (g i+u)/H := (Nat.le_div_iff_mul_le hh).mpr (by omega)
    simp only [Prod.mk.injEq] at he
    have ht := he.2
    rw [he.1] at hl ht
    have : i=j := by omega
    subst i
    exact Prod.ext rfl (by dsimp;omega)

end
end A239428.Thin
