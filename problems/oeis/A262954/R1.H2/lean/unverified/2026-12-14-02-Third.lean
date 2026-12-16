import OffDiag
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

def pairsAt (n q p : ℕ) := blocked n q ×ˢ blocked n p

def agreeSet (n q p : ℕ) := (pairsAt n q p).filter fun z => z.1 ≡ z.2 [MOD q.gcd p]

def projectTwo (q p t : ℕ) := (t%q,t%p)

theorem project_mem (hq : 0<q) (hp : 0<p) (ht : t₀ ∈ blocked n (q.lcm p)) :
    projectTwo q p t₀ ∈ agreeSet n q p := by
  have hx : t₀%q ≡ t₀ [MOD q] := Nat.mod_mod ..
  have hy : t₀%p ≡ t₀ [MOD p] := Nat.mod_mod ..
  have hr := (mem_filter.mp ht).2
  exact mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),
      ((hx.pow 4).mul_left _).trans (hr.of_dvd (Nat.dvd_lcm_left ..))⟩,
     mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),
      ((hy.pow 4).mul_left _).trans (hr.of_dvd (Nat.dvd_lcm_right ..))⟩⟩,
    (hx.of_dvd (Nat.gcd_dvd_left ..)).trans (hy.symm.of_dvd (Nat.gcd_dvd_right ..))⟩

theorem project_inj (n q p : ℕ) : Set.InjOn (projectTwo q p) (blocked n (q.lcm p)) := by
  intro x hx y hy he
  have h₁ : x ≡ y [MOD q] := (Prod.mk.inj he).1
  have h₂ : x ≡ y [MOD p] := (Prod.mk.inj he).2
  exact (Nat.mod_lcm h₁ h₂).eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hx).1)
    (mem_range.mp (mem_filter.mp hy).1)

theorem project_image (hq : 0<q) (hp : 0<p) (n : ℕ) :
    (blocked n (q.lcm p)).image (projectTwo q p) = agreeSet n q p := by
  apply Subset.antisymm
  · exact image_subset_iff.mpr fun t ht => project_mem hq hp ht
  rintro ⟨x,y⟩ h
  obtain ⟨h,hxy⟩ := mem_filter.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp h
  let t := Nat.chineseRemainder' (show x≡y [MOD q.gcd p] from hxy)
  have hu := Nat.chineseRemainder'_lt_lcm hxy hq.ne' hp.ne'
  refine mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_range.mpr hu,Nat.mod_lcm
    (((t.property.1.pow 4).mul_left _).trans (mem_filter.mp hx).2)
    (((t.property.2.pow 4).mul_left _).trans (mem_filter.mp hy).2)⟩,?_⟩
  exact Prod.ext (Eq.trans (show (t:ℕ)%q=x%q from t.property.1) (Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hx).1)))
    (Eq.trans (show (t:ℕ)%p=y%p from t.property.2) (Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hy).1)))

theorem agree_card (hq : 0<q) (hp : 0<p) (n : ℕ) :
    (agreeSet n q p).card=(blocked n (q.lcm p)).card := by
  rw [← project_image hq hp,card_image_of_injOn (project_inj ..)]

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

def joined (q b p a : ℕ) := q.lcm p/q*b + q.lcm p/p*a

def doublePhase (q b p a : ℕ) (z : ℕ × ℕ) :=
  conj (psi q (b*z.1)) * conj (psi p (a*z.2))

theorem psi_inflate (hd : 0<D) (hq : q∣D) (b x : ℕ) :
    psi D ((D/q*b)*x) = psi q (b*(x%q)) := by
  have hp := Nat.pos_of_dvd_of_pos hq hd
  have ht : x%q ≡ x [MOD q] := Nat.mod_mod ..
  rw [psi_eq hp (ht.mul_left b),mul_assoc]
  have hv := psi_cancel (Nat.div_pos (Nat.le_of_dvd hd hq) hp) (d:=q) (b*x)
  rwa [Nat.div_mul_cancel hq] at hv

theorem phase_project (hq : 0<q) (hp : 0<p) (b a x : ℕ) :
    doublePhase q b p a (projectTwo q p x) = conj (psi (q.lcm p) (joined q b p a*x)) := by
  have h := Nat.lcm_pos hq hp
  rw [joined,add_mul,psi_add,psi_inflate h (Nat.dvd_lcm_left ..),
    psi_inflate h (Nat.dvd_lcm_right ..),map_mul]
  rfl

theorem agree_phase (hq : 0<q) (hp : 0<p) (n b a : ℕ) :
    ∑ z ∈ agreeSet n q p, doublePhase q b p a z =
      ∑ x ∈ blocked n (q.lcm p),conj (psi (q.lcm p) (joined q b p a*x)) := by
  rw [← project_image hq hp,sum_image (project_inj ..)]
  exact sum_congr rfl fun x _ => phase_project hq hp b a x

theorem double_avg (n q b p a : ℕ) :
    rootAmp n q b * rootAmp n p a =
    (∑ z ∈ pairsAt n q p, doublePhase q b p a z) / (pairsAt n q p).card := by
  rw [rootAmp,rootAmp,rootAvg,rootAvg,div_mul_div_comm,sum_mul_sum,
    pairsAt,card_product,Nat.cast_mul,sum_product]
  rfl

theorem all_agree (hq : 0<q) (hp : 0<p) (he : agreeSet n q p = pairsAt n q p) (b a : ℕ) :
    rootAmp n q b * rootAmp n p a = rootAmp n (q.lcm p) (joined q b p a) := by
  rw [double_avg,← he,agree_phase hq hp,agree_card hq hp]
  rfl

def remPhase (n q b p a : ℕ) :=
   (∑ z ∈ pairsAt n q p \ agreeSet n q p, doublePhase q b p a z) / (pairsAt n q p).card

def agreeFrac (n q p : ℕ) : ℝ := ((blocked n (q.lcm p)).card:ℝ)/(pairsAt n q p).card

theorem double_split (hq : 0<q) (hp : 0<p) (n b a : ℕ) :
    rootAmp n q b * rootAmp n p a = remPhase n q b p a +
      (agreeFrac n q p:ℂ)*rootAmp n (q.lcm p) (joined q b p a) := by
  have h : agreeSet n q p ⊆ pairsAt n q p := filter_subset ..
  rw [double_avg,← sum_sdiff h,add_div,remPhase,agree_phase hq hp,
     rootAmp,rootAvg,agreeFrac,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast]
  by_cases he : (blocked n (q.lcm p)) = ∅
  · simp [he]
  have hc : ((blocked n (q.lcm p)).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr he))
  rw [div_mul_div_comm,mul_comm ((blocked n (q.lcm p)).card : ℂ),mul_div_mul_right _ _ hc]

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

theorem root_divides (hl : l∣q) (hm : l∣8*n+1) (hs : Squarefree l) (hx : x∈blocked n q) :
    l∣x := by
  have h₈ : l.Coprime 8 := (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by
    by_contra! ha
    have := (show 2∣l by omega).trans hm
    omega))).pow_right 3
  have hv := ((mem_filter.mp hx).2.dvd_iff hl).mpr hm
  exact (hs.dvd_pow_iff_dvd (by decide : 4≠0)).mp (h₈.dvd_of_dvd_mul_left hv)

theorem agree_of_dvd (hm : q.gcd p ∣ 8*n+1) (hs : Squarefree (q.gcd p)) :
    agreeSet n q p = pairsAt n q p := by
  apply filter_true_of_mem
  intro z hz
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  exact (Nat.modEq_zero_iff_dvd.mpr (root_divides (Nat.gcd_dvd_left ..) hm hs hx)).trans
    (Nat.modEq_zero_iff_dvd.mpr (root_divides (Nat.gcd_dvd_right ..) hm hs hy)).symm

theorem singular_pair (hs : shallow n D) (hq : 0<q) (hp : 0<p) (hl : q≤D)
    (hb : q.Coprime b) (ha : a≤p) (hu : rootAmp n q b≠0) (hm : q.gcd p ∣ 8*n+1) :
    rootAmp n q b * conj (rootAmp n p a) =
    rootAmp n (q.lcm p) (joined q b p (p-a)) := by
  have hh := (active_squarefree hs hq hl hb hu).squarefree_of_dvd
    (Nat.dvd_gcd (Nat.gcd_dvd_left ..) hm)
  rw [rootAmp_conj hp ha,all_agree hq hp (agree_of_dvd hm hh)]

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

def rotations (p l : ℕ) := (range p).filter fun r => r^4 ≡ 1 [MOD p] ∧ r ≡ 1 [MOD l]

theorem root_unit (hd : e∣p) (hc : e.Coprime (8*n+1)) (hy : y∈blocked n p) :
    e.Coprime (8*y^4) := by
  have ht := (mem_filter.mp hy).2.of_dvd hd
  apply Nat.coprime_of_dvd
  intro v hv he h
  exact hv.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd he ((ht.dvd_iff he).mp h))

theorem root_unit' (hd : e∣p) (hc : e.Coprime (8*n+1)) (hy : y∈blocked n p) :
    e.Coprime y :=
  (root_unit hd hc hy).of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self y (by decide)) 8)

theorem solve_mul (he : 0<e) (hc : e.Coprime y) (x : ℕ) : ∃ r, r*y ≡ x [MOD e] := by
  haveI : NeZero e := ⟨he.ne'⟩
  refine ⟨((x:ZMod e)*(y:ZMod e)⁻¹).val,?_⟩
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,ZMod.natCast_zmod_val,mul_assoc,
    mul_comm _ (y:ZMod e),ZMod.coe_mul_inv_eq_one y hc.symm,mul_one]

theorem rotation_power (hd : e∣p) (hc : e.Coprime (8*n+1)) (hy : y∈blocked n p)
    (hx : x∈blocked n p) (hr : r*y ≡ x [MOD e]) : r^4 ≡ 1 [MOD e] := by
  apply Nat.ModEq.cancel_left_of_coprime (root_unit hd hc hy).gcd_eq_one
  rw [mul_one,mul_assoc,mul_comm (y^4),← mul_pow]
  exact ((hr.pow 4).mul_left _).trans (((mem_filter.mp hx).2.of_dvd hd).trans
    ((mem_filter.mp hy).2.of_dvd hd).symm)

theorem rotate_mem (hp : 0<p) (hr : r∈rotations p l) (hy : y∈blocked n p) :
    r*y%p ∈ blocked n p := by
  have hm : r*y%p ≡ r*y [MOD p] := Nat.mod_mod ..
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp), ((hm.pow 4).mul_left _).trans ?_⟩
  rw [mul_pow]
  have he := (mem_filter.mp hr).2.1.mul_right (y^4)
  rw [one_mul] at he
  exact (he.mul_left _).trans (mem_filter.mp hy).2

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

theorem rotate_inj (he : p=l*e) (hc : e.Coprime (8*n+1)) (hl : l∣8*n+1)
    (hy : y∈blocked n p) : Set.InjOn (fun r => r*y%p) (rotations p l) := by
  intro r hr s hs h
  have hd : e∣p := by rw [he]; exact dvd_mul_left ..
  have h₁ : r ≡ s [MOD l] := (mem_filter.mp hr).2.2.trans (mem_filter.mp hs).2.2.symm
  have h₂ := Nat.ModEq.cancel_right_of_coprime (root_unit' hd hc hy).gcd_eq_one
    ((show r*y ≡ s*y [MOD p] from h).of_dvd hd)
  have h₃ := (Nat.modEq_and_modEq_iff_modEq_mul (hc.of_dvd_right hl).symm).mp ⟨h₁,h₂⟩
  rw [← he] at h₃
  exact h₃.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hr).1)
    (mem_range.mp (mem_filter.mp hs).1)

theorem rotate_image (hp : 0<p) (he : p=l*e) (hc : e.Coprime (8*n+1)) (hl : l∣8*n+1)
    (hs : Squarefree l) (hy : y∈blocked n p) :
    (rotations p l).image (fun r => r*y%p) = blocked n p := by
  apply Subset.antisymm (image_subset_iff.mpr fun r hr => rotate_mem hp hr hy)
  intro x hx
  have hd : e∣p := by rw [he]; exact dvd_mul_left ..
  have hb : l∣p := by rw [he]; exact dvd_mul_right ..
  have h₀ := Nat.pos_of_dvd_of_pos hd hp
  have h₁ := Nat.pos_of_dvd_of_pos hb hp
  have h₂ := (hc.of_dvd_right hl).symm
  obtain ⟨k,hk⟩ := solve_mul h₀ (root_unit' hd hc hy) x
  let r := Nat.chineseRemainder h₂ 1 k
  have hr : (r:ℕ)<p := by rw [he]; exact Nat.chineseRemainder_lt_mul h₂ _ _ h₁.ne' h₀.ne'
  have hm : (r:ℕ)^4 ≡ 1 [MOD p] := by
    rw [he,← Nat.modEq_and_modEq_iff_modEq_mul h₂]
    exact ⟨by simpa using r.property.1.pow 4,
      (r.property.2.pow 4).trans (rotation_power hd hc hy hx hk)⟩
  have hv : (r:ℕ)*y ≡ x [MOD p] := by
    rw [he,← Nat.modEq_and_modEq_iff_modEq_mul h₂]
    exact ⟨(Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (root_divides hb hl hs hy) _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (root_divides hb hl hs hx)).symm,
      (r.property.2.mul_right _).trans hk⟩
  exact mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_range.mpr hr,hm,r.property.1⟩,
    Eq.trans (show (r:ℕ)*y%p=x%p from hv) (Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hx).1))⟩

def orbit (n p : ℕ) := rotations p (p.gcd (8*n+1))

theorem orbit_bij (hw : shallow n D) (hd : p≤D) (ho : p%2=1)
    (hs : Squarefree (p.gcd (8*n+1))) (hy : y∈blocked n p) :
    (orbit n p).image (fun r => r*y%p) = blocked n p ∧
    Set.InjOn (fun r => r*y%p) (orbit n p) := by
  obtain ⟨e,he⟩ := Nat.gcd_dvd_left p (8*n+1)
  have hc := gcd_rest hw hd ho (mem_filter.mp hy).2 he rfl
  exact ⟨rotate_image (by omega) he hc (Nat.gcd_dvd_right ..) hs hy,
    rotate_inj he hc (Nat.gcd_dvd_right ..) hy⟩

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

theorem orbit_card (hw : shallow n D) (hd : p≤D) (ho : p%2=1)
    (hs : Squarefree (p.gcd (8*n+1))) (hy : y∈blocked n p) :
    (orbit n p).card = (blocked n p).card := by
  obtain ⟨he,hi⟩ := orbit_bij hw hd ho hs hy
  exact (card_image_of_injOn hi).symm.trans (congrArg card he)

theorem orbit_sum (hw : shallow n D) (hd : p≤D) (ho : p%2=1)
    (hs : Squarefree (p.gcd (8*n+1))) (hy : y∈blocked n p) (a : ℕ) :
    ∑ r ∈ orbit n p, conj (psi p (a*r*y)) =
    (orbit n p).card * rootAmp n p a := by
  obtain ⟨he,hi⟩ := orbit_bij hw hd ho hs hy
  have hc : ((blocked n p).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_ne_zero.mpr ⟨y,hy⟩)
  rw [orbit_card hw hd ho hs hy,rootAmp,rootAvg,mul_div_cancel₀ _ hc,← he,sum_image hi]
  apply sum_congr rfl
  intro r _
  rw [mul_assoc]
  exact congrArg (starRingEnd ℂ) (psi_eq (by omega : 0<p)
    ((show r*y%p ≡ r*y [MOD p] from Nat.mod_mod ..).symm.mul_left a))

theorem reduce_root (hd : g∣q) (hg : 0<g) (hx : x∈blocked n q) :
    x%g ∈ blocked n g := by
  have hm : x%g ≡ x [MOD g] := Nat.mod_mod ..
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hg),
    ((hm.pow 4).mul_left _).trans ((mem_filter.mp hx).2.of_dvd hd)⟩

def matchesAt (g x y : ℕ) : ℂ := if x ≡ y [MOD g] then 1 else 0

theorem matches_repeats (g x : ℕ) : Wide.repeats g (matchesAt g x) := by
  intro y z h
  simp only [matchesAt]
  exact if_congr ⟨fun ha => ha.trans h,fun ha => ha.trans h.symm⟩ rfl rfl

theorem matches_unit (hd : g∣q) (hg : 0<g) (hx : x∈blocked n q) :
    ∑ y ∈ blocked n g, matchesAt g x y = 1 := by
  rw [sum_eq_single_of_mem (x%g) (reduce_root hd hg hx)]
  · exact if_pos (show x ≡ x%g [MOD g] from (Nat.mod_mod ..).symm)
  intro y hy h
  exact if_neg fun hxy => h ((Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hy).1)).symm.trans
    (show x%g=y%g from hxy).symm)

theorem matches_lift (hw : shallow n D) (hd : p≤D) (ho : p%2=1)
    (hg : g∣p) (hq : g∣q) (hx : x∈blocked n q) :
    ∑ y ∈ blocked n p, matchesAt g x y =
    ((blocked n p).card:ℂ) / (blocked n g).card := by
  have h₀ := Nat.pos_of_dvd_of_pos hg (by omega : 0<p)
  obtain ⟨k,rfl⟩ := hg
  rw [Wide.lift_induction hw h₀ hd (odd_dvd ho (dvd_mul_left k g)) (matches_repeats g x),
    rootAvg,matches_unit hq h₀ hx,← mul_div_assoc,mul_one]

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

theorem first_marginal (hw : shallow n D) (hd : p≤D) (ho : p%2=1) (q : ℕ)
    (f : ℕ → ℂ) :
    ∑ z ∈ agreeSet n q p, f z.1 =
    (∑ x ∈ blocked n q, f x) * (((blocked n p).card:ℂ) / (blocked n (q.gcd p)).card) := by
  rw [agreeSet,pairsAt,sum_filter,sum_product,sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [← matches_lift hw hd ho (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..) hx,mul_sum]
  simp [matchesAt]

theorem agree_card_mul (hw : shallow n D) (hd : p≤D) (ho : p%2=1) (q : ℕ) :
    ((agreeSet n q p).card:ℂ) = (blocked n q).card *
      (((blocked n p).card:ℂ) / (blocked n (q.gcd p)).card) := by
  simpa using first_marginal hw hd ho q (fun _ => 1)

theorem agree_ne (hw : shallow n D) (hd : p≤D) (ho : p%2=1)
    (hy : y∈blocked n p) (hx : x∈blocked n q) : ((agreeSet n q p).card:ℂ) ≠ 0 := by
  have hg := reduce_root (Nat.gcd_dvd_right q p) (Nat.gcd_pos_of_pos_right _ (by omega)) hy
  rw [agree_card_mul hw hd ho]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (card_ne_zero.mpr ⟨x,hx⟩))
    (div_ne_zero (Nat.cast_ne_zero.mpr (card_ne_zero.mpr ⟨y,hy⟩))
      (Nat.cast_ne_zero.mpr (card_ne_zero.mpr ⟨_,hg⟩)))

theorem first_weight (hw : shallow n D) (hd : p≤D) (ho : p%2=1)
    (hx : x∈blocked n q) (b : ℕ) :
    ∑ z ∈ agreeSet n q p, conj (psi q (b*z.1)) =
      (agreeSet n q p).card * rootAmp n q b := by
  have hc : ((blocked n q).card:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_ne_zero.mpr ⟨x,hx⟩)
  rw [first_marginal hw hd ho q (fun x => conj (psi q (b*x))),agree_card_mul hw hd ho,
    rootAmp,rootAvg,mul_comm ((blocked n q).card:ℂ),mul_assoc,mul_div_cancel₀ _ hc,mul_comm]

theorem rotate_phase_sum (hw : shallow n D) (hd : p≤D) (ho : p%2=1)
    (hs : Squarefree (p.gcd (8*n+1))) (hx : x∈blocked n q) (a b : ℕ) :
    ∑ r ∈ orbit n p, ∑ z ∈ agreeSet n q p, doublePhase q b p (a*r) z =
    (agreeSet n q p).card * rootAmp n q b * ((orbit n p).card * rootAmp n p a) := by
  rw [sum_comm,← first_weight hw hd ho hx,sum_mul]
  apply sum_congr rfl
  intro z hz
  have hy := (mem_product.mp (mem_filter.mp hz).1).2
  rw [← orbit_sum hw hd ho hs hy,mul_sum]
  rfl

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

theorem rotated_avg (hw : shallow n D) (hd : p≤D) (ho : p%2=1)
    (hs : Squarefree (p.gcd (8*n+1))) (hq : 0<q) (hy : y∈blocked n p)
    (hx : x∈blocked n q) (b a : ℕ) :
    rootAmp n q b * rootAmp n p a =
     (∑ r ∈ orbit n p, rootAmp n (q.lcm p) (joined q b p (a*r))) / (orbit n p).card := by
  have hp : 0<p := by omega
  have h₁ := agree_ne hw hd ho hy hx
  have h₂ : ((orbit n p).card:ℂ) ≠ 0 := by
    rw [orbit_card hw hd ho hs hy]
    exact Nat.cast_ne_zero.mpr (card_ne_zero.mpr ⟨y,hy⟩)
  have hj (r : ℕ) : rootAmp n (q.lcm p) (joined q b p (a*r)) =
      (∑ z ∈ agreeSet n q p,doublePhase q b p (a*r) z) / (agreeSet n q p).card := by
    rw [agree_phase hq hp,agree_card hq hp]
    rfl
  simp only [hj,← sum_div]
  rw [rotate_phase_sum hw hd ho hs hx]
  field_simp

theorem active_nonempty (ha : rootAmp n q b ≠ 0) : (blocked n q).Nonempty := by
  by_contra! h
  simp [rootAmp,rootAvg,h] at ha

def jointAmp (n q b p a : ℕ) :=
   (∑ r ∈ orbit n p, rootAmp n (q.lcm p) (joined q b p ((p-a)*r))) / (orbit n p).card

theorem shared_avg (hw : shallow n D) (hd : p≤D) (ho : p%2=1)
    (hq : 0<q) (ha : a≤p) (hc : p.Coprime a)
    (hv : rootAmp n q b ≠ 0) (hu : rootAmp n p a ≠ 0) :
    rootAmp n q b * conj (rootAmp n p a) = jointAmp n q b p a := by
  have hp : 0<p := by omega
  obtain ⟨y,hy⟩ := active_nonempty hu
  obtain ⟨x,hx⟩ := active_nonempty hv
  rw [rootAmp_conj hp ha]
  exact rotated_avg hw hd ho (active_squarefree hw hp hd hc hu) hq hy hx _ _

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

def chip (W : ℕ) (t : ℝ) (x q b : ℕ) : ℂ :=
    if b ∈ band q W ∧ freq ⟨q,b⟩≤t then conj (psi q (b*x)) else 0

theorem bmod_short (hb : b<q) :
    (b:ℤ).bmod q = if 2*b<q then (b:ℤ) else (b:ℤ)-q := by
  rw [Int.bmod_def,Int.emod_eq_of_lt (by omega) (by omega)]
  split_ifs <;> omega

theorem freq_scale (hk : 0<k) (hb : b<q) :
    freq ⟨k*q,k*b⟩ = freq ⟨q,b⟩ := by
  change (↑((↑(k*b):ℤ).bmod (k*q)):ℝ)/↑(k*q) = (↑((b:ℤ).bmod q):ℝ)/q
  rw [bmod_short (Nat.mul_lt_mul_of_pos_left hb hk),bmod_short hb,
    mul_left_comm]
  simp only [Nat.mul_lt_mul_left hk]
  split <;> push_cast <;> field_simp

theorem chip_scale (W : ℕ) (t : ℝ) (x : ℕ) (k : ℕ) (hk : 0<k) (q b : ℕ) :
    chip W t x (k*q) (k*b) = chip W t x q b := by
  unfold chip
  by_cases hb : b<q
  · rw [freq_scale hk hb,mul_assoc,psi_cancel hk]
    simp only [Wide.band_iff (Nat.mul_lt_mul_of_pos_left hb hk),Wide.band_iff hb,
      ← Nat.mul_sub,Nat.mul_min_mul_left,mul_left_comm W k,mul_left_comm 2 k,
      Nat.mul_lt_mul_left hk,mul_ne_zero_iff,and_iff_right hk.ne']
  have h₁ : b ∉ band q W := fun h => hb (mem_range.mp (mem_erase.mp (mem_filter.mp h).1).2)
  have h₂ : k*b ∉ band (k*q) W := fun h => hb ((Nat.mul_lt_mul_left hk).mp
    (mem_range.mp (mem_erase.mp (mem_filter.mp h).1).2))
  simp only [h₁,h₂,false_and,if_false]

def chipAll (W : ℕ) (t : ℝ) (x q : ℕ) := ∑ b ∈ range q, chip W t x q b
def chipRed (W : ℕ) (t : ℝ) (x q : ℕ) := ∑ b ∈ red q, chip W t x q b

theorem chip_divs (W : ℕ) (t : ℝ) (x : ℕ) (q : ℕ) (hq : 0<q) :
    ∑ e ∈ q.divisors, chipRed W t x e = chipAll W t x q :=
  denom_sum hq _ (chip_scale W t x)

theorem chip_mobius (hq : 0<q) (W : ℕ) (t : ℝ) (x : ℕ) :
    ‖chipRed W t x q‖ ≤ ∑ p ∈ q.divisorsAntidiagonal, ‖chipAll W t x p.2‖ := by
  rw [← ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp (chip_divs W t x) q hq]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro p _
  rw [_root_.norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [Complex.norm_intCast]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=p.1))

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

theorem slice_ico {f : ℕ → ℝ}
    (hm : ∀ i ∈ Ico a b, ∀ j ∈ Ico a b, i≤j → f i≤f j) (t : ℝ) :
    ∃ c, (Ico a b).filter (fun i => f i≤t) = Ico a c := by
  let S := (Ico a b).filter (fun i => f i≤t)
  rcases S.eq_empty_or_nonempty with h|h
  · exact ⟨a,by rw [Ico_self]; exact h⟩
  have hz := mem_filter.mp (S.max'_mem h)
  refine ⟨S.max' h+1,Subset.antisymm ?_ ?_⟩
  · intro i hi
    exact mem_Ico.mpr ⟨(mem_Ico.mp (mem_filter.mp hi).1).1,Nat.lt_succ_of_le (S.le_max' i hi)⟩
  intro i hi
  obtain ⟨hi,hl⟩ := mem_Ico.mp hi
  have hx := mem_Ico.mpr ⟨hi,lt_of_le_of_lt (Nat.le_of_lt_succ hl) (mem_Ico.mp hz.1).2⟩
  exact mem_filter.mpr ⟨hx,(hm _ hx _ hz.1 (Nat.le_of_lt_succ hl)).trans hz.2⟩

theorem freq_mono (hi : i<q) (hj : j<q) (he : 2*i<q ↔ 2*j<q) (hl : i≤j) :
    freq ⟨q,i⟩ ≤ freq ⟨q,j⟩ := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Int.cast_le.mpr
  change (i:ℤ).bmod q ≤ (j:ℤ).bmod q
  rw [bmod_short hi,bmod_short hj]
  split_ifs <;> omega

theorem chip_intervals (q W : ℕ) (t : ℝ) :
    (∃ a b, (firstBand q W).filter (fun h => freq ⟨q,h⟩≤t) = Ico a b) ∧
    (∃ a b, (lastBand q W).filter (fun h => freq ⟨q,h⟩≤t) = Ico a b) := by
  unfold firstBand lastBand
  constructor
  · refine ⟨_,slice_ico ?_ _⟩
    intro i hi j hj hl
    rw [mem_Ico] at hi hj
    exact freq_mono (by omega) (by omega) (by omega) hl
  · refine ⟨_,slice_ico ?_ _⟩
    intro i hi j hj hl
    rw [mem_Ico] at hi hj
    exact freq_mono (by omega) (by omega) (by omega) hl

def selectBand (q W : ℕ) (t : ℝ) := (band q W).filter (fun h => freq ⟨q,h⟩≤t)

theorem chip_expand (q W x : ℕ) (t : ℝ) :
    chipAll W t x q = ∑ h ∈ selectBand q W t, Wave.e (((0:ℝ)-x)*(h/(q:ℝ))) := by
  have he : (range q).filter (fun b => b∈band q W ∧ freq ⟨q,b⟩≤t)=selectBand q W t := by
    ext b
    rw [selectBand,mem_filter,mem_filter,and_iff_right_of_imp]
    exact fun h => (mem_erase.mp (mem_filter.mp h.1).1).2
  unfold chipAll chip
  rw [← sum_filter,he]
  apply sum_congr rfl
  intro h _
  simpa [chord] using Wide.chord_exponential q h 0 x

theorem chip_cap_dist (hq : 0<q) (hw : 0<W) (t : ℝ) (x : ℕ) :
    ‖chipAll W t x q‖ * dist q 0 x ≤ 2*q := by
  obtain ⟨⟨a,b,h₁⟩,⟨c,d,h₂⟩⟩ := chip_intervals q W t
  have hh := (band_disjoint q W).mono (filter_subset (fun h => freq ⟨q,h⟩≤t) _)
    (filter_subset (fun h => freq ⟨q,h⟩≤t) _)
  rw [chip_expand,selectBand,band_union hq hw,filter_union,sum_union hh,h₁,h₂]
  apply (mul_le_mul_of_nonneg_right (norm_add_le ..) (Nat.cast_nonneg _)).trans
  rw [add_mul,two_mul]
  simpa only [Nat.cast_zero] using add_le_add (arc_bound hq 0 x a b) (arc_bound hq 0 x c d)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

theorem chip_cap (hq : 0<q) (hw : 0<W) (t : ℝ) (x : ℕ) :
    ‖chipAll W t x q‖ ≤ q*kernelCap W q 0 x := by
  have h₁ : ‖chipAll W t x q‖ ≤ q*(4/(W:ℝ)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm (q:ℝ)]
    apply le_trans _ (show ((band q W).card:ℝ)*W ≤ 4*q by exact_mod_cast band_size hw q)
    rw [chip_expand]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    apply (norm_sum_le _ _).trans
    simpa using (Nat.cast_le (α:=ℝ)).mpr (card_le_card
      (show selectBand q W t ⊆ band q W from filter_subset ..))
  unfold kernelCap
  split
  · exact h₁
  next h =>
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
    refine le_min h₁ ?_
    have : 0<(dist q 0 x:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    rw [← mul_div_assoc,le_div_iff₀ this,mul_comm (q:ℝ)]
    exact chip_cap_dist hq hw t x

theorem chip_mod (hq : 0<q) (W x : ℕ) (t : ℝ) :
    chipAll W t x q = chipAll W t (x%q) q := by
  have hx : x%q ≡ x [MOD q] := Nat.mod_mod ..
  unfold chipAll chip
  refine sum_congr rfl fun b _ => ?_
  rw [psi_eq hq (hx.mul_left b)]

def nearCost (n W q : ℕ) := ∑ x ∈ blocked n q, kernelCap W q 0 x

theorem nearCost_nn (n W q : ℕ) : 0≤nearCost n W q := sum_nonneg fun _ _ => cap_nn ..

theorem chip_all_cost (he : e∣q) (hq : 0<q) (hw : 0<W) (hx : x ∈ blocked n q) (t : ℝ) :
    ‖chipAll W t x e‖ ≤ e*nearCost n W e := by
  have h := Nat.pos_of_dvd_of_pos he hq
  rw [chip_mod h]
  exact (chip_cap h hw t _).trans (mul_le_mul_of_nonneg_left
    (single_le_sum (f:=fun a => kernelCap W e 0 a) (fun _ _ => cap_nn ..)
      (reduce_root he h hx)) (Nat.cast_nonneg _))

def blockCost (n W q : ℕ) :=
    ∑ p ∈ q.divisorsAntidiagonal, nearCost n W p.2 / p.1

theorem blockCost_nn (n W q : ℕ) : 0≤blockCost n W q :=
  sum_nonneg fun _ _ => div_nonneg (nearCost_nn ..) (Nat.cast_nonneg _)

theorem chip_red_cost (hq : 0<q) (hw : 0<W) (hx : x ∈ blocked n q) (t : ℝ) :
    ‖chipRed W t x q‖ ≤ q*blockCost n W q := by
  apply (chip_mobius hq W t x).trans
  unfold blockCost
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have h₁ := (Nat.mem_divisorsAntidiagonal.mp hp).1
  have h₂ : p.2∣q := by rw [← h₁];exact dvd_mul_left ..
  apply (chip_all_cost h₂ hq hw hx t).trans
  have h₃ : 0<p.1 := Nat.pos_of_dvd_of_pos (h₁ ▸ dvd_mul_right p.1 p.2) hq
  rw [← h₁,Nat.cast_mul]
  exact le_of_eq (by field_simp)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

def slice (q W : ℕ) (t : ℝ) := (layerSet q W).filter fun b => freq ⟨q,b⟩≤t

def groupB (n D W : ℕ) (t : ℝ) (q : ℕ) := ∑ b ∈ slice q W t, atom n D 0 1 ⟨q,b⟩

theorem sweep_group (n D W : ℕ) (t : ℝ) :
    sweep n D W 0 1 t = ∑ q ∈ roughSet 2 D, groupB n D W t q := by
  rw [sweep,tones,sum_filter,sum_sigma]
  apply sum_congr rfl
  intro q _
  simp only [groupB,slice,layerSet,sum_filter]

theorem chip_red_eq (q W x : ℕ) (t : ℝ) :
    chipRed W t x q = ∑ b ∈ slice q W t, conj (psi q (b*x)) := by
  unfold chipRed chip slice layerSet
  rw [← sum_filter,filter_filter]

theorem group_avg (n D W q : ℕ) (t : ℝ) :
    groupB n D W t q = (cyl n D q 0 1:ℂ) * rootAvg n q (fun x => chipRed W t x q) := by
  simp only [groupB,atom,rootAmp,rootAvg,chip_red_eq]
  rw [← mul_sum,← sum_div,sum_comm]

theorem chip_avg_cost (hq : 0<q) (hw : 0<W) (n : ℕ) (t : ℝ) :
    ‖rootAvg n q (fun x => chipRed W t x q)‖ ≤ q*blockCost n W q := by
  have h := mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (blockCost_nn n W q)
  rcases (blocked n q).eq_empty_or_nonempty with he|he
  · simpa [rootAvg,he] using h
  rw [rootAvg,norm_div,Complex.norm_natCast,div_le_iff₀
    (show 0<((blocked n q).card:ℝ) by exact_mod_cast card_pos.mpr he)]
  apply (norm_sum_le ..).trans
  apply (sum_le_sum (fun x hx => chip_red_cost hq hw hx t)).trans
  rw [sum_const,nsmul_eq_mul,mul_comm]

theorem group_active (hs : shallow n D) (hq : q∈roughSet 2 D)
    (hh : groupB n D W t q ≠ 0) :
    Squarefree (q.gcd (8*n+1)) := by
  obtain ⟨b,hb,hv⟩ := exists_ne_zero_of_sum_ne_zero hh
  have hu : rootAmp n q b ≠ 0 := fun h => hv (by simp [atom,h])
  exact active_squarefree hs (odd_mem.mp hq).1 (odd_mem.mp hq).2.1
    (mem_red.mp (mem_filter.mp (mem_filter.mp hb).1).1).2 hu

theorem group_cost (hs : shallow n D) (hw : 0<W) (hq : q∈roughSet 2 D) (t : ℝ) :
    ‖groupB n D W t q‖ ≤ logPrice n D * LogBound.tau q^3 * blockCost n W q := by
  have hp := (odd_mem.mp hq).1
  by_cases h : groupB n D W t q = 0
  · rw [h,norm_zero]
    exact mul_nonneg (mul_nonneg (logPrice_nn ..) (pow_nonneg (tau_pos _) _)) (blockCost_nn ..)
  have ha := group_active hs hq h
  rw [group_avg,_root_.norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (chip_avg_cost hp hw n t) (abs_nonneg _)).trans
  rw [← mul_assoc,mul_comm _ (q:ℝ)]
  exact mul_le_mul_of_nonneg_right (cyl_log hs hp ha) (blockCost_nn ..)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

def TauCap (n D : ℕ) (u : ℝ) := 1≤u ∧ ∀ m ≤ 8*n+1+8*D^4+D, LogBound.tau m ≤ u

theorem TauCap.nn (ht : TauCap n D u) : 0≤u := zero_le_one.trans ht.1

theorem TauCap.small (ht : TauCap n D u) (hd : d≤D) : LogBound.tau d≤u :=
  ht.2 _ (by omega)

theorem TauCap.at_gap (ht : TauCap n D u) (hx : x≤D) : LogBound.tau (gap n x)≤u := by
  apply ht.2
  have := Nat.pow_le_pow_left hx 4
  unfold gap
  omega

theorem TauCap.sparse (ht : TauCap n D u) (hs : shallow n D) (hl : g≤D)
    (ho : g%2=1) (hg : Squarefree (g.gcd (8*n+1))) :
    ((blocked n g).card:ℝ) ≤ u^2 := by
  rcases (blocked n g).eq_empty_or_nonempty with h | ⟨x,hx⟩
  · rw [h,card_empty,Nat.cast_zero];exact sq_nonneg _
  let l := g.gcd (8*n+1)
  have hv : l∣8*n+1 := Nat.gcd_dvd_right ..
  have hd : l∣g := Nat.gcd_dvd_left ..
  obtain ⟨e,he⟩ := (show l∣g from hd)
  have hc := gcd_rest hs hl ho (mem_filter.mp hx).2 he rfl
  have hm : e∣g := by rw [he];exact dvd_mul_left ..
  have hp : 0<g := by omega
  have h₀ := Nat.pos_of_dvd_of_pos hd hp
  have h₁ := Nat.pos_of_dvd_of_pos hm hp
  have hk : (blocked n l).card ≤ 1 := by
    have hb := sparse_singular h₀ hv (dvd_refl l) hg
    exact (mul_le_mul_iff_right₀ h₀).mp (by simpa using hb)
  apply le_trans _ (pow_le_pow_left₀ (tau_pos e) (ht.small ((Nat.le_of_dvd hp hm).trans hl)) 2)
  rw [he,blocked_mul h₀ h₁ (hc.of_dvd_right hv).symm,LogBound.tau]
  exact_mod_cast (Nat.mul_le_mul_right _ hk).trans (by
    rw [one_mul]; exact clean_roots (odd_dvd ho hm) hc)

def closeRoots (n d L : ℕ) := (blocked n d).filter fun a => dist d 0 a<L

theorem lift_zero (ha : a∈blocked n d) : 8*(lift d 0 a).natAbs^4 ≡ 8*n+1 [MOD d] := by
  apply Nat.ModEq.trans _ (mem_filter.mp ha).2
  apply Int.natCast_modEq_iff.mp
  push_cast
  rw [show 4=2*2 from rfl,pow_mul,sq_abs,← pow_mul]
  exact ((lift_mod d 0 a).pow 4).mul_left _

theorem close_count (hd : 0<d) (hl : d≤D) (n L : ℕ) :
    (closeRoots n d L).card ≤ 2*(rootsOn (range (min L D)) n d).card := by
  let f (a : ℕ) := (decide (0≤lift d 0 a), (lift d 0 a).natAbs)
  have he : (closeRoots n d L).card ≤
      ((univ : Finset Bool) ×ˢ rootsOn (range (min L D)) n d).card := by
    apply card_le_card_of_injOn f
    · intro a ha
      obtain ⟨hh,hv⟩ := mem_filter.mp ha
      have ht := dist_half hd 0 a
      unfold dist at hv ht
      refine mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_range.mpr ?_,lift_zero hh⟩⟩
      change (lift d 0 a).natAbs < min L D
      unfold lift;omega
    intro a ha b hb eq
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj eq
    apply lift_inj (i:=0) (mem_range.mp (mem_filter.mp (mem_filter.mp ha).1).1)
      (mem_range.mp (mem_filter.mp (mem_filter.mp hb).1).1)
    simp only [decide_eq_decide] at h₁
    omega
  simpa using he

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

def dset (D g : ℕ) := (Icc 1 D).filter fun d => g∣d

theorem mem_dset : d∈dset D g ↔ 0<d ∧ d≤D ∧ g∣d := by
  rw [dset,mem_filter,mem_Icc,and_assoc]
  rfl

theorem class_bound (hg : 0<g) (n L D : ℕ) :
    ((rootsOn (range (min L D)) n g).card:ℝ) ≤
    2*(1+(L:ℝ)/g)*(blocked n g).card := by
  have h := Moment.class_total hg (show g≤g+L by omega) n
  have hu : rootsOn (range (min L D)) n g ⊆ rootsOn (range (g+L)) n g :=
    filter_subset_filter _ (range_mono (by omega))
  have ha := (Nat.mul_le_mul_left g (card_le_card hu)).trans h
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<g by positivity)
  rw [show (g:ℝ)*(2*(1+(L:ℝ)/g)*(blocked n g).card) =
    2*(g+L:ℝ)*(blocked n g).card by field_simp]
  exact_mod_cast ha

theorem roots_limit (ht : TauCap n D u) (g L : ℕ) :
    (∑ d∈dset D g, ((rootsOn (range (min L D)) n d).card:ℝ)) ≤
    ((rootsOn (range (min L D)) n g).card:ℝ)*u := by
  unfold rootsOn
  simp_rw [← sum_boole]
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro x hx
  have hs : {d ∈ dset D g | 8*x^4 ≡ 8*n+1 [MOD d]} ⊆ (gap n x).divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨gap_dvd.mpr (mem_filter.mp hd).2,(gap_pos ..).ne'⟩
  split
  · rw [one_mul,sum_boole]
    exact (Nat.cast_le.mpr (card_le_card hs)).trans (ht.at_gap (by
      have := mem_range.mp hx; omega))
  next h =>
    rw [zero_mul]
    exact le_of_eq (sum_eq_zero fun d hd => if_neg fun he =>
      h (he.of_dvd (mem_dset.mp hd).2.2))

def howClose (n D g L : ℕ) := ∑ d∈dset D g, ((closeRoots n d L).card:ℝ)

theorem howClose_le (ht : TauCap n D u) (hg : 0<g) (L : ℕ) :
    howClose n D g L ≤ 4*u*(blocked n g).card*(1+(L:ℝ)/g) := by
  unfold howClose
  have hm (d) (hd : d∈dset D g) :
      ((closeRoots n d L).card:ℝ) ≤ 2*(rootsOn (range (min L D)) n d).card :=
    by exact_mod_cast close_count (mem_dset.mp hd).1 (mem_dset.mp hd).2.1 n L
  apply (sum_le_sum hm).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left ((roots_limit ht g L).trans
    (mul_le_mul_of_nonneg_right (class_bound hg n L D) ht.nn)) (by norm_num : (0:ℝ)≤2)).trans
  exact le_of_eq (by ring)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

def collectNear (n D g W L : ℕ) := ∑ d∈dset D g,
  ∑ a ∈ closeRoots n d L, kernelCap W d 0 a

theorem collectNear_start (hw : 0<W) (n D g : ℕ) :
    collectNear n D g W W ≤ 4/(W:ℝ)*howClose n D g W := by
  rw [collectNear,howClose,mul_sum]
  refine sum_le_sum fun d hd => ?_
  apply (sum_le_sum (s:=closeRoots n d W) (fun a _ =>
    kernelCap_all (mem_dset.mp hd).1 hw 0 a)).trans
  rw [sum_const,nsmul_eq_mul,mul_comm]

theorem collectNear_next (hw : 0<W) (hl : 0<L) (n D g : ℕ) :
    collectNear n D g W (2*L) ≤ collectNear n D g W L + 2/(L:ℝ)*howClose n D g (2*L) := by
  rw [collectNear,collectNear,howClose,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  have hs : closeRoots n d L ⊆ closeRoots n d (2*L) :=
    fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,lt_of_lt_of_le (mem_filter.mp ha).2 (by omega)⟩
  rw [← sum_sdiff hs,add_comm]
  refine add_le_add le_rfl ?_
  have he := sum_le_sum (s:=closeRoots n d (2*L) \ closeRoots n d L)
    (f:=fun a => kernelCap W d 0 a) (g:=fun _ => 2/(L:ℝ)) (fun a ha => by
      obtain ⟨h,hn⟩ := mem_sdiff.mp ha
      exact kernelCap_dist (mem_dset.mp hd).1 hw (le_of_not_gt fun hh =>
        hn (mem_filter.mpr ⟨(mem_filter.mp h).1,hh⟩)) hl)
  rw [sum_const,nsmul_eq_mul,mul_comm _ (2/(L:ℝ))] at he
  exact he.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sdiff_subset)) (by positivity))

theorem collectNear_bound (hw : 0<W) (hg : 0<g) (ht : TauCap n D u) (k : ℕ) :
    collectNear n D g W (2^k*W) ≤ 16*u*(blocked n g).card *
      (2/W + ((k:ℝ)+1)/g - 1/(↑(2^k*W:ℕ):ℝ)) := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul]
    apply (collectNear_start hw ..).trans
    apply (mul_le_mul_of_nonneg_left (howClose_le ht hg W) (by positivity : (0:ℝ)≤4/W)).trans_eq
    push_cast;field_simp;ring
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    have hp : 0<2^k*W := by positivity
    apply (collectNear_next hw hp ..).trans
    apply (add_le_add ih (mul_le_mul_of_nonneg_left (howClose_le ht hg (2*(2^k*W)))
      (by positivity : (0:ℝ)≤2/↑(2^k*W:ℕ)))).trans_eq
    push_cast;field_simp;ring

theorem nearCost_sum (hw : 0<W) (hg : 0<g) (ht : TauCap n D u) (hk : D<2^k*W) :
    ∑ d∈dset D g, nearCost n W d ≤ 16*u*(blocked n g).card * (2/W + ((k:ℝ)+1)/g) := by
  have he : ∑ d∈dset D g, nearCost n W d = collectNear n D g W (2^k*W) := by
    refine sum_congr rfl fun d hd => ?_
    have hq := mem_dset.mp hd
    rw [nearCost,closeRoots,filter_true_of_mem]
    intro a _
    have := dist_half hq.1 0 a
    omega
  rw [he]
  have := ht.nn
  exact (collectNear_bound hw hg ht k).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

theorem dset_har (hg : 0<g) (D : ℕ) :
    ∑ k∈dset D g, 1/(k:ℝ) ≤ har D / g := by
  have ha := Uniform.avg_multiples hg 1 D
  simp only [ite_div,zero_div,← sum_filter,Uniform.harm_eq,← Mesh.har_eq] at ha
  rw [dset,ha,div_mul_eq_mul_div,one_mul]
  exact div_le_div_of_nonneg_right (har_mono (Nat.div_le_self ..)) (by positivity)

def dshape (D g : ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ) :=
  g.divisors.sigma fun j => dset D j ×ˢ dset D (g/j)

def place (g : ℕ) (p : ℕ × ℕ) : (Σ _ : ℕ, ℕ × ℕ) := ⟨g.gcd p.1,p⟩

theorem place_mem (hg : 0<g) (hq : q∈dset D g) {p : ℕ × ℕ}
    (hp : p∈q.divisorsAntidiagonal) :
    place g p ∈ (dshape D g).filter (fun z => z.2.1*z.2.2=q) := by
  obtain ⟨hp,_⟩ := Nat.mem_divisorsAntidiagonal.mp hp
  obtain ⟨h₀,h₁,h₂⟩ := mem_dset.mp hq
  have ha : p.1∣q := hp ▸ dvd_mul_right ..
  have hb : p.2∣q := hp ▸ dvd_mul_left ..
  refine mem_filter.mpr ⟨mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hg.ne'⟩,
    mem_product.mpr ⟨mem_dset.mpr ⟨Nat.pos_of_dvd_of_pos ha h₀,(Nat.le_of_dvd h₀ ha).trans h₁,
      Nat.gcd_dvd_right ..⟩,mem_dset.mpr ⟨Nat.pos_of_dvd_of_pos hb h₀,
      (Nat.le_of_dvd h₀ hb).trans h₁,reduced_div hg (by change g∣p.1*p.2; rwa [hp])⟩⟩⟩,hp⟩

theorem split_blockCost (hg : 0<g) (n W D : ℕ) :
    ∑ q∈dset D g, blockCost n W q ≤ ∑ j∈g.divisors,
    (∑ i∈dset D j, 1/(i:ℝ)) * ∑ e∈dset D (g/j), nearCost n W e := by
  let F (z : Σ _ : ℕ, ℕ × ℕ) := nearCost n W z.2.2 / z.2.1
  let G (z : Σ _ : ℕ, ℕ × ℕ) := z.2.1*z.2.2
  have hn (z) : 0≤F z := div_nonneg (nearCost_nn ..) (by positivity)
  have he : (∑ j∈g.divisors, (∑ i∈dset D j, 1/(i:ℝ)) *
      ∑ e∈dset D (g/j), nearCost n W e) = ∑ z∈dshape D g,F z := by
    rw [dshape,sum_sigma]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_product,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun e _ => by simp [F,div_eq_mul_inv,mul_comm]
  rw [he]
  have hh : ∑ q∈dset D g, ∑ z∈dshape D g with G z=q,F z ≤ ∑ z∈dshape D g,F z := by
    rw [sum_fiberwise_eq_sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => hn _)
  apply le_trans _ hh
  refine sum_le_sum fun q hq => ?_
  have hi : Set.InjOn (place g) q.divisorsAntidiagonal := fun a _ b _ h =>
    congrArg (fun z : Σ _ : ℕ, ℕ × ℕ => z.2) h
  have hu : q.divisorsAntidiagonal.image (place g) ⊆ (dshape D g).filter (fun z => G z=q) :=
    image_subset_iff.mpr fun p hp => place_mem hg hq hp
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=F) hu (fun _ _ _ => hn _))
  rw [sum_image hi]
  exact le_rfl

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

theorem sqdiv (hg : Squarefree (g.gcd (8*n+1))) (hd : d∣g) :
    Squarefree (d.gcd (8*n+1)) :=
  hg.squarefree_of_dvd (Nat.dvd_gcd ((Nat.gcd_dvd_left ..).trans hd) (Nat.gcd_dvd_right ..))

theorem nearCost_part (hw : 0<W) (ht : TauCap n D u) (hs : shallow n D)
    (hk : D<2^k*W) (hl : g≤D) (ho : g%2=1)
    (hg : Squarefree (g.gcd (8*n+1))) (hj : j∈g.divisors) :
    (∑ i∈dset D j, 1/(i:ℝ)) * (∑ e∈dset D (g/j), nearCost n W e) ≤
      16*har D*u^3 * (2/W+((k:ℝ)+1)/g) := by
  have hd := (Nat.mem_divisors.mp hj).1
  have hp : 0<g := by omega
  have h₀ := Nat.pos_of_dvd_of_pos hd hp
  have h₁ : g/j ∣ g := Nat.div_dvd_of_dvd hd
  have h₂ := Nat.pos_of_dvd_of_pos h₁ hp
  have h₃ := ht.sparse hs ((Nat.le_of_dvd hp h₁).trans hl) (odd_dvd ho h₁) (sqdiv hg h₁)
  have hu := ht.nn
  have hh : 0≤har D := by rw [Mesh.har_eq];exact sum_nonneg fun _ _ => by positivity
  apply (mul_le_mul (dset_har h₀ D) ((nearCost_sum hw h₂ ht hk).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ (by positivity : (0:ℝ)≤16*u))
      (by positivity))) (sum_nonneg fun _ _ => nearCost_nn ..) (by positivity)).trans
  have he : (j:ℝ)*(↑(g/j:ℕ):ℝ) = g := by exact_mod_cast Nat.mul_div_cancel' hd
  calc
    _ = 16*har D*u^3 * (2/W/j+((k:ℝ)+1)/g) := by rw [← he];field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left
        (div_le_self (by positivity) (by exact_mod_cast h₀)) _) (by positivity)

theorem common_blockCost (hw : 0<W) (ht : TauCap n D u) (hs : shallow n D)
    (hk : D<2^k*W) (hl : g≤D) (ho : g%2=1)
    (hg : Squarefree (g.gcd (8*n+1))) :
    ∑ q∈dset D g, blockCost n W q ≤
      16*har D*u^4 * (2/W+((k:ℝ)+1)/g) := by
  apply (split_blockCost (by omega : 0<g) n W D).trans
  apply (sum_le_sum (fun j hj => nearCost_part hw ht hs hk hl ho hg hj)).trans
  rw [sum_const,nsmul_eq_mul]
  have hu := ht.nn
  have hh : 0≤har D := by rw [Mesh.har_eq];exact sum_nonneg fun _ _ => by positivity
  apply (mul_le_mul_of_nonneg_right (ht.small hl) (by positivity)).trans
  exact le_of_eq (by ring)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

variable {G : ℕ}

def commonFee (n D k : ℕ) (u : ℝ) := 16*logPrice n D*har D*u^7*(k+3)

theorem har_nn (D : ℕ) : 0 ≤ har D := by
  rw [Mesh.har_eq]; exact sum_nonneg fun _ _ => by positivity

theorem commonFee_nn (ht : TauCap n D u) (k : ℕ) : 0≤commonFee n D k u := by
  have := ht.nn
  have := har_nn D
  have := logPrice_nn n D
  unfold commonFee; positivity

theorem group_sum_common (ht : TauCap n D u) (hs : shallow n D)
    (hk : D<2^k*W) (hG : 0<G) (hw : G≤W) (hg : G≤g) (t : ℝ) :
    (∑ q∈roughSet 2 D with g∣q, ‖groupB n D W t q‖) ≤ commonFee n D k u / G := by
  have h₀ := hG.trans_le hw
  have h₁ := hG.trans_le hg
  have hu := ht.nn
  have hp := logPrice_nn n D
  have hh := har_nn D
  by_cases h : ∀ q ∈ (roughSet 2 D).filter (fun q => g∣q), groupB n D W t q = 0
  · rw [sum_eq_zero (fun q hq => norm_eq_zero.mpr (h q hq))]
    exact div_nonneg (commonFee_nn ht _) (Nat.cast_nonneg _)
  push Not at h
  obtain ⟨q,hq,hv⟩ := h
  obtain ⟨hr,hd⟩ := mem_filter.mp hq
  obtain ⟨ha,hl,ho⟩ := odd_mem.mp hr
  have he := common_blockCost h₀ ht hs hk ((Nat.le_of_dvd ha hd).trans hl)
    (odd_dvd ho hd) (sqdiv (group_active hs hr hv) hd)
  have hsub : (roughSet 2 D).filter (fun q => g∣q) ⊆ dset D g := by
    intro p h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    exact mem_dset.mpr ⟨(odd_mem.mp h).1,(odd_mem.mp h).2.1,h'⟩
  have hsum := (sum_le_sum_of_subset_of_nonneg (f:=blockCost n W) hsub
    (fun _ _ _ => blockCost_nn ..)).trans he
  apply le_trans (b:=logPrice n D * u^3 * ∑ p∈roughSet 2 D with g∣p,blockCost n W p)
  · rw [mul_sum]
    refine sum_le_sum fun p h => ?_
    have hm := (mem_filter.mp h).1
    exact (group_cost hs h₀ hm t).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tau_pos p)
        (ht.small (odd_mem.mp hm).2.1) _) hp) (blockCost_nn ..))
  apply (mul_le_mul_of_nonneg_left hsum (by positivity : (0:ℝ)≤logPrice n D*u^3)).trans
  have hfrac : 2/(W:ℝ)+((k:ℝ)+1)/g ≤ 2/(G:ℝ)+((k:ℝ)+1)/G := by gcongr
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfrac (by positivity))
    (by positivity)).trans
  exact le_of_eq (by unfold commonFee;ring)

theorem group_sum_all (ht : TauCap n D u) (hs : shallow n D)
    (hk : D<2^k*W) (hw : 0<W) (t : ℝ) :
    (∑ q∈roughSet 2 D, ‖groupB n D W t q‖) ≤ commonFee n D k u := by
  simpa using group_sum_common ht hs hk (G:=1) (g:=1) (by decide) hw le_rfl t

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

variable {G : ℕ}

theorem row_mass (ht : TauCap n D u) (hs : shallow n D)
    (hk : D<2^k*W) (hG : 0<G) (hw : G≤W) (hq : q∈roughSet 2 D) (t : ℝ) :
    (∑ p∈roughSet 2 D with G≤q.gcd p, ‖groupB n D W t p‖) ≤
    u*(commonFee n D k u / G) := by
  let A := q.divisors.filter fun g => G≤g
  let f (p) := ‖groupB n D W t p‖
  have hh (p) (_ : p∈roughSet 2 D) (hv : G≤q.gcd p) :
      f p ≤ ∑ g∈A, if g∣p then f p else 0 := by
    have hd : q.gcd p∈A := mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.gcd_dvd_left ..,(odd_mem.mp hq).1.ne'⟩,hv⟩
    apply le_trans _ (single_le_sum (f:=fun g => if g∣p then f p else 0)
      (fun g _ => by unfold f;split <;> positivity) hd)
    rw [if_pos (Nat.gcd_dvd_right ..)]
  apply le_trans (b:=∑ p∈roughSet 2 D, ∑ g∈A, if g∣p then f p else 0)
  · rw [sum_filter]
    apply sum_le_sum
    intro p hp
    split
    · exact hh p hp ‹_›
    exact sum_nonneg fun g _ => by unfold f;split <;> positivity
  rw [sum_comm]
  apply le_trans (b:=∑ _g∈A,commonFee n D k u / G)
  · refine sum_le_sum fun g hg => ?_
    rw [← sum_filter]
    exact group_sum_common ht hs hk hG hw (mem_filter.mp hg).2 t
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (commonFee_nn ht _) (Nat.cast_nonneg _))
  exact (Nat.cast_le.mpr (card_le_card (show A ⊆ q.divisors from filter_subset ..))).trans
    (ht.small (odd_mem.mp hq).2.1)

def sharedMass (n D W G : ℕ) (t : ℝ) :=
    ∑ q∈roughSet 2 D, ∑ p∈roughSet 2 D with G≤q.gcd p,
      ‖groupB n D W t q‖ * ‖groupB n D W t p‖

theorem shared_mass (ht : TauCap n D u) (hs : shallow n D)
    (hk : D<2^k*W) (hG : 0<G) (hw : G≤W) (t : ℝ) :
    sharedMass n D W G t ≤ u*commonFee n D k u^2 / G := by
  have hh := commonFee_nn ht k
  have hu := ht.nn
  apply le_trans (b:= (∑ q∈roughSet 2 D, ‖groupB n D W t q‖) * (u*(commonFee n D k u / G)))
  · rw [sharedMass,sum_mul]
    apply sum_le_sum
    intro q hq
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (row_mass ht hs hk hG hw hq t) (norm_nonneg _)
  apply (mul_le_mul_of_nonneg_right (group_sum_all ht hs hk (hG.trans_le hw) t)
    (by positivity : 0≤u*(commonFee n D k u/G))).trans
  exact le_of_eq (by ring)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

theorem half_tax (hr : 64≤r) (hl : 2*r≤w) (hb : w=rankBits n) :
    Mesh.tax r ≤ 2^bits n := by
  have h : r≤2^r := Nat.lt_two_pow_self.le
  apply (Nat.pow_le_pow_left (Nat.pow_le_pow_left h r) (2^r)).trans
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have h₁ : r*r≤2^(r-1) := by
    rw [← sq]; exact (Nat.le_mul_of_pos_left _ (by decide : 0<2^30)).trans (square_floor hr)
  rw [← mul_assoc]
  apply (Nat.mul_le_mul_right (2^r) h₁).trans
  rw [← pow_add]
  apply le_trans _ (show 2^(w-1)≤bits n by rw [hb,rankBits,Nat.add_sub_cancel]; exact Nat.pow_log_le_self _ (Nat.succ_pos _).ne')
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem power_limit (g : LargeAt n w) (hd : D≤2*spanT n) :
    8*n+1+8*D^4+D ≤ 2^(3*bits n) := by
  have hl := g.linear
  have hw := g.wide
  have ha := hd.trans (top_half n)
  have h₁ : 8*D^4 ≤ 2^(3*bits n-2) := by
    apply (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left ha 4)).trans
    rw [← pow_mul,show (8:ℕ)=2^3 by decide,← pow_add,endB]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ := (Majority.precision n).trans
    (Nat.pow_le_pow_right (by decide) (by omega : bits n≤3*bits n-2))
  have h₃ := ha.trans (Nat.pow_le_pow_right (by decide)
    (show endB (bits n)≤3*bits n-2 by unfold endB;omega))
  have h₄ : 2^(3*bits n-2)*4=2^(3*bits n) := by
    rw [show (4:ℕ)=2^2 by decide,← pow_add,Nat.sub_add_cancel (by omega)]
  omega

def capExp (b w : ℕ) := (4*b)/(w/2)+1

theorem LargeAt.cap_tau (g : LargeAt n w) (hb : w=rankBits n) (hw : 128≤w)
    (hd : D≤2*spanT n) : TauCap n D (2^(capExp (bits n) w)) := by
  refine ⟨one_le_pow₀ (by norm_num),fun m hm => ?_⟩
  suffices m.divisors.card ≤ 2^capExp (bits n) w by unfold LogBound.tau;exact_mod_cast this
  have hr : 0<w/2 := by omega
  apply (Nat.pow_le_pow_iff_left hr.ne').mp
  apply (Mesh.tau_bound hr m).trans
  apply (Nat.mul_le_mul (half_tax (r:=w/2) (by omega) (by omega) hb)
    (hm.trans (power_limit g hd))).trans
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [show bits n+3*bits n=4*bits n by omega,mul_comm _ (w/2),capExp]
  exact (Nat.lt_mul_div_succ _ hr).le

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

theorem LargeAt.fee_scale (g : LargeAt n w) (hd : D≤2*spanT n) (s : ℕ) :
    commonFee n D (bits n+2) (2^s) ≤ 2^(32*w+7*s) := by
  have hw := g.wide
  have hb := g.high
  have hp : 0<2^w := by positivity
  have hr : rev (8*n+1) ≤ (2:ℝ)^(w+6) := by
    apply (rev_bound n).trans
    have he : 4*Nat.log 2 (bits n)+54 ≤ 2^(w+6) := by
      rw [pow_add]; have := Nat.log_le_self 2 (bits n);omega
    exact_mod_cast he
  have hh : har D ≤ (2:ℝ)^(w+2) := by
    apply ((har_mono (hd.trans g.top)).trans (har_pow _)).trans
    have he : bits n+1+1≤2^(w+2) := by rw [pow_add];omega
    exact_mod_cast he
  have hk : (↑(bits n+2:ℕ):ℝ)+3 ≤ (2:ℝ)^(w+3) := by
    have he : bits n+2+3≤2^(w+3) := by rw [pow_add];omega
    exact_mod_cast he
  have h₀ := rev_nn (8*n+1)
  have h₁ := har_nn D
  unfold commonFee logPrice
  apply le_trans (b:=16*((2^(w+6):ℝ)^14*(2^(w+2))^4)*2^(w+2)*(2^s)^7*2^(w+3))
  · gcongr
  rw [show (16:ℝ)=2^4 by norm_num,← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add,
    ← pow_add,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

def smallG (b w : ℕ) := 2^(128*w+15*capExp b w)

theorem smallG_pos (b w : ℕ) : 0<smallG b w := by unfold smallG;positivity

theorem LargeAt.smallG_le (g : LargeAt n w) (hw : 512≤w) :
    2*smallG (bits n) w ≤ windowAt n w := by
  have h := g.linear
  have hs : capExp (bits n) w ≤ 4*bits n/256+1 := by
    unfold capExp
    exact Nat.add_le_add_right (Nat.div_le_div_left (by omega) (by decide)) _
  apply le_trans _ g.width_min
  rw [smallG,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem LargeAt.room (g : LargeAt n w) (hd : D≤2*spanT n) :
    D<2^(bits n+2)*windowAt n w := by
  have h : 0<windowAt n w := (by positivity : 0<2^(bits n/4-4*w)).trans_le g.width_min
  exact (hd.trans g.top).trans_lt ((Nat.pow_lt_pow_right (by decide : 1<2)
    (show bits n+1<bits n+2 by omega)).trans_le (Nat.le_mul_of_pos_right _ h))

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

variable {G : ℕ}

theorem shared_limit (g : LargeAt n w) (hw : 512≤w) (hb : w=rankBits n)
    (hd : D≤2*spanT n) (hs : shallow n D) (t : ℝ) :
    sharedMass n D (windowAt n w) (smallG (bits n) w) t ≤ marginAt w^2 := by
  have h := g.cap_tau hb (by omega) hd
  have h₀ := g.smallG_le hw
  have h₁ := smallG_pos (bits n) w
  apply (shared_mass h hs (g.room hd) h₁ (by omega) t).trans
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (commonFee_nn h _) (g.fee_scale hd _) 2) (by positivity)) (Nat.cast_nonneg _)).trans
  apply le_trans _ (pow_le_pow_left₀ (by positivity) (margin_min g.wide) 2)
  rw [smallG,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_mul,← pow_mul,
    ← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

def pairRe (n D W : ℕ) (t : ℝ) (q p : ℕ) :=
    (groupB n D W t q * conj (groupB n D W t p)).re

def smallCorr (n D W G : ℕ) (t : ℝ) :=
    ∑ q∈roughSet 2 D, ∑ p∈roughSet 2 D with q.gcd p<G, pairRe n D W t q p

theorem sweep_square (n D W : ℕ) (t : ℝ) :
    ‖sweep n D W 0 1 t‖^2 =
    ∑ q∈roughSet 2 D, ∑ p∈roughSet 2 D, pairRe n D W t q p := by
  rw [sweep_group,← Complex.normSq_eq_norm_sq]
  conv_lhs => rw [← Complex.ofReal_re (Complex.normSq _),← Complex.mul_conj,
    map_sum,sum_mul_sum,Complex.re_sum]
  exact sum_congr rfl fun q _ => Complex.re_sum ..

theorem sweep_split (n D W G : ℕ) (t : ℝ) :
    ‖sweep n D W 0 1 t‖^2 ≤ smallCorr n D W G t + sharedMass n D W G t := by
  rw [sweep_square,smallCorr,sharedMass,← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  rw [← sum_filter_add_sum_filter_not _ (fun p => q.gcd p<G)]
  simp only [not_lt]
  refine add_le_add le_rfl (sum_le_sum fun p _ => ?_)
  rw [pairRe]
  exact (Complex.re_le_norm _).trans_eq (by rw [_root_.norm_mul,RCLike.norm_conj])

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

variable {G : ℕ}

theorem slice_large (hb : b∈slice q W t) : W<2*q := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp (mem_filter.mp hb).1
  have hh := (mem_red.mp h₁).1
  obtain ⟨ha,hl⟩ := (Wide.band_iff hh).mp h₂
  exact (Nat.le_mul_of_pos_right W (show 0 < min b (q-b) by omega)).trans_lt hl

theorem pair_distinct (hw : 2*G≤W) (hg : q.gcd p<G) (hb : b∈slice q W t) : q≠p := by
  intro h
  subst p
  rw [Nat.gcd_self] at hg
  have := slice_large hb
  omega

def coupled (n w : ℕ) :=
  ∃ d ∈ transition (spanT n), ∃ z ∈ tones d (windowAt n w),
    3*marginAt w^2 < smallCorr n d (windowAt n w) (smallG (bits n) w) (freq z)

theorem small_required (g : LargeAt n w) (hw : 512≤w) (he : w=rankBits n)
    (hs : shallow n (2*spanT n)) (hb : burst n (64*w) (scaleUp w)) : coupled n w := by
  obtain ⟨d,hd,z,hz,ht⟩ := hb
  refine ⟨d,hd,z,hz,?_⟩
  have hl := (mem_Icc.mp hd).2
  have hu : 0 < marginAt w := (by positivity : (0:ℝ)<1/2^(22*w)).trans_le (margin_min g.wide)
  have ha : 2*marginAt w < ‖sweep n d (windowAt n w) 0 1 (freq z)‖ := by
    rw [marginAt,mul_div_cancel₀ _ (by norm_num)]
    exact ht
  have h₁ := pow_lt_pow_left₀ ha (by positivity) (by decide : 2≠0)
  have h₂ := shared_limit g hw he hl (fun p hp h => hs p hp (h.trans hl)) (freq z)
  have h₃ := sweep_split n d (windowAt n w) (smallG (bits n) w) (freq z)
  linarith only [h₁,h₂,h₃]

theorem coupled_of (hc : candidate n) (hw : 512≤rankBits n) :
    n∈flaggedAll (bits n) (rankBits n) ∨
    (n∈strong (bits n) (rankBits n) ∧ coupled n (rankBits n)) := by
  have hu : 64≤rankBits n := by omega
  have hj : joint n (rankBits n) := hc.2.2.2.2 hu
  unfold joint at hj
  refine hj.imp_right fun h => And.intro h.2 ?_
  exact small_required (make_large hu) hw rfl hc.2.2.1 h.1

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

theorem divide_support (hg : 0<g) (P : ℕ) :
    ∃ d e, g=d*e ∧ e.Coprime P ∧ ∀ a : ℕ, a.Coprime P → a.Coprime d := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    by_cases he : g=1
    · exact ⟨1,1,by omega,by simp,fun a _ => by simp⟩
    obtain ⟨p,hp,k,hk⟩ := Nat.exists_prime_and_dvd he
    have hm : 0<k := Nat.pos_of_dvd_of_pos (show k∣g by rw [hk];exact dvd_mul_left ..) hg
    have hl : k<g := hk ▸ lt_mul_of_one_lt_left hm hp.one_lt
    obtain ⟨d,e,hde,hc,hd⟩ := ih k hl hm
    by_cases hh : p∣P
    · exact ⟨p*d,e,by rw [hk,hde,mul_assoc],hc,fun a ha =>
        (ha.of_dvd_right hh).mul_right (hd a ha)⟩
    exact ⟨d,p*e,by rw [hk,hde,mul_left_comm],(hp.coprime_iff_not_dvd.mpr hh).mul_left hc,hd⟩

theorem rotate_part (hg : 0<g) (hc : Q.Coprime P) (hr : r^4 ≡ 1 [MOD g*P]) :
    ∃ v : ℕ, v^4 ≡ 1 [MOD g*Q*P] ∧ v ≡ 1 [MOD Q] ∧ v*r ≡ 1 [MOD P] := by
  obtain ⟨d,e,he,hm,hd⟩ := divide_support hg P
  have hh : (e*Q).Coprime (d*P) := (hd _ (hm.mul_left hc)).mul_right (hm.mul_left hc)
  let v := Nat.chineseRemainder hh 1 (r^3)
  have h₁ := v.property.1
  have h₂ := v.property.2
  have ht : d*P ∣ g*P := mul_dvd_mul ⟨e,he⟩ (dvd_refl _)
  have hv : (v:ℕ)*r ≡ 1 [MOD d*P] := by
    apply (h₂.mul_right r).trans
    exact hr.of_dvd ht
  refine ⟨v,?_,h₁.of_dvd (dvd_mul_left ..),hv.of_dvd (dvd_mul_left ..)⟩
  rw [show g*Q*P=e*Q*(d*P) by rw [he];ring,← Nat.modEq_and_modEq_iff_modEq_mul hh]
  refine ⟨by simpa using h₁.pow 4,(h₂.pow 4).trans ?_⟩
  rw [show (r^3)^4=(r^4)^3 by ring]
  simpa using (hr.of_dvd ht).pow 3

theorem lcm_split (_hg : 0<g) (hc : Q.Coprime P) :
    (g*Q).lcm (g*P)=g*Q*P := by
  rw [Nat.lcm_mul_left,hc.lcm_eq_mul,mul_assoc]

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

theorem turn_image (hp : 0<p) (hr : r^4 ≡ 1 [MOD p]) (n : ℕ) :
    (blocked n p).image (fun y => r*y%p) = blocked n p ∧
    Set.InjOn (fun y => r*y%p) (blocked n p) := by
  have hi : Set.InjOn (fun y => r*y%p) (blocked n p) := by
    have hc : p.Coprime r := (Nat.coprime_of_mul_modEq_one (r^3)
      (show r*r^3 ≡ 1 [MOD p] by rwa [← pow_succ'])).symm
    intro x hx y hy h
    have he := Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
      (show r*x ≡ r*y [MOD p] from h)
    exact he.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hx).1)
      (mem_range.mp (mem_filter.mp hy).1)
  refine ⟨eq_of_subset_of_card_le (image_subset_iff.mpr ?_) (card_image_of_injOn hi).ge,hi⟩
  intro y hy
  have hm : r%p ≡ r [MOD p] := Nat.mod_mod ..
  have hu : r%p ∈ rotations p 1 := mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),
    (hm.pow 4).trans hr,Nat.modEq_one⟩
  simpa only [Nat.mod_mul_mod] using rotate_mem hp hu hy

theorem turn_amp (hp : 0<p) (hr : r^4 ≡ 1 [MOD p]) (n a : ℕ) :
    rootAmp n p (r*a) = rootAmp n p a := by
  obtain ⟨he,hi⟩ := turn_image hp hr n
  rw [rootAmp,rootAmp,rootAvg,rootAvg]
  apply congrArg (· / ((blocked n p).card:ℂ))
  conv_rhs => rw [← he,sum_image hi]
  refine sum_congr rfl fun x _ => ?_
  have hm : r*x%p ≡ r*x [MOD p] := Nat.mod_mod ..
  rw [psi_eq hp (hm.mul_left a),mul_comm r a,mul_assoc]

theorem amp_mod (hp : 0<p) (h : a ≡ b [MOD p]) (n : ℕ) :
    rootAmp n p a = rootAmp n p b := by
  unfold rootAmp rootAvg
  simp_rw [fun x => psi_eq hp (h.mul_right x)]

theorem shift_mod (hg : 0<g) (hm : 0 < m) (h : x ≡ y [MOD m]) :
    ∃ j<g, x ≡ y+j*m [MOD g*m] := by
  let z := x+(g*m-1)*y
  have he : y+z=x+g*m*y := by
    unfold z
    rw [show y+(x+(g*m-1)*y)=x+((g*m-1)+1)*y by ring,
      Nat.sub_add_cancel (Nat.mul_pos hg hm)]
  have hy : g*m*y ≡ 0 [MOD g*m] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)
  have hv : y+z ≡ x [MOD g*m] := by rw [he]; simpa using hy.add_left x
  have hd : m∣z := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply Nat.ModEq.add_left_cancel' y
    rw [add_zero]
    exact (hv.of_dvd (dvd_mul_left ..)).trans h
  obtain ⟨k,hk⟩ := hd
  refine ⟨k%g,Nat.mod_lt _ hg,hv.symm.trans ?_⟩
  rw [hk,mul_comm m k]
  exact ((show k ≡ k%g [MOD g] from (Nat.mod_mod ..).symm).mul_right' m).add_left _

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

theorem join_split (hg : 0<g) (hq : 0<Q) (hp : 0<P) (hc : Q.Coprime P)
    (b a : ℕ) : joined (g*Q) b (g*P) a = P*b+Q*a := by
  rw [joined,lcm_split hg hc,Nat.mul_div_cancel_left _ (Nat.mul_pos hg hq),
    mul_right_comm g Q P,Nat.mul_div_cancel_left _ (Nat.mul_pos hg hp)]

theorem turn_congr (hv : x ≡ 1 [MOD Q]) (hr : x*r ≡ 1 [MOD P]) (b a : ℕ) :
    x*(P*b+Q*(a*r)) ≡ P*b+Q*a [MOD Q*P] := by
  have h₁ := (hv.mul_right b).mul_right' P
  have h₂ := (hr.mul_right a).mul_left' Q
  rw [one_mul,mul_comm b P] at h₁
  rw [one_mul] at h₂
  convert h₁.add h₂ using 1
  ring

theorem turn_shift (hg : 0<g) (hq : 0<Q) (hp : 0<P) (hc : Q.Coprime P)
    (hr : r^4 ≡ 1 [MOD g*P]) (n b a : ℕ) :
    ∃ j<g, rootAmp n ((g*Q).lcm (g*P)) (joined (g*Q) b (g*P) (a*r)) =
      rootAmp n ((g*Q).lcm (g*P)) (joined (g*Q) b (g*P) a+j*(Q*P)) := by
  obtain ⟨v,hv,h₁,h₂⟩ := rotate_part hg hc hr
  obtain ⟨j,hj,he⟩ := shift_mod hg (Nat.mul_pos hq hp) (turn_congr h₁ h₂ b a)
  rw [← mul_assoc g Q P] at he
  refine ⟨j,hj,?_⟩
  rw [join_split hg hq hp hc,join_split hg hq hp hc,lcm_split hg hc,
    ← turn_amp (by positivity) hv n (P*b+Q*(a*r))]
  exact amp_mod (by positivity) he n

def spacing (q p : ℕ) := q/q.gcd p*(p/q.gcd p)

theorem shift_exists (hq : 0<q) (hp : 0<p) (hr : r^4 ≡ 1 [MOD p]) (n b a : ℕ) :
    ∃ j<q.gcd p, rootAmp n (q.lcm p) (joined q b p (a*r)) =
      rootAmp n (q.lcm p) (joined q b p a+j*spacing q p) := by
  have hg := Nat.gcd_pos_of_pos_left p hq
  have h₁ := Nat.gcd_dvd_left q p
  have h₂ := Nat.gcd_dvd_right q p
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have hh := turn_shift hg (Nat.div_pos (Nat.le_of_dvd hq h₁) hg)
    (Nat.div_pos (Nat.le_of_dvd hp h₂) hg) hc (r:=r) (by rwa [Nat.mul_div_cancel' h₂]) n b a
  rwa [Nat.mul_div_cancel' h₁,Nat.mul_div_cancel' h₂] at hh

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

theorem spacing_mul (hq : 0<q) (_hp : 0<p) : q.gcd p * spacing q p = q.lcm p := by
  have hg := Nat.gcd_pos_of_pos_left p hq
  have h₁ := Nat.gcd_dvd_left q p
  have h₂ := Nat.gcd_dvd_right q p
  have hh := lcm_split hg (Nat.coprime_div_gcd_div_gcd hg)
  rw [Nat.mul_div_cancel' h₁,Nat.mul_div_cancel' h₂] at hh
  rw [spacing,← mul_assoc,Nat.mul_div_cancel' h₁,hh]

theorem spacing_pos (hq : 0<q) (hp : 0<p) : 0<spacing q p :=
  Nat.pos_of_mul_pos_left (show 0<q.gcd p * spacing q p by rw [spacing_mul hq hp]; exact Nat.lcm_pos hq hp)

theorem spacing_large (hq : 0<q) (hp : 0<p) (hne : q≠p) : 1<spacing q p := by
  by_contra! hh
  have he := le_antisymm hh (spacing_pos hq hp)
  have ht := spacing_mul hq hp
  rw [he,mul_one] at ht
  have hl := Nat.lcm_pos hq hp
  have h₁ := Nat.le_of_dvd hl (Nat.dvd_lcm_left ..)
  have h₂ := Nat.le_of_dvd hl (Nat.dvd_lcm_right ..)
  have h₃ := Nat.le_of_dvd hq (Nat.gcd_dvd_left q p)
  have h₄ := Nat.le_of_dvd hp (Nat.gcd_dvd_right q p)
  omega

theorem numerator_unit (hq : 0<q) (hp : 0<p) (hb : q.Coprime b)
    (ha : p.Coprime a) (a' : a≤p) :
    (spacing q p).Coprime (joined q b p (p-a)) := by
  have hg := Nat.gcd_pos_of_pos_left p hq
  have h₁ := Nat.gcd_dvd_left q p
  have h₂ := Nat.gcd_dvd_right q p
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have hh := join_split hg (Nat.div_pos (Nat.le_of_dvd hq h₁) hg)
    (Nat.div_pos (Nat.le_of_dvd hp h₂) hg) hc b (p-a)
  rw [Nat.mul_div_cancel' h₁,Nat.mul_div_cancel' h₂] at hh
  rw [hh,spacing,Nat.coprime_mul_iff_left,Nat.coprime_add_mul_left_right,
    Nat.coprime_mul_left_add_right]
  exact ⟨hc.mul_right (hb.of_dvd_left (Nat.div_dvd_of_dvd h₁)),hc.symm.mul_right
    ((Nat.coprime_self_sub_right a' |>.mpr ha).of_dvd_left (Nat.div_dvd_of_dvd h₂))⟩

theorem shifted_unit (hq : 0<q) (hp : 0<p) (hb : q.Coprime b)
    (ha : p.Coprime a) (a' : a≤p) (j : ℕ) :
    (spacing q p).Coprime (joined q b p (p-a)+j*spacing q p) :=
  (Nat.coprime_add_mul_right_right ..).mpr (numerator_unit hq hp hb ha a')

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

def detZ (q b p a : ℕ) : ℤ :=
    (↑(q.lcm p/q:ℕ):ℤ) * (b:ℤ).bmod q - (↑(q.lcm p/p:ℕ):ℤ) * (a:ℤ).bmod p

theorem scale_bmod (hd : q∣L) (b : ℕ) :
    (↑(L/q:ℕ):ℤ) * (b:ℤ).bmod q ≡ ↑(L/q:ℕ)*b [ZMOD (L:ℤ)] := by
  have h : (b:ℤ).bmod q ≡ b [ZMOD (q:ℤ)] := Int.bmod_emod
  have hh : ((L/q:ℕ):ℤ)*q = L := by exact_mod_cast Nat.div_mul_cancel hd
  exact hh ▸ (Int.ModEq.mul_left' (c:=((L/q:ℕ):ℤ)) h)

theorem detZ_congr (ha : a≤p) (q b : ℕ) :
    detZ q b p a ≡ joined q b p (p-a) [ZMOD (q.lcm p:ℤ)] := by
  have he := (scale_bmod (Nat.dvd_lcm_left q p) b).sub (scale_bmod (Nat.dvd_lcm_right q p) a)
  apply he.trans
  have hh : ((q.lcm p/p:ℕ):ℤ)*p = q.lcm p := by exact_mod_cast Nat.div_mul_cancel (Nat.dvd_lcm_right ..)
  rw [joined,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub ha,mul_sub,hh]
  apply Int.modEq_iff_dvd.mpr
  refine ⟨1,?_⟩
  ring

theorem detZ_ne (hq : 0<q) (hp : 0<p) (hne : q≠p) (hb : b∈slice q W t)
    (ha : a∈slice p W t) : detZ q b p a ≠ 0 := by
  obtain ⟨_,h₁⟩ := mem_red.mp (mem_filter.mp (mem_filter.mp hb).1).1
  obtain ⟨hl,h₂⟩ := mem_red.mp (mem_filter.mp (mem_filter.mp ha).1).1
  have hc := numerator_unit hq hp h₁ h₂ hl.le
  intro h
  have he := (detZ_congr hl.le q b).symm
  rw [h] at he
  have hd : q.lcm p ∣ joined q b p (p-a) := by
    exact_mod_cast Int.modEq_zero_iff_dvd.mp he
  have ht : spacing q p ∣ q.lcm p := by rw [← spacing_mul hq hp];exact dvd_mul_left ..
  have hh := hc.gcd_eq_one
  rw [Nat.gcd_eq_left (ht.trans hd)] at hh
  exact (spacing_large hq hp hne).ne hh.symm

theorem scaled_narrow (hl : 0<L) (hd : q∣L) (hb : b∈band q W) :
    W*((↑(L/q:ℕ):ℤ)*(b:ℤ).bmod q).natAbs < 2*L := by
  have hh := Nat.pos_of_dvd_of_pos hd hl
  have hu := Nat.mul_lt_mul_of_pos_left (mem_filter.mp hb).2
    (Nat.div_pos (Nat.le_of_dvd hl hd) hh)
  rw [mul_left_comm (L/q) 2,Nat.div_mul_cancel hd] at hu
  rw [Int.natAbs_mul,Int.natAbs_natCast,mul_left_comm]
  exact hu

theorem detZ_small (hq : 0<q) (hp : 0<p) (hb : b∈slice q W t) (ha : a∈slice p W t) :
    W*(detZ q b p a).natAbs < 4*q.lcm p := by
  have hl := Nat.lcm_pos hq hp
  have h₁ := scaled_narrow hl (Nat.dvd_lcm_left ..) (mem_filter.mp (mem_filter.mp hb).1).2
  have h₂ := scaled_narrow hl (Nat.dvd_lcm_right ..) (mem_filter.mp (mem_filter.mp ha).1).2
  rw [detZ]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left W (Int.natAbs_sub_le ..))
  rw [mul_add]
  omega

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

theorem ratio_left (hq : 0<q) (hp : 0<p) : q.lcm p/q = p/q.gcd p := by
  rw [← spacing_mul hq hp,spacing,← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),
    Nat.mul_div_cancel_left _ hq]

theorem ratio_right (hq : 0<q) (hp : 0<p) : q.lcm p/p = q/q.gcd p := by
  rw [Nat.lcm_comm,ratio_left hp hq,Nat.gcd_comm]

theorem slice_diff (hg : 0<g) (hd : g∣q) (hw : 4*g≤W)
    (hb : b∈slice q W t) (ha : a∈slice q W t) :
    ((b:ℤ).bmod q - (a:ℤ).bmod q).natAbs < q/g := by
  apply Nat.lt_of_mul_lt_mul_left (a:=W)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left W (Int.natAbs_sub_le ..))
  rw [mul_add]
  have h₁ := (mem_filter.mp (mem_filter.mp (mem_filter.mp hb).1).2).2
  have h₂ := (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).2).2
  have h₃ := Nat.mul_le_mul_right (q/g) hw
  rw [mul_assoc,Nat.mul_div_cancel' hd] at h₃
  omega

theorem slice_eq (hb : b∈slice q W t) (ha : a∈slice q W t)
    (hh : ((b:ℤ).bmod q - (a:ℤ).bmod q).natAbs = 0) : b=a := by
  have h₁ : (b:ℤ).bmod q ≡ b [ZMOD (q:ℤ)] := Int.bmod_emod
  have h₂ : (a:ℤ).bmod q ≡ a [ZMOD (q:ℤ)] := Int.bmod_emod
  rw [show (b:ℤ).bmod q=(a:ℤ).bmod q by omega] at h₁
  exact (Int.natCast_modEq_iff.mp (h₁.symm.trans h₂)).eq_of_lt_of_lt
    (mem_red.mp (mem_filter.mp (mem_filter.mp hb).1).1).1
    (mem_red.mp (mem_filter.mp (mem_filter.mp ha).1).1).1

theorem detZ_unique (hq : 0<q) (hp : 0<p) (hw : 4*q.gcd p≤W)
    (hb : b∈slice q W t) (ha : a∈slice p W t) (hx : x∈slice q W t) (hy : y∈slice p W t)
    (he : detZ q b p a = detZ q x p y) : b=x ∧ a=y := by
  have hg := Nat.gcd_pos_of_pos_left p hq
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have h₁ := slice_diff hg (Nat.gcd_dvd_left ..) hw hb hx
  have h₂ := slice_diff hg (Nat.gcd_dvd_right ..) hw ha hy
  rw [detZ,detZ,ratio_left hq hp,ratio_right hq hp] at he
  have hv : ((p/q.gcd p:ℕ):ℤ)*((b:ℤ).bmod q-(x:ℤ).bmod q) =
      ((q/q.gcd p:ℕ):ℤ)*((a:ℤ).bmod p-(y:ℤ).bmod p) := by
    rw [mul_sub,mul_sub];omega
  have ht := congrArg Int.natAbs hv
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at ht
  constructor
  · apply slice_eq hb hx
    by_contra! hz
    exact h₁.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hz)
      (hc.dvd_of_dvd_mul_left (by rw [ht]; exact dvd_mul_right ..)))
  apply slice_eq ha hy
  by_contra! hz
  exact h₂.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hz)
    (hc.symm.dvd_of_dvd_mul_left (by rw [← ht];exact dvd_mul_right ..)))

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}

theorem raw_det (hq : 0<q) (hp : 0<p) (b a : ℕ) :
    (q.gcd p:ℤ)*detZ q b p a =
      (p:ℤ)*(b:ℤ).bmod q - (q:ℤ)*(a:ℤ).bmod p := by
  rw [detZ,ratio_left hq hp,ratio_right hq hp,mul_sub,← mul_assoc,← mul_assoc,
    ← Nat.cast_mul,← Nat.cast_mul,Nat.mul_div_cancel' (Nat.gcd_dvd_right ..),
    Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]

theorem raw_mod (hq : 0<q) (hp : 0<p) (b a : ℕ) :
    (q.gcd p:ℤ)*detZ q b p a ≡ ↑(p*b:ℕ) [ZMOD (q:ℤ)] := by
  rw [raw_det hq hp,Nat.cast_mul]
  have he : (b:ℤ).bmod q ≡ b [ZMOD (q:ℤ)] := Int.bmod_emod
  have hm : (q:ℤ)*(a:ℤ).bmod p ≡ 0 [ZMOD (q:ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)
  simpa using (he.mul_left (p:ℤ)).sub hm

theorem det_swap (q b p a : ℕ) : detZ p a q b = -detZ q b p a := by
  rw [detZ,detZ,Nat.lcm_comm,neg_sub]

theorem det_right (hq : 0<q) (hp : 0<p) (ha : a∈slice p W t) (hy : y∈slice p W t)
    (he : detZ q b p a=detZ q b p y) : a=y := by
  have hh := raw_det hq hp b a
  rw [he,raw_det hq hp] at hh
  have hl := mul_left_cancel₀ (by positivity : (q:ℤ)≠0) (sub_right_inj.mp hh)
  apply slice_eq ha hy
  rw [hl,sub_self,Int.natAbs_zero]

theorem det_den (hq : 0<q) (hp : 0<p) (hr : 0<r) (hb : q.Coprime b)
    (he : detZ q b p a=detZ q b r y) (hg : q.gcd p=q.gcd r) (hj : p/q=r/q) :
    p=r := by
  have hh := raw_mod hq hp b a
  rw [he,hg] at hh
  have hv := Int.natCast_modEq_iff.mp (hh.symm.trans (raw_mod hq hr b y))
  have hs : p%q=r%q := Nat.ModEq.cancel_right_of_coprime hb.gcd_eq_one hv
  exact (Nat.mod_add_div p q).symm.trans (by rw [hs,hj,Nat.mod_add_div])

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}
variable {z₃ z₄ : Index} {h₀ : ℤ} {G : ℕ} {F₀ : Finset ℤ}

def fronts (D W : ℕ) (t : ℝ) : Finset Index :=
    (roughSet 2 D).sigma fun q => slice q W t

theorem mem_fronts : z₁∈fronts D W t ↔ z₁.1∈roughSet 2 D ∧ z₁.2∈slice z₁.1 W t :=
  mem_sigma

theorem q_front (h : z₁∈fronts D W t) : 0<z₁.1 := (odd_mem.mp (mem_fronts.mp h).1).1

theorem b_front (h : z₁∈fronts D W t) : z₁.2∈red z₁.1 :=
  (mem_filter.mp (mem_filter.mp (mem_fronts.mp h).2).1).1

def detAt (z₁ z₂ : Index) := detZ z₁.1 z₁.2 z₂.1 z₂.2

def followers (D W : ℕ) (t : ℝ) (z₁ : Index) (h₀ : ℤ) :=
    (fronts D W t).filter fun z₂ => z₁.1≤z₂.1 ∧ detAt z₁ z₂=h₀

def rowKey (q : ℕ) (z : Index) := (q.gcd z.1,z.1/q)

theorem row_inj (h : z₁∈fronts D W t) (h₀ : ℤ) :
    Set.InjOn (rowKey z₁.1) (followers D W t z₁ h₀) := by
  rintro ⟨p,a⟩ ha ⟨r,y⟩ hy he
  obtain ⟨ha,_,hh⟩ := mem_filter.mp ha
  obtain ⟨hy,_,hl⟩ := mem_filter.mp hy
  obtain ⟨hg,hj⟩ := Prod.mk.inj he
  have hv : detZ z₁.1 z₁.2 p a = detZ z₁.1 z₁.2 r y := hh.trans hl.symm
  have hr : p=r := det_den (q_front h) (q_front ha) (q_front hy)
    (mem_red.mp (b_front h)).2 hv hg hj
  subst r
  have hb : a=y := det_right (q_front h) (q_front ha) (mem_fronts.mp ha).2
    (mem_fronts.mp hy).2 hv
  rw [hb]

theorem row_har (h : z₁∈fronts D W t) (h₀ : ℤ) :
    (∑ z∈followers D W t z₁ h₀,1/(z.1:ℝ)) ≤ LogBound.tau z₁.1 * har D / z₁.1 := by
  have hq := q_front h
  let f (p : ℕ × ℕ) : ℝ := 1/(p.2:ℝ)/z₁.1
  have he : ∑ p∈z₁.1.divisors ×ˢ Icc 1 D, f p = LogBound.tau z₁.1 * har D / z₁.1 := by
    rw [sum_product,LogBound.tau,Mesh.har_eq]
    simp only [f,← sum_div,sum_const,nsmul_eq_mul,mul_div_assoc]
  have hi : (followers D W t z₁ h₀).image (rowKey z₁.1) ⊆ z₁.1.divisors ×ˢ Icc 1 D := by
    apply image_subset_iff.mpr
    intro z hz
    obtain ⟨hz,hl,_⟩ := mem_filter.mp hz
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hq.ne'⟩,
      mem_Icc.mpr ⟨Nat.div_pos hl hq,(Nat.div_le_self ..).trans
        (odd_mem.mp (mem_fronts.mp hz).1).2.1⟩⟩
  rw [← he]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=f) hi (fun _ _ _ => by unfold f;positivity))
  rw [sum_image (row_inj h h₀)]
  apply sum_le_sum
  intro z hz
  have hr := Nat.div_pos (mem_filter.mp hz).2.1 hq
  simp only [f,rowKey,div_div]
  exact one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.div_mul_le_self z.1 z₁.1)

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}
variable {z₃ z₄ : Index} {h₀ : ℤ} {G : ℕ} {F₀ : Finset ℤ}

def gram (n D : ℕ) (z₁ z₂ : Index) := ‖atom n D 0 1 z₁‖ * ‖atom n D 0 1 z₂‖

theorem gram_nn (n D : ℕ) (z₁ z₂ : Index) : 0≤gram n D z₁ z₂ := by unfold gram; positivity

theorem front_price (hs : shallow n D) (ht : TauCap n D u) (h : z₁∈fronts D W t) :
    ‖atom n D 0 1 z₁‖ ≤ (logPrice n D*u^3)*(1/(z₁.1:ℝ)) := by
  have hq := (mem_fronts.mp h).1
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by exact_mod_cast q_front h),mul_comm]
  exact (atom_log hs hq (b_front h)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (tau_pos _) (ht.small (odd_mem.mp hq).2.1) 3) (logPrice_nn ..))

theorem row_price (hs : shallow n D) (ht : TauCap n D u) (h : z₁∈fronts D W t) (h₀ : ℤ) :
    ∑ z∈followers D W t z₁ h₀,‖atom n D 0 1 z‖ ≤
      (logPrice n D*u^4*har D)*(1/(z₁.1:ℝ)) := by
  have hh := har_nn D
  have hl := logPrice_nn n D
  have hu := ht.nn
  apply (sum_le_sum fun z hz => front_price hs ht (mem_filter.mp hz).1).trans
  rw [← mul_sum]
  have h₁ := (row_har h h₀).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (ht.small (odd_mem.mp (mem_fronts.mp h).1).2.1) hh)
    (Nat.cast_nonneg _))
  apply (mul_le_mul_of_nonneg_left h₁ (by positivity : 0≤logPrice n D*u^3)).trans
  exact le_of_eq (by ring)

theorem slice_size (hw : 0<W) (q : ℕ) (t : ℝ) :
    (W:ℝ)*(slice q W t).card ≤ 4*q := by
  have h : slice q W t ⊆ band q W :=
    fun b hb => (mem_filter.mp (mem_filter.mp hb).1).2
  rw [mul_comm]
  exact_mod_cast (Nat.mul_le_mul_right _ (card_le_card h)).trans (band_size hw q)

theorem fronts_har (hw : 0<W) (D : ℕ) (t : ℝ) :
    (∑ z∈fronts D W t, (1/(z.1:ℝ))*(1/(z.1:ℝ))) ≤ 4*har D / W := by
  rw [fronts,sum_sigma,le_div_iff₀ (by positivity),sum_mul,Mesh.har_eq,mul_sum]
  have hi : roughSet 2 D ⊆ Icc 1 D :=
    fun q hq => mem_Icc.mpr ⟨(odd_mem.mp hq).1,(odd_mem.mp hq).2.1⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => (4:ℝ)*(1/q)) hi
    (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro q hq
  have hp := (odd_mem.mp hq).1
  simp only [sum_const,nsmul_eq_mul]
  have hh := slice_size hw q t
  apply le_trans _ (show 4*(q:ℝ)*(1/q*(1/q)) = 4*(1/q) by field_simp).le
  exact le_trans (by rw [mul_comm _ (W:ℝ),← mul_assoc])
    (mul_le_mul_of_nonneg_right hh (by positivity))

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}
variable {z₃ z₄ : Index} {h₀ : ℤ} {G : ℕ} {F₀ : Finset ℤ}

def frontPairs (D W : ℕ) (t : ℝ) := fronts D W t ×ˢ fronts D W t

def weightOf (n D : ℕ) (z : Index × Index) := gram n D z.1 z.2

def singleFee (n D W : ℕ) (u : ℝ) := 4*logPrice n D^2*u^7*har D^2 / W

def halfMass (n D W : ℕ) (t : ℝ) (h₀ : ℤ) :=
  ∑ z∈frontPairs D W t with z.1.1≤z.2.1 ∧ detAt z.1 z.2=h₀, weightOf n D z

theorem half_price (hs : shallow n D) (ht : TauCap n D u) (hw : 0<W) (t : ℝ) (h₀ : ℤ) :
    halfMass n D W t h₀ ≤ singleFee n D W u := by
  have hl := logPrice_nn n D
  have hu := ht.nn
  have hh := har_nn D
  rw [halfMass,sum_filter,frontPairs,sum_product]
  let A := logPrice n D*u^3
  let B := logPrice n D*u^4*har D
  have ha : 0≤A := by unfold A;positivity
  have hb : 0≤B := by unfold B;positivity
  apply le_trans (b:=A*B*(∑ z∈fronts D W t,(1/(z.1:ℝ))*(1/(z.1:ℝ))))
  · rw [mul_sum]
    refine sum_le_sum fun z hz => ?_
    simp only [weightOf,gram,← sum_filter,← mul_sum]
    apply (mul_le_mul (front_price hs ht hz) (row_price hs ht hz h₀)
      (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)).trans
    exact le_of_eq (by unfold A B;ring)
  apply (mul_le_mul_of_nonneg_left (fronts_har hw D t) (mul_nonneg ha hb)).trans
  exact le_of_eq (by unfold A B singleFee;ring)

def detFee (n D W : ℕ) (t : ℝ) (h₀ : ℤ) :=
    ∑ z∈frontPairs D W t with detAt z.1 z.2=h₀, weightOf n D z

theorem full_price (hs : shallow n D) (ht : TauCap n D u) (hw : 0<W) (t : ℝ) (h₀ : ℤ) :
    detFee n D W t h₀ ≤ 2*singleFee n D W u := by
  rw [two_mul]
  apply le_trans _ (add_le_add (half_price hs ht hw t h₀) (half_price hs ht hw t (-h₀)))
  simp only [detFee,halfMass,frontPairs,sum_filter,sum_product]
  conv_rhs => rhs;rw [sum_comm]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro z hz
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro v hv
  have he : detAt v z = -detAt z v := det_swap ..
  have hh : weightOf n D (v,z)=gram n D z v := mul_comm .. 
  simp only [he,neg_inj,hh]
  change (if detAt z v=h₀ then gram n D z v else 0) ≤
    (if z.1≤v.1 ∧ detAt z v=h₀ then gram n D z v else 0) +
    (if v.1≤z.1 ∧ detAt z v=h₀ then gram n D z v else 0)
  have := gram_nn n D z v
  split_ifs <;> first | linarith | omega | grind

theorem chosen_price (hs : shallow n D) (ht : TauCap n D u) (hw : 0<W) (t : ℝ)
    (F : Finset ℤ) :
    (∑ z∈frontPairs D W t with detAt z.1 z.2∈F, weightOf n D z) ≤
      F.card*(2*singleFee n D W u) := by
  have hh := sum_le_sum (s:=F) fun h₀ _ => full_price hs ht hw t h₀
  unfold detFee at hh
  rwa [sum_const,nsmul_eq_mul,sum_fiberwise_eq_sum_filter] at hh

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}
variable {z₃ z₄ : Index} {h₀ : ℤ} {G : ℕ} {F₀ : Finset ℤ}
variable {z z' : Index × Index}

def crossTerm (n D : ℕ) (z : Index × Index) :=
    (atom n D 0 1 z.1 * conj (atom n D 0 1 z.2)).re

def overlap (z : Index × Index) := z.1.1.gcd z.2.1
def largeMod (z : Index × Index) := z.1.1.lcm z.2.1
def signedDet (z : Index × Index) := detAt z.1 z.2

def alive (n : ℕ) (z : Index × Index) :=
    rootAmp n z.1.1 z.1.2 ≠ 0 ∧ rootAmp n z.2.1 z.2.2 ≠ 0

def frame (n D W G : ℕ) (t : ℝ) := (frontPairs D W t).filter fun z =>
    overlap z<G ∧ alive n z

theorem frame_mem : z∈frame n D W G t ↔
    (z.1∈fronts D W t ∧ z.2∈fronts D W t) ∧ overlap z<G ∧ alive n z := by
  rw [frame,frontPairs,mem_filter,mem_product]

theorem cross_price (n D : ℕ) (z : Index × Index) : |crossTerm n D z| ≤ weightOf n D z := by
  apply (Complex.abs_re_le_norm _).trans_eq
  rw [_root_.norm_mul,RCLike.norm_conj]
  rfl

theorem small_expand (n D W G : ℕ) (t : ℝ) :
    smallCorr n D W G t =
    ∑ z∈frontPairs D W t with overlap z<G, crossTerm n D z := by
  rw [frontPairs,sum_filter,sum_product,fronts,sum_sigma,smallCorr]
  refine sum_congr rfl fun q _ => ?_
  simp only [sum_sigma]
  conv_rhs => rw [sum_comm]
  rw [sum_filter]
  refine sum_congr rfl fun p _ => ?_
  simp only [overlap]
  split
  · rename_i h
    simp only [h,if_true,pairRe,groupB,map_sum,sum_mul_sum,Complex.re_sum,crossTerm]
  next h => simp [h]

theorem frame_eq (n D W G : ℕ) (t : ℝ) :
    smallCorr n D W G t = ∑ z∈frame n D W G t, crossTerm n D z := by
  rw [small_expand,frame,← filter_filter]
  symm
  apply sum_subset (filter_subset ..)
  intro z hz h
  have hh : ¬alive n z := fun ha => h (mem_filter.mpr ⟨hz,ha⟩)
  unfold alive at hh
  by_cases he : rootAmp n z.1.1 z.1.2 = 0
  · simp [crossTerm,atom,he]
  have hf : rootAmp n z.2.1 z.2.2 = 0 := by_contra fun hn => hh ⟨he,hn⟩
  simp [crossTerm,atom,hf]

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}
variable {z₃ z₄ : Index} {h₀ : ℤ} {G : ℕ} {F₀ : Finset ℤ}
variable {z z' : Index × Index}

def surviving (n D W G : ℕ) (t : ℝ) (F : Finset ℤ) :=
    (frame n D W G t).filter fun z => signedDet z∉F

theorem frame_delete (hs : shallow n D) (ht : TauCap n D u) (hw : 0<W)
    (t : ℝ) (F : Finset ℤ) (G : ℕ) :
    smallCorr n D W G t ≤ F.card * (2*singleFee n D W u) +
      ∑ z∈surviving n D W G t F,crossTerm n D z := by
  rw [frame_eq,← sum_filter_add_sum_filter_not _ (fun z => signedDet z∈F)]
  refine add_le_add ?_ le_rfl
  have h : (frame n D W G t).filter (fun z => signedDet z∈F) ⊆
    (frontPairs D W t).filter (fun z => detAt z.1 z.2∈F) :=
      filter_subset_filter (fun z => signedDet z∈F) (filter_subset ..)
  exact (sum_le_sum (fun z _ => (le_abs_self _).trans (cross_price n D z))).trans
    ((sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => gram_nn ..)).trans (chosen_price hs ht hw t F))

def detCap (b w : ℕ) := 2^(b/4-128*w-7*capExp b w)

theorem exp_room (g : LargeAt n w) (hw : 512≤w) :
    128*w+15*capExp (bits n) w+3 ≤ bits n/4-4*w := by
  have h := g.linear
  have hs : capExp (bits n) w ≤ 4*bits n/256+1 := by
    unfold capExp
    exact Nat.add_le_add_right (Nat.div_le_div_left (by omega) (by decide)) _
  omega

theorem LargeAt.fourG (g : LargeAt n w) (hw : 512≤w) :
    4*smallG (bits n) w ≤ windowAt n w := by
  apply le_trans _ g.width_min
  rw [smallG,mul_comm,show (4:ℕ)=2^2 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := exp_room g hw;omega)

theorem LargeAt.det_factor (g : LargeAt n w) (hd : D≤2*spanT n) :
    8*logPrice n D^2*har D^2 ≤ 2^(64*w) := by
  have h := g.fee_scale hd 0
  rw [commonFee,pow_zero,one_pow,mul_one,mul_zero,add_zero] at h
  have hh : 0≤logPrice n D*har D := mul_nonneg (logPrice_nn ..) (har_nn ..)
  have ha : 4*logPrice n D*har D ≤ 2^(32*w) := by
    apply le_trans _ h
    have ht : (1:ℝ) ≤ (↑(bits n+2:ℕ):ℝ)+3 := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) (bits n)]
    apply le_trans _ (le_mul_of_one_le_right (by nlinarith : 0 ≤ 16*logPrice n D*har D) ht)
    nlinarith
  have ht := pow_le_pow_left₀ (by nlinarith) ha 2
  rw [← pow_mul,show 32*w*2=64*w by omega] at ht
  nlinarith [sq_nonneg (logPrice n D * har D)]

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}
variable {z₃ z₄ : Index} {h₀ : ℤ} {G : ℕ} {F₀ : Finset ℤ}
variable {z z' : Index × Index}

theorem LargeAt.det_scale (g : LargeAt n w) (hw : 512≤w) (hd : D≤2*spanT n)
    (hf : F₀.card≤detCap (bits n) w) :
    F₀.card * (2*singleFee n D (windowAt n w) (2^capExp (bits n) w)) ≤ marginAt w^2 := by
  let s := capExp (bits n) w
  have he := exp_room g hw
  have hf' : (F₀.card:ℝ) ≤ 2^(bits n/4-128*w-7*s) := by exact_mod_cast hf
  have ha : (2:ℝ)^(bits n/4-4*w) ≤ windowAt n w := by exact_mod_cast g.width_min
  have h₀ : 0<(windowAt n w:ℝ) := (by positivity : (0:ℝ)<2^(bits n/4-4*w)).trans_le ha
  have hn : 0≤8*logPrice n D^2*har D^2 := by positivity
  rw [show 2*singleFee n D (windowAt n w) (2^capExp (bits n) w) =
      (8*logPrice n D^2*har D^2)*(2^s)^7/windowAt n w by unfold singleFee s;ring,
    ← mul_div_assoc,div_le_iff₀ h₀]
  apply (mul_le_mul hf' (mul_le_mul_of_nonneg_right (g.det_factor hd)
    (by positivity : (0:ℝ)≤(2^s)^7)) (by positivity) (by positivity)).trans
  apply le_trans _ (mul_le_mul (pow_le_pow_left₀ (by positivity) (margin_min g.wide) 2) ha
    (by positivity) (by positivity))
  rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),
    ← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold s;omega)

def detPersistent (n w : ℕ) :=
  ∃ d ∈ transition (spanT n), ∃ z ∈ tones d (windowAt n w),
    ∀ F : Finset ℤ, F.card≤detCap (bits n) w →
    2*marginAt w^2 < ∑ v∈surviving n d (windowAt n w) (smallG (bits n) w) (freq z) F,
      crossTerm n d v

theorem det_persist (g : LargeAt n w) (hw : 512≤w) (he : w=rankBits n)
    (hs : shallow n (2*spanT n)) (hc : coupled n w) : detPersistent n w := by
  obtain ⟨d,hd,z,hz,ht⟩ := hc
  refine ⟨d,hd,z,hz,fun F hf => ?_⟩
  have hl := (mem_Icc.mp hd).2
  have h₁ := g.det_scale hw hl hf
  have h₂ := frame_delete (fun p hp h => hs p hp (h.trans hl) : shallow n d)
    (g.cap_tau he (by omega) hl)
    ((by positivity : 0<2^(bits n/4-4*w)).trans_le g.width_min) (freq z) F (smallG (bits n) w)
  linarith only [ht,h₁,h₂]

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}
variable {z₃ z₄ : Index} {h₀ : ℤ} {G : ℕ} {F₀ : Finset ℤ}
variable {z z' : Index × Index}

def zAmp (n L : ℕ) (h₀ : ℤ) := rootAmp n L (h₀ % L).toNat

theorem zAmp_eq (hl : 0<L) (he : h₀ ≡ b [ZMOD (L:ℤ)]) (n : ℕ) :
    zAmp n L h₀ = rootAmp n L b := by
  apply amp_mod hl
  apply Int.natCast_modEq_iff.mp
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
  exact (show h₀%(L:ℤ) ≡ h₀ [ZMOD (L:ℤ)] from Int.emod_emod ..).trans he

theorem zAmp_shift (hq : 0<q) (hp : 0<p) (ha : a≤p) (n b j : ℕ) :
    zAmp n (q.lcm p) (detZ q b p a+↑(j*spacing q p:ℕ)) =
      rootAmp n (q.lcm p) (joined q b p (p-a)+j*spacing q p) := by
  apply zAmp_eq (Nat.lcm_pos hq hp)
  rw [Nat.cast_add]
  exact (detZ_congr ha q b).add_right _

def atShift (n q b p a j : ℕ) :=
    zAmp n (q.lcm p) (detZ q b p a+↑(j*spacing q p:ℕ))

def rotatesTo (n q b p a r j : ℕ) : Prop :=
    j<q.gcd p ∧ rootAmp n (q.lcm p) (joined q b p ((p-a)*r)) = atShift n q b p a j

def pickShift (n q b p a r : ℕ) :=
    if h : ∃ j, rotatesTo n q b p a r j then Classical.choose h else 0

theorem pickShift_spec (hq : 0<q) (hp : 0<p) (ha : a≤p) (hr : r∈orbit n p) (b : ℕ) :
    rotatesTo n q b p a r (pickShift n q b p a r) := by
  have h : ∃ j, rotatesTo n q b p a r j := by
    obtain ⟨j,hj,he⟩ := shift_exists hq hp (mem_filter.mp hr).2.1 n b (p-a)
    exact ⟨j,hj,he.trans (zAmp_shift hq hp ha n b j).symm⟩
  rw [pickShift,dif_pos h]
  exact Classical.choose_spec h

def multAt (n q b p a j : ℕ) :=
    ((orbit n p).filter (fun r => pickShift n q b p a r = j)).card

def shareAt (n q b p a j : ℕ) : ℝ :=
    (multAt n q b p a j:ℝ) / (orbit n p).card

theorem share_nonneg (n q b p a j : ℕ) : 0 ≤ shareAt n q b p a j := by
  unfold shareAt;positivity

theorem mult_sum (hq : 0<q) (hp : 0<p) (ha : a≤p) (n b : ℕ) :
    ∑ j∈range (q.gcd p),multAt n q b p a j = (orbit n p).card := by
  unfold multAt
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem]
  exact fun r hr => mem_range.mpr (pickShift_spec hq hp ha hr b).1

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}
variable {z₃ z₄ : Index} {h₀ : ℤ} {G : ℕ} {F₀ : Finset ℤ}
variable {z z' : Index × Index}

theorem orbit_pos (hp : 0<p) (n : ℕ) : 0<(orbit n p).card := by
  have h : 1%p ≡ 1 [MOD p] := Nat.mod_mod ..
  exact card_pos.mpr ⟨1%p,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp),
    by simpa using h.pow 4,h.of_dvd (Nat.gcd_dvd_left ..)⟩⟩

theorem share_sum (hq : 0<q) (hp : 0<p) (ha : a≤p) (n b : ℕ) :
    ∑ j∈range (q.gcd p),shareAt n q b p a j = 1 := by
  unfold shareAt
  rw [← sum_div,← Nat.cast_sum,mult_sum hq hp ha]
  exact div_self (by exact_mod_cast (orbit_pos hp n).ne')

theorem joint_weighted (hq : 0<q) (hp : 0<p) (ha : a≤p) (n b : ℕ) :
    jointAmp n q b p a =
    ∑ j∈range (q.gcd p), (shareAt n q b p a j:ℂ) * atShift n q b p a j := by
  let f (r) := rootAmp n (q.lcm p) (joined q b p ((p-a)*r))
  have hm (r) (hr : r∈orbit n p) : pickShift n q b p a r ∈ range (q.gcd p) :=
    mem_range.mpr (pickShift_spec hq hp ha hr b).1
  rw [jointAmp,← sum_fiberwise_of_maps_to hm f,sum_div]
  refine sum_congr rfl fun j _ => ?_
  have he (r) (hr : r ∈ (orbit n p).filter (fun r => pickShift n q b p a r = j)) :
      f r = atShift n q b p a j := by
    obtain ⟨hr,h⟩ := mem_filter.mp hr
    rw [← h]
    exact (pickShift_spec hq hp ha hr b).2
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,shareAt,multAt,Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.ofReal_natCast,div_mul_eq_mul_div]

theorem joint_real (hq : 0<q) (hp : 0<p) (ha : a≤p) (n b : ℕ) :
    (jointAmp n q b p a).re =
    ∑ j∈range (q.gcd p), shareAt n q b p a j * (atShift n q b p a j).re := by
  rw [joint_weighted hq hp ha,Complex.re_sum]
  simp only [Complex.re_ofReal_mul]

theorem joint_one (hq : 0<q) (hp : 0<p) (ha : a≤p) (hc : q.Coprime p) (n b : ℕ) :
    jointAmp n q b p a = zAmp n (q*p) (detZ q b p a) := by
  have hh := share_sum hq hp ha n b
  rw [hc.gcd_eq_one,sum_range_one] at hh
  rw [joint_weighted hq hp ha,hc.gcd_eq_one,sum_range_one,hh,atShift,hc.lcm_eq_mul]
  simp

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}
variable {z₃ z₄ : Index} {h₀ : ℤ} {G : ℕ} {F₀ : Finset ℤ}
variable {z z' : Index × Index}
variable {J₀ : ℕ × ℕ × ℤ} {R₀ : Finset (Index × Index)}

def pairKey (z : Index × Index) := (largeMod z,overlap z,signedDet z)
def packet (R : Finset (Index × Index)) (J : ℕ × ℕ × ℤ) :=
    R.filter fun z => pairKey z = J

theorem key_eq (h : z∈packet R₀ J₀) :
    largeMod z=J₀.1 ∧ overlap z=J₀.2.1 ∧ signedDet z=J₀.2.2 := by
  have he := (mem_filter.mp h).2
  rw [← he];exact ⟨rfl,rfl,rfl⟩

theorem key_product (h : z∈packet R₀ J₀) : z.1.1*z.2.1=J₀.2.1*J₀.1 := by
  rw [← (key_eq h).1,← (key_eq h).2.1,largeMod,overlap,Nat.gcd_mul_lcm]

theorem front_halves (h : z∈frame n D W G t) : z.1∈fronts D W t ∧ z.2∈fronts D W t :=
  (frame_mem.mp h).1

theorem key_inj (hw : 4*G≤W) (hr : R₀ ⊆ frame n D W G t) (J₀ : ℕ × ℕ × ℤ) :
    Set.InjOn (fun z : Index × Index => z.1.1) (packet R₀ J₀) := by
  rintro ⟨⟨q,b⟩,⟨p,a⟩⟩ hz ⟨⟨r,x⟩,⟨s,y⟩⟩ hy hp
  change q=r at hp
  subst r
  have hf := hr (mem_filter.mp hz).1
  have he := hr (mem_filter.mp hy).1
  obtain ⟨h₁,h₂⟩ := front_halves hf
  obtain ⟨h₃,h₄⟩ := front_halves he
  have hh : p=s := Nat.eq_of_mul_eq_mul_left (q_front h₁)
    ((key_product hz).trans (key_product hy).symm)
  subst s
  have hg : q.gcd p<G := (frame_mem.mp hf).2.1
  have hu : detZ q b p a=detZ q x p y := (key_eq hz).2.2.trans (key_eq hy).2.2.symm
  obtain ⟨rfl,rfl⟩ := detZ_unique (q_front h₁) (q_front h₂)
    (show 4*q.gcd p≤W by omega) (mem_fronts.mp h₁).2 (mem_fronts.mp h₂).2
    (mem_fronts.mp h₃).2 (mem_fronts.mp h₄).2 hu
  rfl

theorem packet_card (hw : 4*G≤W) (hr : R₀ ⊆ frame n D W G t) (J₀ : ℕ × ℕ × ℤ) :
    (packet R₀ J₀).card ≤ J₀.1.divisors.card := by
  apply card_le_card_of_injOn _ _ (key_inj hw hr J₀)
  intro z hz
  obtain ⟨h₁,h₂⟩ := front_halves (hr (mem_filter.mp hz).1)
  rw [← (key_eq hz).1]
  exact Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_left ..,(Nat.lcm_pos (q_front h₁) (q_front h₂)).ne'⟩

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}
variable {z₃ z₄ : Index} {h₀ : ℤ} {G : ℕ} {F₀ : Finset ℤ}
variable {z z' : Index × Index}
variable {J₀ : ℕ × ℕ × ℤ} {R₀ : Finset (Index × Index)}

def factorPair (n D : ℕ) (z : Index × Index) :=
    cyl n D z.1.1 0 1*cyl n D z.2.1 0 1

def sharePair (n : ℕ) (z : Index × Index) (j : ℕ) :=
    shareAt n z.1.1 z.1.2 z.2.1 z.2.2 j

def shiftedRe (n : ℕ) (J : ℕ × ℕ × ℤ) (j : ℕ) :=
    (zAmp n J.1 (J.2.2+↑(j*(J.1/J.2.1):ℕ))).re

theorem cross_join (hs : shallow n D) (hz : z∈frame n D W G t) :
    crossTerm n D z = factorPair n D z *
      (jointAmp n z.1.1 z.1.2 z.2.1 z.2.2).re := by
  obtain ⟨⟨h₁,h₂⟩,_,ha,hb⟩ := frame_mem.mp hz
  obtain ⟨_,hl,ho⟩ := odd_mem.mp (mem_fronts.mp h₂).1
  have he := mem_red.mp (b_front h₂)
  rw [← shared_avg hs hl ho (q_front h₁) he.1.le he.2 ha hb]
  rw [crossTerm,atom,atom,map_mul,Complex.conj_ofReal,mul_mul_mul_comm,
    ← Complex.ofReal_mul,Complex.re_ofReal_mul,factorPair]

theorem cross_key (hs : shallow n D) (hr : R₀ ⊆ frame n D W G t)
    (hz : z∈packet R₀ J₀) :
    crossTerm n D z =
      ∑ j∈range J₀.2.1, (factorPair n D z*sharePair n z j) * shiftedRe n J₀ j := by
  have h := hr (mem_filter.mp hz).1
  obtain ⟨h₁,h₂⟩ := front_halves h
  have hq := q_front h₁
  have hp := q_front h₂
  have ha := (mem_red.mp (b_front h₂)).1.le
  rw [← (mem_filter.mp hz).2,cross_join hs h,joint_real hq hp ha,mul_sum]
  have he : largeMod z/overlap z = spacing z.1.1 z.2.1 := by
    rw [largeMod,overlap,← spacing_mul hq hp,Nat.mul_div_cancel_left _
      (Nat.gcd_pos_of_pos_left _ hq)]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc]
  simp only [shiftedRe,pairKey,he]
  rfl

def coeffKey (n D : ℕ) (R : Finset (Index × Index)) (J : ℕ × ℕ × ℤ) (j : ℕ) :=
  ∑ z∈packet R J, factorPair n D z*sharePair n z j

def signedKey (n D : ℕ) (R : Finset (Index × Index)) (J : ℕ × ℕ × ℤ) :=
  ∑ j∈range J.2.1, coeffKey n D R J j * shiftedRe n J j

theorem packet_eq (hs : shallow n D) (hr : R₀ ⊆ frame n D W G t) (J₀ : ℕ × ℕ × ℤ) :
    (∑ z∈packet R₀ J₀,crossTerm n D z) = signedKey n D R₀ J₀ := by
  rw [sum_congr rfl (fun z hz => cross_key hs hr hz),sum_comm,signedKey]
  exact sum_congr rfl fun j _ => (sum_mul ..).symm

theorem by_keys (hs : shallow n D) (hr : R₀ ⊆ frame n D W G t) :
    (∑ z∈R₀,crossTerm n D z) = ∑ J∈R₀.image pairKey,signedKey n D R₀ J := by
  have h (z) (hz : z∈R₀) : pairKey z∈R₀.image pairKey := mem_image_of_mem _ hz
  rw [← sum_fiberwise_of_maps_to h]
  exact sum_congr rfl fun J _ => packet_eq hs hr J

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}
variable {z₃ z₄ : Index} {h₀ : ℤ} {G : ℕ} {F₀ : Finset ℤ}
variable {z z' : Index × Index}
variable {J₀ : ℕ × ℕ × ℤ} {R₀ : Finset (Index × Index)}

theorem packet_abs (hr : R₀ ⊆ frame n D W G t) (J₀ : ℕ × ℕ × ℤ) :
    (∑ j∈range J₀.2.1, |coeffKey n D R₀ J₀ j|) ≤
      ∑ z∈packet R₀ J₀, |factorPair n D z| := by
  unfold coeffKey
  apply (sum_le_sum fun j _ => abs_sum_le_sum_abs _ _).trans
  rw [sum_comm]
  apply sum_le_sum
  intro z hz
  obtain ⟨h₁,h₂⟩ := front_halves (hr (mem_filter.mp hz).1)
  have he := share_sum (q_front h₁) (q_front h₂) (mem_red.mp (b_front h₂)).1.le n z.1.2
  rw [← (key_eq hz).2.1,overlap]
  simp only [sharePair,abs_mul,abs_of_nonneg (share_nonneg ..),← mul_sum,he,mul_one]
  exact le_rfl

theorem front_cyl (hs : shallow n D) (ht : TauCap n D u) (h : z₁∈fronts D W t)
    (ha : rootAmp n z₁.1 z₁.2 ≠ 0) :
    z₁.1 * |cyl n D z₁.1 0 1| ≤ logPrice n D*u^3 := by
  have hq := q_front h
  have hd := (odd_mem.mp (mem_fronts.mp h).1).2.1
  have hh := active_squarefree hs hq hd (mem_red.mp (b_front h)).2 ha
  exact (cyl_log hs hq hh).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (tau_pos _) (ht.small hd) 3) (logPrice_nn ..))

theorem factor_bound (hs : shallow n D) (ht : TauCap n D u)
    (hr : R₀ ⊆ frame n D W G t) (hz : z∈packet R₀ J₀) :
    (J₀.2.1:ℝ)*J₀.1 * |factorPair n D z| ≤ logPrice n D^2*u^6 := by
  obtain ⟨⟨h₁,h₂⟩,_,ha,hb⟩ := frame_mem.mp (hr (mem_filter.mp hz).1)
  rw [← Nat.cast_mul,← key_product hz,Nat.cast_mul,factorPair,abs_mul,mul_mul_mul_comm]
  have hu := ht.nn
  have hv := logPrice_nn n D
  apply (mul_le_mul (front_cyl hs ht h₁ ha) (front_cyl hs ht h₂ hb)
    (by positivity) (by positivity)).trans_eq
  ring

theorem packet_price (hs : shallow n D) (ht : TauCap n D u) (hw : 4*G≤W)
    (hr : R₀ ⊆ frame n D W G t) (J₀ : ℕ × ℕ × ℤ) :
    (J₀.2.1:ℝ)*J₀.1*(∑ j∈range J₀.2.1, |coeffKey n D R₀ J₀ j|) ≤ logPrice n D^2*u^7 := by
  have hu := ht.nn
  apply (mul_le_mul_of_nonneg_left (packet_abs hr J₀) (by positivity :
    0≤(J₀.2.1:ℝ)*J₀.1)).trans
  rw [mul_sum]
  apply (sum_le_sum (fun z hz => factor_bound hs ht hr hz)).trans
  rw [sum_const,nsmul_eq_mul]
  rcases (packet R₀ J₀).eq_empty_or_nonempty with he|⟨z,hz⟩
  · rw [he,card_empty,Nat.cast_zero,zero_mul];positivity
  have h := hr (mem_filter.mp hz).1
  obtain ⟨h₁,h₂⟩ := front_halves h
  have hl : J₀.1≤8*n+1+8*D^4+D := by
    have h' : z.1.1*z.2.1≤D*D := Nat.mul_le_mul (odd_mem.mp (mem_fronts.mp h₁).1).2.1
      (odd_mem.mp (mem_fronts.mp h₂).1).2.1
    rw [key_product hz] at h'
    have hg : 0<J₀.2.1 := by rw [← (key_eq hz).2.1];exact Nat.gcd_pos_of_pos_left _ (q_front h₁)
    have := (Nat.le_mul_of_pos_left _ hg).trans h'
    have hD := Nat.pow_le_pow_right (show 0<D by
      exact (q_front h₁).trans_le (odd_mem.mp (mem_fronts.mp h₁).1).2.1) (by decide : 2≤4)
    rw [sq] at hD
    omega
  have hc := (Nat.cast_le.mpr (packet_card hw hr J₀)).trans (ht.2 _ hl)
  apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq
  ring

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}
variable {z₃ z₄ : Index} {h₀ : ℤ} {G : ℕ} {F₀ : Finset ℤ}
variable {z z' : Index × Index}
variable {J₀ : ℕ × ℕ × ℤ} {R₀ : Finset (Index × Index)}

theorem key_limits (hw : 4*G≤W) (hr : R₀ ⊆ frame n D W G t)
    (hk : J₀∈R₀.image pairKey) :
    0<J₀.2.1 ∧ J₀.2.1<G ∧ J₀.2.1∣J₀.1 ∧ J₀.2.1*J₀.1 ≤ D^2 ∧
    W^2<4*(J₀.2.1*J₀.1) ∧ J₀.2.2≠0 ∧ W*J₀.2.2.natAbs < 4*J₀.1 := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
  have hv : z∈packet R₀ (pairKey z) := mem_filter.mpr ⟨hz,rfl⟩
  obtain ⟨⟨h₁,h₂⟩,hg,_⟩ := frame_mem.mp (hr hz)
  have hq := q_front h₁
  have hp := q_front h₂
  obtain ⟨hq',hb⟩ := mem_fronts.mp h₁
  obtain ⟨hp',ha⟩ := mem_fronts.mp h₂
  have hn := pair_distinct (G:=G) (by omega) hg hb
  refine ⟨Nat.gcd_pos_of_pos_left _ hq,hg,(Nat.gcd_dvd_left ..).trans (Nat.dvd_lcm_left ..),
    ?_,?_,detZ_ne hq hp hn hb ha,detZ_small hq hp hb ha⟩
  · rw [← key_product hv,sq]
    exact Nat.mul_le_mul (odd_mem.mp hq').2.1 (odd_mem.mp hp').2.1
  rw [← key_product hv,sq,show 4*(z.1.1*z.2.1)=(2*z.1.1)*(2*z.2.1) by ring]
  exact Nat.mul_lt_mul_of_lt_of_lt (slice_large hb) (slice_large ha)

theorem key_excludes (hk : J₀∈(surviving n D W G t F₀).image pairKey) :
    J₀.2.2 ∉ F₀ := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
  exact (mem_filter.mp hz).2

theorem key_coprime (hr : R₀ ⊆ frame n D W G t) (hk : J₀∈R₀.image pairKey) (j : ℕ) :
    (J₀.1/J₀.2.1).Coprime ((J₀.2.2+(↑(j*(J₀.1/J₀.2.1):ℕ)))%J₀.1).toNat := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
  obtain ⟨h₁,h₂⟩ := front_halves (hr hz)
  have hq := q_front h₁
  have hp := q_front h₂
  have hb := (mem_red.mp (b_front h₁)).2
  obtain ⟨ha,hc⟩ := mem_red.mp (b_front h₂)
  have he : (pairKey z).1/(pairKey z).2.1 = spacing z.1.1 z.2.1 := by
    change largeMod z/overlap z=_
    rw [largeMod,overlap,← spacing_mul hq hp,Nat.mul_div_cancel_left _
      (Nat.gcd_pos_of_pos_left _ hq)]
  rw [he]
  have hl := Nat.lcm_pos hq hp
  have hu := (detZ_congr ha.le z.1.1 z.1.2).add_right (↑(j*spacing z.1.1 z.2.1:ℕ):ℤ)
  have hu' := (Int.natCast_modEq_iff (a:=((signedDet z+↑(j*spacing z.1.1 z.2.1:ℕ))%largeMod z).toNat)
    (b:=joined z.1.1 z.1.2 z.2.1 (z.2.1-z.2.2)+j*spacing z.1.1 z.2.1)
    (n:=largeMod z)).mp (by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hl.ne')),Nat.cast_add]
      exact (show _ ≡ _ [ZMOD (largeMod z:ℤ)] from Int.emod_emod ..).trans hu)
  have hd : spacing z.1.1 z.2.1 ∣ largeMod z :=
    ⟨z.1.1.gcd z.2.1,by rw [mul_comm,spacing_mul hq hp];rfl⟩
  apply Nat.coprime_of_dvd
  intro r hr' hrd hrb
  exact hr'.not_dvd_one ((shifted_unit hq hp hb hc ha.le j).gcd_eq_one ▸
    Nat.dvd_gcd hrd ((hu'.dvd_iff (hrd.trans hd)).mp hrb))

end
end A262954.Window

namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)
variable {r₁ r₂ s₁ s₂ t₁ t₂ L₁ L₂ Q₁ Q₂ : ℕ} {z₁ z₂ : Index}
variable {z₃ z₄ : Index} {h₀ : ℤ} {G : ℕ} {F₀ : Finset ℤ}
variable {z z' : Index × Index}
variable {J₀ : ℕ × ℕ × ℤ} {R₀ : Finset (Index × Index)}

def grouped (n D W G : ℕ) (t : ℝ) (F : Finset ℤ) :=
  let R := surviving n D W G t F
  ∑ J∈R.image pairKey, signedKey n D R J

def keyPressure (n w : ℕ) :=
  ∃ d ∈ transition (spanT n), ∃ z ∈ tones d (windowAt n w),
    ∀ F : Finset ℤ, F.card≤detCap (bits n) w →
      2*marginAt w^2 < grouped n d (windowAt n w) (smallG (bits n) w) (freq z) F

theorem pressure_of (hs : shallow n (2*spanT n)) (hp : detPersistent n w) :
    keyPressure n w := by
  obtain ⟨d,hd,z,hz,h⟩ := hp
  have hl := (mem_Icc.mp hd).2
  have hh : shallow n d := fun p hp h => hs p hp (h.trans hl)
  refine ⟨d,hd,z,hz,fun F hf => ?_⟩
  unfold grouped
  exact (h F hf).trans_eq (by_keys hh (filter_subset ..))

theorem pressure_case (hc : candidate n) (hw : 512≤rankBits n) :
    n∈flaggedAll (bits n) (rankBits n) ∨
    (n∈strong (bits n) (rankBits n) ∧ keyPressure n (rankBits n)) := by
  have h := coupled_of hc hw
  refine h.imp_right fun he => And.intro he.1 ?_
  have hs := hc.2.2.1
  exact pressure_of hs (det_persist (make_large (n:=n) (by omega)) hw rfl hs he.2)

def flaggedInput (n : ℕ) := n∈flaggedAll (bits n) (rankBits n)
def longNegative (n : ℕ) := n∈strong (bits n) (rankBits n)
def obstruction (n : ℕ) := Twist.emptyCase n ∨ Twist.loneCase n

theorem reduceCases {f g u : ℕ → Prop}
    (hp : ∀ n, candidate n → 512≤rankBits n → f n ∨ (g n ∧ u n)) :
    (∀ n : ℕ, 3000<n → GoalAt n) ↔
    (∀ n : ℕ, 100000000<n → candidate n → rankBits n<512 → ¬obstruction n) ∧
    (∀ n : ℕ, 100000000<n → candidate n → 512≤rankBits n → f n → ¬obstruction n) ∧
    (∀ n : ℕ, 100000000<n → candidate n → 512≤rankBits n → ¬f n →
      g n → u n → ¬obstruction n) := by
  rw [reduced]
  constructor
  · intro h
    exact ⟨fun n hn hc _ => h n hn hc,fun n hn hc _ _ => h n hn hc,
      fun n hn hc _ _ _ _ => h n hn hc⟩
  rintro ⟨h₁,h₂,h₃⟩ n hn hc
  rcases lt_or_ge (rankBits n) 512 with hw|hw
  · exact h₁ n hn hc hw
  refine Classical.byCases (p:=f n) (fun h => ?_) (fun h => ?_)
  · apply h₂ n hn hc hw
    assumption
  have ht := hp n hc hw
  apply h₃ n hn hc hw
  · assumption
  · exact (ht.resolve_left h).1
  · exact (ht.resolve_left h).2

theorem reduceKeys :
    (∀ n : ℕ, 3000<n → GoalAt n) ↔
    (∀ n : ℕ, 100000000<n → candidate n → rankBits n<512 → ¬obstruction n) ∧
    (∀ n : ℕ, 100000000<n → candidate n → 512≤rankBits n → flaggedInput n → ¬obstruction n) ∧
    (∀ n : ℕ, 100000000<n → candidate n → 512≤rankBits n → ¬flaggedInput n →
      longNegative n → keyPressure n (rankBits n) → ¬obstruction n) :=
    reduceCases (f:=flaggedInput) (g:=longNegative) (u:=fun n => keyPressure n (rankBits n))
      (fun _ hc hw => pressure_case hc hw)

end
end A262954.Window

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}
abbrev AF := ArithmeticFunction ℝ
variable {f f₁ f₂ f₃ : AF}

def makeAF (F : ℕ → ℕ → ℝ) : AF :=
  ⟨fun n => if n=0 then 0 else n.factorization.prod F,by simp⟩

theorem af_eval (hn : n≠0) (F : ℕ → ℕ → ℝ) : makeAF F n = n.factorization.prod F :=
  if_neg hn

theorem af_mult (F : ℕ → ℕ → ℝ) : (makeAF F).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [af_eval], fun {m n} hm hn hc => ?_⟩
  rw [af_eval (mul_ne_zero hm hn),af_eval hm,af_eval hn,Nat.factorization_mul_of_coprime hc,
    Finsupp.prod_add_index_of_disjoint]
  exact hc.disjoint_primeFactors

theorem af_pow (hp : p.Prime) (hk : 0<k) (F : ℕ → ℕ → ℝ) :
    makeAF F (p^k) = F p k := by
  rw [af_eval (pow_ne_zero _ hp.ne_zero),hp.factorization_pow,Finsupp.prod,
    Finsupp.support_single_ne_zero _ hk.ne',prod_singleton,Finsupp.single_eq_same]

theorem conv_pow (hp : p.Prime) (f₁ f₂ : AF) (k : ℕ) :
    (f₁*f₂) (p^k) = ∑ j∈range (k+1), f₁ (p^j)*f₂ (p^(k-j)) := by
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun a b => f₁ a*f₂ b),
    Nat.sum_divisors_prime_pow hp]
  apply sum_congr rfl
  intro j hj
  rw [Nat.pow_div (Nat.le_of_lt_succ (mem_range.mp hj)) hp.pos]

theorem extend_af (h₁ : f₁.IsMultiplicative) (h₂ : f₂.IsMultiplicative)
    (he : ∀ p k : ℕ, p.Prime → (0<k) → f₁ (p^k)=f₂ (p^k)) : f₁=f₂ := by
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ h₁ _ h₂).mpr
  intro p k hp
  rcases Nat.eq_zero_or_pos k with hk|hk
  · rw [hk,pow_zero,h₁.1,h₂.1]
  exact he p k hp hk

theorem af_nonneg (hf : f.IsMultiplicative)
    (hh : ∀ p k : ℕ, p.Prime → 0<k → 0≤f (p^k)) (n : ℕ) : 0≤f n := by
  by_cases hn : n=0
  · simp [hn]
  rw [hf.multiplicative_factorization f hn,Finsupp.prod]
  apply prod_nonneg
  intro p hp
  exact hh _ _ (Nat.prime_of_mem_primeFactors hp) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp))

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

def signOdd : AF := ⟨fun d => if d%2=1 then (chi 1 d:ℝ) else 0, by simp⟩
def oddId : AF := ⟨fun d => if d%2=1 then (1:ℝ) else 0, by simp⟩
def allId : AF := ⟨fun d => if d=0 then (0:ℝ) else 1, by simp⟩

theorem odd_product (m n : ℕ) : (m*n)%2=1 ↔ m%2=1 ∧ n%2=1 := by
  rw [Nat.mul_mod]
  rcases (show m%2=0 ∨ m%2=1 by omega) with h|h <;> rw [h] <;> simp

theorem sign_apply (m : ℕ) : signOdd m = if m%2=1 then (chi 1 m:ℝ) else 0 := rfl
theorem odd_apply (m : ℕ) : oddId m = if m%2=1 then (1:ℝ) else 0 := rfl
theorem all_apply (hm : 0 < m) : allId m = 1 := if_neg hm.ne'

theorem sign_one : signOdd 1=1 := by norm_num [sign_apply,chi,valid]
theorem odd_one : oddId 1=1 := by norm_num [odd_apply]

theorem sign_product (m n : ℕ) : signOdd (m*n) = signOdd m*signOdd n := by
  simp only [sign_apply,odd_product]
  split_ifs <;> simp_all [chi_mul]

theorem odd_product_af (m n : ℕ) : oddId (m*n)=oddId m*oddId n := by
  simp only [odd_apply,odd_product]
  split_ifs <;> simp_all

theorem sign_mult : signOdd.IsMultiplicative := ⟨sign_one,fun _ => sign_product _ _⟩
theorem odd_mult : oddId.IsMultiplicative := ⟨odd_one,fun _ => odd_product_af _ _⟩

theorem all_mult : allId.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  exact ⟨all_apply (by decide),fun {m n} hm hn _ => by
    rw [all_apply (Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn)),
      all_apply (Nat.pos_of_ne_zero hm),all_apply (Nat.pos_of_ne_zero hn),one_mul]⟩

theorem sign_res (m : ℕ) : signOdd m = if m%4=1 then 1 else if m%4=3 then -1 else 0 := by
  simp only [sign_apply,chi,DivSum.valid,if_true]
  split_ifs <;> first | omega | norm_num

theorem sign_pow (p k : ℕ) : signOdd (p^k)=signOdd p^k := by
  induction k with
  | zero => rw [pow_zero,pow_zero,sign_one]
  | succ k ih => rw [pow_succ,pow_succ,sign_product,ih]

theorem sign_sq (m : ℕ) : signOdd m^2 = oddId m := by
  rw [sign_apply,odd_apply,chi]
  split_ifs <;> norm_num

def plus : AF := makeAF fun p _ => if p%4=3 then 2 else 0
def base : AF := makeAF fun p k => if p%4=3 then 2*(-1)^k else 0
def dyad : AF := makeAF fun p _ => if p=2 then 1 else 0

theorem plus_mult : plus.IsMultiplicative := af_mult _
theorem base_mult : base.IsMultiplicative := af_mult _
theorem dyad_mult : dyad.IsMultiplicative := af_mult _

theorem plus_pow (hp : p.Prime) (hk : 0<k) :
    plus (p^k) = if p%4=3 then 2 else 0 := af_pow hp hk _
theorem base_pow (hp : p.Prime) (hk : 0<k) :
    base (p^k) = if p%4=3 then 2*(-1)^k else 0 := af_pow hp hk _
theorem dyad_pow (hp : p.Prime) (hk : 0<k) :
    dyad (p^k) = if p=2 then 1 else 0 := af_pow hp hk _

theorem plus_nn (n : ℕ) : 0≤plus n :=
  af_nonneg plus_mult (fun p k hp hk => by rw [plus_pow hp hk];split <;> norm_num) n
theorem dyad_nn (n : ℕ) : 0≤dyad n :=
  af_nonneg dyad_mult (fun p k hp hk => by rw [dyad_pow hp hk];split <;> norm_num) n

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

theorem conv_step (hp : p.Prime) (hg : f₂ 1=1)
    (he : ∀ i, f₂ (p^(i+1))=f₂ p*f₂ (p^i)) (f₁ : AF) (k : ℕ) :
    (f₁*f₂) (p^(k+1)) = f₁ (p^(k+1)) + f₂ p*(f₁*f₂) (p^k) := by
  rw [conv_pow hp,conv_pow hp,sum_range_succ,tsub_self,pow_zero,hg,mul_one,add_comm,mul_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [show k+1-j=k-j+1 by have := mem_range.mp hj;omega,he,mul_left_comm]

theorem conv_const (hp : p.Prime) (hg : f₂ 1=1)
    (he : ∀ i, 0 < i → f₂ (p^i)=u) (f₁ : AF) (k : ℕ) :
    (f₁*f₂) (p^(k+1)) = f₁ (p^(k+1)) + u*∑ j∈range (k+1),f₁ (p^j) := by
  rw [conv_pow hp,sum_range_succ,tsub_self,pow_zero,hg,mul_one,add_comm,mul_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [he _ (by have := mem_range.mp hj;omega),mul_comm]

theorem plus_sign : plus * signOdd = oddId := by
  apply extend_af (plus_mult.mul sign_mult) odd_mult
  intro p k hp hpos
  clear hpos
  induction k with
  | zero => rw [pow_zero,ArithmeticFunction.mul_apply_one,plus_mult.1,sign_one,odd_one,mul_one]
  | succ k ih =>
    rw [conv_step hp sign_one (fun i => by rw [pow_succ',sign_product]),
      ih,plus_pow hp (Nat.succ_pos k),pow_succ',odd_product_af]
    rcases hp.eq_two_or_odd with he|he
    · subst p
      norm_num [odd_apply,sign_res]
    have ho := he
    have hk : oddId (p^k)=1 := by rw [odd_apply,if_pos (Nat.odd_iff.mp ((Nat.odd_iff.mpr he).pow))]
    rw [hk,odd_apply,if_pos ho,sign_res]
    split_ifs <;> first | omega | norm_num

theorem dyad_odd : dyad * oddId = allId := by
  apply extend_af (dyad_mult.mul odd_mult) all_mult
  intro p k hp hpos
  clear hpos
  induction k with
  | zero => rw [pow_zero,ArithmeticFunction.mul_apply_one,dyad_mult.1,odd_one,all_mult.1,mul_one]
  | succ k ih =>
    rw [conv_step hp odd_one (fun i => by rw [pow_succ',odd_product_af]),
      ih,dyad_pow hp (Nat.succ_pos k),all_apply (pow_pos hp.pos _),
      all_apply (pow_pos hp.pos _),odd_apply]
    rcases hp.eq_two_or_odd with h|h
    · subst p;norm_num
    split_ifs <;> first | omega | norm_num

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

theorem base_abs (n : ℕ) : |base n|=plus n := by
  by_cases hn : n=0
  · simp [hn]
  rw [base_mult.multiplicative_factorization _ hn,
    plus_mult.multiplicative_factorization _ hn,Finsupp.prod,Finsupp.prod,Finset.abs_prod]
  apply prod_congr rfl
  intro p hp
  have hr := Nat.prime_of_mem_primeFactors hp
  have hk := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  rw [base_pow hr hk,plus_pow hr hk]
  split <;> simp [abs_mul]

theorem base_partial (hp : p.Prime) (ha : p%4=3) (k : ℕ) :
    ∑ j∈range (k+1),base (p^j) = (-1)^k := by
  induction k with
  | zero => rw [sum_range_one,pow_zero,pow_zero,base_mult.1]
  | succ k ih =>
    rw [sum_range_succ,ih,base_pow hp (Nat.succ_pos _),if_pos ha,pow_succ];ring

theorem base_inv : base*plus = 1 := by
  apply extend_af (base_mult.mul plus_mult) ArithmeticFunction.isMultiplicative_one
  intro p k hp hk
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [conv_const hp plus_mult.1 (fun i hi => plus_pow hp hi),base_pow hp hk,
    ArithmeticFunction.one_apply,if_neg (one_lt_pow₀ hp.one_lt hk.ne').ne']
  split
  · next ha => rw [base_partial hp ha,pow_succ];ring
  ring

theorem base_odd : base*oddId = signOdd := by
  apply extend_af (base_mult.mul odd_mult) sign_mult
  intro p k hp hk
  clear hk
  induction k with
  | zero => rw [pow_zero,ArithmeticFunction.mul_apply_one,base_mult.1,odd_one,sign_one,mul_one]
  | succ k ih =>
    rw [conv_step hp odd_one (fun i => by rw [pow_succ',odd_product_af]),
      ih,base_pow hp (Nat.succ_pos _),sign_pow,sign_pow,odd_apply,sign_res]
    split_ifs <;> first | omega | (rw [pow_succ]; ring1)

theorem base_all : base*allId=dyad*signOdd := by
  rw [← dyad_odd,mul_left_comm,base_odd]

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

def box (X : ℕ) := Icc 1 X ×ˢ Icc 1 X

theorem factor_box (hn : n∈Icc 1 X) :
    n.divisorsAntidiagonal = (box X).filter fun z => z.1*z.2=n := by
  obtain ⟨h₀,h₁⟩ := mem_Icc.mp hn
  ext z
  rw [Nat.mem_divisorsAntidiagonal,mem_filter,box,mem_product,mem_Icc,mem_Icc]
  have he : z.1*z.2=n → ((1≤z.1 ∧ z.1≤X) ∧ (1≤z.2 ∧ z.2≤X)) := by
    intro h
    have hq : z.1∣n := h ▸ dvd_mul_right ..
    have hp : z.2∣n := h ▸ dvd_mul_left ..
    exact ⟨⟨Nat.pos_of_dvd_of_pos hq h₀,(Nat.le_of_dvd h₀ hq).trans h₁⟩,
      ⟨Nat.pos_of_dvd_of_pos hp h₀,(Nat.le_of_dvd h₀ hp).trans h₁⟩⟩
  exact ⟨fun h => ⟨he h.1,h.1⟩,fun h => ⟨h.2,by omega⟩⟩

theorem factor_slice (hd : d∈Icc 1 X) :
    (Icc 1 X).filter (fun e => d*e∈Icc 1 X) = Icc 1 (X/d) := by
  have h := (mem_Icc.mp hd).1
  ext i
  rw [mem_filter,mem_Icc,mem_Icc,mem_Icc,Nat.le_div_iff_mul_le h,mul_comm i d]
  have : i≤d*i := Nat.le_mul_of_pos_left i h
  omega

theorem conv_sum (f₁ f₂ : AF) (K : ℕ → ℝ) (X : ℕ) :
    ∑ n∈Icc 1 X,(f₁*f₂) n*K n =
    ∑ d∈Icc 1 X, ∑ e∈Icc 1 (X/d),f₁ d*f₂ e*K (d*e) := by
  let F (z : ℕ × ℕ) := f₁ z.1*f₂ z.2*K (z.1*z.2)
  have hh (n) (hn : n∈Icc 1 X) : (f₁*f₂) n*K n =
      ∑ z∈box X with z.1*z.2=n,F z := by
    rw [ArithmeticFunction.mul_apply,factor_box hn,sum_mul]
    exact sum_congr rfl fun z hz => by dsimp only [F];rw [(mem_filter.mp hz).2]
  rw [sum_congr rfl hh,sum_fiberwise_eq_sum_filter,box,sum_filter,sum_product]
  refine sum_congr rfl fun d hd => ?_
  rw [← factor_slice hd,sum_filter]

def tot (f : AF) (X : ℕ) := ∑ n∈Icc 1 X,f n
def avg (f : AF) (X : ℕ) := ∑ n∈Icc 1 X,f n/(n:ℝ)

theorem tot_conv (f₁ f₂ : AF) (X : ℕ) :
    tot (f₁*f₂) X = ∑ d∈Icc 1 X,f₁ d*tot f₂ (X/d) := by
  simpa only [tot,mul_one,mul_sum] using conv_sum f₁ f₂ (fun _ => 1) X

theorem avg_conv (f₁ f₂ : AF) (X : ℕ) :
    avg (f₁*f₂) X = ∑ d∈Icc 1 X,(f₁ d/d)*avg f₂ (X/d) := by
  unfold avg
  have hh := conv_sum f₁ f₂ (fun n => 1/(n:ℝ)) X
  simp only [mul_one_div] at hh
  rw [hh]
  apply sum_congr rfl
  intro d _
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by push_cast;ring

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

theorem tot_next (f : AF) (n : ℕ) : tot f (n+1) = tot f n + f (n+1) := by
  rw [tot,tot,sum_Icc_succ_top (by omega)]

theorem avg_next (f : AF) (n : ℕ) : avg f (n+1) = avg f n + f (n+1)/↑(n+1:ℕ) := by
  rw [avg,avg,sum_Icc_succ_top (by omega)]

theorem tot_sign (n : ℕ) :
    tot signOdd n = if n%4=1 ∨ n%4=2 then 1 else 0 := by
  induction n with
  | zero => simp [tot]
  | succ n ih =>
    rw [tot_next,ih,sign_res]
    split_ifs <;> first | omega | norm_num

theorem tot_sign_nn (n : ℕ) : 0≤tot signOdd n := by rw [tot_sign];split <;> norm_num

theorem tot_odd (n : ℕ) : tot oddId n=↑((n+1)/2:ℕ) := by
  induction n with
  | zero => simp [tot]
  | succ n ih =>
    rw [tot_next,ih,odd_apply]
    split
    · exact_mod_cast (show (n+1)/2+1=(n+1+1)/2 by omega)
    rw [add_zero]
    exact_mod_cast (show (n+1)/2=(n+1+1)/2 by omega)

theorem avg_sign_step (hn : 3≤n) :
    2/3 + tot signOdd n/n ≤ avg signOdd n := by
  induction n,hn using Nat.le_induction with
  | base =>
    norm_num [show (3:ℕ)=((0+1)+1)+1 by decide,avg_next,tot_sign,sign_res,show avg signOdd 0=0 by simp [avg]]
  | succ n hn ih =>
    rw [tot_next,avg_next,add_div,← add_assoc]
    apply add_le_add_left _ _
    apply le_trans _ ih
    exact add_le_add_right (div_le_div_of_nonneg_left (tot_sign_nn n) (by positivity)
      (by exact_mod_cast Nat.le_succ n)) _

theorem avg_sign_low (hn : 0<n) : 2/3≤avg signOdd n := by
  rcases le_or_gt 3 n with h|h
  · exact le_trans (le_add_of_nonneg_right (div_nonneg (tot_sign_nn n) (by positivity)))
      (avg_sign_step h)
  interval_cases n <;> norm_num [avg,sign_res,Finset.sum_Icc_succ_top]

theorem avg_sign_nn (n : ℕ) : 0≤avg signOdd n := by
  rcases Nat.eq_zero_or_pos n with h|h
  · simp [h,avg]
  exact (by norm_num : (0:ℝ)≤2/3).trans (avg_sign_low h)

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

theorem plus_cut (X : ℕ) : tot plus X ≤ tot oddId X + tot plus (X/3) := by
  have he : (Icc 1 X).filter (fun d => d≤X/3) = Icc 1 (X/3) := by
    ext d
    rw [mem_filter,mem_Icc,mem_Icc]
    omega
  rw [← plus_sign,tot_conv,tot,tot,← he,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  have hp := plus_nn d
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hd
  split
  · exact le_add_of_nonneg_left (mul_nonneg hp (tot_sign_nn _))
  next h =>
    have ha : 0<X/d := Nat.div_pos h₂ h₁
    have hb : X/d<3 := by rw [Nat.div_lt_iff_lt_mul h₁];omega
    rw [tot_sign,if_pos (by omega),mul_one,add_zero]

theorem plus_bound (X : ℕ) : tot plus X ≤ X := by
  induction X using Nat.strong_induction_on with
  | h X ih =>
    rcases Nat.eq_zero_or_pos X with h|h
    · simp [h,tot]
    apply (plus_cut X).trans
    rw [tot_odd]
    apply (add_le_add le_rfl (ih (X/3) (by omega))).trans
    exact_mod_cast (show (X+1)/2 + X/3 ≤ X by omega)

theorem two_avg (hn : 4≤n) : 7/6 ≤ avg (dyad*signOdd) n := by
  have hs : ({1,2,4} : Finset ℕ) ⊆ Icc 1 n := by
    intro i hi
    simp at hi
    rw [mem_Icc];omega
  rw [avg_conv]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (f:=fun d : ℕ => dyad d/d * avg signOdd (n/d)) hs
    (fun d _ _ => mul_nonneg (div_nonneg (dyad_nn d) (by positivity)) (avg_sign_nn _)))
  have h₁ := dyad_mult.1
  have h₂ : dyad 2=1 := by simpa using dyad_pow Nat.prime_two (by decide : 0<1)
  have h₄ : dyad 4=1 := by simpa using dyad_pow Nat.prime_two (by decide : 0<2)
  norm_num [h₁,h₂,h₄]
  linarith [avg_sign_low (show 0<n by omega),avg_sign_low (show 0<n/2 by omega),
    avg_sign_low (show 0<n/4 by omega)]

theorem base_lower (hn : 3≤n) : 7/6 ≤ avg (base*allId) n := by
  rw [base_all]
  rcases eq_or_lt_of_le hn with h|h
  · subst n
    have h₁ := dyad_mult.1
    have h₂ : dyad 2=1 := by simpa using dyad_pow Nat.prime_two (by decide : 0<1)
    have h₃ : dyad 3=0 := by simpa using dyad_pow Nat.prime_three (by decide : 0<1)
    rw [avg_conv]
    norm_num [sum_Icc_succ_top,h₁,h₂,h₃,avg,sign_res]
  exact two_avg h

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

def kernel (X d : ℕ) := log (X:ℝ) - log (d:ℝ) + eulerMascheroniConstant
def baseline (X e : ℕ) := ∑ d∈Icc 1 (X/e), (base d/d) * kernel X (e*d)

theorem kernel_error (hx : 0<X) (he : 0<e) (hd : 0<d) :
    |(base d/d) * avg allId (X/e/d) - (base d/d) * kernel X (e*d)| ≤
      plus d*e/X := by
  have hh (Y : ℕ) : avg allId Y = Uniform.harm Y := by
    rw [Uniform.harm_eq,avg]
    exact sum_congr rfl fun i hi => by rw [all_apply (mem_Icc.mp hi).1]
  rw [hh,Nat.div_div_eq_div_mul,← mul_sub,abs_mul,abs_div,Nat.abs_cast,base_abs,kernel,← sub_sub]
  apply (mul_le_mul_of_nonneg_left (Uniform.harm_one hx (Nat.mul_pos he hd))
    (div_nonneg (plus_nn d) (Nat.cast_nonneg _))).trans_eq
  push_cast;field_simp

theorem base_log_diff (hx : 0<X) (he : 0<e) :
    |avg (base*allId) (X/e)-baseline X e| ≤ 1 := by
  rw [avg_conv,baseline,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum fun d hd => kernel_error hx he (mem_Icc.mp hd).1).trans
  rw [← sum_div,← sum_mul,div_le_iff₀ (by positivity),one_mul]
  apply (mul_le_mul_of_nonneg_right (plus_bound (X/e)) (Nat.cast_nonneg e)).trans
  exact_mod_cast Nat.div_mul_le_self X e

theorem baseline_low (he : 0<e) (hl : e≤X) : 1/6 ≤ baseline X e := by
  have hx := he.trans_le hl
  have ha := Nat.div_pos hl he
  by_cases h : 3≤X/e
  · linarith only [base_lower h,(abs_le.mp (base_log_diff hx he)).2]
  have hb : base 2=0 := by simpa using base_pow Nat.prime_two (by decide : 0<1)
  have hk : 1/6 ≤ kernel X e := by
    have hm := log_le_log (show (0:ℝ)<e by positivity) (Nat.cast_le.mpr hl)
    unfold kernel
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  rcases (show X/e=1 ∨ X/e=2 by omega) with hh|hh <;>
    norm_num [baseline,hh,sum_Icc_succ_top,base_mult.1,hb] <;> exact hk

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

def forecast (f : AF) (X : ℕ) := ∑ d∈Icc 1 X,f d/d*kernel X d

theorem baseline_conv (f : AF) (X : ℕ) :
    forecast f X = ∑ e∈Icc 1 X, (f*plus) e/e * baseline X e := by
  have hh := conv_sum (f*plus) base (fun n => kernel X n/n) X
  rw [mul_assoc,mul_comm plus base,base_inv,mul_one] at hh
  unfold forecast
  refine Eq.trans ?_ (hh.trans ?_)
  · exact sum_congr rfl fun d _ => by ring
  apply sum_congr rfl
  intro e _
  rw [baseline,mul_sum]
  exact sum_congr rfl fun d _ => by push_cast;ring

theorem forecast_positive (hf : f.IsMultiplicative) (hx : 0<X)
    (hn : ∀ p k : ℕ, p.Prime → 0<k → 0≤(f*plus) (p^k)) :
    1/6 ≤ forecast f X := by
  have hm := hf.mul plus_mult
  rw [baseline_conv]
  have hh (e) (he : e∈Icc 1 X) : 0≤(f*plus) e/e * baseline X e := by
    obtain ⟨hp,hl⟩ := mem_Icc.mp he
    exact mul_nonneg (div_nonneg (af_nonneg hm hn _) (Nat.cast_nonneg _))
      ((by norm_num : (0:ℝ)≤1/6).trans (baseline_low hp hl))
  apply le_trans _ (single_le_sum hh (mem_Icc.mpr ⟨le_rfl,hx⟩))
  rw [hm.1,Nat.cast_one,div_one,one_mul]
  exact baseline_low (by decide) hx

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

def adjust (n p : ℕ) := p%4=3 ∧ p^2∣8*n+1
def cutCoeff (k : ℕ) : ℝ := if k=1 then -2 else if k=2 then 1 else 0
def weight (n : ℕ) := makeAF fun p k => if adjust n p then cutCoeff k else signOdd p^k

theorem wt_mult (n : ℕ) : (weight n).IsMultiplicative := af_mult _
theorem wt_apply (hp : p.Prime) (hk : 0<k) (n : ℕ) :
    weight n (p^k) = if adjust n p then cutCoeff k else signOdd p^k :=
  af_pow hp hk _

def rated (n : ℕ) : AF :=
    ⟨fun d => weight n d * (blocked n d).card,by simp⟩

theorem rated_apply (n d : ℕ) : rated n d=weight n d*(blocked n d).card := rfl

theorem rated_mult (n : ℕ) : (rated n).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by rw [rated_apply,(wt_mult n).1,Local.blocked_one,Nat.cast_one,mul_one],?_⟩
  intro d e hd he hc
  rw [rated_apply,rated_apply,rated_apply,(wt_mult n).map_mul_of_coprime hc,
    Local.blocked_mul (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero he) hc,Nat.cast_mul]
  ring

theorem roots_simple (hp : p.Prime) (ho : p≠2) (hm : ¬p∣8*n+1) (k : ℕ) :
    (blocked n (p^(k+1))).card = (blocked n p).card := by
  induction k with
  | zero => rw [pow_one]
  | succ k ih =>
    rw [pow_succ _ (k+1),← ih]
    have ht := Wide.root_sum (f:=fun _ => (1:ℂ)) (fun _ _ _ => rfl)
      (fun _ hx => Wide.children_simple hp ho (dvd_pow_self p (Nat.succ_ne_zero k)) hm hx)
    simpa using ht

theorem roots_bad (hp : p.Prime) (ho : p≠2) (hm : p∣8*n+1) :
    blocked n p={0} := by
  ext x
  rw [blocked,mem_filter,mem_range,mem_singleton]
  constructor
  · rintro ⟨hx,he⟩
    have hd := Wide.root_zero hp ho (dvd_refl _) hm he
    exact Nat.eq_zero_of_dvd_of_lt hd hx
  rintro rfl
  refine ⟨hp.pos,?_⟩
  rw [zero_pow (by decide : 4≠0),mul_zero]
  exact (Nat.modEq_zero_iff_dvd.mpr hm).symm

theorem roots_once (hp : p.Prime) (ho : p≠2) (hm : p∣8*n+1) (h₂ : ¬p^2∣8*n+1) (k : ℕ) :
    blocked n (p^(k+2)) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  have he := (mem_filter.mp hx).2
  have hd := Wide.root_zero hp ho (dvd_pow_self _ (by omega)) hm he
  have hq := pow_dvd_pow p (show 2≤k+2 by omega)
  exact h₂ ((he.dvd_iff hq).mp (dvd_mul_of_dvd_right
    ((pow_dvd_pow p (by decide : 2≤4)).trans (pow_dvd_pow_of_dvd hd 4)) _))

theorem roots_square (hp : p.Prime) (ho : p≠2) (hm : p^2∣8*n+1) :
    (blocked n (p^2)).card = p := by
  have he : p∣8*n+1 := (dvd_pow_self _ (by decide : 2≠0)).trans hm
  have hh (x) (hx : x∈blocked n p) : (Wide.children n p p x).card=p := by
    rw [roots_bad hp ho he,mem_singleton] at hx
    subst x
    rw [Wide.children,filter_true_of_mem,card_range]
    intro i _
    have hd : p^2∣8*(0+p*i)^4 := dvd_mul_of_dvd_right
      ((pow_dvd_pow p (by decide : 2≤4)).trans (pow_dvd_pow_of_dvd
        (show p∣0+p*i by simp) 4)) _
    rw [sq] at hm hd
    exact (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr hm).symm
  have ht := Wide.root_sum (f:=fun _ => (1:ℂ)) (fun _ _ _ => rfl) hh
  simpa [sq,roots_bad hp ho he] using ht

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

theorem rated_regular (hp : p.Prime) (ho : p%4≠3) (n : ℕ) (hk : 0<k) :
    0≤(rated n*plus) (p^k) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [conv_const hp plus_mult.1 (fun i hi => plus_pow hp hi),if_neg ho,zero_mul,add_zero,
    rated_apply,wt_apply hp hk,if_neg (fun h => ho h.1)]
  have he : 0 ≤ signOdd p := by rw [sign_res,if_neg ho];split <;> norm_num
  exact mul_nonneg (pow_nonneg he _) (Nat.cast_nonneg _)

theorem rated_red (hp : p.Prime) (ho : p%4=3) (n k : ℕ) :
    (rated n*plus) (p^(k+1)) =
      rated n (p^(k+1))+2*∑ j∈range (k+1), rated n (p^j) := by
  rw [conv_const hp plus_mult.1 (fun i hi => plus_pow hp hi),if_pos ho]

theorem rated_red_next (hp : p.Prime) (ho : p%4=3) (n k : ℕ) :
    (rated n*plus) (p^(k+2)) =
      (rated n*plus) (p^(k+1)) + (rated n (p^(k+2))+rated n (p^(k+1))) := by
  rw [rated_red hp ho,rated_red hp ho,sum_range_succ _ (k+1)]
  ring

theorem rated_first (hp : p.Prime) (ho : p%4=3) (n : ℕ) :
    (rated n*plus) (p^(0+1)) = rated n (p^1)+2 := by
  rw [rated_red hp ho,sum_range_one,pow_zero,(rated_mult n).1,mul_one]

theorem rated_simple (hp : p.Prime) (ho : p%4=3) (hm : ¬p∣8*n+1) (k : ℕ) :
    rated n (p^(k+1)) = (-1:ℝ)^(k+1)*(blocked n p).card := by
  have ha : ¬adjust n p := fun h => hm ((dvd_pow_self _ (by decide : 2≠0)).trans h.2)
  rw [rated_apply,wt_apply hp (Nat.succ_pos _),if_neg ha,sign_res,if_neg (by omega),
    if_pos ho,roots_simple hp (by omega) hm]

theorem simple_plus (hp : p.Prime) (ho : p%4=3) (hm : ¬p∣8*n+1) (k : ℕ) :
    (rated n*plus) (p^(k+1)) = 2-(blocked n p).card := by
  induction k with
  | zero => rw [rated_first hp ho,rated_simple hp ho hm 0];ring
  | succ k ih =>
    rw [rated_red_next hp ho,ih,rated_simple hp ho hm (k+1),rated_simple hp ho hm k,
      pow_succ _ (k+1)]
    ring

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

theorem rated_bad_one (hp : p.Prime) (ho : p%4=3) (hm : p∣8*n+1) :
    rated n (p^1) = if adjust n p then -2 else -1 := by
  rw [rated_apply,wt_apply hp (by decide : 0<1),pow_one,pow_one,roots_bad hp (by omega) hm,card_singleton,
    Nat.cast_one,mul_one,cutCoeff,if_pos rfl,sign_res,if_neg (by omega : p%4≠1),if_pos ho]

theorem rated_bad_two (hp : p.Prime) (ho : p%4=3) (hm : p∣8*n+1) :
    rated n (p^2) = if adjust n p then (p:ℝ) else 0 := by
  rw [rated_apply,wt_apply hp (by decide : 0<2)]
  split
  next h =>
    rw [roots_square hp (by omega) h.2]
    norm_num [cutCoeff]
  next h =>
    have ht : ¬p^2∣8*n+1 := fun h' => h ⟨ho,h'⟩
    rw [roots_once hp (by omega) hm ht 0,card_empty,Nat.cast_zero,mul_zero]

theorem rated_bad_last (hp : p.Prime) (ho : p%4=3) (hm : p∣8*n+1) (j : ℕ) :
    rated n (p^(j+3))=0 := by
  rw [rated_apply,wt_apply hp (by omega : 0<j+3)]
  split
  · rw [cutCoeff,if_neg (by omega),if_neg (by omega),zero_mul]
  next h =>
    have ht : ¬p^2∣8*n+1 := fun h' => h ⟨ho,h'⟩
    rw [roots_once hp (by omega) hm ht (j+1),card_empty,Nat.cast_zero,mul_zero]

theorem bad_plus (hp : p.Prime) (ho : p%4=3) (hm : p∣8*n+1) (k : ℕ) :
    0≤(rated n*plus) (p^(k+1)) := by
  induction k with
  | zero =>
    rw [rated_first hp ho,rated_bad_one hp ho hm]
    split <;> norm_num
  | succ k ih =>
    rw [rated_red_next hp ho]
    cases k with
    | zero =>
      rw [rated_first hp ho,rated_bad_one hp ho hm,
        rated_bad_two hp ho hm]
      have hh : (2:ℝ)≤p := by exact_mod_cast hp.two_le
      split <;> linarith
    | succ k =>
      rw [rated_bad_last hp ho hm,zero_add]
      apply add_nonneg ih
      cases k with
      | zero => rw [rated_bad_two hp ho hm];split <;> positivity
      | succ k => rw [rated_bad_last hp ho hm]

theorem local_positive (n p k : ℕ) (hp : p.Prime) (hk : 0<k) :
    0≤(rated n*plus) (p^k) := by
  by_cases ho : p%4=3
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    by_cases hm : p∣8*n+1
    · exact bad_plus hp ho hm j
    rw [simple_plus hp ho hm]
    exact sub_nonneg.mpr (by exact_mod_cast SplitSieve.bad_roots hp ho n)
  exact rated_regular hp ho n hk

theorem uniform_forecast (n : ℕ) (hx : 0<X) : 1/6≤forecast (rated n) X :=
  forecast_positive (rated_mult n) hx (local_positive n)

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

def clear (n R : ℕ) := ∀ p : ℕ, p.Prime → p∣R → ¬adjust n p

def score (n X R : ℕ) := ∑ d∈R.divisors,weight n d*kernel X d

theorem clear.wt (hc : clear n R) (hd : d∣R) : weight n d = signOdd d := by
  by_cases h : d=0
  · simp [h]
  rw [(wt_mult n).multiplicative_factorization _ h,
    sign_mult.multiplicative_factorization _ h,Finsupp.prod,Finsupp.prod]
  refine prod_congr rfl fun p hp => ?_
  have hv := Nat.mem_primeFactors.mp hp
  rw [wt_apply hv.1 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)),
    if_neg (hc p hv.1 (hv.2.1.trans hd)),sign_pow]

theorem clear.score_eq (hc : clear n R) (hR : R%8=1) (X : ℕ) :
    score n X R = (sigma 1 R:ℝ)*(log X+eulerMascheroniConstant-log R/2) := by
  have h : 0<R := by omega
  have he (d : ℕ) (hd : d ∈ R.divisors) : R/d ∈ R.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1,h.ne'⟩
  have hv (d : ℕ) (hd : d ∈ R.divisors) : R/(R/d) = d :=
    Nat.div_div_self (Nat.mem_divisors.mp hd).1 h.ne'
  let f (d : ℕ) := weight n d*kernel X d
  have hh : score n X R = ∑ d∈R.divisors,f (R/d) := by
    refine sum_bij' (fun d _ => R/d) (fun d _ => R/d) he he hv hv ?_
    intro d hd
    rw [hv d hd]
  apply mul_left_cancel₀ (by norm_num : (2:ℝ)≠0)
  rw [two_mul]
  conv_lhs => rhs;rw [hh]
  rw [score,← sum_add_distrib,sigma,Int.cast_sum,sum_mul,mul_sum]
  apply sum_congr rfl
  intro d hd
  have hd' := (Nat.mem_divisors.mp hd).1
  have ho : R%2=1 := by omega
  have hp := Nat.pos_of_dvd_of_pos hd' h
  have hq := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd') h
  have hs : log (R:ℝ) = log (d:ℝ)+log (↑(R/d:ℕ):ℝ) := by
    rw [← log_mul (by positivity) (by positivity),← Nat.cast_mul,Nat.mul_div_cancel' hd']
  dsimp only [f,kernel]
  rw [hc.wt hd',hc.wt (Nat.div_dvd_of_dvd hd'),sign_apply,sign_apply,
    if_pos (odd_dvd ho hd'),if_pos (odd_dvd ho (Nat.div_dvd_of_dvd hd')),
    Straight.complement_chi hR hd',hs]
  ring

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

theorem second_difference (hp : p.Prime) (hd : 0<d) (X : ℕ) :
    kernel X d - 2*kernel X (p*d)+kernel X (p^2*d) = 0 := by
  have ht := hp.pos
  unfold kernel
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),Real.log_pow]
  push_cast
  ring

theorem adjust_column (hp : p.Prime) (ha : adjust n p) (hd : 0<d) (hc : p.Coprime d)
    (hk : 2≤k) (X : ℕ) :
    ∑ j∈range (k+1), weight n (p^j*d)*kernel X (p^j*d)=0 := by
  induction k,hk using Nat.le_induction with
  | base =>
    rw [sum_range_succ,sum_range_succ,sum_range_one,pow_zero,one_mul,
      (wt_mult n).map_mul_of_coprime (hc.pow_left 1),
      (wt_mult n).map_mul_of_coprime (hc.pow_left 2),wt_apply hp (by decide : 0<1),
      wt_apply hp (by decide : 0<2),if_pos ha,if_pos ha]
    norm_num [cutCoeff]
    linear_combination weight n d * second_difference hp hd X
  | succ k hk ih =>
    rw [sum_range_succ,ih,(wt_mult n).map_mul_of_coprime (hc.pow_left _),
      wt_apply hp (Nat.succ_pos _),if_pos ha,cutCoeff,if_neg (by omega),if_neg (by omega)]
    ring

theorem score_zero (hp : p.Prime) (ha : adjust n p) (hd : p^2∣R) (hr : 0<R) (X : ℕ) :
    score n X R=0 := by
  let k := R.factorization p
  let m := R/p^k
  have hk : 2≤k := (hp.pow_dvd_iff_le_factorization hr.ne').mp hd
  have hc : p.Coprime m := Nat.coprime_ordCompl hp hr.ne'
  have he : p^k*m=R := Nat.ordProj_mul_ordCompl_eq_self R p
  have hm : 0 < m := Nat.pos_of_mul_pos_left (he.symm ▸ hr : 0<p^k*m)
  rw [score,← he,Local.divisor_product (hc.pow_left k),sum_comm]
  apply sum_eq_zero
  intro d hd
  rw [Nat.sum_divisors_prime_pow hp]
  have h := (Nat.mem_divisors.mp hd).1
  exact adjust_column hp ha (Nat.pos_of_dvd_of_pos h hm) (hc.of_dvd_right h) hk X

theorem common_square (hp : p.Prime) (ha : adjust n p) (h : p∣R)
    (he : R+8*x^4=8*n+1) : p^2∣R := by
  have h₂ : p≠2 := by have := ha.1;omega
  have hm : p∣8*n+1 := (dvd_pow_self _ (by decide : 2≠0)).trans ha.2
  have hv : 8*x^4 ≡ 8*n+1 [MOD p] := by
    rw [← he]
    simpa using ((Nat.modEq_zero_iff_dvd.mpr h).symm.add_right (8*x^4))
  have hx := Wide.root_zero hp h₂ (dvd_refl _) hm hv
  have h₁ : p^2∣8*x^4 := dvd_mul_of_dvd_right
    ((pow_dvd_pow p (by decide : 2≤4)).trans (pow_dvd_pow_of_dvd hx 4)) _
  exact (Nat.dvd_add_iff_left h₁).mpr (by rw [he]; exact ha.2)

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

open Wide (height)
open Window (norms budget)
open OMA.S_oeis_a262954 (a)

theorem score_le (hx : x^4<n) (hl : 8*n+1≤X) :
    |score n X (res n x)| ≤ |norms n x 1 0| * (log X+eulerMascheroniConstant) := by
  have he : res n x+8*x^4=8*n+1 := by unfold res;omega
  have hr : res n x%8=1 := by unfold res;omega
  have hp : 1≤res n x := by omega
  have hh : 0≤ log (res n x:ℝ) := log_nonneg (by exact_mod_cast hp)
  have ht : log (res n x:ℝ)≤ log X := log_le_log (by positivity)
    (by exact_mod_cast (show res n x≤X by omega))
  have hg := Uniform.gamma_range.1
  by_cases hc : clear n (res n x)
  · rw [hc.score_eq hr,norms,one_mul,zero_mul,add_zero,abs_mul,
      abs_of_nonneg (by linarith : 0≤ log X+eulerMascheroniConstant-log (res n x:ℝ)/2)]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (abs_nonneg _)
  unfold clear at hc
  push Not at hc
  obtain ⟨p,hp',hd,ha⟩ := hc
  rw [score_zero hp' ha (common_square hp' ha hd he) hp,abs_zero]
  exact mul_nonneg (abs_nonneg _) (by linarith)

theorem score_total (hn : 40000000<n) (hl : 8*n+1≤X) :
    ∑ x∈range (height n), |score n X (res n x)| ≤
    budget n * (log X+eulerMascheroniConstant) := by
  apply (sum_le_sum (fun x hx => score_le ((Wide.setup hn).lt (mem_range.mp hx)) hl)).trans
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right
    (Window.oriented.all_norms (by norm_num [Window.oriented] : Window.oriented 1 0) hn)
    (add_nonneg (log_nonneg (by exact_mod_cast (by omega : 1≤X))) Uniform.gamma_range.1)

def actual (n X : ℕ) := ∑ x∈range (height n), score n X (res n x)
def shortfall (n X : ℕ) := height n * forecast (rated n) X - actual n X

theorem shortfall_le (hn : 40000000<n) (hl : 8*n+1≤X) :
    height n / (6:ℝ) - budget n * (log X+eulerMascheroniConstant) ≤ shortfall n X := by
  unfold shortfall
  apply sub_le_sub
  · rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (uniform_forecast n (by omega)) (Nat.cast_nonneg _)
  exact ((le_abs_self _).trans (abs_sum_le_sum_abs ..)).trans (score_total hn hl)

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}
open SplitSieve (point)
open OMA.S_oeis_a262954 (P)
variable {S : Finset ℕ}

def emptyLine (n b L : ℕ) := ∀ i<L, ¬∃ y, OMA.S_oeis_a262954.P n (point n (b+i)) y

theorem empty_half (hf : ¬GoalAt n) (L : ℕ) :
    emptyLine n 0 L ∨ emptyLine n L L := by
  by_cases h : emptyLine n 0 L
  · exact .inl h
  unfold emptyLine at h
  push Not at h
  obtain ⟨i,hi,y,hy⟩ := h
  right
  rintro j hj ⟨z,hz⟩
  exact hf (ofTwo hy hz (.inl (by unfold point;omega)))

theorem empty_score (hf : ¬GoalAt n) (hn : (2*H)^4≤n) (hh : b+L≤H)
    (he : emptyLine n b L) (hi : i<L) (X : ℕ) :
    score n X (res n (point n (b+i))) = 0 := by
  have hu : b+i<H := by omega
  have hs := MainWeight.miss_zero hf hn hu (he i hi)
  let m := res n (point n (b+i))
  have hm : m+8*point n (b+i)^4=8*n+1 := by
    have hx : point n (b+i)^4<n := (phase_spec hn hu).1
    unfold m res;omega
  have h₀ : m%8=1 := by unfold m res;omega
  change score n X m=0
  by_cases hc : clear n m
  · change sigma 1 m=0 at hs
    rw [hc.score_eq h₀,hs,Int.cast_zero,zero_mul]
  unfold clear at hc
  push Not at hc
  obtain ⟨p,hp,hd,ha⟩ := hc
  exact score_zero hp ha (common_square hp ha hd hm) (by omega) X

def hits (n d b L : ℕ) :=
    (range L).filter fun i => point n (b+i)%d ∈ blocked n d

theorem score_hits (hn : (2*H)^4≤n) (hh : b+L≤H) (hx : 8*n+1≤X) :
    ∑ i∈range L,score n X (res n (point n (b+i))) =
    ∑ d∈Icc 1 X,(hits n d b L).card * (weight n d*kernel X d) := by
  have he (i) (hi : i∈range L) :
      (res n (point n (b+i))).divisors =
      (Icc 1 X).filter (fun d => point n (b+i)%d ∈ blocked n d) := by
    have hu : b+i<H := by have := mem_range.mp hi;omega
    have ht : point n (b+i)^4<n := (phase_spec hn hu).1
    have hm : 0<res n (point n (b+i)) := by unfold res;omega
    have hl : res n (point n (b+i))≤X := by unfold res;omega
    ext d
    rw [Nat.mem_divisors,mem_filter,mem_Icc]
    by_cases hd : 0<d
    · rw [Straight.block_iff hd ht]
      exact ⟨fun h => ⟨⟨hd,(Nat.le_of_dvd hm h.1).trans hl⟩,h.1⟩,fun h => ⟨h.2,hm.ne'⟩⟩
    exact ⟨fun h => (hd (Nat.pos_of_dvd_of_pos h.1 hm)).elim,fun h => (hd h.1.1).elim⟩
  unfold score
  have eq (i) (hi : i∈range L) := congrArg (fun s : Finset ℕ => ∑ d∈s, weight n d*kernel X d) (he i hi)
  rw [sum_congr rfl eq]
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}
open SplitSieve (point)
variable {S : Finset ℕ}

def centered (n X b L : ℕ) :=
    ∑ d∈Icc 1 X, (weight n d*kernel X d) *
        ((hits n d b L).card - (L:ℝ)*(blocked n d).card/d)

theorem centered_eq (hn : (2*H)^4≤n) (hh : b+L≤H) (hx : 8*n+1≤X) :
    centered n X b L =
    (∑ i∈range L, score n X (res n (point n (b+i)))) - L*forecast (rated n) X := by
  rw [score_hits hn hh hx,forecast,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun d _ => by rw [rated_apply];ring

theorem empty_centered (hf : ¬GoalAt n) (hn : (2*H)^4≤n) (hh : b+L≤H) (hx : 8*n+1≤X)
    (he : emptyLine n b L) : centered n X b L ≤ -(L:ℝ)/6 := by
  rw [centered_eq hn hh hx,sum_eq_zero (fun i hi => empty_score hf hn hh he (mem_range.mp hi) X),
    zero_sub,neg_div,neg_le_neg_iff,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (uniform_forecast n (by omega)) (Nat.cast_nonneg _)

theorem shortfall_required (hf : ¬GoalAt n) (hn : (4*L)^4≤n) :
    ∃ b, (b=0 ∨ b=L) ∧ ∀ X : ℕ, 8*n+1≤X → centered n X b L ≤ -(L:ℝ)/6 := by
  have hh : (2*(2*L))^4≤n := by rw [show 2*(2*L)=4*L by omega]; exact hn
  rcases empty_half hf L with h|h
  · exact ⟨0,.inl rfl,fun _ hx => empty_centered hf hh (by omega) hx h⟩
  exact ⟨L,.inr rfl,fun _ hx => empty_centered hf hh (by omega) hx h⟩

theorem goal_of_centered (hn : (4*L)^4≤n)
    (h : ∀ b, (b=0 ∨ b=L) → ∃ X, 8*n+1≤X ∧ -(L:ℝ)/6 < centered n X b L) : GoalAt n := by
  by_contra hf
  obtain ⟨b,hb,hh⟩ := shortfall_required hf hn
  obtain ⟨X,hx,hv⟩ := h b hb
  exact hv.not_ge (hh X hx)

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}
open SplitSieve (point)
variable {S : Finset ℕ}
open MainWeight (roughSet)
open LowFreq (smear blockSum band nonzero highBand)

def tax (n X d : ℕ) := weight n d*kernel X d*(chi 1 d:ℝ)

def oscillation (n X b i : ℕ) : ℂ :=
  ∑ d∈roughSet 2 X,(tax n X d:ℂ)*LowFreq.packet n 1 b d i

theorem tax_packet (hd : d∈roughSet 2 X) (n b i : ℕ) :
    (tax n X d:ℂ)*LowFreq.packet n 1 b d i =
      (↑((weight n d*kernel X d)*((hits n d (b+i) 1).card -
        (1:ℝ)*(blocked n d).card/d)):ℂ) := by
  have hm : Bilinear.smooth 2 1 := fun p hp h => (hp.not_dvd_one h).elim
  have hp := (Wide.odd_mem.mp hd).1
  have ho := (Wide.odd_mem.mp hd).2.2
  rw [LowFreq.packet_eq (by decide : 1<2) hm (mem_filter.mp hd).2 hp,Short.single,if_pos ho,
    hits,tax,one_mul]
  simp only [range_one,filter_singleton,add_zero]
  unfold chi
  split_ifs <;> norm_num <;> ring

theorem osc_centered (n X b i : ℕ) :
    oscillation n X b i = (centered n X (b+i) 1:ℂ) := by
  rw [oscillation,centered,Complex.ofReal_sum]
  apply Eq.trans (sum_congr rfl fun _ hd => tax_packet hd n b i)
  simp only [Nat.cast_one]
  apply sum_subset (filter_subset ..)
  intro d hd hn
  have ho : d%2≠1 := fun h => hn (Wide.odd_mem.mpr ⟨(mem_Icc.mp hd).1,(mem_Icc.mp hd).2,h⟩)
  simp [hits,Window.blocked_even ho]

theorem osc_empty (hf : ¬GoalAt n) (hn : (2*H)^4≤n) (hh : b+L≤H) (hx : 8*n+1≤X)
    (he : emptyLine n b L) (hi : i<L) :
    oscillation n X b i = -(forecast (rated n) X:ℂ) := by
  rw [osc_centered,centered_eq hn (by omega : b+i+1≤H) hx,sum_range_one,add_zero,
    empty_score hf hn hh he hi X]
  simp

def tones (T : ℕ → Finset ℕ) (n X b W j : ℕ) :=
  ∑ d∈roughSet 2 X,(tax n X d:ℂ)*blockSum T n 1 b W 1 j d

theorem osc_apply (n X b W j : ℕ) :
    smear W 1 j (oscillation n X b) 0 = tones nonzero n X b W j := by
  unfold oscillation tones
  rw [LowFreq.smear_sum]
  exact sum_congr rfl fun d _ => by rw [LowFreq.smear_mul,LowFreq.apply_packet]

theorem tones_empty (hf : ¬GoalAt n) (hn : (2*H)^4≤n) (hh : b+L≤H) (hx : 8*n+1≤X)
    (he : emptyLine n b L) (hw : 0<W) (hj : j*(W-1)<L) :
    tones nonzero n X b W j = -(forecast (rated n) X:ℂ) := by
  rw [← osc_apply]
  exact Explicit.smear_const hw (fun _ hi => osc_empty hf hn hh hx he hi) (by omega)

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}
open SplitSieve (point)
variable {S : Finset ℕ}
open MainWeight (roughSet)
open LowFreq (smear blockSum band nonzero highBand)

theorem weight_bound (n d : ℕ) : |weight n d| ≤ (d:ℝ) := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp [(wt_mult n).1]
  | prime_pow p k hp hk =>
    have h₂ : (2:ℝ) ≤ ↑(p^k:ℕ) := by exact_mod_cast hp.two_le.trans (Nat.le_self_pow hk.ne' p)
    rw [Nat.cast_pow] at h₂
    rw [wt_apply hp hk]
    split
    · unfold cutCoeff;split_ifs <;> norm_num <;> linarith
    rw [sign_res];split_ifs <;> simp [abs_pow,zero_pow hk.ne'] <;> linarith
  | coprime d e hd he hc ihd ihe =>
    rw [(wt_mult n).map_mul_of_coprime hc,abs_mul,Nat.cast_mul]
    exact mul_le_mul ihd ihe (abs_nonneg _) (Nat.cast_nonneg _)

theorem kernel_le (hd : 0<d) (hl : d≤X) : |kernel X d|≤(X:ℝ) := by
  have hx := hd.trans_le hl
  have he := log_le_log (show (0:ℝ)<d by positivity) (Nat.cast_le.mpr hl)
  have hh := log_nonneg (show 1≤(d:ℝ) by exact_mod_cast hd)
  have ht := log_le_sub_one_of_pos (show (0:ℝ)<X by positivity)
  obtain ⟨h₀,h₁⟩ := Uniform.gamma_range
  rw [kernel,abs_le]
  constructor <;> linarith

theorem tax_le (hd : d∈roughSet 2 X) (n : ℕ) : |tax n X d| ≤ (X:ℝ)^2 := by
  obtain ⟨hp,hl,_⟩ := Wide.odd_mem.mp hd
  rw [tax,abs_mul,abs_mul,Window.amp_chi,mul_one,sq]
  exact mul_le_mul ((weight_bound n d).trans (Nat.cast_le.mpr hl)) (kernel_le hp hl)
    (abs_nonneg _) (Nat.cast_nonneg _)

theorem tones_split (n X b W j : ℕ) :
    tones nonzero n X b W j - tones (fun d => band d W) n X b W j =
    tones (highBand W) n X b W j := by
  rw [tones,tones,tones,← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [← mul_sub,blockSum,blockSum,blockSum,← mul_sub,← sum_sub_distrib]
  have hs : band d W ⊆ nonzero d := filter_subset ..
  simp only [highBand,sum_sdiff_eq_sub hs]

theorem high_price (hw : 0<W) (n X b j : ℕ) :
    ‖tones (highBand W) n X b W j‖ ≤ (X:ℝ)^4*(1/2)^j := by
  apply (norm_sum_le ..).trans
  apply le_trans (b:=∑ _d∈roughSet 2 X,(X:ℝ)^2*(X*(1/2:ℝ)^j))
  · apply sum_le_sum
    intro d hd
    obtain ⟨hp,hl,_⟩ := Wide.odd_mem.mp hd
    rw [_root_.norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul (tax_le hd _) _ (norm_nonneg _) (by positivity)
    apply (LowFreq.high_block hw hp n 1 b 1 j).trans
    rw [Nat.cast_one,one_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact Nat.cast_le.mpr ((card_le_card (show blocked n d ⊆ range d from filter_subset ..)).trans
      ((card_range _).le.trans hl))
  rw [sum_const,nsmul_eq_mul]
  have hh : (roughSet 2 X).card≤X :=
    (card_le_card (show roughSet 2 X ⊆ Icc 1 X from filter_subset ..)).trans (by simp)
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) (by positivity)).trans_eq
  ring

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}
open SplitSieve (point)
variable {S : Finset ℕ}
open MainWeight (roughSet)
open LowFreq (smear blockSum band nonzero highBand)

open Spectrum (bits)

def rounds (n : ℕ) := 4*bits n+4
def span (n L : ℕ) := (L-1)/rounds n + 1

theorem span_ok (hl : 0<L) (n : ℕ) :
    0 < span n L ∧ rounds n*(span n L-1)<L := by
  rw [span,Nat.add_sub_cancel]
  exact ⟨Nat.succ_pos _,(Nat.mul_div_le _ _).trans_lt (by omega)⟩

theorem high_small (hw : 0<W) (n b : ℕ) :
    ‖tones (highBand W) n (8*n+1) b W (rounds n)‖ ≤ 1/16 := by
  apply (high_price hw n _ b _).trans
  have hh : ((↑(8*n+1:ℕ)):ℝ) ≤ 2^bits n := by exact_mod_cast Majority.precision n
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 4)
    (by positivity)).trans
  rw [rounds,mul_comm 4,pow_add,← pow_mul,div_pow,one_pow]
  norm_num

def lowPart (n b W : ℕ) := (tones (fun d => band d W) n (8*n+1) b W (rounds n)).re

theorem low_empty (hf : ¬GoalAt n) (hn : (2*H)^4≤n) (hh : b+L≤H)
    (he : emptyLine n b L) (hw : 0<W) (hj : rounds n*(W-1)<L) :
    lowPart n b W < -(1/10:ℝ) := by
  have hh' := tones_empty hf hn hh le_rfl he hw hj
  have ht := high_small hw n b
  rw [← tones_split,hh'] at ht
  have h := (Complex.abs_re_le_norm _).trans ht
  rw [Complex.sub_re,Complex.neg_re,Complex.ofReal_re] at h
  unfold lowPart
  linarith only [(abs_le.mp h).1,uniform_forecast n (show 0<8*n+1 by omega)]

theorem forced_low (hf : ¬GoalAt n) (hn : (4*L)^4≤n) :
    ∃ b, (b=0 ∨ b=L) ∧ ∀ W, 0<W → rounds n*(W-1)<L → lowPart n b W < -(1/10:ℝ) := by
  have hh : (2*(2*L))^4≤n := by rw [show 2*(2*L)=4*L by omega]; exact hn
  rcases empty_half hf L with h|h
  · exact ⟨0,.inl rfl,fun _ hw hj => low_empty hf hh (by omega) h hw hj⟩
  exact ⟨L,.inr rfl,fun _ hw hj => low_empty hf hh (by omega) h hw hj⟩

theorem direct_low (hf : ¬GoalAt n) (hn : (4*L)^4≤n) (hl : 0<L) :
    lowPart n 0 (span n L) < -(1/10:ℝ) ∨ lowPart n L (span n L) < -(1/10:ℝ) := by
  obtain ⟨b,hb,h⟩ := forced_low hf hn
  have hv := h _ (span_ok hl n).1 (span_ok hl n).2
  rcases hb with hb|hb <;> rw [hb] at hv
  · exact .inl hv
  exact .inr hv

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

theorem odd_count_error (hd : 0 < d) (X : ℕ) :
    |2 * tot oddId (X/d) - X/(d:ℝ)| ≤ 1 := by
  rw [tot_odd]
  have h₁ : (↑(X/d:ℕ):ℝ) ≤ (X:ℝ)/d := Nat.cast_div_le
  have h₂ := Nat.lt_floor_add_one ((X:ℝ)/d)
  rw [Nat.floor_div_eq_div] at h₂
  have h₃ : 2 * (↑((X/d+1)/2:ℕ):ℝ) ≤ ↑(X/d:ℕ)+1 := by
    exact_mod_cast (show 2*((X/d+1)/2) ≤ X/d+1 by omega)
  have h₄ : (↑(X/d:ℕ):ℝ) ≤ 2 * ↑((X/d+1)/2:ℕ) := by
    exact_mod_cast (show X/d ≤ 2*((X/d+1)/2) by omega)
  rw [abs_le]
  constructor <;> linarith

theorem avg_base_error (X : ℕ) :
    |2*tot signOdd X - X*avg base X| ≤ X := by
  rw [← base_odd,tot_conv,avg,mul_sum,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (plus_bound X)
  refine sum_le_sum fun d hd => ?_
  rw [show 2 * (base d * tot oddId (X/d)) - X * (base d / (d:ℝ)) =
    base d * (2*tot oddId (X/d)-X/(d:ℝ)) by ring,abs_mul,base_abs]
  exact mul_le_of_le_one_right (plus_nn _) (odd_count_error (mem_Icc.mp hd).1 X)

theorem avg_base_bound (X : ℕ) : |avg base X| ≤ 3 := by
  rcases Nat.eq_zero_or_pos X with h|h
  · simp [h,avg]
  have hl : (1:ℝ)≤X := by exact_mod_cast h
  have ha := abs_le.mp (avg_base_error X)
  have hh : |(X:ℝ)*avg base X|≤X*3 := by
    rw [tot_sign] at ha
    rw [abs_le]
    split at ha <;> constructor <;> linarith
  rw [abs_mul,Nat.abs_cast] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

open A262954.Uniform (harm)
theorem avg_odd_harm (n : ℕ) :
    avg oddId n = harm n - harm (n/2)/2 := by
  have he (k : ℕ) : harm (k+1) = harm k + 1/↑(k+1:ℕ) := by
    rw [Uniform.harm_eq,Uniform.harm_eq,sum_Icc_succ_top (by omega)]
  induction n with
  | zero => simp [avg,harm]
  | succ n ih =>
    rw [avg_next,ih,he,odd_apply]
    split
    next h =>
      rw [show (n+1)/2=n/2 by omega];ring
    next h =>
      rw [show (n+1)/2=n/2+1 by omega,he]
      have h₁ : (↑(n+1:ℕ):ℝ)=2*↑(n/2+1:ℕ) := by exact_mod_cast (show n+1=2*(n/2+1) by omega)
      rw [h₁];ring

def cOdd := (eulerMascheroniConstant + log 2)/2

theorem odd_c_bounds : 0 ≤ cOdd ∧ cOdd ≤ 1 := by
  unfold cOdd
  constructor <;> linarith [Uniform.gamma_range.1,Uniform.gamma_range.2,
    log_two_lt_d9,log_two_gt_d9]

def cover (n : ℕ) (t : ℝ) := (n:ℝ)≤t ∧ t≤(n:ℝ)+1

theorem harm_near (hu : 0<u) (hh : cover n u) :
    |harm n - log u - eulerMascheroniConstant| ≤ 1/u := by
  refine abs_le.mpr ⟨?_, Uniform.harm_up hu hh.1⟩
  have he := (eulerMascheroniConstant_lt_eulerMascheroniSeq' (n+1)).le
  rw [eulerMascheroniSeq',if_neg (Nat.succ_ne_zero _),harmonic_succ] at he
  push_cast at he
  have ht := log_le_log hu hh.2
  have hv := one_div_le_one_div_of_le hu hh.2
  rw [one_div] at hv
  unfold harm
  linarith only [he,ht,hv]

theorem avg_odd_near (hu : 0<u) (hh : cover n u) :
    |avg oddId n - log u/2 - cOdd| ≤ 2/u := by
  have ha : cover (n/2) (u/2) := by
    have h₁ : 2*(↑(n/2:ℕ):ℝ) ≤ n := by exact_mod_cast (show 2*(n/2)≤n by omega)
    have h₂ : (n:ℝ)+1 ≤ 2*(↑(n/2:ℕ)+1:ℝ) := by exact_mod_cast (show n+1≤2*(n/2+1) by omega)
    constructor <;> linarith [hh.1,hh.2]
  have h := abs_le.mp (harm_near (by positivity) ha)
  rw [log_div hu.ne' (by norm_num),show 1/(u/2)=2/u by ring] at h
  have h' := abs_le.mp (harm_near hu hh)
  rw [avg_odd_harm,cOdd,abs_le]
  rw [show 2/u=2*(1/u) by ring] at h ⊢
  constructor <;> linarith

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

def logAvg (f : AF) (u : ℝ) :=
  ∑ k∈Icc 1 ⌊u⌋₊, f k/k * (log u - log k)

def defect (u : ℝ) := logAvg oddId u - (log u)^2/4 - cOdd*log u

theorem floor_cover (hu : 0≤u) : cover ⌊u⌋₊ u :=
  ⟨Nat.floor_le hu,(Nat.lt_floor_add_one u).le⟩

theorem logAvg_cover (h : cover n u) (f : AF) :
    logAvg f u = ∑ k∈Icc 1 n, f k/k * (log u - log k) := by
  unfold logAvg
  rcases lt_or_eq_of_le h.2 with he|he
  · rw [Nat.floor_eq_iff (by linarith [h.1] : 0≤u) |>.mpr ⟨h.1,he⟩]
  have hu : u=↑(n+1:ℕ) := by push_cast; exact he
  rw [hu,Nat.floor_natCast,sum_Icc_succ_top (by omega),sub_self,mul_zero,add_zero]

theorem logAvg_diff (h : cover n u) (h' : cover n v) (f : AF) :
    logAvg f v-logAvg f u = avg f n*(log v-log u) := by
  rw [logAvg_cover h,logAvg_cover h',avg,sum_mul,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem logAvg_one (f : AF) : logAvg f 1=0 := by simp [logAvg]
theorem defect_one : defect 1=0 := by simp [defect,logAvg_one]

theorem log_ratio (hu : 0<u) (hv : u≤v) (hw : v≤2*u) :
    (1/u)*(log v-log u) ≤ 2*(1/u-1/v) := by
  have hv' := hu.trans_le hv
  have he := log_le_sub_one_of_pos (show 0<v/u by positivity)
  rw [log_div hv'.ne' hu.ne'] at he
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0≤1/u)).trans
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hw)]

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

theorem logarithmic_variation {F : ℝ → ℝ} (hu : 1≤u) (huv : u≤v)
    (hb : ∀ ⦃a b : ℝ⦄ ⦃k : ℕ⦄, u≤a → a≤b → b≤v → cover k a → cover k b →
      |F b-F a| ≤ 4*(1/a-1/b)) :
    |F v-F u| ≤ 4*(1/u-1/v) := by
  suffices ∀ k : ℕ, ∀ b : ℝ, u≤b → b≤v → cover k b →
      |F b-F u| ≤ 4*(1/u-1/b) from
    this _ v huv le_rfl (floor_cover (by linarith))
  intro k
  induction k with
  | zero =>
    intro b h₁ h₂ h₃
    exact hb le_rfl h₁ h₂ ⟨by simp;linarith,h₁.trans h₃.2⟩ h₃
  | succ k ih =>
    intro b h₁ h₂ h₃
    by_cases h : (↑(k+1:ℕ):ℝ)≤u
    · exact hb le_rfl h₁ h₂ ⟨h,h₁.trans h₃.2⟩ h₃
    have ha := le_of_not_ge h
    have hc := h₃.1
    have hf := ih _ ha (hc.trans h₂) (by constructor <;> push_cast <;> linarith)
    have hg := hb ha hc h₂ ⟨le_rfl,by linarith⟩ h₃
    exact (abs_sub_le _ _ _).trans (by linarith only [hf,hg])

theorem defect_bound (hu : 1≤u) (hv : u≤v) :
    |defect v-defect u| ≤ 4*(1/u-1/v) := by
  apply logarithmic_variation hu hv
  intro a b k h₁ h₂ _ ha hb
  have hp : 0<a := by linarith
  have hq := hp.trans_le h₂
  have hh : b≤2*a := by linarith [ha.1,hb.2]
  have hl := log_le_log hp h₂
  have he : |avg oddId k - (log b+log a)/4 - cOdd|≤2/a := by
    have hx := abs_le.mp (avg_odd_near hp ha)
    have hy := abs_le.mp (avg_odd_near hq hb)
    have hz := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) hp h₂
    rw [abs_le]
    constructor <;> linarith
  rw [show defect b-defect a = (avg oddId k - (log b+log a)/4 - cOdd)*(log b-log a) by
    unfold defect;linear_combination logAvg_diff ha hb oddId,
    abs_mul,abs_of_nonneg (sub_nonneg.mpr hl)]
  apply (mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hl)).trans
  rw [show 2/a=2*(1/a) by ring]
  linarith only [log_ratio hp h₂ hh]

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

theorem avg_tail (hn : 0<n) (hm : n≤ m) :
    (avg signOdd m - avg signOdd n + (1-tot signOdd m)/m ≤ (1-tot signOdd n)/n) ∧
    (avg signOdd n - avg signOdd m + tot signOdd m/m ≤ tot signOdd n/n) := by
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hmp := hn.trans_le hm
    have hc : (m:ℝ)≤↑(m+1:ℕ) := by exact_mod_cast Nat.le_succ m
    have ht := tot_sign_nn m
    have ht' : 0≤1-tot signOdd m := by rw [tot_sign];split <;> norm_num
    have h₁ := div_le_div_of_nonneg_left ht (by positivity) hc
    have h₂ := div_le_div_of_nonneg_left ht' (by positivity) hc
    rw [avg_next,tot_next,add_div,← sub_sub,sub_div (1-tot signOdd m)]
    constructor <;> linarith only [ih,h₁,h₂]

theorem avg_sign_tail (hn : 0<n) (hm : n≤ m) :
    |avg signOdd m-avg signOdd n| ≤ 1/n := by
  have he := avg_tail hn hm
  have h (k) : 0≤tot signOdd k ∧ tot signOdd k≤1 := by
    rw [tot_sign];split <;> norm_num
  have ha := div_nonneg (h m).1 (Nat.cast_nonneg (α:=ℝ) m)
  have hb := div_nonneg (sub_nonneg.mpr (h m).2) (Nat.cast_nonneg (α:=ℝ) m)
  have hc := div_le_div_of_nonneg_right (h n).2 (Nat.cast_nonneg (α:=ℝ) n)
  have hd := div_le_div_of_nonneg_right (sub_le_self 1 (h n).1) (Nat.cast_nonneg (α:=ℝ) n)
  rw [abs_le]
  constructor <;> linarith only [he,ha,hb,hc,hd]

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

theorem sign_log (hu : 1≤u) (hn : u≤n) :
    |logAvg signOdd u-avg signOdd n*log u| ≤ 4 := by
  let F : ℝ → ℝ := fun t => logAvg signOdd t-avg signOdd n*log t
  have h (a b : ℝ) (k : ℕ) (h₁ : 1≤a) (h₂ : a≤b) (h₃ : b≤u)
      (ha : cover k a) (hb : cover k b) :
      |F b - F a| ≤ 4*(1/a-1/b) := by
    rcases Nat.eq_zero_or_pos k with hk|hk
    · have he : a=b := by have := hb.2;rw [hk,Nat.cast_zero] at this;linarith
      rw [he,sub_self,sub_self,abs_zero,mul_zero]
    have hp : 0<a := by linarith
    have hh : b≤2*a := by linarith [ha.1,hb.2]
    have hl := log_le_log hp h₂
    have hv : (k:ℝ)≤n := by linarith [ha.1]
    have ht : (1:ℝ)/k≤2/a := by
      rw [div_le_div_iff₀ (by positivity) hp]
      linarith [ha.2,show (1:ℝ)≤k by exact_mod_cast hk]
    have he := (avg_sign_tail hk (Nat.cast_le.mp hv)).trans ht
    rw [show F b-F a = (avg signOdd k-avg signOdd n)*(log b-log a) by
      unfold F;linear_combination logAvg_diff ha hb signOdd,
      abs_mul,abs_of_nonneg (sub_nonneg.mpr hl),abs_sub_comm]
    apply (mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hl)).trans
    rw [show 2/a=2*(1/a) by ring]
    linarith only [log_ratio hp h₂ hh]
  have hh := logarithmic_variation (F:=F) le_rfl hu (fun {_ _ _} => h _ _ _)
  rw [show F 1=0 by simp [F,logAvg_one],sub_zero,div_one] at hh
  exact hh.trans (by have : 0 < u := by linarith
                     linarith [show 0≤1/u by positivity])

theorem avg_sign_upper (n : ℕ) : avg signOdd n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with hn|hn
  · simp [hn,avg]
  have h := (avg_tail (by decide : 0<1) hn).1
  have hh : 0≤(1-tot signOdd n)/n := by
    rw [tot_sign];split <;> apply div_nonneg <;> first | norm_num | positivity
  rw [show avg signOdd 1=1 by simp [avg,sign_one],tot_sign 1] at h
  norm_num at h
  linarith

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

theorem defect_step (he : 0<e) (hd : 0<d) (hl : e*(d+1)≤X) :
    |defect (X/((e:ℝ)*d)) - defect (X/((e:ℝ)*(d+1)))| ≤ 4*e/X := by
  have hx : 0<X := lt_of_lt_of_le (by positivity) hl
  have hu : 1≤(X:ℝ)/(e*(d+1:ℝ)) := (one_le_div (by positivity)).mpr (by exact_mod_cast hl)
  have hv : (X:ℝ)/(e*(d+1:ℝ))≤(X:ℝ)/(e*d:ℝ) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  apply (defect_bound hu hv).trans_eq
  field_simp
  <;> ring

def remainder (X e n : ℕ) :=
    ∑ d∈Icc 1 n,base d/d * defect (X/((e:ℝ)*d))

theorem remainder_near (he : 0<e) (hn : 1≤n) (hl : e*n≤X) :
    |remainder X e n - avg base n * defect (X/((e:ℝ)*n))| ≤ 12*e*n/X := by
  induction n,hn using Nat.le_induction with
  | base => simp [remainder,avg];positivity
  | succ n hn ih =>
    specialize ih (by nlinarith)
    have hh := mul_le_mul (avg_base_bound n) (defect_step he hn hl) (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at hh
    rw [show remainder X e (n+1)=remainder X e n+
      base (n+1)/↑(n+1:ℕ)*defect (X/((e:ℝ)*↑(n+1:ℕ))) by
        rw [remainder,remainder,sum_Icc_succ_top (by omega)],avg_next]
    rw [add_mul,add_sub_add_right_eq_sub,Nat.cast_add,Nat.cast_one]
    apply (abs_sub_le _ (avg base n*defect (X/((e:ℝ)*n))) _).trans
    rw [← mul_sub]
    apply (add_le_add ih hh).trans_eq
    ring

theorem remainder_bound (he : 0<e) (hl : e≤X) :
    |remainder X e (X/e)|≤24 := by
  have hx := he.trans_le hl
  have hh := Nat.div_pos hl he
  have hl' := Nat.mul_div_le X e
  have hv : 1≤(X:ℝ)/(e*↑(X/e:ℕ)) := (one_le_div (by positivity)).mpr (by exact_mod_cast hl')
  have hu := defect_bound le_rfl hv
  rw [defect_one,sub_zero,div_one] at hu
  have hm := mul_le_mul (avg_base_bound (X/e)) (hu.trans
      (show 4*(1-1/((X:ℝ)/(e*↑(X/e:ℕ))))≤4 by
        linarith [show 0≤1/((X:ℝ)/(e*↑(X/e:ℕ))) by positivity])) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hm
  have hn : 12*(e:ℝ)*↑(X/e:ℕ)/X≤12 := by
    rw [div_le_iff₀ (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl') (by norm_num)
  exact le_trans (abs_sub_abs_le_abs_sub .. |>.trans (remainder_near he hh hl') |>.trans hn
    |> sub_le_iff_le_add.mp) (by linarith)

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

theorem decompose_log (hx : 0<X) (he : 0<e) (hd : 0<d) :
    log (X/((e:ℝ)*d)) = log ((X:ℝ)/e)-log d := by
  rw [← div_div,log_div (by positivity) (by positivity)]

theorem linear_error (he : 0<e) (hl : e≤X) :
    |avg signOdd (X/e) -
      (logAvg base ((X:ℝ)/e)/2 + cOdd * avg base (X/e))| ≤ 2 := by
  have hx := he.trans_le hl
  rw [← base_odd,avg_conv,logAvg,Nat.floor_div_eq_div,sum_div,show avg base (X/e)=∑ d∈Icc 1 (X/e),base d/d from rfl,mul_sum,
    ← sum_add_distrib,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=(∑ d∈Icc 1 (X/e), 2*e*plus d/X))
  · refine sum_le_sum fun d hd => ?_
    obtain ⟨hd₀,hd₁⟩ := mem_Icc.mp hd
    have hh := avg_odd_near (show 0<X/((e:ℝ)*d) by positivity)
      (floor_cover (by positivity))
    rw [← Nat.cast_mul,Nat.floor_div_eq_div,← Nat.div_div_eq_div_mul,Nat.cast_mul,
      decompose_log hx he hd₀] at hh
    apply le_trans _ ((mul_le_mul_of_nonneg_left hh (abs_nonneg (base d/(d:ℝ)))).trans ?_)
    · rw [← abs_mul]
      exact le_of_eq (congrArg abs (by ring))
    rw [abs_div,Nat.abs_cast,base_abs]
    apply le_of_eq
    field_simp
  rw [← sum_div,← mul_sum,div_le_iff₀ (by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (mul_le_mul_of_nonneg_left (plus_bound _) (Nat.cast_nonneg e)).trans
    (by exact_mod_cast Nat.mul_div_le X e)

theorem linear_bound (he : 0<e) (hl : e≤X) :
    |logAvg base ((X:ℝ)/e)| ≤ 12 := by
  have ha := mul_le_mul odd_c_bounds.2 (avg_base_bound (X/e)) (abs_nonneg _) (by norm_num)
  rw [← abs_of_nonneg odd_c_bounds.1,← abs_mul] at ha
  have hh := abs_le.mp ha
  rw [abs_le]
  constructor <;> linarith only [hh,avg_sign_nn (X/e),avg_sign_upper (X/e),
    abs_le.mp (linear_error he hl)]

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

theorem log_convolve (hx : 0<X) (he : 0<e) (f g : AF) :
    logAvg (f*g) ((X:ℝ)/e) =
    ∑ d∈Icc 1 (X/e),f d/d * logAvg g (X/((e:ℝ)*d)) := by
  have ha := conv_sum f g (fun k => (log ((X:ℝ)/e)-log k)/k) (X/e)
  unfold logAvg
  rw [Nat.floor_div_eq_div]
  refine Eq.trans ?_ (ha.trans ?_)
  · exact sum_congr rfl fun _ _ => by ring
  apply sum_congr rfl
  intro d hd
  have hd₀ := (mem_Icc.mp hd).1
  rw [← Nat.cast_mul,Nat.floor_div_eq_div,← Nat.div_div_eq_div_mul,Nat.cast_mul,
    decompose_log hx he hd₀,mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk₀ := (mem_Icc.mp hk).1
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
  ring

def rise (X e : ℕ) : ℝ := max (log X-log e) 0
def ramp (X e : ℕ) := (rise X e)^2/4
def curved (X e : ℕ) := ∑ d∈Icc 1 (X/e),base d/d*ramp X (e*d)

theorem rise_eq (he : 0<e) (hl : e≤X) : rise X e=log ((X:ℝ)/e) := by
  have hx := he.trans_le hl
  rw [rise,max_eq_left (sub_nonneg.mpr (log_le_log (by positivity) (Nat.cast_le.mpr hl))),
    log_div (by positivity) (by positivity)]

theorem rise_zero (hx : 0<X) (hl : X≤e) : rise X e=0 := by
  exact max_eq_right (sub_nonpos.mpr (log_le_log (by positivity) (Nat.cast_le.mpr hl)))

theorem curvature (he : 0<e) (hl : e≤X) :
    logAvg signOdd ((X:ℝ)/e) =
    curved X e + cOdd * logAvg base ((X:ℝ)/e) + remainder X e (X/e) := by
  have hx := he.trans_le hl
  rw [← base_odd,log_convolve hx he,curved,remainder,
    show logAvg base ((X:ℝ)/e) = ∑ d∈Icc 1 (X/e), base d/d*(log ((X:ℝ)/e)-log d) by
      rw [logAvg,Nat.floor_div_eq_div],mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  obtain ⟨hd₀,hd₁⟩ := mem_Icc.mp hd
  have h : e*d≤X := by rw [mul_comm];exact (Nat.le_div_iff_mul_le he).mp hd₁
  rw [defect,ramp,rise_eq (Nat.mul_pos he hd₀) h,Nat.cast_mul,decompose_log hx he hd₀]
  ring

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

theorem curved_zero (hl : X<e) : curved X e=0 := by
  simp [curved,Nat.div_eq_of_lt hl]

theorem curved_bound (hx : 0<X) (he : 0<e) (hn : X≤n) :
    |curved X e - avg signOdd n*rise X e| ≤ 40 := by
  rcases le_or_gt e X with hl|hl
  · have hu : 1≤(X:ℝ)/e := (one_le_div (by positivity)).mpr (Nat.cast_le.mpr hl)
    have hv : (X:ℝ)/e≤n := (div_le_self (by positivity) (by exact_mod_cast he)).trans
      (Nat.cast_le.mpr hn)
    have hh := sign_log hu hv
    rw [curvature he hl] at hh
    have ht := mul_le_mul odd_c_bounds.2 (linear_bound he hl) (abs_nonneg _) (by norm_num)
    rw [← abs_of_nonneg odd_c_bounds.1,← abs_mul] at ht
    rw [rise_eq he hl,abs_le]
    constructor <;> linarith only [abs_le.mp ht,abs_le.mp hh,abs_le.mp (remainder_bound he hl)]
  rw [curved_zero hl,rise_zero hx hl.le,mul_zero,sub_zero,abs_zero]
  norm_num

def curvedSum (f : AF) (X : ℕ) := ∑ d∈Icc 1 X,f d/d*ramp X d

theorem curved_conv (f : AF) (X : ℕ) :
    curvedSum f X = ∑ e∈Icc 1 X, (f*plus) e/e * curved X e := by
  have hh := conv_sum (f*plus) base (fun n => ramp X n/n) X
  rw [mul_assoc,mul_comm plus base,base_inv,mul_one] at hh
  unfold curvedSum
  refine Eq.trans ?_ (hh.trans ?_)
  · exact sum_congr rfl fun d _ => by ring
  apply sum_congr rfl
  intro e _
  rw [curved,mul_sum]
  exact sum_congr rfl fun d _ => by push_cast;ring

theorem curved_extend (f : AF) (hn : X≤n) :
    curvedSum f X = ∑ e∈Icc 1 n, (f*plus) e/e * curved X e := by
  rw [curved_conv]
  apply sum_subset (Icc_subset_Icc le_rfl hn)
  intro e he h
  rw [mem_Icc] at he h
  rw [curved_zero (show X<e by omega),mul_zero]

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
structure Ladder (X A B Y : ℕ) : Prop where
  pos : 0<Y
  lo : Y≤B
  mid : B≤A
  hi : A≤X
  eq : X*Y=A*B

def tent (X A B Y e : ℕ) := rise X e-rise A e-rise B e+rise Y e
def bend (X A B Y d : ℕ) := ramp X d-ramp A d-ramp B d+ramp Y d
def knot (X A B Y e : ℕ) := curved X e-curved A e-curved B e+curved Y e
def bendSum (f : AF) (X A B Y : ℕ) :=
    ∑ d∈Icc 1 X, f d/d * bend X A B Y d

theorem Ladder.logs (w : Ladder X A B Y) :
    log X + log Y = log A + log B := by
  have hy := w.pos
  have hb := hy.trans_le w.lo
  have ha := hb.trans_le w.mid
  have hx := ha.trans_le w.hi
  rw [← log_mul (by positivity) (by positivity),← log_mul (by positivity) (by positivity),
    ← Nat.cast_mul,← Nat.cast_mul,w.eq]

theorem rise_exact (he : 0<e) (hl : e≤X) : rise X e=log X-log e := by
  exact max_eq_left (sub_nonneg.mpr (log_le_log (by positivity) (Nat.cast_le.mpr hl)))

theorem Ladder.peak (w : Ladder X A B Y) (hl : B≤e) (hr : e≤A) :
    tent X A B Y e=log X-log A := by
  have hb := w.pos.trans_le w.lo
  have he := hb.trans_le hl
  rw [tent,rise_exact he (hr.trans w.hi),rise_exact he hr,rise_zero hb hl,
    rise_zero w.pos (w.lo.trans hl)]
  ring

theorem Ladder.tent_nn (w : Ladder X A B Y) (he : 0<e) :
    0≤tent X A B Y e := by
  have hb := w.pos.trans_le w.lo
  have ha := hb.trans_le w.mid
  rcases le_total e B with h|h
  · rw [tent,rise_exact he (h.trans (w.mid.trans w.hi)),rise_exact he (h.trans w.mid),
      rise_exact he h]
    linarith only [w.logs,show log Y-log e ≤ rise Y e from le_max_left ..]
  rcases le_total e A with h'|h'
  · rw [w.peak h h']
    exact sub_nonneg.mpr (log_le_log (by positivity) (Nat.cast_le.mpr w.hi))
  rw [tent,rise_zero ha h',rise_zero hb h,rise_zero w.pos (w.lo.trans h),
    sub_zero,sub_zero,add_zero]
  exact le_max_right ..

theorem Ladder.knot_bound (w : Ladder X A B Y) (he : 0<e) :
    |knot X A B Y e - avg signOdd X*tent X A B Y e| ≤ 160 := by
  have hb := w.pos.trans_le w.lo
  have ha := hb.trans_le w.mid
  have hx := ha.trans_le w.hi
  unfold knot tent
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (curved_bound hx he le_rfl),
    abs_le.mp (curved_bound ha he w.hi),abs_le.mp (curved_bound hb he (w.mid.trans w.hi)),
    abs_le.mp (curved_bound w.pos he (w.lo.trans (w.mid.trans w.hi)))]

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}

theorem curvedSum_extend (f : AF) (hx : 0<X) (hn : X≤n) :
    curvedSum f X = ∑ d∈Icc 1 n, f d/d*ramp X d := by
  apply sum_subset (Icc_subset_Icc le_rfl hn)
  intro d hd h
  rw [mem_Icc] at hd h
  rw [ramp,rise_zero hx (show X≤d by omega)]
  ring

theorem Ladder.conv (w : Ladder X A B Y) (f : AF) :
    bendSum f X A B Y = ∑ e∈Icc 1 X,(f*plus) e/e*knot X A B Y e := by
  have hb := w.pos.trans_le w.lo
  have ha := hb.trans_le w.mid
  have hx := ha.trans_le w.hi
  have hb' := w.mid.trans w.hi
  have hy' := w.lo.trans hb'
  have h : bendSum f X A B Y =
      curvedSum f X-curvedSum f A-curvedSum f B+curvedSum f Y := by
    rw [bendSum,curvedSum_extend f hx le_rfl,curvedSum_extend f ha w.hi,
      curvedSum_extend f hb hb',curvedSum_extend f w.pos hy',
      ← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by unfold bend;ring
  rw [h,curved_conv,curved_extend f w.hi,curved_extend f hb',curved_extend f hy',
    ← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by unfold knot;ring

def bulk (f : AF) (B A : ℕ) := ∑ e∈Icc B A, (f*plus) e/e

theorem Ladder.gain (w : Ladder X A B Y) (hf : ∀ d,0≤(f*plus) d) :
    2/3*(log X-log A)*bulk f B A - 160*avg (f*plus) X ≤ bendSum f X A B Y := by
  have hb := w.pos.trans_le w.lo
  have ha := hb.trans_le w.mid
  have hx := ha.trans_le w.hi
  have hs : Icc B A ⊆ Icc 1 X := Icc_subset_Icc hb w.hi
  rw [w.conv,sub_le_iff_le_add,bulk,mul_sum,avg,mul_sum,← sum_add_distrib]
  apply le_trans (b:=∑ e∈Icc 1 X, (f*plus) e/e * (2/3*tent X A B Y e))
  · apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun e he _ =>
      mul_nonneg (div_nonneg (hf _) (by positivity)) (mul_nonneg (by norm_num)
        (w.tent_nn (mem_Icc.mp he).1))))
    apply sum_le_sum
    intro e he
    rw [w.peak (mem_Icc.mp he).1 (mem_Icc.mp he).2,mul_comm]
  apply sum_le_sum
  intro e he
  have h := (mem_Icc.mp he).1
  have h₁ := mul_le_mul_of_nonneg_right (avg_sign_low hx) (w.tent_nn h)
  have h₂ := (abs_le.mp (w.knot_bound h)).1
  rw [mul_comm 160,← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂]) (div_nonneg (hf _) (by positivity))

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}

def curve (u : ℝ) := (max u 0)^2/4

theorem curve_opposite (u : ℝ) : curve u+curve (-u)=u^2/4 := by
  unfold curve
  rcases le_total u 0 with h|h
  · rw [max_eq_right h,max_eq_left (by linarith)];ring
  rw [max_eq_left h,max_eq_right (by linarith)];ring

theorem curve_dist (ht : 0≤t) (hu : u≤t) (hv : v≤t) :
    |curve u-curve v| ≤ t*|u-v|/2 := by
  have hh : |max u 0-max v 0|≤|u-v| := by
    have he := abs_le.mp (le_refl |u-v|)
    rw [abs_le]
    rcases le_total u 0 with h|h <;> rcases le_total v 0 with h'|h' <;>
      simp only [max_eq_left,max_eq_right,h,h'] <;>
      constructor <;> linarith [abs_nonneg (u-v)]
  have hs : |max u 0+max v 0| ≤ 2*t := by
    rw [abs_of_nonneg (add_nonneg (le_max_right ..) (le_max_right ..)),two_mul]
    exact add_le_add (max_le hu ht) (max_le hv ht)
  rw [curve,curve,← sub_div,sq_sub_sq,mul_comm (max u 0 + max v 0),abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  linarith only [mul_le_mul hh hs (abs_nonneg _) (abs_nonneg _)]

def loss (Z R : ℕ) := (log Z + log R)*|log R - log Z|

theorem ramp_pair (hx : 0<X) (hy : 0<Y) (hd : 0<d) (hq : 0<q)
    (hz : X*Y=Z) (hr : d*q=R) :
    |ramp X d+ramp Y q-(log X-log d)^2/4| ≤ loss Z R/2 := by
  subst Z R
  have h₁ : 0≤log X := log_nonneg (by exact_mod_cast hx)
  have h₂ : 0≤log Y := log_nonneg (by exact_mod_cast hy)
  have h₃ : 0≤log d := log_nonneg (by exact_mod_cast hd)
  have h₄ : 0≤log q := log_nonneg (by exact_mod_cast hq)
  rw [loss,Nat.cast_mul,Nat.cast_mul,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),← curve_opposite]
  change |curve _+curve (log Y - log q)-(curve _+curve _)|≤_
  rw [add_sub_add_left_eq_sub,abs_sub_comm,show log d + log q - (log X+log Y) =
    -(log X - log d)-(log Y-log q) by ring]
  apply curve_dist <;> linarith

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}

def incline (X A B : ℕ) := (log X-log A)*(log X-log B)/2

theorem Ladder.square (w : Ladder X A B Y) (d : ℕ) :
    (log X-log d)^2/4-(log A-log d)^2/4-(log B-log d)^2/4+
      (log Y-log d)^2/4 = incline X A B := by
  rw [show log Y=log A+log B-log X by linarith only [w.logs],incline]
  ring

theorem Ladder.bend_pair (w : Ladder X A B Y) (hd : 0<d) (hq : 0<q) (hr : d*q=R) :
    |bend X A B Y d+bend X A B Y q-incline X A B| ≤ 2*loss (X*Y) R := by
  have hy := w.pos
  have hb := hy.trans_le w.lo
  have ha := hb.trans_le w.mid
  have hx := ha.trans_le w.hi
  rw [bend,bend,← w.square d,abs_le]
  constructor <;> linarith only [abs_le.mp (ramp_pair hx hy hd hq rfl hr),
    abs_le.mp (ramp_pair ha hb hd hq w.eq.symm hr),
    abs_le.mp (ramp_pair hb ha hd hq ((mul_comm _ _).trans w.eq.symm) hr),
    abs_le.mp (ramp_pair hy hx hd hq (mul_comm _ _) hr)]

def bendScore (X A B Y R : ℕ) :=
    ∑ d∈R.divisors, signOdd d * bend X A B Y d

theorem score_pair (hr : R%8=1) (X A B Y : ℕ) :
    2*bendScore X A B Y R - (sigma 1 R:ℝ) * incline X A B =
    ∑ d∈R.divisors, signOdd d * (bend X A B Y d+bend X A B Y (R/d)-incline X A B) := by
  have hp : 0<R := by omega
  have hh : bendScore X A B Y R =
      ∑ d∈R.divisors, signOdd d * bend X A B Y (R/d) := by
    have he (d : ℕ) (hd : d ∈ R.divisors) : R/d ∈ R.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1,hp.ne'⟩
    have hv (d : ℕ) (hd : d ∈ R.divisors) : R/(R/d) = d :=
      Nat.div_div_self (Nat.mem_divisors.mp hd).1 hp.ne'
    refine sum_bij' (fun d _ => R/d) (fun d _ => R/d) he he hv hv ?_
    intro d hd
    have hd' := (Nat.mem_divisors.mp hd).1
    have ho : R%2=1 := by omega
    rw [hv d hd,sign_apply,sign_apply,if_pos (odd_dvd ho hd'),
      if_pos (odd_dvd ho (Nat.div_dvd_of_dvd hd')),Straight.complement_chi hr hd']
  rw [two_mul]
  conv_lhs => lhs;rhs;rw [hh]
  rw [bendScore,sigma,Int.cast_sum,sum_mul,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  rw [sign_apply,if_pos (odd_dvd (by omega : R%2=1) (Nat.mem_divisors.mp hd).1)]
  ring

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}

theorem sign_unit (d : ℕ) : |signOdd d|≤1 := by
  rw [sign_res]
  split_ifs <;> norm_num

theorem Ladder.miss (w : Ladder X A B Y) (hr : R%8=1) (hs : sigma 1 R=0) :
    |bendScore X A B Y R| ≤ (R.divisors.card:ℝ)*loss (X*Y) R := by
  have hp : 0<R := by omega
  have ht : |2*bendScore X A B Y R - (sigma 1 R:ℝ)*incline X A B| ≤
      ∑ _d∈R.divisors,2*loss (X*Y) R := by
    rw [score_pair hr]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro d hd
    have hd' := (Nat.mem_divisors.mp hd).1
    have h₁ := Nat.pos_of_dvd_of_pos hd' hp
    have h₂ := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd') hp
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sign_unit d)).trans
      (w.bend_pair h₁ h₂ (Nat.mul_div_cancel' hd'))
  rw [hs,Int.cast_zero,zero_mul,sub_zero,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    sum_const,nsmul_eq_mul] at ht
  linarith only [ht]

def unram (n : ℕ) : AF :=
  ⟨fun d => if d.Coprime (8*n+1) then rated n d else 0,by simp⟩

theorem unram_apply (n d : ℕ) :
    unram n d = if d.Coprime (8*n+1) then rated n d else 0 := rfl

theorem unram_mult (n : ℕ) : (unram n).IsMultiplicative := by
  refine ⟨by simp [unram_apply,(rated_mult n).1],?_⟩
  intro a b hc
  rw [unram_apply,unram_apply,unram_apply,(rated_mult n).map_mul_of_coprime hc]
  simp only [Nat.coprime_mul_iff_left]
  split_ifs <;> simp_all

theorem unram_nn (n d : ℕ) : 0≤(unram n*plus) d := by
  apply af_nonneg ((unram_mult n).mul plus_mult)
  intro p k hp hk
  rw [conv_pow hp]
  by_cases h : p.Coprime (8*n+1)
  · have hh := local_positive n p k hp hk
    rw [conv_pow hp] at hh
    apply hh.trans_eq
    apply sum_congr rfl
    intro j _
    rw [unram_apply,if_pos (h.pow_left j)]
  apply sum_nonneg
  intro j _
  apply mul_nonneg _ (plus_nn _)
  rcases Nat.eq_zero_or_pos j with hj|hj
  · rw [hj,pow_zero,(unram_mult n).1];norm_num
  rw [unram_apply,if_neg (fun hc => h (hc.of_dvd_left (dvd_pow_self _ hj.ne')))]

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

theorem coprime_clear (h : d.Coprime (8*n+1)) : clear n d := by
  intro p hp hd ha
  have ht : p∣8*n+1 := (dvd_pow_self _ (by decide : 2≠0)).trans ha.2
  exact hp.not_dvd_one (by rw [← h.gcd_eq_one];exact Nat.dvd_gcd hd ht)

theorem unram_eq (n d : ℕ) :
    unram n d = signOdd d * (if d.Coprime (8*n+1) then ((blocked n d).card:ℝ) else 0) := by
  rw [unram_apply,rated_apply]
  split
  next h => rw [(coprime_clear h).wt (dvd_refl _)]
  rw [mul_zero]

theorem clean_res (hx : x^4<n) (hc : x.Coprime (8*n+1)) :
    (res n x).Coprime (8*n+1) := by
  have h : res n x+8*x^4=8*n+1 := by unfold res;omega
  have h₀ : Nat.Coprime 8 (8*n+1) := by
    rw [Nat.Coprime,Nat.gcd_rec]
    simp [show (8*n+1)%8=1 by omega]
  have ht := h₀.mul_left (hc.pow_left 4)
  rw [← h] at ht ⊢
  exact Nat.coprime_self_add_right.mpr (Nat.coprime_add_self_right.mp ht).symm

def cleanLine (n b L : ℕ) :=
    (range L).filter fun i => (point n (b+i)).Coprime (8*n+1)

def cleanHits (n b L d : ℕ) :=
    (cleanLine n b L).filter fun i => point n (b+i)%d ∈ blocked n d

def cleanCount (n b L : ℕ) : ℝ := (cleanLine n b L).card

theorem clean_mod (hn : (2*H)^4≤n) (hh : b+L≤H)
    (hd : 0<d) (hc : ¬d.Coprime (8*n+1)) :
    cleanHits n b L d = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨hi,hb⟩ := mem_filter.mp hi
  obtain ⟨hi,ht⟩ := mem_filter.mp hi
  have hu := mem_range.mp hi
  have hx := (phase_spec hn (show b+i<H by omega)).1
  exact hc ((clean_res hx ht).of_dvd_left ((Straight.block_iff hd hx).mp hb))

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

theorem Ladder.bend_zero (w : Ladder X A B Y) (hd : X≤d) :
    bend X A B Y d=0 := by
  have hb := w.pos.trans_le w.lo
  have ha := hb.trans_le w.mid
  have hx := ha.trans_le w.hi
  have ha' := w.hi.trans hd
  have hb' := w.mid.trans ha'
  simp [bend,ramp,rise_zero hx hd,rise_zero ha ha',rise_zero hb hb',
    rise_zero w.pos (w.lo.trans hb')]

theorem Ladder.score_hits (w : Ladder X A B Y) (hx : (point n i)^4<n) :
    bendScore X A B Y (res n (point n i)) =
    ∑ d∈Icc 1 X with (point n i)%d∈blocked n d,signOdd d * bend X A B Y d := by
  symm
  have hp : 0<res n (point n i) := by unfold res;omega
  have hs : ((Icc 1 X).filter fun d => (point n i)%d∈blocked n d) ⊆ (res n (point n i)).divisors := by
    intro d hd
    obtain ⟨hd,hb⟩ := mem_filter.mp hd
    exact Nat.mem_divisors.mpr ⟨(Straight.block_iff (mem_Icc.mp hd).1 hx).mp hb,hp.ne'⟩
  apply sum_subset hs
  intro d hd h
  have hd' := (Nat.mem_divisors.mp hd).1
  have hd₀ := Nat.pos_of_dvd_of_pos hd' hp
  have hh := (Straight.block_iff hd₀ hx).mpr hd'
  rw [mem_filter,mem_Icc] at h
  rw [w.bend_zero (show X≤d by by_contra hl;exact h ⟨⟨hd₀,by omega⟩,hh⟩),mul_zero]

def cleanError (n b L X A B Y : ℕ) :=
    ∑ d∈Icc 1 X with d.Coprime (8*n+1),signOdd d*bend X A B Y d *
      ((cleanHits n b L d).card - cleanCount n b L * (blocked n d).card/d)

theorem Ladder.clean_eq (w : Ladder X A B Y) (hn : (2*H)^4≤n) (hh : b+L≤H) :
    cleanError n b L X A B Y =
    (∑ i∈cleanLine n b L, bendScore X A B Y (res n (point n (b+i)))) -
      cleanCount n b L * bendSum (unram n) X A B Y := by
  have he (i) (hi : i∈cleanLine n b L) : point n (b+i)^4<n := by
    have ht := mem_range.mp (mem_filter.mp hi).1
    exact (phase_spec hn (show b+i<H by omega)).1
  rw [sum_congr rfl (fun i hi => w.score_hits (he i hi))]
  simp only [sum_filter]
  rw [sum_comm,bendSum,mul_sum,← sum_sub_distrib,cleanError,sum_filter]
  apply sum_congr rfl
  intro d hd
  rw [← sum_filter,sum_const,nsmul_eq_mul,unram_eq]
  change _ = (↑(cleanHits n b L d).card:ℝ) * _ - _
  split
  · ring
  next h =>
    rw [clean_mod hn hh (mem_Icc.mp hd).1 h,card_empty]
    ring

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

def cleanLoss (n b L Z : ℕ) :=
    ∑ i∈cleanLine n b L, ((res n (point n (b+i))).divisors.card:ℝ)*loss Z (res n (point n (b+i)))

def revenue (f : AF) (X A B : ℕ) :=
    2/3*(log X-log A)*bulk f B A - 160*avg (f*plus) X

theorem Ladder.clean_pressure (w : Ladder X A B Y) (hf : ¬GoalAt n) (hn : (2*H)^4≤n)
    (hh : b+L≤H) (he : emptyLine n b L) :
    cleanError n b L X A B Y ≤ cleanLoss n b L (X*Y) -
      cleanCount n b L * revenue (unram n) X A B := by
  rw [w.clean_eq hn hh]
  apply sub_le_sub _ (mul_le_mul_of_nonneg_left (w.gain (unram_nn n)) (by
    unfold cleanCount;positivity))
  refine sum_le_sum fun i hi => (le_abs_self _).trans (w.miss ?_ ?_)
  · unfold res;omega
  have ht := mem_range.mp (mem_filter.mp hi).1
  exact MainWeight.miss_zero hf hn (by omega : b+i<H) (he i ht)

def pressed (n b L : ℕ) : Prop :=
    ∀ X A B Y, Ladder X A B Y → cleanError n b L X A B Y ≤
      cleanLoss n b L (X*Y) - cleanCount n b L * revenue (unram n) X A B

theorem forced_clean (hf : ¬GoalAt n) (hn : (4*L)^4≤n) :
    pressed n 0 L ∨ pressed n L L := by
  have hh : (2*(2*L))^4≤n := by rw [show 2*(2*L)=4*L by omega]; exact hn
  rcases empty_half hf L with h|h
  · exact .inl fun _ _ _ _ w => w.clean_pressure hf hh (by omega) h
  exact .inr fun _ _ _ _ w => w.clean_pressure hf hh (by omega) h

theorem yield_goal (hn : (4*L)^4≤n) (h : ∀ b, b=0 ∨ b=L →
    ∃ X A B Y, Ladder X A B Y ∧ cleanLoss n b L (X*Y) -
      cleanCount n b L * revenue (unram n) X A B < cleanError n b L X A B Y) :
    GoalAt n := by
  by_contra hf
  rcases forced_clean hf hn with hp|hp
  · obtain ⟨_,_,_,_,w,hw⟩ := h 0 (.inl rfl)
    exact hw.not_ge (hp _ _ _ _ w)
  obtain ⟨_,_,_,_,w,hw⟩ := h L (.inr rfl)
  exact hw.not_ge (hp _ _ _ _ w)

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

def surplus (n : ℕ) := unram n*plus

theorem surplus_mult (n : ℕ) : (surplus n).IsMultiplicative := (unram_mult n).mul plus_mult
theorem surplus_nn (n d : ℕ) : 0≤ surplus n d := unram_nn n d

theorem surplus_fresh (hp : p.Prime) (hm : ¬ p∣8*n+1) (hk : 0<k) :
    surplus n (p^k)=(rated n*plus) (p^k) := by
  have hc := hp.coprime_iff_not_dvd.mpr hm
  rw [surplus,conv_pow hp,conv_pow hp]
  refine sum_congr rfl fun j _ => ?_
  rw [unram_apply,if_pos (hc.pow_left j)]

theorem surplus_old (hp : p.Prime) (hm : p∣8*n+1) (hk : 0<k) :
    surplus n (p^k) = if p%4=3 then 2 else 0 := by
  rw [surplus,conv_pow hp,sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · rw [pow_zero,(unram_mult n).1,one_mul,Nat.sub_zero,plus_pow hp hk]
  intro i _ hi
  have h : ¬(p^i).Coprime (8*n+1) := fun hc =>
    (hp.coprime_iff_not_dvd.mp (hc.of_dvd_left (dvd_pow_self _ hi))) hm
  rw [unram_apply,if_neg h,zero_mul]

theorem surplus_at (hp : p.Prime) (n k : ℕ) :
    surplus n (p^(k+1)) =
    if p∣8*n+1 then (if p%4=3 then 2 else 0) else
    if p%4=3 then (2:ℝ)-(blocked n p).card else
    if p=2 then 0 else ((blocked n p).card:ℝ) := by
  split
  next hm => exact surplus_old hp hm (Nat.succ_pos _)
  next hm =>
    rw [surplus_fresh hp hm (Nat.succ_pos _)]
    split
    next hr => exact simple_plus hp hr hm k
    next hr =>
      rw [conv_const hp plus_mult.1 (fun i hi => plus_pow hp hi),if_neg hr,zero_mul,add_zero,
        rated_apply,wt_apply hp (Nat.succ_pos _),if_neg (fun h => hr h.1)]
      split
      next he =>
        subst p
        norm_num [sign_res]
      next he =>
        have ho := hp.eq_two_or_odd.resolve_left he
        rw [sign_res,if_pos (by omega),one_pow,one_mul,roots_simple hp he hm]

theorem surplus_const (hp : p.Prime) (hk : 0<k) (n : ℕ) :
    surplus n (p^k)=surplus n p := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simpa only [zero_add,pow_one] using (surplus_at hp n j).trans (surplus_at hp n 0).symm

theorem surplus_le (hp : p.Prime) (n : ℕ) : surplus n p ≤ 4 := by
  have hh := surplus_at hp n 0
  rw [zero_add,pow_one] at hh
  rw [hh]
  split_ifs <;> first | norm_num1 | skip
  · linarith [Nat.cast_nonneg (α:=ℝ) (blocked n p).card]
  · have h₂ : p≠2 := by assumption
    have h₄ : (blocked n p).card ≤ 4 := by
      simpa using Local.root_bound (k:=1) hp h₂ n 0 (by decide)
    exact_mod_cast h₄

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

open scoped ArithmeticFunction.vonMangoldt
open ArithmeticFunction (vonMangoldt_nonneg vonMangoldt_ne_zero_iff vonMangoldt_sum)

theorem surplus_pp (hp : p.Prime) (hk : 0<k) (hd : 0<d) (n : ℕ) :
    surplus n (p^k*d) ≤ 4*surplus n d := by
  by_cases hc : p.Coprime d
  · rw [(surplus_mult n).map_mul_of_coprime (hc.pow_left k),surplus_const hp hk]
    exact mul_le_mul_of_nonneg_right (surplus_le hp n) (surplus_nn _ _)
  let i := d.factorization p
  let m := d/p^i
  have hi : 0 < i := by
    have hd' := not_not.mp (fun h => hc (hp.coprime_iff_not_dvd.mpr h))
    exact (hp.pow_dvd_iff_le_factorization hd.ne').mp (by rwa [pow_one])
  have h : p.Coprime m := Nat.coprime_ordCompl hp hd.ne'
  have he : p^i*m=d := Nat.ordProj_mul_ordCompl_eq_self d p
  rw [← he,← mul_assoc,← pow_add,(surplus_mult n).map_mul_of_coprime (h.pow_left _),
    (surplus_mult n).map_mul_of_coprime (h.pow_left _),surplus_const hp hi,
    surplus_const hp (by omega : 0<k+i)]
  exact le_mul_of_one_le_left (mul_nonneg (surplus_nn n p) (surplus_nn n m)) (by norm_num)

def reserve (n X : ℕ) := avg (surplus n) X
def moment (n X : ℕ) := ∑ d∈Icc 1 X, surplus n d/d * log d

theorem reserve_nn (n X : ℕ) : 0≤reserve n X := by
  unfold reserve avg
  exact sum_nonneg fun _ _ => div_nonneg (surplus_nn _ _) (by positivity)

theorem reserve_mono (h : Y≤X) (n : ℕ) : reserve n Y ≤ reserve n X :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h)
    (fun _ _ _ => div_nonneg (surplus_nn _ _) (by positivity))

theorem reserve_one (hx : 0<X) (n : ℕ) : 1≤reserve n X := by
  apply le_trans _ (reserve_mono hx n)
  simp [reserve,avg,(surplus_mult n).1]

theorem moment_upper (n X : ℕ) :
    moment n X ≤ 4 * ∑ q∈Icc 1 X, Λ q/q * reserve n (X/q) := by
  have h := Arc.hyp_sum X (fun q k => Λ q/q * (surplus n k/k))
  rw [show (∑ q∈Icc 1 X, Λ q/q * reserve n (X/q)) =
      ∑ q∈Icc 1 X,∑ k∈Icc 1 (X/q), Λ q/q * (surplus n k/k) by
        simp only [reserve,avg,mul_sum],← h,mul_sum,moment]
  apply sum_le_sum
  intro d hd
  have hd₀ := (mem_Icc.mp hd).1
  rw [← vonMangoldt_sum,mul_sum,mul_sum]
  apply sum_le_sum
  intro q hq
  by_cases hz : Λ q=0
  · rw [hz];ring_nf;exact le_rfl
  have he := (Nat.mem_divisors.mp hq).1
  have hq₀ := Nat.pos_of_dvd_of_pos he hd₀
  have hm := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd he) hd₀
  have hs : surplus n d ≤ 4 * surplus n (d/q) := by
    conv_lhs => rw [← Nat.mul_div_cancel' he]
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff q).mp (vonMangoldt_ne_zero_iff.mp hz)
    exact surplus_pp hp hk hm n
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs
    (Nat.cast_nonneg d)) vonMangoldt_nonneg).trans_eq
  have he' : (d:ℝ)=q*↑(d/q:ℕ) := by exact_mod_cast (Nat.mul_div_cancel' he).symm
  rw [he']
  ring

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

open scoped ArithmeticFunction.vonMangoldt
open ArithmeticFunction (vonMangoldt_nonneg vonMangoldt_ne_zero_iff vonMangoldt_sum)

theorem moment_lower (hy : 0<Y) (hh : Y≤X) (n : ℕ) :
    log Y*(reserve n X-reserve n Y) ≤ moment n X := by
  have he : ((Icc 1 X).filter fun d => d≤Y) = Icc 1 Y := by
    ext d;simp only [mem_filter,mem_Icc];omega
  unfold reserve avg moment
  rw [← he,sum_filter,← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro d hd
  have ha := div_nonneg (surplus_nn n d) (Nat.cast_nonneg (α:=ℝ) d)
  split
  · rw [sub_self,mul_zero]
    exact mul_nonneg ha (log_nonneg (by exact_mod_cast (mem_Icc.mp hd).1))
  next h =>
    rw [sub_zero,mul_comm]
    exact mul_le_mul_of_nonneg_left (log_le_log (by positivity)
      (Nat.cast_le.mpr (le_of_not_ge h))) ha

theorem moment_split (hz : 0<Z) (hx : 0<X) (hl : X≤Y*Z) (n : ℕ) :
    moment n X ≤ 4*((log Z+7)*reserve n X + (log X+7)*reserve n Y) := by
  apply (moment_upper n X).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hh : ((Icc 1 X).filter fun q => q≤Z) ⊆ Icc 1 Z :=
    fun q h => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  have ht : (∑ q∈Icc 1 X with q≤Z,Λ q/q)≤log Z+7 :=
    (sum_le_sum_of_subset_of_nonneg hh
      (fun _ _ _ => div_nonneg vonMangoldt_nonneg (by positivity))).trans (SplitSieve.mertens_le hz)
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_right ht (reserve_nn n X))
    (mul_le_mul_of_nonneg_right (SplitSieve.mertens_le hx) (reserve_nn n Y)))
  rw [sum_mul,sum_mul,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro q hq
  have hp := (mem_Icc.mp hq).1
  have hc := div_nonneg (show 0≤Λ q from vonMangoldt_nonneg) (Nat.cast_nonneg (α:=ℝ) q)
  split
  · exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (reserve_mono (Nat.div_le_self _ _) n) hc)
      (mul_nonneg hc (reserve_nn _ _))
  next h =>
    rw [zero_add]
    have hh' : X/q≤Y := Nat.le_of_mul_le_mul_right
      ((Nat.div_mul_le_self _ _).trans (hl.trans (Nat.mul_le_mul_left Y (le_of_not_ge h)))) hp
    exact mul_le_mul_of_nonneg_left (reserve_mono hh' n) hc

theorem moment_gain (hz : 0<Z) (hy : 0<Y) (hk : 8*(log Z+7)≤log Y)
    (hx : X≤Y*Z) (n : ℕ) : reserve n X ≤ 12*reserve n Y := by
  rcases le_total X Y with hh|hh
  · exact (reserve_mono hh n).trans (le_mul_of_one_le_left (reserve_nn _ _) (by norm_num))
  have h₁ := (moment_lower hy hh n).trans (moment_split hz (hy.trans_le hh) hx n)
  have h₂ := log_le_log (show (0:ℝ)<X by have := hy.trans_le hh;positivity) (Nat.cast_le.mpr hx)
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)] at h₂
  have ht : 0<log Y := by linarith [log_nonneg (show (1:ℝ)≤Z by exact_mod_cast hz)]
  have hu : 8*(log X+7)≤9*log Y := by linarith
  apply le_of_mul_le_mul_left _ ht
  linarith only [h₁,mul_le_mul_of_nonneg_right hk (reserve_nn n X),
    mul_le_mul_of_nonneg_right hu (reserve_nn n Y),mul_nonneg ht.le (reserve_nn n Y)]

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

theorem reserve_power (hz : 1≤Z) (hl : 7≤log Z) (hx : X≤Z^(16+j)) (n : ℕ) :
    reserve n X ≤ 12^j*reserve n (Z^16) := by
  induction j generalizing X with
  | zero => simpa using reserve_mono hx n
  | succ j ih =>
    have ht : 8*(log Z+7)≤log (↑(Z^(16+j):ℕ)) := by
      rw [Nat.cast_pow,log_pow]
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (show 0≤log Z by linarith)]
    rw [← add_assoc,pow_succ] at hx
    apply (moment_gain hz (by positivity) ht hx n).trans
    rw [pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih le_rfl) (by norm_num)

structure Strip (S : Finset ℕ) (V B A : ℕ) : Prop where
  small : V<B
  prime : ∀ p∈S, p.Prime
  lower : ∀ p∈S, B≤p
  upper : ∀ p∈S, p*V≤A

def fuel (n : ℕ) (S : Finset ℕ) := ∑ p∈S,surplus n p/p

theorem Strip.prod_mem (h : Strip S V B A) {z : ℕ × ℕ} (hz : z∈S ×ˢ Icc 1 V) :
    z.1*z.2∈Icc B A := by
  obtain ⟨hp,he⟩ := mem_product.mp hz
  exact mem_Icc.mpr ⟨(h.lower _ hp).trans (Nat.le_mul_of_pos_right _ (mem_Icc.mp he).1),
    (Nat.mul_le_mul_left _ (mem_Icc.mp he).2).trans (h.upper _ hp)⟩

theorem Strip.coprime (h : Strip S V B A) (hp : p∈S) (he : e∈Icc 1 V) :
    p.Coprime e := by
  apply (h.prime _ hp).coprime_iff_not_dvd.mpr
  have ht := (mem_Icc.mp he).2.trans_lt (h.small.trans_le (h.lower _ hp))
  exact fun hh => ht.not_ge (Nat.le_of_dvd (mem_Icc.mp he).1 hh)

theorem Strip.prod_inj (h : Strip S V B A) :
    Set.InjOn (fun z : ℕ×ℕ => z.1*z.2) ↑(S ×ˢ Icc 1 V) := by
  rintro ⟨p,d⟩ h₁ ⟨q,e⟩ h₂ he
  obtain ⟨hp,hd⟩ := mem_product.mp h₁
  obtain ⟨hq,hq'⟩ := mem_product.mp h₂
  change p*d=q*e at he
  have hpd : p∣q*e := he ▸ dvd_mul_right ..
  have ht := (h.coprime hp hq').dvd_of_dvd_mul_right hpd
  have hh := (Nat.prime_dvd_prime_iff_eq (h.prime _ hp) (h.prime _ hq)).mp ht
  change p=q at hh
  subst q
  rw [Nat.eq_of_mul_eq_mul_left (h.prime _ hp).pos he]

theorem Strip.bulk_lower (h : Strip S V B A) (n : ℕ) :
    fuel n S * reserve n V ≤ bulk (unram n) B A := by
  have hs : (S ×ˢ Icc 1 V).image (fun z => z.1*z.2) ⊆ Icc B A := by
    rintro d hd
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hd
    exact h.prod_mem hz
  unfold bulk
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ =>
    div_nonneg (unram_nn n _) (by positivity)))
  rw [sum_image h.prod_inj,sum_product,fuel,sum_mul,reserve,avg]
  apply sum_le_sum
  intro p hp
  rw [mul_sum]
  apply sum_le_sum
  intro e he
  change _ ≤ surplus n (p*e)/(↑(p*e:ℕ):ℝ)
  rw [(surplus_mult n).map_mul_of_coprime (h.coprime hp he),Nat.cast_mul]
  exact le_of_eq (by ring)

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

theorem Ladder.revenue_bound (w : Ladder X A B Y)
    (hs : Strip S (Z^16) B A) (hz : 1≤Z) (hl : 7≤log Z) (hx : X≤Z^(16+j))
    (n : ℕ) :
    (2/3*(log X-log A)*fuel n S-160*12^j)*reserve n (Z^16) ≤
      revenue (unram n) X A B := by
  have ha := (w.pos.trans_le w.lo).trans_le w.mid
  have hh := log_le_log (show (0:ℝ)<A by positivity) (Nat.cast_le.mpr w.hi)
  rw [revenue,sub_mul,mul_assoc _ (fuel n S),mul_assoc 160]
  apply sub_le_sub
  · exact mul_le_mul_of_nonneg_left (hs.bulk_lower n)
      (mul_nonneg (by norm_num) (sub_nonneg.mpr hh))
  exact mul_le_mul_of_nonneg_left (reserve_power hz hl hx n) (by norm_num)

theorem pressed.primes (h : pressed n b L) (w : Ladder X A B Y)
    (hs : Strip S (Z^16) B A) (hz : 1≤Z) (hl : 7≤log Z) (hx : X≤Z^(16+j)) :
    cleanError n b L X A B Y ≤ cleanLoss n b L (X*Y) -
      cleanCount n b L * ((2/3*(log X-log A)*fuel n S-160*12^j)*reserve n (Z^16)) := by
  exact (h _ _ _ _ w).trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (w.revenue_bound hs hz hl hx n) (by unfold cleanCount;positivity)) _)

theorem pressed.either (h : pressed n b L) (w : Ladder X A B Y)
    (hs : Strip S (Z^16) B A) (hz : 1≤Z) (hl : 7≤log Z) (hx : X≤Z^(16+j))
    (he : cleanLoss n b L (X*Y) ≤ cleanCount n b L) :
    (log X-log A)*fuel n S < 240*12^j + 3 ∨
    cleanError n b L X A B Y ≤ -cleanCount n b L := by
  rcases lt_or_ge ((log X-log A)*fuel n S) (240*12^j + 3) with ht|ht
  · exact .inl ht
  right
  have h₁ : 2≤(2/3*(log X-log A)*fuel n S-160*12^j : ℝ) := by linarith
  have h₂ := mul_le_mul h₁ (reserve_one (pow_pos hz 16) n) (by norm_num)
    (by linarith : 0≤(2/3*(log X-log A)*fuel n S-160*12^j : ℝ))
  have h₃ := mul_le_mul_of_nonneg_left h₂
    (show 0≤cleanCount n b L by unfold cleanCount;positivity)
  linarith only [h₃,he,h.primes w hs hz hl hx]

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

open Taper (Choice)
open MainWeight (root)

def origin (n Z : ℕ) := root n/Z^20

theorem origin_floor (n Z : ℕ) : origin n Z * Z^20 ≤ root n :=
  Nat.div_mul_le_self .. 

theorem origin_min (e : Choice n Z k) (hk : 12≤k) : Z^8 ≤ origin n Z := by
  have hz := e.pos
  rw [origin,Nat.le_div_iff_mul_le (by positivity),← pow_add]
  exact (Nat.pow_le_pow_right hz (by omega : 8+20 ≤ 2*k+4)).trans e.sqrt

theorem origin_max (e : Choice n Z k) :
    origin n Z * Z^20 ≤ Z^(2*k+5) := by
  apply (origin_floor n Z).trans
  have h : root n ^2≤8*n+1 := Nat.le_sqrt'.mp le_rfl
  apply le_of_not_gt
  intro ht
  apply (Nat.pow_lt_pow_left ht (by decide : 2≠0)).not_ge
  rw [← pow_mul]
  exact h.trans (e.max.trans (Nat.pow_le_pow_right e.pos (by omega)))

theorem origin_cap (e : Choice n Z k) :
    origin n Z * Z^40 ≤ Z^(16+(2*k+9)) := by
  rw [show (40:ℕ)=20+20 by decide,pow_add,← mul_assoc,
    show 16+(2*k+9)=2*k+5+20 by omega,pow_add Z (2*k+5)]
  exact Nat.mul_le_mul_right _ (origin_max e)

theorem standard (ht : 0<T) (hz : 0<Z) :
    Ladder (T*Z^40) (T*Z^32) (T*Z^8) T := by
  refine ⟨ht,Nat.le_mul_of_pos_right _ (by positivity),Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hz (by decide)),Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hz (by decide)),?_⟩
  ring

theorem choice_log (e : Choice n Z k) : log (↑(8*n+1:ℕ))≤Z := by
  have hh : 8*n+1≤2^Z := e.max.trans
    ((Nat.pow_le_pow_right e.pos (by omega : 4*k+9≤4*k+11)).trans e.fit)
  have h := log_le_log (show (0:ℝ)<↑(8*n+1:ℕ) by positivity) (Nat.cast_le.mpr hh)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at h
  exact h.trans (mul_le_of_le_one_right (by positivity) (by linarith [log_two_lt_d9]))

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

open Taper (Choice)
open MainWeight (root)

def near (M R Z : ℕ) := R≤M ∧ M*Z^4≤R*Z^4+2048*M

theorem near.half (h : near M R Z) (hz : 8200≤Z) : M≤2*R := by
  have hu := Nat.le_self_pow (by decide : 4≠0) Z
  have ht := Nat.mul_le_mul_right M (by omega : 4096≤Z^4)
  rw [mul_comm (Z^4) M] at ht
  apply Nat.le_of_mul_le_mul_right _ (show 0<Z^4 by omega)
  rw [mul_assoc]
  have := h.2
  omega

theorem center_close (ht : 0<T) (hv : Z^4≤T) (hl : (T*U)^2≤M)
    (hu : M<((T+1)*U)^2) : near M ((T*U)^2) Z := by
  refine ⟨hl,?_⟩
  have hh : M ≤ (T*U)^2+3*T*U^2 := by
    apply hu.le.trans
    rw [mul_pow,mul_pow]
    nlinarith [Nat.mul_le_mul_right (U^2) (show (T+1)^2≤T^2+3*T by nlinarith)]
  apply (Nat.mul_le_mul_right _ hh).trans
  rw [add_mul]
  apply Nat.add_le_add_left
  calc
    3*T*U^2*Z^4 ≤ 3*T*U^2*T := Nat.mul_le_mul_left _ hv
    _ = 3*(T*U)^2 := by ring
    _ ≤ 2048*M := Nat.mul_le_mul (by decide) hl

theorem origin_near (e : Choice n Z k) (hk : 12≤k) :
    near (8*n+1) (origin n Z*Z^40*origin n Z) Z := by
  have hz := e.pos
  have h := (Nat.pow_le_pow_right hz (by decide : 4≤8)).trans (origin_min e hk)
  rw [show origin n Z*Z^40*origin n Z=(origin n Z*Z^20)^2 by ring]
  apply center_close (lt_of_lt_of_le (by positivity) h) h
  · exact Nat.le_sqrt'.mp (origin_floor n Z)
  apply Nat.sqrt_lt'.mp
  rw [add_mul,one_mul,origin,mul_comm (root n/Z^20)]
  exact Nat.lt_mul_div_succ _ (by positivity)

theorem res_near (e : Choice n Z k) (hx : x<4*Z^(k+1)) :
    near (8*n+1) (res n x) Z := by
  have hl := e.min
  have ht : 8*x^4*Z^4≤2048*(8*n+1) := by
    calc
      _ ≤ 8*(4*Z^(k+1))^4*Z^4 := by gcongr
      _ = 2048*Z^(4*k+8) := by rw [mul_pow,← pow_mul];ring
      _ ≤ _ := Nat.mul_le_mul_left _ hl
  apply And.intro (by unfold res;omega)
  have hh : (8*n+1)*Z^4≤(res n x+8*x^4)*Z^4 := Nat.mul_le_mul_right _ (by unfold res;omega)
  rw [add_mul (res n x)] at hh
  omega

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

open Taper (Choice)
open MainWeight (root)

theorem near.log_range (h : near M R Z) (hz : 8200≤Z) (hm : 0<M) :
    0≤log R ∧ log R≤log M ∧ log M-log R≤4096/(Z:ℝ)^4 := by
  have hl := h.half hz
  have hr : 0<R := by omega
  refine ⟨log_nonneg (by exact_mod_cast hr),log_le_log (by positivity)
    (Nat.cast_le.mpr h.1),?_⟩
  have he := log_le_sub_one_of_pos (show 0<(M:ℝ)/R by positivity)
  rw [log_div (by positivity) (by positivity)] at he
  apply he.trans
  have hz' : 0<Z := by omega
  rw [sub_le_iff_le_add',div_le_iff₀ (by positivity),add_mul,one_mul,div_mul_eq_mul_div,
    ← sub_le_iff_le_add',le_div_iff₀ (by positivity),sub_mul,sub_le_iff_le_add']
  have hh : M*Z^4≤R*Z^4+4096*R := by have := h.2;omega
  exact_mod_cast hh

theorem loss_small (e : Choice n Z k) (h : near (8*n+1) R Z) (g : near (8*n+1) U Z) :
    (R.divisors.card:ℝ)*loss U R ≤ 1 := by
  have hm : 0<8*n+1 := by omega
  obtain ⟨hr,hr',hr''⟩ := h.log_range e.lo hm
  obtain ⟨hu,hu',hu''⟩ := g.log_range e.lo hm
  have hc := choice_log e
  have hz := e.pos
  have ht : (8200:ℝ)≤Z := by exact_mod_cast e.lo
  have ha : |log R-log U|≤4096/(Z:ℝ)^4 := abs_le.mpr (by constructor <;> linarith)
  have hb : log U+log R ≤ 2*Z := by linarith
  have hd : (R.divisors.card:ℝ)≤Z := by exact_mod_cast e.divisors R h.1
  apply (mul_le_mul hd (mul_le_mul hb ha (abs_nonneg _) (by positivity))
    (mul_nonneg (add_nonneg hu hr) (abs_nonneg _)) (by positivity)).trans
  field_simp
  nlinarith

theorem clean_loss_small (e : Choice n Z k) (hk : 12≤k) (hb : b≤Z^(k+1)) :
    cleanLoss n b (Z^(k+1)) (origin n Z*Z^40*origin n Z) ≤ cleanCount n b (Z^(k+1)) := by
  rw [cleanLoss,cleanCount]
  apply le_trans (b:=∑ _i∈cleanLine n b (Z^(k+1)),(1:ℝ))
  · apply sum_le_sum
    intro i hi
    have hh := mem_range.mp (mem_filter.mp hi).1
    apply loss_small e (res_near e ?_) (origin_near e hk)
    unfold point phase
    split <;> omega
  simp

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

open Taper (Choice)
open MainWeight (root)

open SplitSieve (primes mem_primes primes_mono g)
open RedLog (pool mem_pool)
open RootMoment (drift bias)

def fixed (Z k : ℕ) := pool (Z^(2*k-7)) (Z^(2*k))

theorem fixed_spec (e : Choice n Z k) (hk : 13≤k) :
    Strip (fixed Z k) (Z^16) (origin n Z * Z^8) (origin n Z * Z^32) := by
  have hz := e.pos
  have ht : Z^8<origin n Z := by
    apply lt_of_lt_of_le (Nat.pow_lt_pow_right (by have := e.lo;omega : 1<Z) (by decide : 8<9))
    rw [origin,Nat.le_div_iff_mul_le (by positivity),← pow_add]
    exact (Nat.pow_le_pow_right hz (by omega : 9+20≤2*k+4)).trans e.sqrt
  refine ⟨?_,fun p hp => (mem_pool.mp hp).1,?_,?_⟩
  · rw [show (16:ℕ)=8+8 by decide,pow_add]
    exact Nat.mul_lt_mul_of_pos_right ht (by positivity)
  · intro p hp
    apply le_trans _ (mem_pool.mp hp).2.2.2.le
    apply Nat.le_of_mul_le_mul_right _ (show 0<Z^12 by positivity)
    rw [mul_assoc,← pow_add,← pow_add,show 2*k-7+12=2*k+5 by omega]
    exact origin_max e
  intro p hp
  have hh : Z^(2*k) ≤ origin n Z*Z^16 := by
    have h : Z^(2*k-16)≤origin n Z := by
      rw [origin,Nat.le_div_iff_mul_le (by positivity),← pow_add,show 2*k-16+20=2*k+4 by omega]
      exact e.sqrt
    apply le_trans _ (Nat.mul_le_mul_right _ h)
    rw [← pow_add,show 2*k-16+16=2*k by omega]
  rw [show (32:ℕ)=16+16 by decide,pow_add,← mul_assoc]
  exact Nat.mul_le_mul_right _ ((mem_pool.mp hp).2.2.1.trans hh)

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

open Taper (Choice)
open MainWeight (root)

open SplitSieve (primes mem_primes primes_mono g)
open RedLog (pool mem_pool)
open RootMoment (drift bias)

theorem fixed_logs (hz : 0<Z) (hk : 13≤k) (hc : 49+2*SplitSieve.surplus≤log Z) :
    6*log Z ≤ ∑ p∈fixed Z k, SplitSieve.g p*log p := by
  have hh : Z^(2*k-7)≤Z^(2*k) := Nat.pow_le_pow_right hz (by omega)
  rw [fixed,Uniform.pool_sdiff,sum_sdiff_eq_sub (primes_mono hh)]
  have hl := SplitSieve.g_lower (show 0<Z^(2*k) by positivity)
  have hu := SplitSieve.g_sum (show 0<Z^(2*k-7) by positivity)
  rw [Nat.cast_pow,log_pow] at hl hu
  rw [Nat.cast_sub (by omega)] at hu
  push_cast at hu hl
  linarith only [hu,hl,hc]

theorem fixed_recips (hz : 0<Z) (hk : 13≤k) (hc : 49+2*SplitSieve.surplus≤log Z) :
    1/(k:ℝ) ≤ ∑ p∈fixed Z k, (1:ℝ)/p := by
  have hp : 0<log Z := by linarith [SplitSieve.surplus_nn]
  have hk' : 0<k := by omega
  have hh : ∑ p∈fixed Z k, SplitSieve.g p*log p ≤
      4*k*log Z * ∑ p∈fixed Z k, (1:ℝ)/p := by
    rw [mul_sum]
    apply sum_le_sum
    intro p h
    obtain ⟨hr,_,h₁,_⟩ := mem_pool.mp h
    have hm := log_le_log (show (0:ℝ)<p by exact_mod_cast hr.pos) (Nat.cast_le.mpr h₁)
    rw [Nat.cast_pow,log_pow] at hm
    push_cast at hm
    apply (mul_le_mul_of_nonneg_left hm (show 0≤SplitSieve.g p by unfold SplitSieve.g;positivity)).trans_eq
    unfold SplitSieve.g;ring
  apply le_of_mul_le_mul_left _ (show 0<4*k*log Z by positivity)
  rw [show 4*k*log Z*(1/k)=4*log Z by field_simp]
  exact (show 4*log Z≤6*log Z by linarith).trans ((fixed_logs hz hk hc).trans hh)

theorem red_bias (hp : p.Prime) (hr : p%4=3) (n : ℕ) :
    (1:ℝ)/p ≤ surplus n p/p + bias p n := by
  have h := surplus_at hp n 0
  rw [zero_add,pow_one,if_pos hr,if_pos hr] at h
  rw [RootMoment.bias,h,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  split <;> linarith [Nat.cast_nonneg (α:=ℝ) (blocked n p).card]

theorem fixed_bias (hz : 0<Z) (hk : 13≤k) (hc : 49+2*SplitSieve.surplus≤log Z) (n : ℕ) :
    1/(k:ℝ) ≤ fuel n (fixed Z k)+drift (fixed Z k) n := by
  rw [fuel,drift,← sum_add_distrib]
  apply (fixed_recips hz hk hc).trans
  exact sum_le_sum fun _ h => red_bias (mem_pool.mp h).1 (mem_pool.mp h).2.1 n

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

open Taper (Choice)
open MainWeight (root)

open SplitSieve (primes mem_primes primes_mono g)
open RedLog (pool mem_pool)
open RootMoment (drift bias)

structure Season (Z k : ℕ) : Prop where
  index : 13≤k
  primes : 49+2*SplitSieve.surplus≤log Z
  size : (k:ℝ)*(160*12^(2*k+9)+1)≤log Z

def abnormal (Z k n : ℕ) := 1/(2*(k:ℝ)) ≤ drift (fixed Z k) n

def yieldAt (Z k n : ℕ) := log Z/k * reserve n (Z^16)

theorem Season.log_pos (h : Season Z k) : 7≤log Z := by
  linarith only [h.primes,SplitSieve.surplus_nn]

theorem Season.fuel (h : Season Z k) (hz : 0<Z) (hn : ¬abnormal Z k n) :
    1/(2*(k:ℝ)) ≤ LogMean.fuel n (fixed Z k) := by
  have hh := fixed_bias hz h.index h.primes n
  unfold abnormal at hn
  rw [show (1:ℝ)/(2*k)=1/k/2 by ring] at hn ⊢
  linarith

theorem Season.reserve (h : Season Z k) : 160*12^(2*k+9)+1 ≤ log Z/k := by
  have hk : 0<k := lt_of_lt_of_le (by decide) h.index
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact h.size

theorem Season.revenue (h : Season Z k) (e : Choice n Z k) (hn : ¬abnormal Z k n) :
    yieldAt Z k n + 1 ≤ revenue (unram n) (origin n Z*Z^40) (origin n Z*Z^32)
      (origin n Z*Z^8) := by
  have hz := e.pos
  have ht := lt_of_lt_of_le (pow_pos hz 8) (origin_min e (by have := h.index;omega))
  have hg := (standard ht hz).revenue_bound (fixed_spec e h.index) hz h.log_pos (origin_cap e) n
  apply le_trans _ hg
  have hl : log (↑(origin n Z * Z^40:ℕ))-log (↑(origin n Z * Z^32:ℕ))=8*log Z := by
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_pow,log_pow]
    push_cast;ring
  rw [hl,yieldAt]
  have hp : 0≤log Z := by linarith [h.log_pos]
  have hh := mul_le_mul_of_nonneg_left (h.fuel hz hn)
    (show 0≤2/3*(8*log Z) by positivity)
  have hd : 0≤log Z/k := by positivity
  rw [show 2/3*(8*log Z)*(1/(2*k))=8/3*(log Z/k) by ring] at hh
  have hu : log Z/k+1≤2/3*(8*log Z)*LogMean.fuel n (fixed Z k)-160*12^(2*k+9) := by
    linarith only [hh,h.reserve,hd]
  apply le_trans _ (mul_le_mul_of_nonneg_right hu (reserve_nn _ _))
  linarith only [reserve_one (pow_pos hz 16) n]

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

open Taper (Choice)
open MainWeight (root)

open SplitSieve (primes mem_primes primes_mono g)
open RedLog (pool mem_pool)
open RootMoment (drift bias)

def fallen (n Z k b : ℕ) :=
    cleanError n b (Z^(k+1)) (origin n Z*Z^40) (origin n Z*Z^32)
        (origin n Z*Z^8) (origin n Z) ≤ -(cleanCount n b (Z^(k+1)) * yieldAt Z k n)

theorem pressed.fallen (h : Season Z k) (e : Choice n Z k) (hn : ¬abnormal Z k n)
    (hb : b≤Z^(k+1)) (hp : pressed n b (Z^(k+1))) : LogMean.fallen n Z k b := by
  have hz := e.pos
  have hk : 12≤k := by have := h.index;omega
  have ht := lt_of_lt_of_le (pow_pos hz 8) (origin_min e hk)
  apply (hp _ _ _ _ (standard ht hz)).trans
  have hi := mul_le_mul_of_nonneg_left (h.revenue e hn)
    (show 0≤cleanCount n b (Z^(k+1)) by unfold cleanCount;positivity)
  linarith only [hi,clean_loss_small e hk hb]

theorem forced_fixed (h : Season Z k) (e : Choice n Z k) (hf : ¬GoalAt n) :
    abnormal Z k n ∨ fallen n Z k 0 ∨ fallen n Z k (Z^(k+1)) := by
  by_cases hn : abnormal Z k n
  · exact .inl hn
  right
  have hh : (4*Z^(k+1))^4≤n := by
    have hi := e.height
    rw [← mul_assoc,show (2:ℕ)*2=4 by decide] at hi
    omega
  exact (forced_clean hf hh).imp (pressed.fallen h e hn (Nat.zero_le _))
    (pressed.fallen h e hn le_rfl)

theorem season_at (k : ℕ) (hk : 13≤k) :
    ∃ N, ∀ n≥N, ∃ Z, Choice n Z k ∧ Season Z k := by
  obtain ⟨N,hN⟩ := Taper.choose k
  let d := max (49+2*SplitSieve.surplus) ((k:ℝ)*(160*12^(2*k+9)+1))
  obtain ⟨B,hb⟩ := exists_nat_gt (exp d)
  refine ⟨N+B^(4*k+9),fun n hn => ?_⟩
  obtain ⟨Z,e⟩ := hN n (by omega)
  have hh := e.max
  have hl : B≤Z := le_of_not_gt fun h =>
    (Nat.pow_lt_pow_left h (show 4*k+9≠0 by omega)).not_ge (by omega)
  have hv : d≤log Z := (le_log_iff_exp_le (by have := e.pos;positivity)).mpr
    (hb.le.trans (Nat.cast_le.mpr hl))
  exact ⟨Z,e,hk,(le_max_left ..).trans hv,(le_max_right ..).trans hv⟩

theorem late_test (hk : 13≤k) :
    ∃ N, ∀ n≥N, ¬GoalAt n → ∃ Z, Choice n Z k ∧ Season Z k ∧
      (abnormal Z k n ∨ fallen n Z k 0 ∨ fallen n Z k (Z^(k+1))) := by
  obtain ⟨N,hN⟩ := season_at k hk
  refine ⟨N,fun n hn hf => ?_⟩
  obtain ⟨Z,e,h⟩ := hN n hn
  exact ⟨Z,e,h,forced_fixed h e hf⟩

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

open Taper (Choice)
open MainWeight (root)

open SplitSieve (primes mem_primes primes_mono g)
open RedLog (pool mem_pool)
open RootMoment (drift bias)

def exceptions (Z k : ℕ) := (range (Z^(4*k+9))).filter (abnormal Z k)
def factor (k : ℕ) := 64 * RootMoment.coef 1 * (2*(k:ℝ))^2

theorem exceptions_mem (e : Choice n Z k) (ha : abnormal Z k n) :
    n∈exceptions Z k := mem_filter.mpr ⟨mem_range.mpr (by have := e.max;omega),ha⟩

theorem exceptional_count (hz : 0<Z) (hk : 13≤k) :
    ((exceptions Z k).card:ℝ) ≤ factor k * (Z:ℝ)^(2*k+16) := by
  have hg : RootMoment.Grid (Z^(2*k)) (Z^(4*k+9)) (2*1) :=
    ⟨by positivity,by rw [← pow_mul];exact Nat.pow_le_pow_right hz (by omega)⟩
  have hs : fixed Z k ⊆ primes (Z^(2*k)) := by
    rw [fixed,Uniform.pool_sdiff]
    exact sdiff_subset
  have ht : fixed Z k ⊆ Ioc (Z^(2*k-7)) (Z^(2*k)) := by
    intro p hp
    obtain ⟨_,_,h₁,h₂⟩ := mem_pool.mp hp
    exact mem_Ioc.mpr ⟨h₂,h₁⟩
  have hl : ∑ _i∈exceptions Z k,(1/(2*(k:ℝ)))^(2*1) ≤
      ∑ i∈range (Z^(4*k+9)), drift (fixed Z k) i^(2*1) := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show exceptions Z k ⊆ range (Z^(4*k+9)) from filter_subset ..)
      (fun _ _ _ => sq_nonneg _))
    exact sum_le_sum fun _ hi => pow_le_pow_left₀ (by positivity) (mem_filter.mp hi).2 _
  have ha := (hl.trans (RootMoment.major hg hs)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (RootMoment.var_nn _) (RootMoment.var_max (by positivity) ht) 1)
    (mul_nonneg (by positivity) (RootMoment.coef_pos _).le))
  have hk' : 0<k := by omega
  rw [sum_const,nsmul_eq_mul,Nat.cast_pow,Nat.cast_pow,pow_one,div_pow,one_pow,
    ← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at ha
  apply ha.trans_eq
  rw [factor,show 4*k+9=2*k+16+(2*k-7) by omega,pow_add]
  field_simp
  <;> ring

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

open ArithmeticFunction (sum_eq_iff_sum_mul_moebius_eq moebius abs_moebius_le_one)

theorem mu_delta (hm : 0<M) :
    ∑ d∈M.divisors,(moebius d:ℝ) = if M=1 then 1 else 0 := by
  have hh (n : ℕ) (hn : 0<n) : ∑ d∈n.divisors,(if d=1 then (1:ℝ) else 0)=1 := by
    rw [sum_ite_eq',if_pos (Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩)]
  have ht := sum_eq_iff_sum_mul_moebius_eq.mp hh M hm
  rw [Nat.sum_divisorsAntidiagonal (fun a _ => (moebius a:ℝ)*1)] at ht
  simpa only [mul_one] using ht

theorem mu_ratio (hm : 0<M) :
    ∑ d∈M.divisors,(moebius d:ℝ)/d = M.totient/(M:ℝ) := by
  have hh (n : ℕ) (_ : 0<n) : ∑ d∈n.divisors,(d.totient:ℝ)=(n:ℝ) := by
    exact_mod_cast Nat.sum_totient n
  have ht := sum_eq_iff_sum_mul_moebius_eq.mp hh M hm
  rw [Nat.sum_divisorsAntidiagonal (fun a b => (moebius a:ℝ)*b)] at ht
  rw [← ht,sum_div]
  apply sum_congr rfl
  intro d hd
  have he := (Nat.mem_divisors.mp hd).1
  have hd' := Nat.pos_of_dvd_of_pos he hm
  rw [Nat.cast_div he (by positivity : (d:ℝ)≠0)]
  field_simp

theorem mu_coprime (hm : 0<M) (x : ℕ) :
    ∑ d∈M.divisors with d∣x,(moebius d:ℝ) = if x.Coprime M then 1 else 0 := by
  have hg := Nat.gcd_pos_of_pos_right x hm
  have hh : M.divisors.filter (fun d => d∣x) = (x.gcd M).divisors := by
    ext d
    simp [Nat.mem_divisors,hm.ne',hg.ne',Nat.dvd_gcd_iff,and_comm]
  rw [hh,mu_delta hg]

def multiples (S : Finset ℕ) (f : ℕ → ℕ) (d : ℕ) := S.filter fun i => d∣f i

theorem coprime_count (hm : 0<M) (S : Finset ℕ) (f : ℕ → ℕ) :
    ((S.filter fun i => (f i).Coprime M).card:ℝ) =
      ∑ d∈M.divisors,(moebius d:ℝ)*(multiples S f d).card := by
  simp only [multiples,← sum_boole,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [mul_ite,mul_zero,mul_one,← sum_filter,mu_coprime hm]

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

open ArithmeticFunction (sum_eq_iff_sum_mul_moebius_eq moebius abs_moebius_le_one)

def share (M : ℕ) := M.totient/(M:ℝ)

theorem count_cost (hm : 0<M) (S : Finset ℕ) (f : ℕ → ℕ)
    (hh : ∀ d∈M.divisors, |(↑(multiples S f d).card:ℝ)-u/d| ≤ 1) :
    |((S.filter fun i => (f i).Coprime M).card:ℝ) - u*share M| ≤ M.divisors.card := by
  rw [coprime_count hm,share,← mu_ratio hm,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ _d∈M.divisors,(1:ℝ))
  · apply sum_le_sum
    intro d hd
    rw [show (moebius d:ℝ)*(multiples S f d).card-u*((moebius d:ℝ)/d) =
      (moebius d:ℝ)*((multiples S f d).card-u/d) by ring,abs_mul]
    have ha : |(moebius d:ℝ)|≤1 := by exact_mod_cast abs_moebius_le_one (n:=d)
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans (hh d hd)
  simp

theorem share_lower (hm : 0<M) : 1≤(M.divisors.card:ℝ)*share M := by
  have hp : 0<M.totient := Nat.totient_pos.mpr hm
  have hl : M ≤ M.divisors.card*M.totient := by
    calc
      M = ∑ d∈M.divisors,d.totient := (Nat.sum_totient M).symm
      _ ≤ ∑ _d∈M.divisors,M.totient := sum_le_sum fun _ hd =>
        Nat.le_of_dvd hp (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
      _ = _ := by simp
  rw [share,← mul_div_assoc,one_le_div (by positivity)]
  exact_mod_cast hl

def lane (n b L d r : ℕ) := (range L).filter fun i => point n (b+i)%d=r

theorem lane_cost (ho : d%2=1) (hr : r<d) (n b L : ℕ) :
    |((lane n b L d r).card:ℝ)-L/(d:ℝ)|≤1 := by
  have hc : d.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ho)
  obtain ⟨j,hj,he⟩ := index_residue (a:=phase n+2*b) hc hr
  have hh : lane n b L d r = Bilinear.line L d j := by
    ext i
    rw [lane,Bilinear.line,mem_filter,mem_filter,point,mul_add,← add_assoc,he]
  rw [hh]
  simpa using (Rat.cast_le (K:=ℝ)).mpr (Bilinear.line_error L hj)

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

open ArithmeticFunction (sum_eq_iff_sum_mul_moebius_eq moebius abs_moebius_le_one)

theorem clean_est (n b L : ℕ) :
    |cleanCount n b L - L*share (8*n+1)| ≤ (8*n+1).divisors.card := by
  apply count_cost (show 0<8*n+1 by omega) (range L) (fun i => point n (b+i))
  intro d hd
  have he : multiples (range L) (fun i => point n (b+i)) d=lane n b L d 0 := by
    ext i
    rw [multiples,lane,mem_filter,mem_filter,Nat.dvd_iff_mod_eq_zero]
  have ho := odd_dvd (show (8*n+1)%2=1 by omega) (Nat.mem_divisors.mp hd).1
  rw [he]
  exact lane_cost ho (by omega) n b L

theorem clean_lower (e : Taper.Choice n Z k) (hk : 13≤k) (b : ℕ) :
    (Z:ℝ)^(k+1) ≤ 2*Z*cleanCount n b (Z^(k+1)) := by
  have hz := e.pos
  have hm : 0<8*n+1 := by omega
  have hh := (abs_le.mp (clean_est n b (Z^(k+1)))).1
  have ht : ((8*n+1).divisors.card:ℝ) ≤ Z := by exact_mod_cast e.divisors _ le_rfl
  have ha := (share_lower hm).trans
    (mul_le_mul_of_nonneg_right ht (by unfold share;positivity))
  rw [Nat.cast_pow] at hh
  have hu : 2*(Z:ℝ)^2 ≤ (Z:ℝ)^(k+1) := by
    have hl : 2*Z^2≤Z^(k+1) := calc
      _ ≤ Z*Z^2 := Nat.mul_le_mul_right _ (by have := e.lo;omega)
      _ = Z^3 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hz (by omega)
    exact_mod_cast hl
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) Z),
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) Z),
    mul_le_mul_of_nonneg_left ha (show 0≤(Z:ℝ)^(k+1) by positivity),hu]

theorem clean_pos (e : Taper.Choice n Z k) (hk : 13≤k) (b : ℕ) :
    0<cleanCount n b (Z^(k+1)) := by
  have hz := e.pos
  exact pos_of_mul_pos_right ((show (0:ℝ)<(Z:ℝ)^(k+1) by positivity).trans_le
    (clean_lower e hk b)) (by positivity)

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

open ArithmeticFunction (sum_eq_iff_sum_mul_moebius_eq moebius abs_moebius_le_one)

def keptLane (n b L d r : ℕ) :=
    (lane n b L d r).filter fun i => (point n (b+i)).Coprime (8*n+1)

theorem lane_joint (ho : d%2=1) (hr : r<d) (hm : m%2=1) (hc : d.Coprime m)
    (n b L : ℕ) :
    |((multiples (lane n b L d r) (fun i => point n (b+i)) m).card:ℝ) -
      (L/(d:ℝ))/m| ≤ 1 := by
  let a := Nat.chineseRemainder hc r 0
  have ha : a.val<d*m := Nat.chineseRemainder_lt_mul hc r 0 (by omega) (by omega)
  have he (x : ℕ) : x%d=r ∧ m∣x ↔ x%(d*m)=a.val := by
    have ht : x%(d*m)=a.val ↔ x ≡ a.val [MOD d*m] := by
      rw [Nat.ModEq,Nat.mod_eq_of_lt ha]
    rw [ht,← Nat.modEq_and_modEq_iff_modEq_mul hc,Nat.dvd_iff_mod_eq_zero]
    have h₁ : a.val%d=r := by simpa [Nat.ModEq,Nat.mod_eq_of_lt hr] using a.property.1
    have h₂ : a.val%m=0 := by simpa [Nat.ModEq] using a.property.2
    simp only [Nat.ModEq,h₁,h₂]
  have hh : multiples (lane n b L d r) (fun i => point n (b+i)) m = lane n b L (d*m) a.val := by
    ext i
    simp only [multiples,lane,mem_filter,and_assoc,he]
  rw [hh,div_div,← Nat.cast_mul]
  exact lane_cost ((odd_product d m).mpr ⟨ho,hm⟩) ha n b L

theorem lane_est (ho : d%2=1) (hr : r<d) (hc : d.Coprime (8*n+1)) (b L : ℕ) :
    |((keptLane n b L d r).card:ℝ)-cleanCount n b L/d|≤2*(8*n+1).divisors.card := by
  have h : |((keptLane n b L d r).card:ℝ)-L/(d:ℝ)*share (8*n+1)| ≤ (8*n+1).divisors.card := by
    apply count_cost (by omega) (lane n b L d r) (fun i => point n (b+i))
    intro m hm
    have hv := (Nat.mem_divisors.mp hm).1
    exact lane_joint ho hr (odd_dvd (by omega) hv) (hc.of_dvd_right hv) n b L
  apply (abs_sub_le _ _ _).trans (add_le_add h ?_ |>.trans_eq (two_mul _).symm)
  rw [show L/(d:ℝ)*share (8*n+1)=L*share (8*n+1)/d by ring,abs_sub_comm,
    ← sub_div,abs_div,Nat.abs_cast]
  exact (div_le_self (abs_nonneg _) (by exact_mod_cast (show 1≤d by omega))).trans (clean_est n b L)

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

open ArithmeticFunction (sum_eq_iff_sum_mul_moebius_eq moebius abs_moebius_le_one)

theorem hits_split (n b L d : ℕ) :
    (cleanHits n b L d).card= ∑ r∈blocked n d, (keptLane n b L d r).card := by
  have hh (r : ℕ) : keptLane n b L d r =
      (cleanLine n b L).filter (fun i => point n (b+i)%d=r) := by
    ext i
    simp only [keptLane,lane,cleanLine,mem_filter]
    tauto
  have h := sum_fiberwise_eq_sum_filter (cleanLine n b L) (blocked n d)
    (fun i => point n (b+i)%d) (fun _ => (1:ℕ))
  simpa [hh,cleanHits] using h.symm

def driftAt (n b L d : ℕ) : ℝ :=
    (cleanHits n b L d).card - cleanCount n b L * (blocked n d).card/d

theorem drift_bound (hc : d.Coprime (8*n+1)) (b L : ℕ) :
    |driftAt n b L d| ≤ 2*(8*n+1).divisors.card*(blocked n d).card := by
  by_cases ho : d%2=1
  · have he : cleanCount n b L*(blocked n d).card/d =
        ∑ _r∈blocked n d,cleanCount n b L/d := by rw [sum_const,nsmul_eq_mul];ring
    rw [driftAt,he,hits_split,Nat.cast_sum,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    apply le_trans (sum_le_sum fun r hr => lane_est ho (mem_range.mp (mem_filter.mp hr).1) hc b L)
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact le_rfl
  simp [driftAt,hits_split,Window.blocked_even ho]

theorem drift_error (n b L X A B Y : ℕ) :
    cleanError n b L X A B Y =
    ∑ d∈Icc 1 X with d.Coprime (8*n+1),
      signOdd d*bend X A B Y d*driftAt n b L d := rfl

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

open Taper (Choice)
open MainWeight (root)

theorem ramp_cost (ha : 0<A) (hh : A≤X) (hd : 0<d) :
    |ramp A d|≤(log X)^2/4 := by
  have hx := ha.trans_le hh
  have hu : rise A d≤log X := max_le
    ((sub_le_self _ (log_nonneg (by exact_mod_cast hd))).trans
      (log_le_log (by positivity) (Nat.cast_le.mpr hh))) (log_nonneg (by exact_mod_cast hx))
  rw [ramp,abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_right ..) hu _) (by norm_num)

theorem Ladder.cost (w : Ladder X A B Y) (hd : 0<d) :
    |bend X A B Y d| ≤ (log X)^2 := by
  have hb := w.pos.trans_le w.lo
  have ha := hb.trans_le w.mid
  have hx := ha.trans_le w.hi
  rw [bend,abs_le]
  constructor <;> linarith only [abs_le.mp (ramp_cost hx le_rfl hd),
    abs_le.mp (ramp_cost ha w.hi hd),abs_le.mp (ramp_cost hb (w.mid.trans w.hi) hd),
    abs_le.mp (ramp_cost w.pos (w.lo.trans (w.mid.trans w.hi)) hd)]

theorem all_roots (hc : d.Coprime (8*n+1)) :
    (blocked n d).card ≤ d.divisors.card^2 := by
  by_cases ho : d%2=1
  · exact Window.clean_roots ho hc
  rw [Window.blocked_even ho,card_empty]
  exact Nat.zero_le _

def brick (n b L X A B Y d : ℕ) :=
    signOdd d*bend X A B Y d*driftAt n b L d

theorem brick_cost (e : Choice n Z k) (w : Ladder X A B Y) (hx : X≤8*n+1)
    (hd : d∈Icc 1 X) (hc : d.Coprime (8*n+1)) (b L : ℕ) :
    |brick n b L X A B Y d| ≤ 2*(Z:ℝ)^5 := by
  obtain ⟨hd₀,hd₁⟩ := mem_Icc.mp hd
  have hv : (log X)^2 ≤ (Z:ℝ)^2 := pow_le_pow_left₀
    (log_nonneg (by exact_mod_cast (hd₀.trans hd₁ : 1≤X)))
    ((log_le_log (by exact_mod_cast (hd₀.trans hd₁ : 0<X)) (Nat.cast_le.mpr hx)).trans
      (choice_log e)) _
  have hh : ((blocked n d).card:ℝ) ≤ (Z:ℝ)^2 := by
    exact_mod_cast (all_roots hc).trans (Nat.pow_le_pow_left (e.divisors d (hd₁.trans hx)) 2)
  have ht : ((8*n+1).divisors.card:ℝ) ≤ Z := by exact_mod_cast e.divisors _ le_rfl
  rw [brick,abs_mul,abs_mul]
  apply le_trans (mul_le_mul (mul_le_mul (sign_unit d) ((w.cost hd₀).trans hv)
    (abs_nonneg _) (by norm_num)) (drift_bound hc b L) (abs_nonneg _) (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ)≤2)) hh (by positivity)
    (by positivity)) (by positivity))
  exact le_of_eq (by ring)

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

open Taper (Choice)
open MainWeight (root)

def far (n b L X A B Y D : ℕ) :=
    ∑ d∈Ioc D X with d.Coprime (8*n+1), brick n b L X A B Y d

theorem far_diff (e : Choice n Z k) (w : Ladder X A B Y) (hx : X≤8*n+1)
    (b L D : ℕ) :
    |cleanError n b L X A B Y - far n b L X A B Y D| ≤ D*(2*(Z:ℝ)^5) := by
  let S := (Icc 1 X).filter (fun d => d.Coprime (8*n+1))
  let T := S.filter fun d => d≤D
  have ht : T ⊆ Icc 1 D := fun d hd =>
    mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1,(mem_filter.mp hd).2⟩
  have hs : T.card ≤ D := (card_le_card ht).trans (by simp)
  have hh : S.filter (fun d => ¬d≤D) = (Ioc D X).filter (fun d => d.Coprime (8*n+1)) := by
    ext d
    simp only [S,mem_filter,mem_Icc,mem_Ioc]
    omega
  have he : cleanError n b L X A B Y - far n b L X A B Y D =
      ∑ d∈T, brick n b L X A B Y d := by
    rw [far,← hh,sub_eq_iff_eq_add]
    exact (sum_filter_add_sum_filter_not S _ _).symm
  rw [he]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ _d∈T, 2*(Z:ℝ)^5)
  · apply sum_le_sum
    intro d hd
    have h := mem_filter.mp (mem_filter.mp hd).1
    exact brick_cost e w hx h.1 h.2 b L
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)

theorem short_small (e : Choice n Z k) (hk : 13≤k) (b : ℕ) :
    (↑(Z^(k-6):ℕ):ℝ)*(2*(Z:ℝ)^5) ≤ cleanCount n b (Z^(k+1))/2 := by
  have hz := e.pos
  have hh := clean_lower e hk b
  rw [Nat.cast_pow,le_div_iff₀ (by norm_num)]
  apply le_of_mul_le_mul_left _ (by positivity : 0<2*(Z:ℝ))
  apply le_trans _ hh
  rw [show 2*(Z:ℝ)*(Z^(k-6)*(2*Z^5)*2)=8*Z^(k-6+6) by ring,
    show k-6+6=k by omega,pow_succ']
  have hv : (8:ℝ)≤Z := by exact_mod_cast (show 8≤Z by have := e.lo;omega)
  exact mul_le_mul_of_nonneg_right hv (by positivity)

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

open Taper (Choice)
open MainWeight (root)

def distal (n Z k b : ℕ) :=
    far n b (Z^(k+1)) (origin n Z*Z^40) (origin n Z*Z^32)
      (origin n Z*Z^8) (origin n Z) (Z^(k-6)) ≤
      -(cleanCount n b (Z^(k+1))*yieldAt Z k n/2)

theorem yield_one (e : Choice n Z k) (h : Season Z k) : 1≤yieldAt Z k n := by
  have hh : 1≤log Z/k := by
    linarith only [h.reserve,show 0≤(160:ℝ)*12^(2*k+9) by positivity]
  exact one_le_mul_of_one_le_of_one_le hh (reserve_one (pow_pos e.pos 16) n)

theorem small_end (e : Choice n Z k) (hk : 13≤k) :
    origin n Z*Z^40 ≤ 8*n+1 := by
  have ht := lt_of_lt_of_le (pow_pos e.pos 8) (origin_min e (by omega))
  exact (Nat.le_mul_of_pos_right _ ht).trans (origin_near e (by omega)).1

theorem fallen.far (e : Choice n Z k) (h : Season Z k) (hf : fallen n Z k b) :
    distal n Z k b := by
  have hk := h.index
  have ht := lt_of_lt_of_le (pow_pos e.pos 8) (origin_min e (by omega))
  have hh := abs_le.mp ((far_diff e (standard ht e.pos) (small_end e hk) b (Z^(k+1)) _).trans
    (short_small e hk b))
  unfold distal
  unfold fallen at hf
  linarith only [hh,hf,mul_le_mul_of_nonneg_left (yield_one e h)
    (clean_pos e hk b).le]

theorem far_test (h : Season Z k) (e : Choice n Z k) (hf : ¬GoalAt n) :
    abnormal Z k n ∨ distal n Z k 0 ∨ distal n Z k (Z^(k+1)) :=
  (forced_fixed h e hf).imp_right fun hh => hh.imp (fallen.far e h) (fallen.far e h)

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

theorem quadratic_deriv (u : ℝ) : HasDerivAt (fun t : ℝ => t^2/4) (u/2) u := by
  have hh := ((hasDerivAt_id' u).pow 2).div_const 4
  norm_num at hh
  rw [show 2*u/4=u/2 by ring] at hh
  exact hh

theorem curve_deriv (u : ℝ) : HasDerivAt curve (max u 0 / 2) u := by
  rcases lt_trichotomy u 0 with h|h|h
  · rw [max_eq_right h.le,zero_div]
    apply (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with t ht
    simp [curve,max_eq_right ht.le]
  · subst u
    rw [max_self,zero_div,← hasDerivWithinAt_univ,← (show Set.Iic (0:ℝ) ∪ Set.Ici 0 = Set.univ from Set.Iic_union_Ici)]
    apply HasDerivWithinAt.union
    · apply (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr_of_mem _ Set.self_mem_Iic
      exact fun x hx => by simp [curve,max_eq_right (show x≤0 from hx)]
    · have hh := quadratic_deriv 0
      rw [zero_div] at hh
      apply hh.hasDerivWithinAt.congr_of_mem _ Set.self_mem_Ici
      exact fun x hx => by simp [curve,max_eq_left (show 0≤x from hx)]
  rw [max_eq_left h.le]
  apply (quadratic_deriv u).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds h] with t ht
  simp [curve,max_eq_left ht.le]

theorem shifted_deriv (u v : ℝ) :
    HasDerivAt (fun t => curve (u-t)) (-(max (u-v) 0 / 2)) v := by
  have hh := (curve_deriv (u-v)).comp v ((hasDerivAt_id' v).const_sub u)
  rw [mul_neg,mul_one] at hh
  exact hh

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

def profile (X A B Y : ℕ) (s : ℝ) :=
    curve (log X-s)-curve (log A-s)-curve (log B-s)+curve (log Y-s)

theorem Ladder.ord (w : Ladder X A B Y) :
    log Y≤log B ∧ log B≤log A ∧ log A≤log X := by
  have hy := w.pos
  have hb := hy.trans_le w.lo
  have ha := hb.trans_le w.mid
  exact ⟨log_le_log (by positivity) (Nat.cast_le.mpr w.lo),
    log_le_log (by positivity) (Nat.cast_le.mpr w.mid),
    log_le_log (by positivity) (Nat.cast_le.mpr w.hi)⟩

theorem Ladder.profile_anti (w : Ladder X A B Y) : Antitone (profile X A B Y) := by
  have hh (s : ℝ) := (((shifted_deriv (log X) s).sub (shifted_deriv (log A) s)).sub
    (shifted_deriv (log B) s)).add (shifted_deriv (log Y) s)
  unfold profile
  apply antitone_of_deriv_nonpos (fun s => (hh s).differentiableAt)
  intro s
  rw [(hh s).deriv]
  have ⟨h₁,h₂,h₃⟩ := w.ord
  have he := w.logs
  simp only [max_def]
  split_ifs <;> linarith

theorem Ladder.antitone (w : Ladder X A B Y) (hd : 0<d) (he : d≤e) :
    bend X A B Y e ≤ bend X A B Y d :=
  w.profile_anti (log_le_log (by positivity) (Nat.cast_le.mpr he))

theorem Ladder.flat (w : Ladder X A B Y) (hd : 0<d) (he : d≤Y) :
    bend X A B Y d=incline X A B := by
  have hb := he.trans w.lo
  have ha := hb.trans w.mid
  have hx := ha.trans w.hi
  rw [bend,ramp,ramp,ramp,ramp,rise_exact hd hx,rise_exact hd ha,rise_exact hd hb,rise_exact hd he]
  exact w.square d

theorem std_incline (ht : 0<T) (hz : 0<Z) :
    incline (T*Z^40) (T*Z^32) (T*Z^8) = 128*(log Z)^2 := by
  simp only [incline,Nat.cast_mul,Nat.cast_pow,log_mul (by positivity : (T:ℝ)≠0)
    (by positivity : (Z:ℝ)^40≠0),log_mul (by positivity : (T:ℝ)≠0)
    (by positivity : (Z:ℝ)^32≠0),log_mul (by positivity : (T:ℝ)≠0)
    (by positivity : (Z:ℝ)^8≠0),log_pow]
  push_cast;ring

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

theorem pull_min {F G : ℕ → ℝ} (hd : D<Y) (hy : Y<X)
    (hc : ∀ i, D< i → i≤Y → F i=t) (ha : ∀ i, Y≤ i → i<X → F (i+1)≤F i)
    (he : F X=0) :
    ∃ s, Y≤ s ∧ s<X ∧
      t*(∑ d∈Ioc D s,G d) ≤ ∑ d∈Ioc D X,F d*G d := by
  obtain ⟨s,hs,hm⟩ := exists_min_image (Ico Y X) (fun s => ∑ d∈Ioc D s,G d)
    (nonempty_Ico.mpr hy)
  have hh (i : ℕ) (hi : Y≤ i) (hx : i≤X) :
      F i*(∑ d∈Ioc D i,G d)+(t-F i)*(∑ d∈Ioc D s,G d) ≤
        ∑ d∈Ioc D i,F d*G d := by
    induction i,hi using Nat.le_induction with
    | base =>
      rw [hc Y hd le_rfl,sub_self,zero_mul,add_zero,mul_sum]
      apply sum_le_sum
      intro i hi
      rw [hc i (mem_Ioc.mp hi).1 (mem_Ioc.mp hi).2]
    | succ i hi ih =>
      have hw := mul_le_mul_of_nonneg_left (hm i (mem_Ico.mpr ⟨hi,hx⟩))
        (sub_nonneg.mpr (ha i hi hx))
      rw [sum_Ioc_succ_top (hd.le.trans hi),sum_Ioc_succ_top (hd.le.trans hi)]
      linarith only [hw,ih (by omega)]
  refine ⟨s,(mem_Ico.mp hs).1,(mem_Ico.mp hs).2,?_⟩
  simpa only [he,zero_mul,sub_zero,zero_add] using hh X hy.le le_rfl

def plain (n b L D s : ℕ) :=
    ∑ d∈Ioc D s with d.Coprime (8*n+1), signOdd d*driftAt n b L d

theorem Ladder.pull (w : Ladder X A B Y) (hd : D<Y) (hy : Y<X) (n b L : ℕ) :
    ∃ s, Y≤ s ∧ s<X ∧ incline X A B * plain n b L D s ≤ far n b L X A B Y D := by
  let G (d : ℕ) := if d.Coprime (8*n+1) then signOdd d*driftAt n b L d else 0
  obtain ⟨s,hs,hx,h⟩ := pull_min (F:=bend X A B Y) (G:=G) hd hy
    (fun _ hi he => w.flat (by omega) he)
    (fun i hi _ => w.antitone (w.pos.trans_le hi) (Nat.le_succ i)) (w.bend_zero le_rfl)
  refine ⟨s,hs,hx,?_⟩
  rw [plain,sum_filter,far,sum_filter]
  apply h.trans_eq
  apply sum_congr rfl
  intro d _
  dsimp [G,brick]
  split <;> ring

end
end A262954.LogMean

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

open Taper (Choice)
open MainWeight (root)

open SplitSieve (primes mem_primes primes_mono g)
open RedLog (pool mem_pool)
open RootMoment (drift bias)

theorem origin_gt (e : Choice n Z k) (hk : 13≤k) : Z^(k-6)<origin n Z := by
  have hz := e.pos
  have hz' : 1<Z := by have := e.lo;omega
  apply lt_of_lt_of_le (Nat.pow_lt_pow_right hz' (show k-6<k-5 by omega))
  rw [origin,Nat.le_div_iff_mul_le (by positivity),← pow_add]
  exact (Nat.pow_le_pow_right hz (by omega : k-5+20 ≤ 2*k+4)).trans e.sqrt

def slump (n Z k b : ℕ) := ∃ s, origin n Z≤ s ∧ s<origin n Z*Z^40 ∧
    plain n b (Z^(k+1)) (Z^(k-6)) s ≤
      -(cleanCount n b (Z^(k+1))*reserve n (Z^16)/(256*k*log Z))

theorem distal.plain (e : Choice n Z k) (h : Season Z k) (hf : distal n Z k b) :
    slump n Z k b := by
  have hk := h.index
  have hk' : 0<k := by omega
  have hz := e.pos
  have hz' : 1<Z := by have := e.lo;omega
  have hp : 0<log Z := by linarith only [h.log_pos]
  have ht := origin_gt e hk
  have hv := (Nat.zero_le _).trans_lt ht
  have hh : origin n Z<origin n Z*Z^40 := by
    exact lt_mul_of_one_lt_right hv (one_lt_pow₀ hz' (by decide))
  obtain ⟨s,hs,hx,he⟩ := (standard hv hz).pull ht hh n b (Z^(k+1))
  refine ⟨s,hs,hx,?_⟩
  rw [std_incline hv hz] at he
  apply le_of_mul_le_mul_left _ (by positivity : 0<128*(log Z)^2)
  apply (he.trans hf).trans_eq
  unfold yieldAt
  field_simp
  <;> ring

theorem plain_test (h : Season Z k) (e : Choice n Z k) (hf : ¬GoalAt n) :
    abnormal Z k n ∨ slump n Z k 0 ∨ slump n Z k (Z^(k+1)) :=
  (far_test h e hf).imp_right fun hh => hh.imp (distal.plain e h) (distal.plain e h)

theorem plain_late (hk : 13≤k) :
    ∃ N, ∀ n≥N, ¬GoalAt n → ∃ Z, Choice n Z k ∧ Season Z k ∧
      (n∈exceptions Z k ∨ slump n Z k 0 ∨ slump n Z k (Z^(k+1))) := by
  obtain ⟨N,hN⟩ := season_at k hk
  refine ⟨N,fun n hn hf => ?_⟩
  obtain ⟨Z,e,h⟩ := hN n hn
  exact ⟨Z,e,h,(plain_test h e hf).imp_left (exceptions_mem e)⟩

end
end A262954.LogMean
