import R6ca
open OMA.S_oeis_a262954
namespace A262954
namespace Spectrum
open Finset Sift Bilinear Wave MainWeight LowFreq
open SplitSieve (point)
open Divide (branch interval)
open scoped Classical ComplexConjugate
noncomputable section
variable {n m r p k i j h d a b H D X Y Z W L A K B q c : ℕ}
variable {S : Finset ℕ} {T : ℕ → Finset ℕ} {u v w t : ℝ}

theorem offset_hit (hc : d.Coprime (2*m)) (ha : a < d) (n r : ℕ) :
    offset n m r d a < d ∧ ∀ i : ℕ,
      point n (r+m*i)%d = a ↔ i ≡ offset n m r d a [MOD d] := by
  rw [LowFreq.offset,dif_pos ⟨hc,ha⟩]
  obtain ⟨hl,he⟩ := Classical.choose_spec (index_residue (a:=phase n+2*r) hc ha)
  refine ⟨hl,fun i => ?_⟩
  rw [Nat.ModEq,Nat.mod_eq_of_lt hl,point,show phase n + 2*(r+m*i) =
    phase n+2*r+2*m*i by ring,he]

def suitable (Z m : ℕ) (S : Finset ℕ) :=
  1 < Z ∧ ∀ d ∈ S, 0 < d ∧ Rough Z d ∧ d.Coprime (2*m)

theorem good (hz : 1 < Z) (hm : Refine.extendsBy Z (p^2) m) (D X : ℕ) :
    suitable Z m (interval Z p D X) := by
  refine ⟨hz,?_⟩
  intro d hd
  obtain ⟨hd,hc⟩ := mem_filter.mp hd
  obtain ⟨he,hr⟩ := mem_filter.mp hd
  obtain ⟨a,ha,rfl⟩ := hm
  have h₀ := (mem_Ioc.mp he).1
  have h₁ := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (Straight.rough_odd hz hr))
  exact ⟨by omega,hr,h₁.mul_right ((hc.symm.pow_right 2).mul_right (rough_coprime hr ha))⟩

def tone (T : ℕ → Finset ℕ) (c n m r d i : ℕ) :=
  ((DivSum.chi c d:ℂ)/d) * ∑ a ∈ blocked n d,
    ∑ h ∈ T d, e (((i:ℝ)-offset n m r d a)*(h/(d:ℝ)))


theorem tone_eq (hz : 1 < Z) (hm : d.Coprime (2*m)) (hd : Rough Z d) (hp : 0 < d)
    (c n r i : ℕ) : tone nonzero c n m r d i =
      (if point n (r+m*i)%d ∈ blocked n d then (DivSum.chi c d:ℂ) else 0) -
        (Short.single c n d:ℂ) := by
  let u := point n (r+m*i)%d
  have hv (a : ℕ) (ha : a ∈ blocked n d) :
      (1/(d:ℂ)) * ∑ h ∈ nonzero d, e (((i:ℝ)-offset n m r d a)*(h/(d:ℝ))) =
        (if u=a then (1:ℂ) else 0) - 1/(d:ℂ) := by
    rw [← indicator hp]
    simp only [u,(offset_hit hm (mem_range.mp (mem_filter.mp ha).1) n r).2 i]
  have hl : (∑ a ∈ blocked n d, if u=a then (1:ℂ) else 0) =
      if u ∈ blocked n d then 1 else 0 := by simp
  rw [tone,show (DivSum.chi c d:ℂ)/d = (DivSum.chi c d:ℂ)*(1/d) by ring,
    mul_assoc,mul_sum (blocked n d) _ (1/(d:ℂ)),sum_congr rfl hv,sum_sub_distrib,
    hl,sum_const,nsmul_eq_mul,Short.single,if_pos (Straight.rough_odd hz hd)]
  push_cast
  unfold u
  split <;> ring


def play (T : ℕ → Finset ℕ) (S : Finset ℕ) (c n m r i : ℕ) :=
  ∑ d ∈ S, tone T c n m r d i

theorem total (hs : suitable Z m S) (hr : r < m) (n c H : ℕ) :
    ∑ i ∈ range (len m H r), play nonzero S c n m r i =
      (↑(∑ d ∈ S, Joint.term c n H m r d):ℂ) := by
  unfold play
  rw [Rat.cast_sum,sum_comm]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hp,ht,hm⟩ := hs.2 d hd
  rw [sum_congr rfl (fun i _ => tone_eq hs.1 hm ht hp c n r i)]
  have he := line_sum hr (fun u => (if point n u%d ∈ blocked n d then
    (DivSum.chi c d:ℂ) else 0) - (Short.single c n d:ℂ)) H
  rw [he,sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    Joint.term,Bands.freq,Short.single,if_pos (Straight.rough_odd hs.1 ht)]
  push_cast
  ring

end
end Spectrum

end A262954
