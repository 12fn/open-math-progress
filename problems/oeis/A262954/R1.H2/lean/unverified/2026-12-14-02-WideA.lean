import TestMom
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority Wave
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r : ℕ} {u v t z ε : ℝ}

def safe (c n i : ℕ) := c=2 ∨ ∀ t : ℕ, ¬n ≡ i^4+8*t^2 [MOD 56]
def sites (c n d : ℕ) := {i ∈ range (56*d) | safe c n i ∧ 8*i^4 ≡ 8*n+1 [MOD d]}

theorem occurs (hd : 0<d) (hi : i^4<n) (c : ℕ) :
    i%(56*d) ∈ sites c n d ↔ safe c n i ∧ d ∣ res n i := by
  have h : i%(56*d) ≡ i [MOD 56*d] := Nat.mod_mod _ _
  have hs := (h.of_dvd (dvd_mul_right 56 d)).pow 4
  have he := ((h.of_dvd (dvd_mul_left d 56)).pow 4).mul_left 8
  have h₁ : safe c n (i%(56*d)) ↔ safe c n i := by
    unfold safe
    exact or_congr_right <| forall_congr' fun t => not_congr
      ⟨fun g => g.trans (hs.add_right _),fun g => g.trans (hs.symm.add_right _)⟩
  rw [sites,mem_filter,mem_range,and_iff_right (Nat.mod_lt _ (by positivity)),h₁,
      show res n i = 8*n+1-8*i^4 by unfold res;omega,← Nat.modEq_iff_dvd' (by omega)]
  exact and_congr_right fun _ => ⟨he.symm.trans, he.trans⟩

def present (c n i : ℕ) := if safe c n i then sigma c (res n i) else 0
def uniqueAt (n H r : ℕ) := ∀ i<H, i≠r → ∀ c, c=1 ∨ c=2 → present c n i=0

structure Data (n H T : ℕ) : Prop where
  pos : 0<T
  upper : 8*n+1≤T^2
  lower : 3*T^2+32*H^4 ≤ 4*(8*n+1)
  size : H^4≤n

theorem Data.lt (g : Data n H T) (hi : i<H) : i^4<n :=
  (Nat.pow_lt_pow_left hi (by decide : 4≠0)).trans_le g.size

theorem one (hf : ¬GoalAt n) (g : Data n H T) (hp : 0<H) :
    ∃ r<H, uniqueAt n H r := by
  have he (i) (hi : i<H) (h : ¬∃ y, OMA.S_oeis_a262954.P n i y)
      (c) (hc : c=1 ∨ c=2) : present c n i=0 := by
    unfold present
    split
    · rename_i hh
      rcases hc with rfl|rfl
      · have h₀ (t : ℕ) : n-i^4 ≠ 8*t^2 := by
          intro ht
          have hx := g.lt hi
          exact (hh.resolve_left (by decide)) t (by rw [show i^4+8*t^2=n by omega];exact Nat.ModEq.refl _)
        exact by_contra fun ht => h (second_present hf (g.lt hi) h₀ ht).1
      · exact by_contra fun ht => h (of_sigma (g.lt hi) ht)
    · rfl
  by_cases hh : ∃ i<H, ∃ y, OMA.S_oeis_a262954.P n i y
  · obtain ⟨r,hr,y,hy⟩ := hh
    refine ⟨r,hr,fun i hi hne => he i hi ?_⟩
    rintro ⟨z,hz⟩
    exact hf (ofTwo hy hz (.inl hne.symm))
  exact ⟨0,hp,fun i hi _ => he i hi fun h => hh ⟨i,hi,h⟩⟩

def tone (F : ℕ → Finset ℕ) (c n d i : ℕ) :=
  ((chi c d:ℂ)/(56*d:ℕ)) * ∑ a ∈ sites c n d,
    ∑ h ∈ F (56*d), e (((i:ℝ)-a)*(h/(↑(56*d:ℕ):ℝ)))
def mean (c n d : ℕ) := (chi c d:ℂ)/(56*d:ℕ) * (sites c n d).card

theorem tone_eq (hd : 0<d) (hi : i^4<n) (c : ℕ) :
    tone nonzero c n d i + mean c n d =
      (if safe c n i ∧ d ∣ res n i then (chi c d:ℂ) else 0) := by
  let D := 56*d
  have hv (a : ℕ) (ha : a ∈ sites c n d) :
      (1/(D:ℂ)) * ∑ h ∈ nonzero D, e (((i:ℝ)-a)*(h/(D:ℝ))) =
        (if i%D=a then (1:ℂ) else 0) - 1/(D:ℂ) := by
    rw [← indicator (show 0<D by unfold D;positivity)]
    simp only [Nat.ModEq,Nat.mod_eq_of_lt (show a<D from mem_range.mp (mem_filter.mp ha).1)]
  have hl : (∑ a ∈ sites c n d, if i%D=a then (1:ℂ) else 0) =
      if i%D ∈ sites c n d then 1 else 0 := by simp
  simp only [← occurs hd hi]
  rw [tone,mean,show (chi c d:ℂ)/(56*d:ℕ) = (chi c d:ℂ)*(1/D) by unfold D;ring,
    mul_assoc,mul_sum (sites c n d) _ (1/(D:ℂ)),sum_congr rfl hv,sum_sub_distrib,hl,
    sum_const,nsmul_eq_mul]
  unfold D
  split <;> ring

end
end A262954.Wide
