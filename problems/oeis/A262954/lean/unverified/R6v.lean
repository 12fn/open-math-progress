import R6u
open OMA.S_oeis_a262954
namespace A262954
namespace Joint
open Finset Sift SplitSieve Bilinear Straight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s : ℕ}
variable {u v t h b δ : ℝ} {a f : ℕ → ℝ}

def floorAt (p : ℕ) : ℝ := -(if p%4=3 then g p else 0)
def excess (a : ℕ → ℝ) (p : ℕ) := a p - floorAt p

theorem floor_le (p : ℕ) : floorAt p ≤ 0 := by
  unfold floorAt g; split <;> simp; positivity

theorem e_nn (ha : Valid Z X a) (hp : p ∈ ps Z X) : 0 ≤ excess a p :=
  sub_nonneg.mpr (ha p hp).2

theorem e_le (hz : 0 < Z) (ha : Valid Z X a) (hp : p ∈ ps Z X) : excess a p ≤ 6/(Z:ℝ) := by
  have h := (abs_le.mp (ha p hp).1).2
  have he : 0 < (p:ℝ) := by exact_mod_cast ps_pos _ hp
  unfold excess floorAt g
  apply le_trans _ (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 6)
    (by positivity : (0:ℝ) < Z) (by exact_mod_cast (mem_ps.mp hp).1.le : (Z:ℝ) ≤ p))
  split
  · rw [sub_neg_eq_add,show (6:ℝ)=4+2 by norm_num,add_div]; gcongr
  · rw [neg_zero,sub_zero]; exact h.trans (div_le_div_of_nonneg_right (by norm_num) he.le)

theorem part_change (hp : p ∈ P) (h : ∀ q ∈ P.erase p, a q = f q) (u : ℝ) :
    part P a u - part P f u = (a p-f p)*part (P.erase p) a (u-Real.log p) := by
  rw [part,part,remove hp,remove hp,← sum_sub_distrib,part,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have hh : w f d = w a d := prod_congr rfl fun q hq => (h q (mem_powerset.mp hd hq)).symm
  have hv : p ∉ d := fun hv => notMem_erase p P (mem_powerset.mp hd hv)
  have he : height (insert p d) = Real.log p + height d := sum_insert hv
  rw [hh,he,show cut u (Real.log p+height d) = cut (u-Real.log p) (height d) by
    simp only [cut,le_sub_iff_add_le']]
  ring

end
end Joint
namespace Joint
open Finset Sift SplitSieve Bilinear Straight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s : ℕ}
variable {u v t h b δ : ℝ} {a f : ℕ → ℝ}
theorem partial_nn (hk : 0 < K) (hf : MainWeight.Fine K Z) (hm : 0 < X)
    (hy : X ≤ Z^K) (ha : Straight.Valid Z X a) (h : 0 ≤ t) (ht : t ≤ Real.log X) :
    0 ≤ part (ps Z X) a t := by
  obtain ⟨hz,hl,hb,_⟩ := hf
  have hu : (1:ℝ) ≤ K := by exact_mod_cast hk
  have ht' := RedLog.log_bound hm hy
  have hp : 0 < Real.log Z := by linarith
  have hx := loss_le (by omega : 0 < Z) hl hm hu ha ht'
  have h₁ : Straight.budget K ≤ Real.log Z*(1/(4*(K:ℝ)))^(2*K)/4 := by
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by norm_num : (0:ℝ) < 4),
      le_div_iff₀ (by positivity)]
    linarith only [hb]
  have hw := part_steps (by omega : 0 < Z) hp hm hu ha (2*K) (hx.trans h₁) h ht
    (ht.trans ht') (by push_cast; linarith)
  exact le_trans (by positivity) hw


def trim (a : ℕ → ℝ) (S : Finset ℕ) (p : ℕ) := if p ∈ S then (a p+floorAt p)/2 else a p

theorem trim_valid (ha : Valid Z X a) (S : Finset ℕ) : Valid Z X (trim a S) := by
  intro p hp
  have h₁ := abs_le.mp (ha p hp).1
  have h₂ : floorAt p ≤ a p := (ha p hp).2
  have h₃ : -(4/(p:ℝ)) ≤ floorAt p := by
    unfold floorAt g
    split
    · exact neg_le_neg (div_le_div_of_nonneg_right (by norm_num) (by positivity))
    · simp; positivity
  change _ ∧ floorAt p ≤ _
  unfold trim
  rw [abs_le]
  split <;> constructor <;> first | linarith | constructor <;> linarith

theorem trim_mass (ha : Valid Z X a) (hb : B ⊆ ps Z X) (S : Finset ℕ) :
    (∑ p ∈ B, excess a p)/2 ≤ ∑ p ∈ B, excess (trim a S) p := by
  rw [sum_div]
  refine sum_le_sum fun p hp => ?_
  have h := e_nn ha (hb hp)
  unfold excess trim at *
  split <;> linarith

theorem erase_part (hp : p ∈ P) (u : ℝ) (a : ℕ → ℝ) :
    part (P.erase p) a u = part P (fun q => if q = p then 0 else a q) u := by
  rw [part,part,remove hp]
  refine sum_congr rfl fun d hd => ?_
  have hh : w (fun q => if q = p then 0 else a q) d = w a d :=
    prod_congr rfl fun q hq => if_neg (mem_erase.mp (mem_powerset.mp hd hq)).1
  simp [hh]

end
end Joint
namespace Joint
open Finset Sift SplitSieve Bilinear Straight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s : ℕ}
variable {u v t h b δ : ℝ} {a f : ℕ → ℝ}

theorem zero_valid (ha : Valid Z X a) (p : ℕ) :
    Valid Z X (fun q => if q=p then 0 else a q) := by
  intro q hq
  change |if q=p then (0:ℝ) else a q| ≤ _ ∧ floorAt q ≤ if q=p then 0 else a q
  split
  · exact ⟨by rw [abs_zero]; positivity,floor_le _⟩
  exact ha q hq

theorem step_mass (hz : 0 < Z) (ha : Valid Z X a) (hb : B ⊆ ps Z X)
    (hp : p ∈ B) (hh : h ≤ ∑ q ∈ B, excess a q) (hh' : 24 ≤ h*Z) (S : Finset ℕ) :
    h/4 ≤ ∑ q ∈ B.erase p, excess (fun q => if q=p then 0 else trim a S q) q := by
  have he : (∑ q ∈ B.erase p, excess (fun q => if q=p then 0 else trim a S q) q) =
      ∑ q ∈ B.erase p, excess (trim a S) q := by
    exact sum_congr rfl fun q hq => by simp [excess,(mem_erase.mp hq).1]
  rw [he]
  have h₁ := trim_mass ha hb S
  rw [← add_sum_erase _ (excess (trim a S)) hp] at h₁
  have h₂ := e_le hz (trim_valid ha S) (hb hp)
  have h₃ : 6/(Z:ℝ) ≤ h/4 := by rw [div_le_iff₀ (by positivity)]; linarith
  linarith

theorem trim_step (hp : p ∈ P) (hs : p ∉ S) (a : ℕ → ℝ) (u : ℝ) :
    part P (trim a S) u - part P (trim a (insert p S)) u =
    excess a p / 2 * part (P.erase p) (trim a S) (u-Real.log p) := by
  rw [part_change hp,show trim a S p - trim a (insert p S) p = excess a p/2 by
    simp [trim,hs,excess]; ring]
  intro q hq
  simp [trim,(mem_erase.mp hq).1]

theorem restore (ha : Valid Z X a) (hb : B ⊆ ps Z X)
    (hl : ∀ p ∈ B, ∀ S : Finset ℕ, δ ≤ part ((ps Z X).erase p) (trim a S) (u-Real.log p)) :
    (∑ p ∈ B, excess a p) / 2 * δ ≤
      part (ps Z X) a u - part (ps Z X) (trim a B) u := by
  induction B using Finset.induction_on with
  | empty => simp [show trim a ∅ = a by ext; simp [trim]]
  | @insert p S hs ih =>
    have hp := hb (mem_insert_self p S)
    have h₁ := ih ((subset_insert ..).trans hb) fun q hq => hl q (mem_insert_of_mem hq)
    have h₂ := mul_le_mul_of_nonneg_left (hl p (mem_insert_self ..) S)
      (div_nonneg (e_nn ha hp) (by norm_num : (0:ℝ) ≤ 2))
    rw [← trim_step hp hs] at h₂
    rw [sum_insert hs,add_div,add_mul]
    linarith only [h₁,h₂]

end
end Joint

end A262954
