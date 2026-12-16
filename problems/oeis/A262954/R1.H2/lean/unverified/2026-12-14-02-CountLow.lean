import Improved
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

theorem meet_reduce {L : ℝ} (hL : 1≤L) (hH : 0<H) (hr : 0<R) (hp : 0<P)
    (hh : H≤2*R*P) (hx : har D ≤ L) (hy : har (2*H^2)≤L) :
    (∑ q ∈ Ioc R D, meet H q/q) ≤ 65*H*L^7*P := by
  have ht : Ioc R D ⊆ Icc 1 D := fun q h =>
    mem_Icc.mpr ⟨by have := (mem_Ioc.mp h).1;omega,(mem_Ioc.mp h).2⟩
  apply (meet_low ht hr (fun q h => (mem_Ioc.mp h).1.le) hL hH hy).trans
  have hl : har D ≤ L^7*P := hx.trans ((le_self_pow₀ hL (by decide : 7≠0)).trans
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hp)))
  have hm : (H:ℝ)≤2*R*P := by exact_mod_cast hh
  have he : 32*(H:ℝ)^2*L^7/R ≤ 64*H*L^7*P := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hm (show 0≤(H:ℝ)*L^7 by positivity)]
  linarith only [he,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) H)]

theorem energy_scaled (hb : 2≤b) (hr : 0<R) (hp : 0<P)
    (hh : horiz b ≤ 2*R*P) :
    (∑ n ∈ range (2^b), (Arc.part (horiz b) n (Ioc R (endQ b)))^2) ≤
      2^22*(2:ℝ)^b*horiz b*(b+3)^10*P := by
  have hd : endQ b^2 ≤ 2^(b+6) := by
    rw [endQ,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold endB;omega)
  have hx : har (endQ b) ≤ (b:ℝ)+3 := (har_pow (endB b)).trans (by
    exact_mod_cast (by unfold endB;omega : endB b + 1 ≤ b+3))
  have hy : har (2*(horiz b)^2) ≤ (b:ℝ)+3 := by
    apply le_trans _ hx
    apply har_mono
    rw [horiz,← pow_mul,← pow_succ',endQ]
    exact Nat.pow_le_pow_right (by decide) (by unfold endB;omega)
  have hs : 8*2^b ≤ 2^(b+6) := by rw [pow_add];omega
  have hm := meet_reduce (by linarith [Nat.cast_nonneg (α:=ℝ) b] : (1:ℝ)≤b+3)
    (by unfold horiz;positivity) hr hp hh hx hy
  have ht : Ioc R (endQ b) ⊆ Icc 1 (endQ b) := fun q h =>
    mem_Icc.mpr ⟨by have := (mem_Ioc.mp h).1;omega,(mem_Ioc.mp h).2⟩
  apply (Mesh.tail_square le_rfl ht (by positivity) hd hs (horiz b)).trans
  rw [Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ ≤ ((b:ℝ)+3)^2 * (64*2^(b+6)*(4*((b:ℝ)+3)*(65*horiz b*((b:ℝ)+3)^7*P))) := by
      have hx' : (0:ℝ)≤(∑ q ∈ Ioc R (endQ b),meet (horiz b) q/q) :=
        sum_nonneg fun q _ => div_nonneg (Mesh.meet_pos ..) (Nat.cast_nonneg _)
      gcongr <;> linarith
    _ = (1064960:ℝ)*2^b*horiz b*(b+3)^10*P := by rw [pow_add];ring
    _ ≤ _ := by gcongr <;> norm_num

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

theorem energy_to_count {f : ℕ → ℝ} (hs : S ⊆ range N) (hh : 0<H) (he : 0<E)
    (hf : ∀ n ∈ S, f n ≤ -((H:ℝ)*(1/E)))
    (hv : ∑ n ∈ range N, (f n)^2 ≤ 2^22*(N:ℝ)*H*(b+3)^10*P) :
    H*S.card ≤ N*(2^22*(b+3)^10*P*E^2) := by
  have ht : (S.card:ℝ)*(H*(1/(E:ℝ)))^2 ≤ ∑ n ∈ range N,(f n)^2 := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => sq_nonneg _))
    refine sum_le_sum fun n hn => ?_
    rw [← sq_abs (f n)]
    exact pow_le_pow_left₀ (by positivity) ((le_neg.mpr (hf n hn)).trans (neg_le_abs _)) _
  have ht' := mul_le_mul_of_nonneg_right (ht.trans hv) (show (0:ℝ)≤(E:ℝ)^2 by positivity)
  rw [mul_assoc,← mul_pow,mul_assoc,one_div,inv_mul_cancel₀ (by positivity),mul_one] at ht'
  have hr : (H:ℝ)*S.card ≤ N*(2^22*((b:ℝ)+3)^10*P*E^2) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<H by positivity)
    convert ht' using 1 <;> ring
  exact_mod_cast hr

def tailRate (b w : ℕ) := 2^22*(b+3)^10*spend w*invU w^2
def strong (b w : ℕ) := {n ∈ range (2^b) |
  longSum b w n ≤ -((horiz b:ℝ)*(1/invU w))}

theorem strong_bound (g : LargeAt n w) :
    horiz (bits n)*(strong (bits n) w).card ≤ 2^bits n*tailRate (bits n) w := by
  have hw := g.wide
  have hl := g.linear
  have hr : 0 < startQ (bits n) w := (by decide : 0<2).trans_le (g.zone.trans g.qzone)
  have he := energy_scaled (by omega : 2≤bits n) hr (spend_pos hw) g.full.2
  unfold tailRate
  apply energy_to_count (f:=longSum (bits n) w) (filter_subset ..)
    (by unfold horiz;positivity) (invU_pos hw) (fun i h => (mem_filter.mp h).2)
  rw [Nat.cast_pow]
  exact he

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

def smallShell (b : ℕ) := {n ∈ range (2^b) |
  bits n = b ∧ FourthFree (8*n+1) ∧ OMA.S_oeis_a262954.a n≤1}

def outerRate (b : ℕ) := 1+tailRate b (Nat.log 2 b+1)

theorem outer_mono (h : b≤B) : outerRate b ≤ outerRate B := by
  have h₁ := Nat.log_mono_right (b:=2) h
  unfold outerRate tailRate spend costU invU
  gcongr <;> omega

theorem smallShell_mem : n ∈ smallShell b ↔
    bits n=b ∧ FourthFree (8*n+1) ∧ OMA.S_oeis_a262954.a n≤1 := by
  rw [smallShell,mem_filter,mem_range,and_iff_right_of_imp]
  rintro ⟨rfl,_⟩
  have := Majority.precision n
  omega

theorem in_union (g : LargeAt n w) (hw : rankBits n = w) (hb : b=bits n) :
    smallShell b ⊆ flaggedAll b w ∪ strong b w := by
  intro m hm
  obtain ⟨h₁,h₂,h₃⟩ := smallShell_mem.mp hm
  have he := h₁.trans hb
  have gh : LargeAt m w := ⟨g.wide,he.symm ▸ g.low,he.symm ▸ g.high⟩
  have wh : rankBits m=w := by rw [rankBits,he,← rankBits,hw]
  have hs : shallow m (2*spanT m) := fun p hp _ => h₂ p hp.one_lt
  have hf : ¬GoalAt m := by
    intro h
    have := gh.big
    have ht := h.2 (by have := h.1 (by omega);omega)
    simp [exceptions] at ht
    omega
  rw [← h₁,mem_union]
  apply (force_or_flag gh wh hf hs).imp_right
  intro ht
  exact mem_filter.mpr ⟨mem_range.mpr (by have := Majority.precision m;omega),ht⟩

theorem shell_bound (hb : 2^63≤b) : horiz b*(smallShell b).card ≤ 2^b*outerRate b := by
  rcases (smallShell b).eq_empty_or_nonempty with he|⟨n,hn⟩
  · rw [he,card_empty,mul_zero];exact Nat.zero_le _
  obtain ⟨rfl,_,_⟩ := smallShell_mem.mp hn
  have hr : 64≤rankBits n := Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) hb)
  have g := make_large hr
  apply (Nat.mul_le_mul_left _ ((card_le_card (in_union g rfl rfl)).trans (card_union_le ..))).trans
  rw [mul_add,outerRate,mul_add (2^bits n),mul_one]
  apply Nat.add_le_add _ (strong_bound g)
  apply (Nat.mul_le_mul_left _ (all_bound hr g.linear g.high)).trans
  rw [horiz,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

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

open OMA.S_oeis_a262954
theorem free_of_small (hn : OMA.S_oeis_a262954.a n ≤ 1) :
    ∃ m k : ℕ, 8*n+1=k^4*(8*m+1) ∧ FourthFree (8*m+1) ∧ OMA.S_oeis_a262954.a m ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : FourthFree (8*n+1)
    · exact ⟨n,1,by simp,h,hn⟩
    unfold FourthFree at h
    push Not at h
    obtain ⟨k,hk,h⟩ := h
    obtain ⟨ho,d,hd,he⟩ := split_fourth hk h
    have hh : OMA.S_oeis_a262954.a d ≤ 1 := le_of_not_gt (fun hh => hn.not_gt (lift_two ho he hh))
    obtain ⟨m,r,hr,hm,ha⟩ := ih d hd hh
    exact ⟨m,k*r,by rw [he,hr,mul_pow,mul_assoc],hm,ha⟩

def baseBlock (B J : ℕ) := (Ioc (max (2*B) (4*(J-1))) (4*J)).biUnion smallShell

theorem base_scale (h : 2^63≤2*B) (hj : J≤B) (hb : b∈Ioc (max (2*B) (4*(J-1))) (4*J)) :
    (smallShell b).card ≤ 2^(3*J+3)*outerRate (2^2*B) := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hb
  have hh := shell_bound (by omega : 2^63≤b)
  apply Nat.le_of_mul_le_mul_left _ (by unfold horiz;positivity : 0<horiz b)
  apply hh.trans
  rw [← mul_assoc,horiz,← pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (outer_mono (by omega))

theorem base_count (h : 2^63≤2*B) (hj : J≤B) :
    (baseBlock B J).card ≤ 4*(2^(3*J+3)*outerRate (2^2*B)) := by
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun b hb => base_scale h hj hb)).trans
  rw [sum_const,smul_eq_mul,Nat.card_Ioc]
  exact Nat.mul_le_mul_right _ (by omega)

def outValue (z : ℕ × ℕ) := (z.2^4*(8*z.1+1))/8
def fullBlock (B J : ℕ) :=
  ((baseBlock B J) ×ˢ range (2^(B-J+1))).image outValue
def shortBlock (B : ℕ) :=
  (range (2^(2*B)) ×ˢ range (2^B)).image outValue

theorem short_block_count (B : ℕ) : (shortBlock B).card ≤ 2^(3*B) := by
  apply card_image_le.trans
  rw [card_product,card_range,card_range,← pow_add,show 2*B+B=3*B by omega]

theorem full_count (h : 2^63≤2*B) (hj : J≤B) :
    (fullBlock B J).card ≤ 64*outerRate (2^2*B)*2^B*4^J := by
  apply card_image_le.trans
  rw [card_product,card_range]
  apply (Nat.mul_le_mul_right _ (base_count h hj)).trans
  rw [show (4:ℕ)=2^2 by decide,show (64:ℕ)=2^6 by decide,← pow_mul]
  have he : 2^(3*J+3)*2^(B-J+1) = 2^4*2^B*2^(2*J) := by
    simp only [← pow_add]
    congr 1
    omega
  rw [show 2^2*(2^(3*J+3)*outerRate (2^2*B))*2^(B-J+1) =
    2^2*outerRate (2^2*B)*(2^(3*J+3)*2^(B-J+1)) by ring,he]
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

def atMostOne (B : ℕ) := {n ∈ range (2^(4*B)) |
    8*n+1 < 2^(4*B) ∧ OMA.S_oeis_a262954.a n ≤ 1}

theorem atMostOne_mem :
    n∈atMostOne B ↔ 8*n+1 < 2^(4*B) ∧ OMA.S_oeis_a262954.a n ≤ 1 := by
  rw [atMostOne,mem_filter,mem_range,and_iff_right_of_imp];omega

theorem exponent_of_base (hl : 4*j < bits m) (he : k^4*(8*m+1)<2^(4*B)) (hj : j≤B) :
    k<2^(B-j) := by
  have hm := (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 4*j≤bits m-1)).trans
    (bits_low m)
  by_contra! h
  have hn := Nat.mul_le_mul (Nat.pow_le_pow_left h 4) hm
  rw [← pow_mul,← pow_add,show (B-j)*4+4*j=4*B by omega] at hn
  exact he.not_ge hn

theorem by_base (B : ℕ) : atMostOne B ⊆ shortBlock B ∪
    (range (B+1)).biUnion (fullBlock B) := by
  intro n hn
  obtain ⟨hl,ha⟩ := atMostOne_mem.mp hn
  obtain ⟨m,k,he,hf,hm⟩ := free_of_small ha
  have hs : outValue (m,k)=n := by simp only [outValue,← he];omega
  rw [he] at hl
  have hk := exponent_of_base (j:=0) (by simp [bits]) hl (Nat.zero_le _)
  rw [mem_union]
  rcases le_or_gt (bits m) (2*B) with hb|hb
  · left
    have hq := (Majority.precision m).trans (Nat.pow_le_pow_right (by decide) hb)
    exact mem_image.mpr ⟨(m,k),mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),mem_range.mpr hk⟩,hs⟩
  right
  have ht : 8*m+1 < 2^(4*B) := (Nat.le_mul_of_pos_left _ (by
    by_contra! h
    have : k^4=0 := by omega
    rw [this,zero_mul] at he;omega : 0<k^4)).trans_lt hl
  have hq : bits m ≤ 4*B := by
    by_contra! h
    exact ht.not_ge ((Nat.pow_le_pow_right (by decide) (by omega : 4*B≤bits m-1)).trans (bits_low _))
  let j := (bits m+3)/4
  have hj : j≤B := by unfold j;omega
  have hj' : 4*(j-1)<bits m := by unfold j;omega
  have hh := exponent_of_base hj' hl (by omega)
  rw [show B-(j-1)=B-j+1 by omega] at hh
  have hv : m∈baseBlock B j := mem_biUnion.mpr ⟨bits m,mem_Ioc.mpr
    ⟨by omega,by unfold j;omega⟩,smallShell_mem.mpr ⟨rfl,hf,hm⟩⟩
  exact mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),mem_image.mpr
    ⟨(m,k),mem_product.mpr ⟨hv,mem_range.mpr hh⟩,hs⟩⟩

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

theorem four_geom (B : ℕ) : ∑ j ∈ range (B+1), 4^j ≤ 2*4^B := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [sum_range_succ,pow_succ]
    omega

theorem all_small (h : 2^63≤2*B) :
    (atMostOne B).card ≤ 2^(3*B)*(1+128*outerRate (4*B)) := by
  apply ((card_le_card (by_base B)).trans (card_union_le ..)).trans
  rw [mul_add,mul_one]
  apply Nat.add_le_add (short_block_count _) (card_biUnion_le.trans _)
  apply (sum_le_sum fun j hj => full_count h (Nat.le_of_lt_succ (mem_range.mp hj))).trans
  rw [← mul_sum]
  apply (Nat.mul_le_mul_left _ (four_geom B)).trans
  have he : 2^B*4^B = 2^(3*B) := by rw [← mul_pow,pow_mul];rfl
  change 64*outerRate (4*B)*2^B*(2*4^B) ≤ _
  rw [← he]
  exact le_of_eq (by ring)

end
end A262954.Window
