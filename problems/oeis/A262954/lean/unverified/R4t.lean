import R4s
open OMA.S_oeis_a262954
namespace A262954
namespace RedLog
open Finset Sift SplitSieve Straight
open scoped Classical
noncomputable section
variable {n N H m i r p q K X Y Z M b : ℕ} {S T d : Finset ℕ} {u v t : ℝ} {a : ℕ → ℝ}
open Local Wave Bilinear LowFreq
open scoped ComplexConjugate
variable {x y b₁ b₂ c l h j W A L : ℕ}

theorem line_ram (hz : 1 < Z) (hm : smooth Z m) (hd : Rough Z b)
    (hy : y < b) (n r i : ℕ) :
    ram b (point n (r+m*i)) y = ram b i (offset n m r b y) := by
  have hb : 0 < b := by omega
  have hc : b.Coprime (2*m) :=
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (rough_odd hz hd))).mul_right
      (rough_coprime hd hm)
  let a := offset n m r b y
  have ht : point n (r+m*a) ≡ y [MOD b] :=
    Eq.trans (((offset_spec hz hm hd hy n r).2 a).mpr (Nat.ModEq.refl a))
      (Nat.mod_eq_of_lt hy).symm
  have he (j : ℕ) : point n (r+m*j) = (2*m)*j+point n r := by unfold point; ring
  rw [ram_congr (Nat.ModEq.refl _) ht.symm,he,he,ram_add hb,ram_unit hb hc]

theorem ram_wave (b i a : ℕ) :
    ram b i a = ∑ h ∈ red b, e (((i:ℝ)-a)*(h/(b:ℝ))) := by
  refine sum_congr rfl fun h _ => ?_
  rw [chord,psi,psi,← e_sub]
  push_cast
  ring_nf

def primitiveLine (n m r b i : ℕ) :=
  ((DivSum.chi 1 b:ℂ)/b) * ∑ y ∈ blocked n b,
    ∑ h ∈ red b, e (((i:ℝ)-offset n m r b y)*(h/(b:ℝ)))

theorem prod_line (hz : 1 < Z) (hm : smooth Z m)
    (hn : (2*H)^4 ≤ n) (hi : r+m*i < H) (hd : d ⊆ pool Z M) :
    (w (localDiff n (r+m*i)) d:ℂ) = primitiveLine n m r (modulus d) i := by
  rw [diff_prod hz hn hi hd,core,primitiveLine]
  congr 1
  refine sum_congr rfl fun y hy => ?_
  rw [line_ram hz hm (mod_rough (hd.trans (pool_sub ..))) (mem_range.mp (mem_filter.mp hy).1),
    ram_wave]


def spectrum (n m r Z i : ℕ) : ℂ := ∑ d ∈ support n Z,
  (amp n Z d:ℂ) * primitiveLine n m r (modulus d) i

theorem spectrum_eq (g : Range n Z H K) (hm : smooth Z m) (hi : r+m*i < H) :
    spectrum n m r Z i = (centered n Z (r+m*i):ℂ) := by
  rw [center_eq,Complex.ofReal_sum,spectrum]
  refine sum_congr rfl fun d hd => ?_
  rw [Complex.ofReal_mul,prod_line g.fine.1 hm g.fits hi (support_mem.mp hd).2.1,mul_comm]

theorem spectrum_row (g : Range n Z H K) (hm : smooth Z m) (hr : r < m) :
    ∑ i ∈ range (len m H r), spectrum n m r Z i = (row H m r (centered n Z):ℂ) := by
  change _ = ((∑ i ∈ line H m r, centered n Z i : ℝ):ℂ)
  rw [← line_sum hr,Complex.ofReal_sum]
  exact sum_congr rfl fun i hi => spectrum_eq g hm ((len_spec hr).mp (mem_range.mp hi))

def weighted (T : ℕ → Finset ℕ) (n m r Z W A q : ℕ) : ℂ :=
  ∑ d ∈ support n Z, (amp n Z d:ℂ)*blockSum T n m r W A q (modulus d)

theorem smear_primitive (n m r W A q b : ℕ) :
    smear W A q (primitiveLine n m r b) 0 = blockSum red n m r W A q b := by
  unfold primitiveLine blockSum
  rw [smear_mul,smear_sum]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [smear_sum]
  exact sum_congr rfl fun h _ => smear_char _ _ _ _ _

theorem smear_spectrum (n m r Z W A q : ℕ) :
    smear W A q (spectrum n m r Z) 0 = weighted red n m r Z W A q := by
  unfold spectrum weighted
  rw [smear_sum]
  exact sum_congr rfl fun d _ => by rw [smear_mul,smear_primitive]


def thin (W b : ℕ) := red b ∩ band b W
def tailSet (W b : ℕ) := red b \ thin W b

theorem split_weight (n m r Z W A q : ℕ) :
    weighted red n m r Z W A q - weighted (thin W) n m r Z W A q =
      weighted (tailSet W) n m r Z W A q := by
  rw [weighted,weighted,weighted,← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [← mul_sub,blockSum,blockSum,blockSum,← mul_sub,← sum_sub_distrib]
  congr 2
  exact sum_congr rfl fun y _ => (sum_sdiff_eq_sub (inter_subset_left :
    thin W (modulus d) ⊆ red (modulus d))).symm

theorem smear_row (g : Range n Z H K) (hm : smooth Z m) (hr : r < m) (hw : 0 < W)
    (ha : A+q*W = len m H r) :
    ‖(row H m r (centered n Z):ℂ) - weighted red n m r Z W A q‖ ≤
      q*(W:ℝ)*scale n := by
  rw [← smear_spectrum,← spectrum_row g hm hr,← Nat.cast_mul,show q*W = len m H r - A by omega]
  refine smear_error hw (fun i hi => ?_) (by omega)
  rw [spectrum_eq g hm ((len_spec hr).mp hi),Complex.norm_real,Real.norm_eq_abs]
  exact abs_centered g.pos g.fine g.lower g.upper _

end
end RedLog


end A262954
