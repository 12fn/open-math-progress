import R3a
open OMA.S_oeis_a262954
namespace A262954

namespace Centered
open Finset Sift Local Short DivSum Shift
noncomputable section

def free (n a H M : ℕ) :=
  {i ∈ range H | M.Coprime (res n (a+2*i))}

theorem removed {n a H W M : ℕ} (hw : 1 < W) (hm : 0 < M)
    (hg : ∀ p : ℕ, p.Prime → p ∣ M → W < p)
    (hs : ∀ i < H, eligible n (a+2*i)) :
    (range H \ free n a H M).card ≤ Nat.log W M * (4*(H/W+1)) := by
  let F := fun p : ℕ => {i ∈ range H | p ∣ res n (a+2*i)}
  have h : range H \ free n a H M ⊆ (largeFactors M W).biUnion F := by
    intro i hi
    obtain ⟨hi,hc⟩ := mem_sdiff.mp hi
    have hn : ¬M.Coprime (res n (a+2*i)) := fun h => hc (mem_filter.mpr ⟨hi,h⟩)
    obtain ⟨p,hp,h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,h₁,hm.ne'⟩,
      hg p hp h₁⟩,mem_filter.mpr ⟨hi,h₂⟩⟩
  apply (card_le_card h).trans
  apply card_biUnion_le.trans
  apply le_trans (b:=∑ _p ∈ largeFactors M W, (4*(H/W+1)))
  · exact sum_le_sum fun p hp => visit (Nat.prime_of_mem_primeFactors
      (mem_filter.mp hp).1) hw (mem_filter.mp hp).2 hs
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (factors_le hm hw)

theorem kept {T : Finset ℕ} {R n a H W M : ℕ}
    (hw : 1 < W) (hm : 0 < M) (hg : ∀ p : ℕ, p.Prime → p ∣ M → W < p)
    (ht : T ⊆ Icc 1 R) (hs : ∀ i < H, eligible n (a+2*i)) (hf : ¬GoalAt n) :
    (∑ i ∈ free n a H M, rest T n (a+2*i)) ≤
      (∑ i ∈ range H, rest T n (a+2*i)) +
        (↑(Nat.log W M * (4*(H/W+1)) * (R+1)):ℤ) := by
  have he : free n a H M ⊆ range H := filter_subset ..
  rw [← sum_sdiff he]
  have hv : -(↑(Nat.log W M * (4*(H/W+1)) * (R+1)):ℤ) ≤
      ∑ i ∈ range H \ free n a H M, rest T n (a+2*i) := by
    apply le_trans (b:=∑ _i ∈ range H \ free n a H M, -((R:ℤ)+1))
    · rw [sum_const,nsmul_eq_mul,mul_neg]
      exact neg_le_neg (by exact_mod_cast Nat.mul_le_mul_right (R+1) (removed hw hm hg hs))
    · exact sum_le_sum fun i hi =>
        (abs_le.mp (rest_abs ht hf (hs i (mem_range.mp (mem_sdiff.mp hi).1)))).1
  omega


theorem loss_scale {j : ℕ} : 2^(120*j+3) * 64000 ≤ cutoff (j+16) := by
  have hg : 2^(120*j+3) * 64000 ≤ 2^(120*j+3)*2^16 := Nat.mul_le_mul_left _ (by decide)
  apply hg.trans
  rw [← pow_add,cutoff,pow_add 2 j]
  exact Nat.pow_le_pow_right (by decide) (by have := Nat.lt_two_pow_self (n:=j); omega)

theorem loss_total {H L R j : ℕ} (hh : cutoff (j+17) ≤ H) (hl : L ≤ 4000)
    (hr : R ≤ cutoff (j+16)) :
    2^(120*j+3) * (L*(4*(H/cutoff (j+17)+1))*(R+1)) ≤ H := by
  let U := cutoff (j+16)
  have he : cutoff (j+17) = U^2 := cutoff_succ (j+16)
  have hu : 1 ≤ U := (cutoff_le _).le
  rw [he] at hh ⊢
  have h₁ : U^2 * (L*(4*(H/U^2+1))*(R+1)) ≤ H*(64000*U) := by
    have ha : U^2*(H/U^2+1) ≤ 2*H := by
      rw [mul_add,mul_one]
      have := Nat.mul_div_le H (U^2)
      omega
    have hb : R+1 ≤ 2*U := by change R ≤ U at hr; omega
    calc
      _ = (U^2*(H/U^2+1))*L*4*(R+1) := by ring
      _ ≤ 2*H*4000*4*(2*U) := Nat.mul_le_mul
        (Nat.mul_le_mul_right 4 (Nat.mul_le_mul ha hl)) hb
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (show 0 < U from hu) 2)
  rw [mul_left_comm]
  apply (Nat.mul_le_mul_left _ h₁).trans
  have hs : 2^(120*j+3) * 64000 ≤ U := loss_scale
  exact le_trans (le_of_eq (by ring : 2^(120*j+3) * (H*(64000*U)) =
    (2^(120*j+3) * 64000)*U*H))
    ((Nat.mul_le_mul_right H (Nat.mul_le_mul_right U hs)).trans_eq (by ring))


theorem loss_combine {a b : ℤ} {H L i : ℕ}
    (hv : (2:ℤ)^i*a ≤ -(H:ℤ)) (h₁ : b ≤ a + L) (h₂ : 2^(i+1)*L ≤ H) :
    (2:ℤ)^(i+1)*b ≤ -(H:ℤ) := by
  have hh : (2:ℤ)^(i+1)*(L:ℤ) ≤ H := by exact_mod_cast h₂
  apply le_trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  rw [mul_add,pow_succ]
  rw [pow_succ] at hh
  linarith only [hh,hv]

theorem rest_free {n a H M j : ℕ} {T : Finset ℕ}
    (ht : T ⊆ Icc 1 ((cutoff j)^65260))
    (ht' : 1 ≤ 2^(120*j+1) * ∑ d ∈ T, center n d)
    (hh : (cutoff j)^70000 ≤ H) (hh' : cutoff (j+17) ≤ H)
    (hl : ∀ i < H, 8*(a+2*i)^4 + ((cutoff j)^65260)^2 ≤ 8*n)
    (hs : ∀ i < H, eligible n (a+2*i)) (hf : ¬GoalAt n)
    (hm : 0 < M) (hg : ∀ p : ℕ, p.Prime → p ∣ M → cutoff (j+17) < p)
    (hl' : Nat.log (cutoff (j+17)) M ≤ 4000) :
    (2:ℤ)^(120*j+3) * ∑ i ∈ free n a H M, rest T n (a+2*i) ≤ -(H:ℤ) := by
  have hv := rest_progression ht ht' hh hl hs hf
  have h₁ := kept (cutoff_le (j+17)) hm hg ht hs hf
  exact loss_combine hv h₁ (loss_total hh' hl' (cut_sixteen j))

theorem box {R n y H : ℕ} (hr : R ≤ H) (hn : (4*H)^4 ≤ n) (hy : y < 4*H) :
    8*y^4+R^2 ≤ 8*n := by
  have he := Nat.pow_lt_pow_left hy (by decide : 2 ≠ 0)
  have h₁ : y^4+R^2 ≤ n := by
    apply le_trans _ hn
    calc
      _ ≤ (4*H)^2*y^2 + (4*H)^2 := Nat.add_le_add (by
        rw [show y^4=y^2*y^2 by ring]
        exact Nat.mul_le_mul_right _ he.le) (Nat.pow_le_pow_left (by omega) 2)
      _ = (4*H)^2*(y^2+1) := by ring
      _ ≤ (4*H)^2*(4*H)^2 := Nat.mul_le_mul_left _ he
      _ = _ := by ring
  omega

theorem res_log {n W : ℕ} (hw : 1 < W) (hn : n < (4*(W^2)^498)^4) (x : ℕ) :
    Nat.log W (res n x) ≤ 4000 := by
  have hv : 8*n+1 ≤ W^4000 := by
    rw [mul_pow,← pow_mul,← pow_mul] at hn
    change n < 256*W^3984 at hn
    have hu := Nat.mul_le_mul_right (W^3984) (Nat.pow_le_pow_left hw 16)
    rw [← pow_add] at hu
    change 65536*W^3984 ≤ W^4000 at hu
    omega
  have hl : res n x ≤ W^4000 := by unfold res; omega
  exact (Nat.log_mono_right (b:=W) hl).trans_eq (Nat.log_pow hw _)

theorem inside {j : ℕ} : (cutoff j)^70000 ≤ cutoff (j+17) := by
  unfold cutoff
  rw [← pow_mul,pow_add]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by decide))


theorem shift_free {n H x j : ℕ} {T : Finset ℕ}
    (ht : T ⊆ Icc 1 ((cutoff j)^65260))
    (ht' : 1 ≤ 2^(120*j+1) * ∑ d ∈ T, center n d)
    (hh : cutoff (j+17) ≤ H) (hn : (4*H)^4 ≤ n)
    (hn' : n < (4*((cutoff (j+17))^2)^498)^4)
    (hf : ¬GoalAt n) (hx : x ∈ screen n H (cutoff (j+17))) :
    (2:ℤ)^(120*j+3) * ∑ i ∈ free n (x+2) H (res n x), rest T n (x+2+2*i) ≤ -(H:ℤ) := by
  have h₁ := inside.trans hh
  have h₂ : (cutoff j)^65260 ≤ H :=
    (Nat.pow_le_pow_right (cutoff_le _).le (by decide : 65260 ≤ 70000)).trans h₁
  have hg := (screen_spec ((Nat.pow_le_pow_left (by omega : 2*H ≤ 4*H) 4).trans hn) hx).2
  refine rest_free ht ht' h₁ hh ?_ (fun i hi => shifted_eligible hn hx hi) hf
    (by unfold res; omega) hg (res_log (cutoff_le _) hn' _)
  exact fun i hi => box h₂ hn (by have := screen_lt hx; omega)

end
end Centered

end A262954
