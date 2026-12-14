import R3aj
open OMA.S_oeis_a262954
namespace A262954

namespace Bilinear
open Finset Sift
open SplitSieve (modulus point)
noncomputable section
variable {P S U V : Finset ℕ} {n i m H Z p r j L s Q : ℕ} {A M : ℚ} {f : ℕ → ℚ}
open Local Short DivSum Shift
open scoped Classical
variable {k a d b : ℕ}

def ShortList (j : ℕ) (T : Finset ℕ) : Prop :=
  Icc 1 (middleCut j) ⊆ T ∧ T ⊆ Icc 1 ((middleCut j)^65260) ∧
    ∀ n, 1 ≤ (2:ℚ)^(120*(2*j)+1)*mainTerm (cutoff j) n T

theorem exists_short (j : ℕ) : ∃ T, ShortList j T := selected_rough (cutoff j) (2*j)

theorem raw_failure (hn : start 1024 ≤ n) (hf : ¬GoalAt n) :
    ∃ j ≥ 1024, start j ≤ n ∧ n < start (j+1) ∧
      ∀ T, ShortList j T →
      ∃ m ≤ (middleCut j)^10000, smooth (cutoff j) m ∧ ∃ r < m,
        (length j:ℚ)/m*(1/saving j) <
          |∑ i ∈ line (length j) m r, tailFun n (cutoff j) T i| := by
  obtain ⟨j,hj,hl,hu⟩ := choose_j hn
  refine ⟨j,hj,hl,hu,?_⟩
  intro T ht
  have hh : ¬ flat (length j) (cutoff j) (depth j) (tailFun n (cutoff j) T) (1/saving j) :=
    fun h => hf (solve_bilinear hj hl hu ht.2.1 (ht.2.2 n) h)
  unfold flat at hh
  rw [depth_eq] at hh
  push Not at hh
  exact hh

def longSet (j : ℕ) (T : Finset ℕ) (n : ℕ) :=
  {d ∈ Ioc (middleCut j) (8*n).sqrt | d ∉ T ∧ Rough (cutoff j) d}

theorem long_spec {T : Finset ℕ} (ht : ShortList j T) (n i : ℕ) :
    tailFun n (cutoff j) T i =
    ∑ d ∈ longSet j T n,
      if d ∣ Sift.residual n i ∧ d^2 < Sift.residual n i then (bias d:ℚ) else 0 := by
  let b := Sift.residual n i
  have hp : b ≠ 0 := (SplitSieve.res_pos ..).ne'
  have he : ((rdiv (cutoff j) b \ T).filter (fun d => d^2 < b)) =
      ((longSet j T n).filter (fun d => d ∣ b ∧ d^2 < b)) := by
    ext d
    simp only [mem_filter,mem_sdiff,rdiv,Nat.mem_divisors,longSet,mem_Ioc]
    constructor
    · rintro ⟨⟨⟨⟨hd,hb⟩,hr⟩,ho⟩,hs⟩
      have hl := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hb)
      have ht' : middleCut j < d := lt_of_not_ge fun h => ho (ht.1 (mem_Icc.mpr ⟨hl,h⟩))
      have hu : d ≤ (8*n).sqrt := by
        apply Nat.le_sqrt.mpr
        unfold b Sift.residual at hs
        rw [← sq]
        omega
      exact ⟨⟨⟨ht',hu⟩,ho,hr⟩,hd,hs⟩
    · rintro ⟨⟨_,ho,hr⟩,hd,hs⟩
      exact ⟨⟨⟨⟨hd,hp⟩,hr⟩,ho⟩,hs⟩
  unfold tailFun high valAt
  rw [← sum_filter,← sum_filter]
  exact sum_congr he fun _ _ => rfl


def visits (n H m r d : ℕ) :=
  #{i ∈ line H m r | d ∣ Sift.residual n i ∧ d^2 < Sift.residual n i}

def countSign (j : ℕ) (T : Finset ℕ) (n m r : ℕ) :=
  ∑ d ∈ longSet j T n, (bias d:ℚ)*visits n (length j) m r d

theorem countSign_eq {T : Finset ℕ} (ht : ShortList j T) (n m r : ℕ) :
    countSign j T n m r = ∑ i ∈ line (length j) m r, tailFun n (cutoff j) T i := by
  simp_rw [long_spec ht n]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm,visits]

theorem large_signed (hn : start 1024 ≤ n) (hf : ¬GoalAt n) :
    ∃ j ≥ 1024, start j ≤ n ∧ n < start (j+1) ∧
      ∀ T, ShortList j T → ∃ m ≤ (middleCut j)^10000, smooth (cutoff j) m ∧
        (∀ d ∈ longSet j T n, middleCut j < d ∧ Rough (cutoff j) d ∧ d.Coprime m) ∧
        ∃ r < m, (length j:ℚ) < m * saving j * |countSign j T n m r| := by
  obtain ⟨j,hj,hl,hu,h⟩ := raw_failure hn hf
  refine ⟨j,hj,hl,hu,fun T ht => ?_⟩
  obtain ⟨m,hm,hs,r,hr,he⟩ := h T ht
  refine ⟨m,hm,hs,fun d hd => ?_,r,hr,?_⟩
  · obtain ⟨ht,_,ha⟩ := mem_filter.mp hd
    exact ⟨(mem_Ioc.mp ht).1,ha,rough_coprime ha hs⟩
  · have hp : 0 < (m:ℚ) := by exact_mod_cast (show 0 < m by omega)
    have ht' : 0 < saving j := by unfold saving; positivity
    rw [countSign_eq ht]
    rw [div_mul_div_comm,mul_one,div_lt_iff₀ (by positivity),mul_comm _ ((m:ℚ)*saving j)] at he
    exact he

end
end Bilinear

end A262954
