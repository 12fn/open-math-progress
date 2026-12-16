import Weight
namespace A282161.Brun.Rule
open Finset
variable (f : Rule)

def sift (N M a : ℕ) (S : Finset ℕ) := (range N).filter fun x =>
  x ≡ a [MOD M] ∧ ∀ p ∈ S, x%p ∉ f.bad p

noncomputable def diff (N M a : ℕ) (S : Finset ℕ) : ℝ :=
  (f.sift N M a S).card - (N:ℝ)/M*f.W S

lemma base (N M a : ℕ) (hm : 0 < M) : |f.diff N M a ∅| ≤ 1 := by
  let R := f.sift N M a ∅
  have hl : (range (N/M)).card ≤ R.card := by
    apply card_le_card_of_injOn (fun i => M*i+a%M)
    · intro i hi
      have h := mem_range.mp hi
      have h' := (Nat.le_div_iff_mul_le hm).mp (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul,mul_comm i] at h'
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp;have := Nat.mod_lt a hm;omega),
        by simp [Nat.ModEq],by simp⟩
    · intro i _ j _ e
      exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel e)
  have hu : R.card ≤ (range (N/M+1)).card := by
    apply card_le_card_of_injOn (·/M)
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (mem_range.mp (mem_filter.mp hi).1).le))
    intro i hi j hj e
    have ei : i%M=a%M := (mem_filter.mp hi).2.1
    have ej : j%M=a%M := (mem_filter.mp hj).2.1
    have h := Nat.div_add_mod i M
    change i/M=j/M at e
    rwa [e,ei,← ej,Nat.div_add_mod,eq_comm] at h
  rw [card_range] at hl hu
  have h₁ : R.card*M ≤ N+M := by nlinarith [Nat.div_mul_le_self N M]
  have h₂ : N ≤ R.card*M+M := by
    have := Nat.div_add_mod N M
    nlinarith [Nat.mod_lt N hm]
  have hpos : (0:ℝ)<M := by exact_mod_cast hm
  have h₁' : (R.card:ℝ)*M ≤ N+M := by exact_mod_cast h₁
  have h₂' : (N:ℝ) ≤ R.card*(M:ℝ)+M := by exact_mod_cast h₂
  rw [diff,W,prod_empty,mul_one,abs_le]
  change -1 ≤ (R.card:ℝ)-N/M ∧ (R.card:ℝ)-N/M ≤ 1
  constructor <;> field_simp <;> linarith

lemma sift_add (N M a : ℕ) (S : Finset ℕ) {p : ℕ} (co : M.Coprime p) :
    (f.sift N M a (insert p S)).card +
      ∑ r ∈ f.bad p, (f.sift N (M*p) (Nat.chineseRemainder co a r).val S).card =
        (f.sift N M a S).card := by
  let R := f.sift N M a S
  let T := R.filter (fun i => i%p ∈ f.bad p)
  have he : (f.sift N M a (insert p S))=R.filter (fun i => i%p ∉ f.bad p) := by
    ext i
    simp only [R,sift,mem_filter,forall_mem_insert]
    tauto
  have hT : Set.MapsTo (fun i => i%p) ↑T ↑(f.bad p) := fun _ h => (mem_filter.mp h).2
  have hf (r : ℕ) (hr : r ∈ f.bad p) :
      f.sift N (M*p) (Nat.chineseRemainder co a r).val S = T.filter (fun i => i%p=r) := by
    obtain ⟨b,hb,hb'⟩ := Nat.chineseRemainder co a r
    change b % p = r%p at hb'
    rw [Nat.mod_eq_of_lt (f.small p r hr)] at hb'
    ext i
    simp only [sift,mem_filter,Nat.modEq_and_modEq_iff_modEq_mul co |>.symm,T,R]
    unfold Nat.ModEq at *
    rw [hb,hb']
    constructor
    · rintro ⟨h,⟨e,e'⟩,h'⟩
      exact ⟨⟨⟨h,e,h'⟩,e'.symm ▸ hr⟩,e'⟩
    · rintro ⟨⟨⟨h,e,h'⟩,-⟩,e'⟩
      exact ⟨h,⟨e,e'⟩,h'⟩
  have hs := card_eq_sum_card_fiberwise hT
  rw [he,sum_congr rfl (fun i h => congrArg Finset.card (hf i h)),← hs,add_comm]
  exact card_filter_add_card_filter_not (s:=R) (fun i => i%p ∈ f.bad p)

lemma recurrence (N M a : ℕ) {S : Finset ℕ} {p : ℕ} (co : M.Coprime p) (hp : p∉S) :
    f.diff N M a (insert p S) =
    f.diff N M a S - ∑ r ∈ f.bad p, f.diff N (M*p) (Nat.chineseRemainder co a r).val S := by
  have h := f.sift_add N M a S co
  simp only [diff,W,prod_insert hp,sum_sub_distrib,sum_const,nsmul_eq_mul,
    ← h, Nat.cast_add,Nat.cast_sum,Nat.cast_mul,δ]
  ring

lemma expand {N M a p : ℕ} {S : Finset ℕ} {x y : ℝ} (co : M.Coprime p) (hp : p∉S)
    (h₁ : |f.diff N M a S| ≤ x)
    (h₂ : ∀ r : ℕ, |f.diff N (M*p) r S| ≤ y) :
    |f.diff N M a (insert p S)| ≤ x+(f.bad p).card*y := by
  rw [f.recurrence _ _ _ co hp]
  refine (abs_sub _ _).trans (add_le_add h₁ ?_)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [nsmul_eq_mul] using
    (sum_le_card_nsmul (f.bad p)
      (fun r => |f.diff N (M*p) (Nat.chineseRemainder co a r).val S|) y (fun r _ => h₂ _))

end A282161.Brun.Rule
