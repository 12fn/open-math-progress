import R83
namespace A239428.Valley
open A239428.Grid A239428.Ramp
open Finset Filter
open Triple (order order_tends depth)
open scoped Classical

theorem no_rectangle {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, let k := order N
      ∀ q, 0 < q → q ≤ len k → ∀ L R : Finset ℕ,
        L.card = width k → R.card = width k → ¬ rectangleAt A N q L R := by
  filter_upwards [order_tends.eventually (enough_space ha),order_tends.eventually
    (eventually_ge_atTop 1600),weighed (by positivity : 0 < 4*A)] with N hs hk hw
  intro k q hq hq' L R hl hr hf
  let h := width k
  let v := len k
  let F := free N h L R (shifts R q)
  have hp : 0 < h := width_pos _
  have h₁ : h ≤ N := (sizes (by unfold k;omega : 0 < k)).2.1.trans (Nat.log_le_self _ _)
  have h₂ (i) (hi : i ∈ L ×ˢ R) : (N:ℝ) < 4*A*(k:ℝ)^2*(v:ℝ)^3*F i := by
    obtain ⟨⟨ht,hu⟩,he,_⟩ := endpoints hf hi
    have hm := Nat.cast_le (α := ℝ) |>.mpr (remaining hf hq hr hi)
    push_cast at hm
    have hb := row_bill (T := shifts R q) hk (fun _ hj => (endpoints hf hj).1.2) hl hr hi
    have hg := hw _ ht hu
    have ha' : 0 ≤ A*(k:ℝ)^2*(v:ℝ)^3 := by positivity
    unfold F h v k at *
    linarith only [he,hg,mul_le_mul_of_nonneg_left hm ha',
      mul_le_mul_of_nonneg_left hb ha']
  have ht := sum_lt_sum_of_nonempty (card_pos.mp (by rw [card_product,hl,hr];exact Nat.mul_pos hp hp
    : 0 < (L ×ˢ R).card)) h₂
  rw [sum_const,nsmul_eq_mul,card_product,hl,hr,Nat.cast_mul,← sq,← mul_sum,
    ← Nat.cast_sum] at ht
  have hu : ((↑(∑ i ∈ L ×ˢ R, F i : ℕ)):ℝ) * h ≤ 20*N*(v:ℝ) := by
    exact_mod_cast (pack_total hf hq h₁).trans (Nat.mul_le_mul_left (20*N) hq')
  change 80*A*(k:ℝ)^2*(v:ℝ)^4 ≤ (h:ℝ)^3 at hs
  change (h:ℝ)^2*N < _ at ht
  linarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) N),
    mul_lt_mul_of_pos_right ht (by positivity : (0:ℝ)<h),
    mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ A*(k:ℝ)^2*(v:ℝ)^3)]
end A239428.Valley
