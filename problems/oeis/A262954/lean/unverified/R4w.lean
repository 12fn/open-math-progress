import R4v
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

def box (j m : ℕ) := span j / (m*j^17)
def iter (j : ℕ) := 64*j
def room (j m r : ℕ) := len m (span j) r - iter j * box j m
def unitCost (j m : ℕ) : ℝ := (span j:ℝ)/m/(10000*(j:ℝ)^14)
def focus (n j m r : ℕ) := peak n m r (size j) (box j m) (room j m r) (iter j)

theorem span_ge (j : ℕ) : size j^3 ≤ span j :=
  Nat.pow_le_pow_right (by unfold size; positivity) (by decide : 3 ≤ 4)

theorem box_pos (hj : Ready j) (hm : m ≤ size j^3) (hp : 0 < m) : 0 < box j m := by
  have hh : 0 < j := by have := hj.big; omega
  apply Nat.div_pos _ (by positivity)
  exact (Nat.mul_le_mul hm hj.pow).trans (pow_succ (size j) 3).ge

theorem box_upper (j m : ℕ) : box j m * (m*j^17) ≤ span j :=
  Nat.div_mul_le_self ..

theorem room_eq (hj : Ready j) (hr : r < m) :
    room j m r + iter j * box j m = len m (span j) r := by
  have ht : iter j ≤ j^17 := by
    rw [iter,mul_comm,show 17=1+16 by decide,pow_add,pow_one]
    exact Nat.mul_le_mul_left _ (le_trans (by have := hj.big; omega)
      (Nat.le_self_pow (by decide : 16 ≠ 0) j))
  rw [room,Nat.sub_add_cancel]
  apply len_lower (by omega : 0 < m)
  calc
    _ ≤ m*(j^17*box j m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ht)
    _ = _ := by ring
    _ ≤ span j := box_upper j m

theorem room_le (hr : r < m) (hm : m ≤ size j^3) :
    (room j m r:ℝ) ≤ 2*((span j:ℝ)/m) :=
  (Nat.cast_le.mpr (Nat.sub_le ..)).trans (length_bound hr (hm.trans (span_ge j)))

theorem quota_le (hj : Ready j) (m : ℕ) :
    10*unitCost j m ≤ quota (size j) (span j) / m := by
  have hp := B_pos (size j)
  rw [unitCost,quota,div_right_comm (span j:ℝ) _ (m:ℝ),
    show 10*((span j:ℝ)/m/(10000*(j:ℝ)^14)) = (span j:ℝ)/m/(1000*(j:ℝ)^14) by ring]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact (pow_le_pow_left₀ hp.le hj.mass 7).trans_eq (pow_mul (j:ℝ) 2 7).symm


theorem box_cost (hj : Ready j) (g : Range n (size j) (span j) 17) (hp : 0 < m) :
    iter j*(box j m:ℝ)*scale n ≤ unitCost j m := by
  have ht : (10880000:ℝ) ≤ j := by exact_mod_cast (show 10880000 ≤ j by have := hj.big; omega)
  have hh : (0:ℝ) < j := by linarith
  have hb : (box j m:ℝ)*((m:ℝ)*j^17) ≤ span j := by exact_mod_cast box_upper j m
  apply le_trans (mul_le_mul_of_nonneg_left (scale_le g) (by positivity :
    (0:ℝ) ≤ iter j*(box j m:ℝ)))
  rw [unitCost,le_div_iff₀ (by positivity),le_div_iff₀ (by positivity),iter]
  push_cast
  apply le_trans _ hb
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ (box j m:ℝ)*m*j^16) |>.trans_eq
      (by ring))

theorem iter_decay (hj : Ready j) (g : Range n (size j) H 17) :
    ((8*n+1:ℕ):ℝ)^2 * scale n * (1/2)^iter j ≤ 1/(20000*(j:ℝ)^14) := by
  have hz : 0 < (size j:ℝ) := by unfold size; positivity
  have hj' : 0 < j := by have := hj.big; omega
  have hh : ((8*n+1:ℕ):ℝ)^2 * scale n ≤ (size j:ℝ)^35 := by
    apply (mul_le_mul (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast g.upper : ((8*n+1:ℕ):ℝ) ≤ (size j:ℝ)^17) 2)
      (scale_size hj g) (scale_nn n) (by positivity)).trans
    rw [← pow_mul]
    exact (pow_succ _ 34).ge
  apply le_trans (mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ (1/2)^iter j))
  have ht : (2:ℝ)^iter j = (size j:ℝ)^35 * (size j:ℝ)^29 := by
    rw [← pow_add,size,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,iter,mul_comm 64]
  rw [div_pow,one_pow,ht,← mul_div_assoc,mul_div_mul_left _ _ (by positivity)]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  exact_mod_cast (index_bound hj).trans (Nat.le_self_pow (by decide : 29 ≠ 0) _)


theorem tail_cost (hj : Ready j) (g : Range n (size j) (span j) 17)
    (hr : r < m) (hm : m ≤ size j^3) :
    ((8*n+1:ℕ):ℝ)^2 * scale n * (room j m r*(1/2)^iter j) ≤ unitCost j m := by
  rw [mul_comm (room j m r:ℝ),← mul_assoc]
  exact (mul_le_mul (iter_decay hj g) (room_le hr hm) (by positivity) (by positivity)).trans_eq
    (by unfold unitCost; ring)

theorem focus_error (hj : Ready j) (g : Range n (size j) (span j) 17) (hs : smooth (size j) m)
    (hr : r < m) (hm : m ≤ size j^3) :
    |row (span j) m r (centered n (size j)) - (focus n j m r).re| ≤ 2*unitCost j m := by
  rw [two_mul]
  exact (peak_error g hs hr (box_pos hj hm (by omega)) (room_eq hj hr)).trans
    (add_le_add (box_cost hj g (by omega)) (tail_cost hj g hr hm))

def Burst (n j : ℕ) :=
  ∃ S ⊆ primes (size j), modulus S ≤ size j^3 ∧ ∃ r < modulus S,
    8*unitCost j (modulus S) < |(focus n j (modulus S) r).re|

theorem burst (hj : Ready j) (g : Range n (size j) (span j) 17)
    (hf : ¬GoalAt n) : Burst n j := by
  obtain ⟨S,hs,hm,r,hr,he⟩ := row_failure g hf
  refine ⟨S,hs,hm,r,hr,?_⟩
  have hu := (quota_le hj _).trans_lt he
  have ht := (abs_sub_abs_le_abs_sub ..).trans (focus_error hj g (smooth_modulus hs) hr hm)
  linarith only [hu,ht]

theorem large_burst :
    ∃ J, ∀ n ≥ bottom J, ¬GoalAt n →
      ∃ j ≥ J, bottom j ≤ n ∧ n < bottom (j+1) ∧ Ready j ∧ Burst n j := by
  obtain ⟨J,hJ⟩ := ready_eventually
  refine ⟨J,fun n hn hf => ?_⟩
  obtain ⟨j,hj,hl,hu⟩ := greedy_step bottom bottom_ge hn
  exact ⟨j,hj,hl,hu,hJ j hj,burst (hJ j hj) (good_range (hJ j hj) hl hu) hf⟩

end
end RedLog


end A262954
