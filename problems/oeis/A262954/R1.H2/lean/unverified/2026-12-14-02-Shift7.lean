import PrimeAbel
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
def onSeven (w : ℕ → ℝ) (j e : ℕ) := scaled w e j

def deviation (c n X : ℕ) (w : ℕ → ℝ) (u : ℝ) (j : ℕ) :=
  primeSum c n X (onSeven w j) - u*scaled w 1 j

theorem prime_local (c n X k : ℕ) (w : ℕ → ℝ) :
    primeSum c n X (local7 c n k w) =
    seven n c 1 k (fun j => primeSum c n X (onSeven w j)) := by
  unfold primeSum local7 seven onSeven
  simp only [mul_sub,mul_sum,sum_sub_distrib]
  rw [sum_comm (s:=reducedSet X) (t:=range k)]
  congr 1
  · apply sum_congr rfl
    intro e he
    have hh : share c n e = share c n 1 := by
      simp [share,(reduced_mem.mp he).2.2.2]
    rw [hh];ring
  · apply sum_congr rfl
    intro j hj
    rw [sum_mul,mul_sum]
    apply sum_congr rfl
    intro e he
    ring

theorem deviation_eq (hk : X<7^(k+1)) (c n : ℕ) (w : ℕ → ℝ) (hs : ∀ d, X<d → w d=0)
    (u : ℝ) :
    whole c n X w - u*local7 c n k w 1 =
      seven n c 1 k (deviation c n X w u) := by
  rw [extract hk c n w hs,prime_local,local7,seven,seven,seven,mul_sub,mul_sum]
  simp only [deviation,sub_mul,mul_sub,sum_sub_distrib]
  have hh : (∑ i ∈ range k, (-1:ℝ)^i *
        (u * scaled w 1 (i+1) * (Local.ratio n 7 (i+1):ℝ))) =
      ∑ i ∈ range k, u*((-1:ℝ)^i * (scaled w 1 (i+1)*Local.ratio n 7 (i+1))) :=
    sum_congr rfl fun i _ => by ring
  rw [hh]
  ring

theorem deviation_near (hy : 0<Y) (hx : Y≤X) (h : near c n Y X u ε) (w : ℕ → ℝ)
    (hf : ∀ i, 0< i → i≤Y → w (7^j*i) = w (7^j*Y)) (hw : ∀ i, 0≤w i) (ha : Antitone w)
    (he : 0 ≤ ε) : |deviation c n X w u j| ≤ w 1*ε :=
  (compare hy hx h (onSeven w j) hf (fun i => hw _)
    (fun _ _ hh => ha (Nat.mul_le_mul_left _ hh))).trans
    (mul_le_mul_of_nonneg_right (ha (by exact Nat.succ_le_of_lt (by positivity) : 1≤7^j*1)) he)

end
end A262954.Wide
