import Folding
import Moduli

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

def delta (d : ℕ) := d.factorial.factorization 2 - d/5
def threes (d : ℕ) := d/3 + d/9
def sevens (d : ℕ) := d/7
def fives (d : ℕ) := d/5
def total (f : ℕ → ℕ) (ds : List ℕ) := (ds.map f).sum

theorem denominator_decomposition (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    (ds.map Nat.factorial).prod =
      2^(total delta ds) * 10^(total fives ds) * 3^(total threes ds) * 7^(total sevens ds) := by
  induction ds with
  | nil => simp [total]
  | cons d ds ih =>
    have h := ih fun _ hx => hd _ (List.mem_cons_of_mem _ hx)
    have hs : d.factorial = 2^(delta d)*10^(fives d)*3^(threes d)*7^(sevens d) := by
      have := hd d List.mem_cons_self
      interval_cases d <;> decide +kernel
    simp only [total, List.map_cons, List.sum_cons, List.prod_cons, pow_add]
    rw [h,hs]
    unfold total
    ring

def proxy (s h v x : ℕ) : ℕ := s.factorial / (3^v * 7^x) * 5^h

theorem fixed_proxy {n : ℕ} (hn : a n = n) :
    let ds := Nat.digits 10 n
    proxy ds.sum (total delta ds) (total threes ds) (total sevens ds) =
      10^(total delta ds + total fives ds)*n := by
  let ds := Nat.digits 10 n
  have he := fixed_product hn
  change n * (ds.map Nat.factorial).prod = ds.sum.factorial at he
  rw [denominator_decomposition ds (fun _ hx => Nat.digits_lt_base (by decide) hx)] at he
  change proxy ds.sum (total delta ds) (total threes ds) (total sevens ds) = 10^(total delta ds + total fives ds)*n
  generalize total delta ds = h at he ⊢
  generalize total threes ds = v at he ⊢
  generalize total sevens ds = x at he ⊢
  generalize total fives ds = w at he ⊢
  change proxy ds.sum h v x = 10^(h+w)*n
  have hd : ds.sum.factorial = (n*2^h*10^w)*(3^v*7^x) := by rw [← he]; ring
  rw [proxy, hd, Nat.mul_div_cancel _ (by positivity), pow_add]
  have hm : 2^h * 5^h = 10^h := by rw [← mul_pow]; rfl
  calc
    _ = (2^h*5^h)*10^w*n := by ring
    _ = _ := by rw [hm]

theorem fixed_folded {n : ℕ} (hn : a n = n) (k : ℕ) (hk : 0 < k) :
    let ds := Nat.digits 10 n
    decimalSum (positiveResidue (proxy ds.sum (total delta ds) (total threes ds)
      (total sevens ds)) (10^k-1)) ≤ ds.sum := by
  dsimp only
  rw [fixed_proxy hn]
  have hn' : n ≠ 0 := by rintro rfl; simp [a] at hn
  have h := folded_sum_le (10^(total delta (Nat.digits 10 n)+total fives (Nat.digits 10 n))*n) k
    (Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero hn')) hk
  apply h.trans
  simp [decimalSum, trailing_digits n _ (Nat.pos_of_ne_zero hn')]

theorem signature_bounds (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    4*total delta ds ≤ 3*ds.sum ∧
    9*total threes ds ≤ 4*ds.sum ∧ 7*total sevens ds ≤ ds.sum ∧
    total threes ds ≤ total delta ds ∧ 2*total sevens ds ≤ total threes ds ∧
    3*total sevens ds ≤ total delta ds := by
  induction ds with
  | nil => simp [total]
  | cons d ds ih =>
    have h := ih fun _ hx => hd _ (List.mem_cons_of_mem _ hx)
    have h' : 4*delta d ≤ 3*d ∧ 9*threes d ≤ 4*d ∧ 7*sevens d ≤ d ∧
        threes d ≤ delta d ∧ 2*sevens d ≤ threes d ∧ 3*sevens d ≤ delta d := by
      have := hd d List.mem_cons_self
      interval_cases d <;> decide +kernel
    simp only [total, List.map_cons, List.sum_cons] at h ⊢
    omega

end OMA.DecimalMultinomial
