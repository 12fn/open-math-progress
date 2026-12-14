import Density
import Projection

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

def charge : ℕ → ℕ
  | 2 => 13 | 3 => 25 | 4 => 36 | 5 => 55 | 6 => 65 | 7 => 74 | 8 => 83 | 9 => 91
  | _ => 0

theorem charge_eq (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    total charge ds = total (weight 16) ds := by
  have he : ∀ d : Fin 10, charge d.val = weight 16 d.val := by decide +kernel
  exact congrArg List.sum (List.map_congr_left fun d hd' => he ⟨d,hd d hd'⟩)

theorem charge_bounds (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    12*total delta ds ≤ total charge ds ∧ 22*total threes ds ≤ total charge ds ∧
    74*total sevens ds ≤ total charge ds ∧
    8*total delta ds+9*total threes ds+7*total sevens ds ≤ total charge ds := by
  induction ds with
  | nil => simp [total]
  | cons d ds ih =>
    have h := ih fun _ hx => hd _ (List.mem_cons_of_mem _ hx)
    have hc : 12*delta d ≤ charge d ∧ 22*threes d ≤ charge d ∧ 74*sevens d ≤ charge d ∧
        8*delta d+9*threes d+7*sevens d ≤ charge d := by
      have := hd d List.mem_cons_self
      interval_cases d <;> decide +kernel
    simp only [total, List.map_cons, List.sum_cons] at h ⊢
    omega

theorem total_shift (f : ℕ → ℕ) (hf : f 0 = 0) (m t : ℕ) :
    total f (Nat.digits 10 (10^t*m)) = total f (Nat.digits 10 m) := by
  by_cases hm : m = 0
  · simp [hm]
  · simp [total, trailing_digits m t (Nat.pos_of_ne_zero hm), hf]

theorem scaled_candidate (n c H V X : ℕ) (hn : a n = n) :
    let ds := Nat.digits 10 n
    let h := total delta ds
    let v := total threes ds
    let x := total sevens ds
    let g := 10^c*2^H*3^V*7^X
    h ≤ H → v ≤ V → x ≤ X → g ∣ ds.sum.factorial →
    let Q := ds.sum.factorial/g * 2^(H-h) * 3^(V-v) * 7^(X-x)
    10^c * Q = 10^(total fives ds)*n := by
  intro ds h v x g hh hv hx hg Q
  have e := Nat.div_mul_cancel hg
  have en := fixed_product hn
  change n * (ds.map Nat.factorial).prod = ds.sum.factorial at en
  rw [denominator_decomposition ds (fun _ hz => Nat.digits_lt_base (by decide) hz)] at en
  apply Nat.mul_right_cancel (m := 2^h*3^v*7^x) (by positivity)
  calc
    10^c*Q*(2^h*3^v*7^x) =
        (ds.sum.factorial/g) * (10^c * (2^(H-h)*2^h) * (3^(V-v)*3^v) * (7^(X-x)*7^x)) := by
      dsimp [Q]
      ring
    _ = ds.sum.factorial := by
      rw [← pow_add, ← pow_add, ← pow_add, Nat.sub_add_cancel hh, Nat.sub_add_cancel hv,
        Nat.sub_add_cancel hx]
      exact e
    _ = _ := by rw [← en]; dsimp [h,v,x]; ring

def decimalTotal (f : ℕ → ℕ) (n : ℕ) := total f (Nat.digits 10 n)

theorem decimalTotal_step (f : ℕ → ℕ) (hf : f 0 = 0) (n : ℕ) :
    decimalTotal f n = f (n%10) + decimalTotal f (n/10) := by
  by_cases hn : n = 0
  · simp [hn,hf]
  · simp [decimalTotal,total,Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hn)]

/-- Nine bits per three-digit block encode its decimal weight. -/
def chargeTable : ℕ := 0x88c2600f776b699ec35b2da13017c3bdcad263aed5cae803e1dee66e3257cb252a95eeef73375a6c05aaa5389c76b95b8d364ad9569f49249b4d264b016ca34c230fe7f67b1d7cb555a611a813a1d186bb592a53e8c409d4d0685b2b94a9c491fce8682d96d6cae52a71247f3a1a0b65b84c05f0ef72b498ebb572ba02f97839dbaca5facd4ca67c3c1cede6a3056caa4ea75dee76f35596b856a85289472b75a8cb60ab9469745229a4ca60ae15c9b48210ee7763afd6cad51a410a79361b176b3552852e843c9b4c060572993a94451dcd8602994d5ca64ea51147736180a653803e1dee66e3257cb252a95f0f073b79a8c15b2a93a9d77b9dbcd565ae15aa14a251ccde6ab3184af52261168b6e35196c25c295348e40a0592c15c2bd4a92439ecdc6e5f2d95aa44d21cf8703198d64aa50a611c7b38190ae5752a75288b409b8c657251294a9d4a22d026e3195c944a7bbbdccdd69b016aa94e271dee76f35596b856a85289473379aacc612bd489845a2dbad56630d72a64da3d048269b2d84b957a7122853c1e180b857a9938893f1c8ca655aab5489b489f8e6672d16952a14c23d0a723396c9c4e4e25116823c194b44e20905389445a08f0652d138824176b95b8d364ad9569f49249cadd6a32d82ae51a5d148a6e35196c25c295348e40a05a6cb612e55e9c48a14f07864b0570af52a490e7b371b96cae52a71247f3a1a0b65b55a8d3491439d0d25d281413e9747214f6682e94488444922902783716ca0441b8dd248a409e0dc5b281106e376d34992c05b28d308c3f9fda4ca60ae15c9b48210ee7764b0570af52a490e7b371b980b857a9938893f1c8ca655b2b94a9c491fce8682d96d469b49224fe6c3095490484c2410e7e3a184ac4a1e8f518843d9c8d055250f862313f9dcdc652d9207a3112090fe7737194b6481e8c4482467b1d7cb555a611a813a1d18ebf5b2b54690429e4d86c5f2d95aa44d21cf8703198d6aad5226d227e3999cb45a55a8d3491439d0d25d281413090439f8e8612b1287a3d46a14f87334958963f190c902793819cba4a1f8cc4c263a1b0c65a280f464260c864e86c31968a03d19098321961aed64a94fa310275341a176b3552852e843c9b4c060592a94298471ece0642b95d52a14c23d0a723396c9c4e4fa5d1c853d9a0ba512211118843d9c8d055250f86231409e4e0672e9287e3313098ea6d3216ca23e1989c341a34180ae4e220c44c1a06834d0602b9388831130681a0d5b2b94a9c491fce8682d96d5ca64ea51147736180a65352a75288b409b8c65725129389445a08f0652d13882414922902783716ca0441b8dcfe7737194b6481e8c448243a1b0c65a280f464260c864d0602b9388831130681a0d2d94c94411b890320d00000b653251046e240c83400005b2b94a9c491fce8682d96d5ca64ea51147736180a65352a75288b409b8c65725129389445a08f0652d13882414922902783716ca0441b8dcfe7737194b6481e8c448243a1b0c65a280f464260c864d0602b9388831130681a0d2d94c94411b890320d00000b653251046e240c8340000

def blockCharge (d : ℕ) : ℕ := (chargeTable >>> (9*d)) % 512

theorem blockCharge_table : ∀ d : Fin 1000, blockCharge d.val =
    charge (d.val%10) + charge (d.val/10%10) + charge (d.val/100) := by decide +kernel

theorem charge_step (n : ℕ) :
    decimalTotal charge n = blockCharge (n%1000) + decimalTotal charge (n/1000) := by
  have ht := blockCharge_table ⟨n%1000, Nat.mod_lt _ (by decide)⟩
  dsimp only at ht
  rw [decimalTotal_step charge rfl n, decimalTotal_step charge rfl (n/10),
    decimalTotal_step charge rfl (n/10/10), ht]
  rw [show n%1000%10 = n%10 by omega, show n%1000/10%10 = n/10%10 by omega,
    show n%1000/100 = n/10/10%10 by omega, show n/10/10/10 = n/1000 by omega]
  omega

def exceedsCharge : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k+1, n, cap =>
    let c := blockCharge (n%1000)
    if cap < c then true else exceedsCharge k (n/1000) (cap-c)

theorem exceedsCharge_sound (k n b : ℕ) (hh : exceedsCharge k n b = true) :
    b < decimalTotal charge n := by
  induction k generalizing n b with
  | zero => cases hh
  | succ k ih =>
    rw [exceedsCharge] at hh
    rw [charge_step n]
    split at hh
    · omega
    · have := ih _ _ hh
      omega

end OMA.DecimalMultinomial
