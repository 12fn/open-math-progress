import Gap

open Finset
namespace OrdinalSched
variable {m H k : ℕ} {r u v : ℝ} {i : Fin m} {X : Input} {a b : ℕ → Fin m} {p : ℕ → ℝ}

theorem localByJob (ok : LocalRate (profile a) i r u H)
    (hp : ∀ j, 0 ≤ p j) (dec : Antitone p) (fit : ∀ l, work b H p l ≤ 1) :
    work a H p i + u * (m - ∑ j ∈ range H, p j) ≤ r := by
  obtain ⟨X,g,e,h⟩ := represent H p (fun j _ => hp j) (fun _ _ le _ => dec le)
  have eq (w : ℕ → Fin m) (l) : load (profile w) X l = work w H p l := by
    rw [byJob w X H e]
    apply sum_congr rfl
    intro j hj
    simp only [h j (mem_range.mp hj)]
  have high := ok X g e (profile b) (fun l => by rw [eq]; exact fit l)
  rw [eq,volByJob e,sum_congr rfl (fun j hj => h j (mem_range.mp hj))] at high
  exact high

theorem inserted (ok : Rate (profile a) i r u) (hp : ∀ j, 0 ≤ p j) (dec : Antitone p)
    (fit : ∀ l, work b H p l ≤ 1) (le : H ≤ k) {d : ℝ} (hd : 0 ≤ d)
    (space : (∑ j ∈ range H, p j) + (k + (m:ℝ) - 1)*d ≤ m)
    (large : ∀ j < H, d ≤ p j) :
    work a H p i + u * (m - ∑ j ∈ range H, p j) +
      (rc (profile a) i k - rc (profile a) i H - u * ((k:ℝ)-H)) * d ≤ r := by
  obtain ⟨c,hc⟩ := test_pack hp dec fit hd space
  have hi := localByJob (ok.loc k) (fun j => hd.trans (above _ _ _ _))
    (test_dec dec H d) hc
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le le
  have first (j) (hj : j ∈ range H) : test p H d j = p j := by
    simp [test,mem_range.mp hj,large j (mem_range.mp hj)]
  have last (j) : test p H d (H+j) = d := by simp [test]
  have eq : work a H (test p H d) i = work a H p i := by
    apply sum_congr rfl; intro j hj; rw [first j hj]
  have wt := work_add a H n (fun _ => d) i
  rw [work_add,eq,sum_range_add,sum_congr rfl first] at hi
  simp only [last, sum_const, card_range, nsmul_eq_mul] at hi
  rw [work_const, work_const] at wt
  push_cast
  linarith

-- Use the first cut where all larger slopes have been ruled out.
-- If a count exceeds its line, uniformly raise the feasible slope there.
theorem raiseLocal (ok : Rate (profile a) i r u) (nn : 0 ≤ u)
    (lt : u < v) (prev : ∀ n, H = n+1 → LocalRate (profile a) i r v n)
    (le : H ≤ k) (bad : rc (profile a) i H + u * ((k:ℝ)-H) < rc (profile a) i k) :
    ∃ w > u, LocalRate (profile a) i r w H := by
  let dlt := rc (profile a) i k - rc (profile a) i H - u * ((k:ℝ)-H)
  have dp : 0 < dlt := by unfold dlt; linarith
  let c := min ((v-u)/2) (1 / ((k:ℝ)+m+1))
  have cp : 0 < c := lt_min (by linarith) (by positivity)
  let z := min c (dlt*c)
  have zp : 0 < z := lt_min cp (by positivity)
  refine ⟨u+z,by linarith,fun X g e t f => ?_⟩
  obtain ⟨b,rfl⟩ := word t
  let p := fun j => price X (j+1)
  have hp : ∀ j, 0 ≤ p j := pricepos g
  have dec : Antitone p := fun _ _ le => ordered g (by omega)
  have fit : ∀ l, work b H p l ≤ 1 := fun l => by rw [← byJob b X H e]; exact f l
  let D := (m:ℝ) - ∑ j ∈ range H, p j
  have D0 : 0 ≤ D := sub_nonneg.mpr (capacity fit)
  rw [byJob a X H e,volByJob e]
  change work a H p i + (u+z)*D ≤ r
  by_cases large : ∀ j < H, c*D ≤ p j
  · have space : (∑ j ∈ range H, p j) + (k + (m:ℝ) - 1)*(c*D) ≤ m := by
      have h1 : c * ((k:ℝ)+m+1) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      have h2 : ((k:ℝ)+m-1)*c ≤ 1 := by linarith
      have h3 := mul_le_mul_of_nonneg_right h2 D0
      unfold D at *
      linarith
    have high := inserted ok hp dec fit le (mul_nonneg cp.le D0) space large
    change work a H p i + u*D + dlt * (c*D) ≤ r at high
    linarith [mul_le_mul_of_nonneg_right (show z ≤ dlt*c from min_le_right _ _) D0]
  push Not at large
  obtain ⟨j,hj,small⟩ := large
  cases H with
  | zero => omega
  | succ n =>
    have high := localByJob (prev n rfl) hp dec
      (b := b) (fun l => (work_mono b hp l (Nat.le_succ n)).trans (fit l))
    have d : D = (m:ℝ) - (∑ j ∈ range n, p j) - p n := by unfold D; rw [sum_range_succ]; ring
    have old : work a n p i + v * D ≤ r := by
      rw [d]
      linarith [mul_nonneg (nn.trans lt.le) (hp n)]
    have gain : u+z+c ≤ v := by
      have hc : c ≤ (v-u)/2 := min_le_left _ _
      have hz : z ≤ c := min_le_left _ _
      linarith
    have add : work a (n+1) p i ≤ work a n p i + p n := by
      rw [work_succ]; split <;> simp [hp]
    linarith [mul_le_mul_of_nonneg_right gain D0,dec (Nat.le_of_lt_succ hj)]

theorem deadline (h : competitive a r) (i : Fin m) :
    let u := topRate (profile a) i r
    ∃ H, (∀ v > u, ¬LocalRate (profile a) i r v H) ∧
      ∀ k ≥ H, rc (profile a) i k ≤ rc (profile a) i H + u * ((k:ℝ)-H) := by
  classical
  intro u
  have ach := (equivalence _ _).mp h
  obtain ⟨nn,ok⟩ := topOK ach i
  have someH := finiteTop ach i
  let H := Nat.find someH
  have best := Nat.find_spec someH
  refine ⟨H,best,fun k hk => ?_⟩
  by_contra! bad
  obtain ⟨v,lt,prev⟩ : ∃ v > u, ∀ n, H = n+1 → LocalRate (profile a) i r v n := by
    cases e : H with
    | zero => exact ⟨u+1,by linarith,fun _ eq => by omega⟩
    | succ n =>
      have hprev := Nat.find_min someH (show n < H by omega)
      push Not at hprev
      obtain ⟨v,lt,good⟩ := hprev
      exact ⟨v,lt,fun j eq => by rw [show j = n by omega]; exact good⟩
  obtain ⟨w,gt,ok'⟩ := raiseLocal ok nn lt prev hk bad
  exact best w gt ok'

#print axioms deadline
end OrdinalSched
