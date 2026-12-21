import Attain

open Finset
namespace OrdinalSched
variable {m H : ℕ} {a : ℕ → Fin m} {r u : ℝ} {i : Fin m} {X : Input} {s t : Schedule m}

def Rate (s : Schedule m) (i : Fin m) (r u : ℝ) : Prop :=
  ∀ X : Input, Good X → ∀ t : Schedule m, fits t X →
    load s X i + u * (m - volume X) ≤ r

def LocalRate (s : Schedule m) (i : Fin m) (r u : ℝ) (H : ℕ) : Prop :=
  ∀ X : Input, Good X → ends X H → ∀ t : Schedule m, fits t X →
    load s X i + u * (m - volume X) ≤ r

theorem Rate.loc (h : Rate s i r u) (k) : LocalRate s i r u k :=
  fun X g _ => h X g

theorem volByJob (e : ends X H) :
    volume X = ∑ j ∈ range H, price X (j+1) := by
  induction X with
  | nil => simp [volume,price,ev]
  | cons a X ih =>
    have ha := e a (by simp)
    have hx : ends X H := fun b hb => e b (List.mem_cons_of_mem _ hb)
    have eq : ∑ j ∈ range H, unitAt (j+1) a.1 = (a.1:ℝ) := by
      rw [← sum_subset (range_mono ha)]
      · rw [sum_congr (s₁ := range a.1) (f := fun j => unitAt (j+1) a.1) rfl (g := fun _ => (1:ℝ)) (fun j hj =>
          if_pos (Nat.succ_le_of_lt (mem_range.mp hj)))]
        simp
      · intro j _ hj; simp [unitAt,Nat.succ_le_iff] at hj ⊢; omega
    change a.2 * (a.1:ℝ) + volume X =
      ∑ j ∈ range H, (a.2 * unitAt (j+1) a.1 + price X (j+1))
    rw [sum_add_distrib,← mul_sum,eq,ih hx]

theorem pricepos (g : Good X) (j) : 0 ≤ price X (j+1) := by
  rw [← (ev X).map_zero]
  apply eval_mono g
  intro k
  simp [unitAt]; split <;> norm_num

theorem fluid_local {f : Fin m → ℝ} (h : fluid a H f (fun _ => r)) (i : Fin m) :
    LocalRate (profile a) i r (f i) H := by
  intro X g e t fit
  obtain ⟨b,rfl⟩ := word t
  rw [byJob a X H e,volByJob e]
  exact h _ (pricepos g) (fun _ _ le => ordered g (by omega)) b
    (fun j => by rw [← byJob b X H e]; exact fit j) i

def values (s : Schedule m) (i : Fin m) (r : ℝ) : Set ℝ :=
  {z | ∃ X : Input, Good X ∧ (∃ t : Schedule m, fits t X) ∧
    volume X < m ∧ z = (r - load s X i) / (m - volume X)}

noncomputable def topRate (s : Schedule m) (i : Fin m) (r : ℝ) := sInf (values s i r)

theorem hasValue (s : Schedule m) (i : Fin m) (r : ℝ) : (values s i r).Nonempty := by
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  exact ⟨_,[],by simp [Good],⟨s,by simp [fits,load,ev]⟩,by simp [volume,ev,hm],rfl⟩

theorem Rate.le (h : Rate s i r u) : u ≤ topRate s i r := by
  apply le_csInf (hasValue ..)
  rintro _ ⟨X,g,⟨t,f⟩,lt,rfl⟩
  rw [le_div_iff₀ (sub_pos.mpr lt)]
  linarith [h X g t f]

theorem topOK (h : achieves s r) (i : Fin m) :
    0 ≤ topRate s i r ∧ Rate s i r (topRate s i r) := by
  have z : Rate s i r 0 := by
    intro X g t f
    simpa using h X g t f i
  refine ⟨z.le,fun X g t f => ?_⟩
  rcases (bulk f).eq_or_lt with eq|lt
  · simpa [eq] using h X g t f i
  have l : BddBelow (values s i r) := by
    refine ⟨0,?_⟩
    rintro _ ⟨Y,gy,⟨b,ff⟩,lt,rfl⟩
    exact div_nonneg (sub_nonneg.mpr (h Y gy b ff i)) (sub_nonneg.mpr lt.le)
  have u : topRate s i r ≤ (r - load s X i)/(m - volume X) :=
    csInf_le l ⟨X,g,⟨t,f⟩,lt,rfl⟩
  linarith [(le_div_iff₀ (sub_pos.mpr lt)).mp u]

-- Pack the threshold test from the approximation theorem. For fixed X,
-- the additive error in the count bound is constant in the new rank.
theorem longBound (h : competitive a r) (i : Fin m) (g : Good X)
    (e : ends X H) (fit : fits t X) (lt : volume X < m) (k : ℕ) (hk : H ≤ k) :
    rc (profile a) i k ≤ rc (profile a) i H +
      (r - load (profile a) X i)/(m-volume X) * (k + (m:ℝ)) := by
  obtain ⟨b,rfl⟩ := word t
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  let p := fun j => price X (j+1)
  have dec : Antitone p := fun _ _ le => ordered g (by omega)
  have f : ∀ l, work b H p l ≤ 1 := fun l => by rw [← byJob b X H e]; exact fit l
  let d := ((m:ℝ)-volume X)/(k+m)
  have dp : 0 < d := div_pos (sub_pos.mpr lt) (by positivity)
  have hd : d * (k+m) = m - volume X := div_mul_cancel₀ _ (by positivity)
  obtain ⟨c,hc⟩ := test_pack (pricepos g) dec (H := k) f dp.le (by
    rw [← volByJob e]; linarith)
  have hh := restrict k h _ (fun j => dp.le.trans (above _ _ _ _)) (test_dec dec H d) c hc i
  have low : work a H p i + work a k (fun _ => d) i ≤
      work a k (test p H d) i + work a H (fun _ => d) i := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [work_add a H n,work_add a H n]
    have pre : work a H p i ≤ work a H (test p H d) i :=
      work_le _ _ _ fun j hj => by simp [test,hj]
    have post := work_le (fun j => a (H+j)) n i (p := fun _ => d)
      (q := fun j => test p H d (H+j)) (fun j _ => above _ _ _ _)
    linarith
  rw [work_const,work_const,← byJob a X H e] at low
  apply le_of_mul_le_mul_right _ dp
  rw [add_mul, mul_assoc, mul_comm (↑k+↑m : ℝ) d, hd, div_mul_cancel₀ _ (sub_pos.mpr lt).ne']
  change work a k (test p H d) i ≤ r at hh
  linarith

theorem eventuallyBelow (h : achieves s r) {v : ℝ} (hv : topRate s i r < v) :
    ∃ N : ℕ, ∀ k > N, rc s i k ≤ v * k := by
  obtain ⟨a,rfl⟩ := word s
  obtain ⟨z,⟨X,g,⟨t,f⟩,lt,eq⟩,hz⟩ := exists_lt_of_csInf_lt (hasValue ..) hv
  obtain ⟨H,e⟩ := finiteEnds X
  obtain ⟨N,l⟩ := exists_nat_gt ((rc (profile a) i H + z*m)/(v-z))
  refine ⟨max N H,fun k hk => ?_⟩
  have kN : (N:ℝ) < k := by exact_mod_cast (show N < k by omega)
  have lo := (div_lt_iff₀ (sub_pos.mpr hz)).mp (l.trans kN)
  have hi := longBound ((equivalence a r).mpr h) i g e f lt k (by omega)
  rw [← eq] at hi
  linarith

end OrdinalSched
