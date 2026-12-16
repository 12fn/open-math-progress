import Boost
namespace A270706
namespace Moment
open Finset
open scoped Pointwise
noncomputable section

def box (s m : ℕ) : Finset (Fin s → ℕ) :=
  Fintype.piFinset fun _ => m.divisors
def tensor {s : ℕ} (u : Fin s → ℕ) (n : ℕ) := ∏ i, raised n (u i)
def moment (s m : ℕ) : ℝ := ∑ u ∈ box s m, |avg m (tensor u)|

lemma mem_box {s m : ℕ} {u : Fin s → ℕ} :
    u ∈ box s m ↔ ∀ i, u i ∈ m.divisors := Fintype.mem_piFinset

lemma tensor_cycle {s m : ℕ} {u : Fin s → ℕ} (h : u ∈ box s m) :
    cycles m (tensor u) := by
  intro a b he
  apply prod_congr rfl
  intro i _
  exact raised_cycle _ (he.of_dvd (Nat.mem_divisors.mp (mem_box.mp h i)).1)

lemma tensor_one {s : ℕ} (n : ℕ) : tensor (fun _ : Fin s => 1) n = 1 := by
  simp [tensor,raised_one]

lemma moment_one (s : ℕ) : moment s 1 = 1 := by
  have h : box s 1 = {fun _ => 1} := by
    ext; simp [mem_box,funext_iff]
  simp [moment,h,avg,tensor_one]

lemma moment_nonneg (s m : ℕ) : 0 ≤ moment s m := sum_nonneg fun _ _ => abs_nonneg _

lemma coprime_unique {a b x y u v : ℕ} (hc : a.Coprime b)
    (hx : x ∣ a) (hy : y ∣ b) (hu : u ∣ a) (hv : v ∣ b) (he : x*y = u*v) : x = u := by
  apply Nat.dvd_antisymm
  · apply ((hc.of_dvd_left hx).of_dvd_right hv).dvd_of_dvd_mul_right
    rw [←he]; exact dvd_mul_right ..
  · apply ((hc.of_dvd_left hu).of_dvd_right hy).dvd_of_dvd_mul_right
    rw [he]; exact dvd_mul_right ..

lemma moment_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (s : ℕ) :
    moment s (a*b) = moment s a * moment s b := by
  unfold moment
  rw [sum_mul_sum,←sum_product']
  symm
  apply sum_bij (fun w _ i => w.1 i * w.2 i)
  · rintro ⟨u,v⟩ hw
    obtain ⟨h1,h2⟩ := mem_product.mp hw
    apply mem_box.mpr
    intro i
    rw [Nat.divisors_mul]
    exact mem_mul.mpr ⟨_,mem_box.mp h1 i,_,mem_box.mp h2 i,rfl⟩
  · rintro ⟨u,v⟩ hw ⟨x,y⟩ hz he
    obtain ⟨h1,h2⟩ := mem_product.mp hw
    obtain ⟨h3,h4⟩ := mem_product.mp hz
    have hu (i) := (Nat.mem_divisors.mp (mem_box.mp h1 i)).1
    have hv (i) := (Nat.mem_divisors.mp (mem_box.mp h2 i)).1
    have hx (i) := (Nat.mem_divisors.mp (mem_box.mp h3 i)).1
    have hy (i) := (Nat.mem_divisors.mp (mem_box.mp h4 i)).1
    have hh (i : Fin s) : u i * v i = x i * y i := congrFun he i
    have ht : u = x := funext fun i => coprime_unique hc (hu i) (hv i) (hx i) (hy i) (hh i)
    subst x
    exact Prod.ext rfl (funext fun i => Nat.eq_of_mul_eq_mul_left
      (Nat.pos_of_dvd_of_pos (hu i) ha) (hh i))
  · intro w hw
    have he (i : Fin s) : ∃ x ∈ a.divisors, ∃ y ∈ b.divisors, x*y = w i := by
      apply mem_mul.mp
      rw [←Nat.divisors_mul]
      exact mem_box.mp hw i
    choose x hx y hy h using he
    exact ⟨(x,y),mem_product.mpr ⟨mem_box.mpr hx,mem_box.mpr hy⟩,funext h⟩
  · rintro ⟨u,v⟩ hw
    obtain ⟨h1,h2⟩ := mem_product.mp hw
    have he : tensor (fun i => u i*v i) = fun n => tensor u n * tensor v n := by
      funext n
      rw [tensor,tensor,tensor,←prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      exact (raised_multi n).2 _ _
        ((hc.of_dvd_left (Nat.mem_divisors.mp (mem_box.mp h1 i)).1).of_dvd_right
          (Nat.mem_divisors.mp (mem_box.mp h2 i)).1)
    dsimp only
    rw [he,avg_crt ha hb hc (tensor_cycle h1) (tensor_cycle h2),abs_mul]

end
end Moment
end A270706
