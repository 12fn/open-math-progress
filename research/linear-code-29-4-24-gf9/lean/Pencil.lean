import Affine
noncomputable section
open Finset
open scoped Classical
set_option linter.unusedSectionVars false
namespace Nine

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
variable (q : Fintype.card K = 9)
include q
lemma scale (g : Forms K V) (x : V) (r : K) (hr : r ≠ 0) :
    powerSum g (r • x) = powerSum g x := by
  simp [powerSum,map_smul,smul_eq_mul,mul_pow,eight q r,hr]

lemma split9 {A : Type} [AddCommMonoid A] (f : K → A) (z : A)
    (h : ∀ r, r ≠ 0 → f r = z) : ∑ r, f r = f 0 + 8 • z := by
  rw [← add_sum_erase _ _ (mem_univ (0 : K))]
  congr 1
  rw [sum_congr rfl (g := fun _ => z) (fun x hx => h x (mem_erase.mp hx).1)]
  simp [card_erase_of_mem,q]

variable [CharP K 3]

lemma pencil (g : Forms K V) (a b : V) :
    ∑ t : K, powerSum g (a+t • b) = -powerSum g b := by
  unfold powerSum
  rw [sum_comm, ← Finset.sum_neg_distrib]
  refine sum_congr rfl ?_
  intro i _
  simp only [map_add,map_smul,smul_eq_mul]
  by_cases h : g i b = 0
  · have f : (3:K) = 0 := by simpa using CharP.cast_eq_zero K 3
    have e : (9:K) = 0 := by linear_combination 3*f
    simp [h,q,e]
  have hz (t : K) : (g i a + t*g i b)^8 = 1 - if t = -(g i a)/g i b then 1 else 0 := by
    rw [eight q, eq_div_iff h, show g i a + t*g i b = 0 ↔ t*g i b = -g i a by
      constructor <;> intro e <;> linear_combination e]
    split <;> simp
  have e : (9:K) = 0 := by
    have f : (3:K) = 0 := by simpa using CharP.cast_eq_zero K 3
    linear_combination 3*f
  simp [hz,sum_sub_distrib,q,e,eight q (g i b),h]

lemma two_hits (f : K → K) (t : K) (h : f t ≠ 0) (s : ∑ x, f x ≠ f t) :
    2 ≤ ∑ x, flag (f x) := by
  by_contra! hu
  apply s
  rw [← add_sum_erase _ _ (mem_univ t), flag_one h] at hu
  have hh := (sum_eq_zero_iff_of_nonneg (s := univ.erase t) (f := fun x => flag (f x))
      fun _ _ => Nat.zero_le _).mp (by omega)
  rw [sum_eq_single t _ (by simp)]
  exact fun x hx hxt => flag_eq.mp (hh x (mem_erase.mpr ⟨hxt,hx⟩))

variable [Fintype V] (size : Fintype.card V = 729)
include size
lemma chart (b c : V) (hb : b ≠ 0) (hc : ∀ t : K, c ≠ t • b) :
    ∃ a : V, Function.Bijective (fun t : K × K × K => t.1 • a + t.2.1 • c + t.2.2 • b) := by
  have ne : ¬ Function.Surjective (fun t : K × K => t.1 • c + t.2 • b) := by
    intro h
    have := Fintype.card_le_of_surjective _ h
    simp [size,q] at this
  unfold Function.Surjective at ne
  push Not at ne
  obtain ⟨a,ha⟩ := ne
  refine ⟨a,(Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by simp [size,q]⟩⟩
  rintro ⟨r,x,y⟩ ⟨s,u,v⟩ h
  change r • a + x • c + y • b = s • a + u • c + v • b at h
  have e : r = s := by
    by_contra hn
    have eq : (u-x) • c + (v-y) • b = (r-s) • a := by
      simp only [sub_smul]
      linear_combination (norm := abel) -h
    apply ha ((r-s)⁻¹*(u-x), (r-s)⁻¹*(v-y))
    simp only [mul_smul,← smul_add,eq,inv_smul_smul₀ (sub_ne_zero.mpr hn)]
  subst s
  have e : x = u := by
    by_contra hn
    apply hc ((x-u)⁻¹*(v-y))
    have eq : (x-u) • c = (v-y) • b := by
      simp only [sub_smul]
      linear_combination (norm := abel) h
    rw [mul_smul,← eq,inv_smul_smul₀ (sub_ne_zero.mpr hn)]
  subst u
  have eq := add_left_cancel h
  have hy := smul_left_injective K hb eq
  rw [hy]

omit size in
lemma decomp (a b c : V)
    (basis : Function.Bijective (fun t : K × K × K => t.1 • a + t.2.1 • c + t.2.2 • b))
    (m : V → ℕ) (mz : m 0 = 0) (ms : ∀ (r : K), r ≠ 0 → ∀ v, m (r • v) = m v) :
    ∑ v, m v = 8*(m b + (∑ t : K, m (c+t • b)) + ∑ y : K, ∑ x : K, m (a+y • b+x • c)) := by
  rw [← Equiv.sum_comp (Equiv.ofBijective _ basis) m]
  simp only [Fintype.sum_prod_type, Equiv.ofBijective_apply]
  let B := ∑ x : K, ∑ y : K, m (a+x • c+y • b)
  have h (r : K) (hr : r ≠ 0) :
      ∑ x : K, ∑ y : K, m (r • a+x • c+y • b) = B := by
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ r hr)]
    apply sum_congr rfl
    intro x _
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ r hr)]
    simp only [Equiv.mulLeft₀_apply,mul_smul,← smul_add, ms r hr]
  rw [split9 q _ B h]
  simp only [zero_smul,zero_add]
  have h' (r : K) (hr : r ≠ 0) :
      ∑ y : K, m (r • c+y • b) = ∑ y : K, m (c+y • b) := by
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ r hr)]
    simp only [Equiv.mulLeft₀_apply,mul_smul,← smul_add,ms r hr]
  rw [split9 q _ _ h']
  simp only [zero_smul,zero_add]
  rw [split9 q _ (m b) (fun r hr => ms r hr b)]
  have eq : B = ∑ y : K, ∑ x : K, m (a+y • b+x • c) := by
    unfold B
    rw [sum_comm]
    simp only [add_right_comm a (_ • c) (_ • b)]
  simp only [eq,zero_smul,mz,smul_eq_mul]
  omega

omit size in
lemma sparse_grid (g : Forms K V) (a b c : V)
    (low : (∑ y : K, ∑ x : K, flag (powerSum g (a+y • b+x • c))) ≤ 15)
    (small : powerSum g c = 0 ∨
        (∑ y : K, ∑ x : K, flag (powerSum g (a+y • b+x • c))) ≤ 8)
    (hb : powerSum g b = 1) :
    ∃ u : K, ∀ x : K, powerSum g (a+u • b+x • c) = -1 := by
  have empty : ∃ y : K, ∀ x : K, powerSum g (a+y • b+x • c) = 0 := by
    by_contra! he
    rcases small with h|h
    · have e : (∑ _y : K, 2) ≤ ∑ y : K, ∑ x : K, flag (powerSum g (a+y • b+x • c)) := by
        apply sum_le_sum
        intro y _
        obtain ⟨x,hx⟩ := he y
        apply two_hits q _ x hx
        rw [pencil q,h,neg_zero]
        exact Ne.symm hx
      simp [q] at e
      omega
    · have e : (∑ _y : K, 1) ≤ ∑ y : K, ∑ x : K, flag (powerSum g (a+y • b+x • c)) := by
        apply sum_le_sum
        intro y _
        obtain ⟨x,hx⟩ := he y
        rw [← add_sum_erase _ _ (mem_univ x),flag_one hx]
        omega
      simp [q] at e
      omega
  obtain ⟨u,hu⟩ := grid q g a b c low empty
  refine ⟨u,fun x => ?_⟩
  have h := pencil q g (a+x • c) b
  rw [hb,sum_eq_single u _ (by simp),add_right_comm] at h
  · exact h
  · intro y _ hy
    rw [add_right_comm]
    exact hu y hy x

def signCount (g : Forms K V) (s : K) := ∑ x : V, if powerSum g x = s then 1 else (0 : ℕ)

lemma large (g : Forms K V)
    (pp : 9 < signCount g 1)
    (mm : signCount g (-1) < 72) :
    144 < ∑ v, flag (powerSum g v) := by
  by_contra! ht
  have pos : 9 < (univ.filter (fun x : V => powerSum g x = 1)).card := by
    simpa [signCount] using pp
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < _ from lt_trans (by decide : 0 < 9) pos)
  have pb := (mem_filter.mp hb).2
  have z : powerSum g 0 = 0 := by simp [powerSum]
  have nb : b ≠ 0 := by intro h; rw [h,z] at pb; exact zero_ne_one pb
  obtain ⟨v,pv,hv⟩ : ∃ v : V, powerSum g v = 1 ∧ ∀ t : K, v ≠ t • b := by
    by_contra! h
    have le : (univ.filter fun x => powerSum g x = 1) ⊆ univ.image (fun t : K => t • b) := by
      intro v hm
      obtain ⟨t,e⟩ := h v (mem_filter.mp hm).2
      exact mem_image.mpr ⟨t,mem_univ _,e.symm⟩
    have := (card_le_card le).trans card_image_le
    rw [card_univ,q] at this
    omega
  obtain ⟨t,ht'⟩ : ∃ t : K, powerSum g (v+t • b) = 0 ∨
        ∀ x : K, powerSum g (v+x • b) ≠ 0 := by
    by_cases h : ∃ t : K, powerSum g (v+t • b) = 0
    · exact h.imp fun _ x => Or.inl x
    · push Not at h
      exact ⟨0,Or.inr h⟩
  let c := v+t • b
  have hc (u : K) : c ≠ u • b := by
    intro e
    change v+t • b = _ at e
    apply hv (u-t)
    rw [sub_smul,eq_sub_iff_add_eq]
    exact e
  obtain ⟨a,basis⟩ := chart q size b c nb hc
  rw [decomp q a b c basis _ (by simp [z]) (by intro r hr u; rw [scale q _ _ _ hr])] at ht
  rw [flag_one (show powerSum g b ≠ 0 by rw [pb]; simp)] at ht
  have hh : powerSum g (c+(-t) • b) = 1 := by simp [c,add_assoc,pv]
  have h2 : 2 ≤ ∑ u : K, flag (powerSum g (c+u • b)) := by
    refine two_hits q (fun x => powerSum g (c+x • b)) (-t) (by rw [hh]; simp) ?_
    rw [pencil q,pb,hh]
    intro e
    have e3 : (3:K) = 0 := by simpa using CharP.cast_eq_zero K 3
    exact one_ne_zero (α := K) (by linear_combination e3 + e)
  have low : (∑ y : K, ∑ x : K, flag (powerSum g (a+y • b+x • c))) ≤ 15 := by omega
  have small : powerSum g c = 0 ∨
      (∑ y : K, ∑ x : K, flag (powerSum g (a+y • b+x • c))) ≤ 8 := by
    rcases ht' with e|e
    · exact Or.inl e
    right
    have e' (x : K) : flag (powerSum g (c+x • b)) = 1 := by
      apply flag_one
      unfold c
      rw [add_assoc,← add_smul]
      apply e
    simp only [e',sum_const,card_univ,q,smul_eq_mul,mul_one] at ht
    omega
  obtain ⟨u,hu⟩ := sparse_grid q g a b c low small pb
  unfold signCount at mm
  rw [decomp q a b c basis _ (by simp [z]) (by intro r hr v; rw [scale q _ _ _ hr])] at mm
  have ee : 9 ≤ ∑ y : K, ∑ x : K, if powerSum g (a+y • b+x • c) = -1 then 1 else (0 : ℕ) := by
    rw [← add_sum_erase _ _ (mem_univ u)]
    simp [hu,q]
  omega
#print axioms large
end Nine
