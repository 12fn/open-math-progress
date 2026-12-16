import Heavy
namespace A282161.Box
open Finset

def point (a b T : ℕ) (v : Triple) : Triple :=
  (1+40*v.1,a+80*(64*T^2+v.2.1),b+16*(1+v.2.2))

def grid (a b T : ℕ) := (range T ×ˢ (range (T^2) ×ˢ range (T^2))).image (point a b T)

lemma grid_card (a b T : ℕ) : (grid a b T).card=T^5 := by
  have hi : Function.Injective (point a b T) := by
    rintro ⟨i,j,k⟩ ⟨x,y,z⟩ e
    simp [point] at e
    simp [e.1,e.2.1,e.2.2]
  rw [grid,card_image_of_injOn hi.injOn,card_product,card_product,card_range,card_range]
  ring

lemma grid_mem {a b T : ℕ} (ha : a ≤ 4) (hb : b ≤ 7) {t r s : ℕ}
    (h : (t,r,s) ∈ grid a b T) :
    0<t ∧ t ≤ 40*T ∧ 5120*T^2 ≤ r ∧ r ≤ 5200*T^2 ∧ 0<s ∧ s ≤ 23*T^2 ∧
    t ≡ 1 [MOD 40] ∧ r ≡ a [MOD 80] ∧ s ≡ b [MOD 16] := by
  obtain ⟨⟨i,j,k⟩,h,e⟩ := mem_image.mp h
  simp only [mem_product,mem_range] at h
  simp only [point,Prod.mk.injEq] at e
  unfold Nat.ModEq
  omega

lemma grid_bounds {a b T : ℕ} (ha : a ≤ 4) (hb : b ≤ 7) {t r s : ℕ}
    (h : (t,r,s) ∈ grid a b T) :
    T^4 ≤ W (t,r,s)/5 ∧ W (t,r,s) < 300000000*T^4 ∧
    3*t^4 ≤ r^2 ∧ 2*t^2 ≤ 3*r := by
  obtain ⟨ht,ht',hr,hr',hs,hs',-⟩ := grid_mem ha hb h
  have h₁ := Nat.pow_le_pow_left ht' 4
  have h₂ := Nat.pow_le_pow_left hr 2
  have h₃ := Nat.pow_le_pow_left hr' 2
  have h₄ := Nat.pow_le_pow_left hs' 2
  have h₅ := Nat.pow_le_pow_left ht' 2
  have h₆ : 0 < t^4 := by positivity
  unfold W
  dsimp only
  rw [Nat.le_div_iff_mul_le (by decide : 0<5)]
  constructor
  · linarith [Nat.zero_le (s^2)]
  constructor
  · linarith
  constructor <;> linarith

lemma grid_energy {a b T : ℕ} (ha : a ≤ 4) (hb : b ≤ 7) (ht : 0<T) :
    (collisions (grid a b T)).card ≤ 10^20*T^6 := by
  have hT : 300000*T^2 ≤ (41*T)^10 := by
    rw [mul_pow]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right ht (by decide))
  have hS : ∀ v ∈ grid a b T, fits (41*T) (300000*T^2) v := by
    rintro ⟨t,r,s⟩ hv
    obtain ⟨-,h₁,-,h₂,-,h₃,-⟩ := grid_mem ha hb hv
    unfold fits
    dsimp
    omega
  refine (energy (by positivity) hT hS).trans ?_
  rw [grid_card]
  have h₁ : 5*(300000*T^2)+1 ≤ 1500001*T^2 := by nlinarith
  have h₂ : T^5 ≤ T^6 := Nat.pow_le_pow_right ht (by decide)
  calc
    _ ≤ T^6+2053*(16*(300000*T^2)*(1500001*T^2)*(41*T)^2) := by gcongr
    _ ≤ _ := by linarith [Nat.zero_le (T^6)]

lemma grid_many {a b T : ℕ} (ha : a ≤ 4) (hb : b ≤ 7) (ht : 0<T) :
    T^4 ≤ 4*10^20*(many (grid a b T) T).card := by
  apply many_count ht (grid_card _ _ _) _ (grid_energy ha hb ht)
  rw [← card_range (300000000*T^4)]
  apply card_le_card
  intro z hz
  obtain ⟨⟨t,r,s⟩,h,rfl⟩ := mem_image.mp hz
  exact mem_range.mpr (grid_bounds ha hb h).2.1
end A282161.Box
