import Grid
namespace A282161.Box
open Finset OMA.S_oeis_a282161

lemma grid_fiber {a₀ b T n : ℕ} (ha : a₀ ≤ 4) (hb : b ≤ 7) (hn : Hard n) :
    (fiber (grid a₀ b T) (5*n)).card ≤ a n := by
  let f : Code → Triple := fun c => (c.1,c.2.2.1/3,c.2.2.2/3)
  rw [count_codes hn,← Set.ncard_coe_finset]
  refine le_trans ?_ (Set.ncard_image_le (f:=f) (finite_codes hn))
  apply Set.ncard_le_ncard _ ((finite_codes hn).image f)
  rintro ⟨t,r,s⟩ h
  obtain ⟨h,he⟩ := mem_filter.mp h
  obtain ⟨ht,-,-,-,hs,-⟩ := grid_mem ha hb h
  have hp : Pair t (↑(t^2:ℕ)) := by
    refine ⟨8*(t:ℤ)^2,18*(t:ℤ)^2,by positivity,by positivity,by ring,?_⟩
    push_cast
    ring
  have he' : 5*t^4+(t^2)^2+((3*r)^2+5*(3*s)^2)=5*n := by
    change 6*t^4+9*r^2+45*s^2=5*n at he
    linarith
  obtain ⟨d,hd⟩ := choose_sign ht hp (by positivity) (grid_bounds ha hb h).2.2.2 he'
  exact ⟨(t,d,3*r,3*s),hd,by simp [f]⟩

lemma successful {N a₀ b T z : ℕ} (hn : Hard N) (ha : a₀ ≤ 4) (hb : b ≤ 7)
    (he : (6+9*a₀^2+45*b^2)%160=(5*N)%160) (hz : z ∈ many (grid a₀ b T) T) :
    z=5*(z/5) ∧ T^4 ≤ z/5 ∧ z/5 < 60000000*T^4 ∧ z/5 ≡ N [MOD 32] ∧
    1 < a (z/5) ∧ T ≤ 600000000*a (z/5) := by
  obtain ⟨hz,hsize⟩ := mem_filter.mp hz
  obtain ⟨⟨t,r,s⟩,h,hw⟩ := mem_image.mp hz
  obtain ⟨-, -,-,-,-,-,ht,hr,hs⟩ := grid_mem ha hb h
  obtain ⟨h₁,h₂,h₃,-⟩ := grid_bounds ha hb h
  have hW : W (t,r,s)%160=(5*N)%160 := residue_step he hr hs ht
  rw [hw] at h₁ h₂ hW
  have h₄ : z=5*(z/5) := by omega
  have h₅ : z/5%32=N%32 := by omega
  have h₆ : Hard (z/5) := by unfold Hard at hn ⊢; omega
  refine ⟨h₄,h₁,by omega,h₅,pair_of_one h₆ ht (hw.trans h₄) h₃,?_⟩
  rw [h₄] at hsize
  exact hsize.trans (Nat.mul_le_mul_left _ (grid_fiber ha hb h₆))

theorem density {N : ℕ} (hn : Hard N) (T : ℕ) (ht : 0<T) :
    ∃ S : Finset ℕ, T^4 ≤ 4*10^20*S.card ∧ ∀ n ∈ S,
    T^4 ≤ n ∧ n < 60000000*T^4 ∧ n ≡ N [MOD 32] ∧ 1 < a n ∧ T ≤ 600000000*a n := by
  obtain ⟨a₀,b,ha,hb,he⟩ := residues _ hn
  let Z := many (grid a₀ b T) T
  refine ⟨Z.image (·/5),?_,?_⟩
  · have hi : Set.InjOn (fun z => z/5) ↑Z := by
      intro x hx y hy h
      change x/5=y/5 at h
      rw [(successful hn ha hb he hx).1,(successful hn ha hb he hy).1,h]
    rw [card_image_of_injOn hi]
    exact grid_many ha hb ht
  · intro n h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact (successful hn ha hb he hz).2
end A282161.Box
