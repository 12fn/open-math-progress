import J48
namespace A239428.Coarse
open OMA.S_oeis_a239428 Finset
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r L Y H D C : ℕ}

def height (n : ℕ) := primeCounting (intervalCount n)

theorem local_upper (hk : 3 ≤ k) (h : b ≤ x) (hu : x ≤ b+width k) :
    (height x-height b)*k^2 ≤ 51000000*width k := by
  let u := primeCounting (2*b+2*width k)-primeCounting (2*b)
  have hp : (2^k)^40 ≤ width k := Nat.pow_le_pow_right (by positivity) (by decide)
  have ha : u*k ≤ 5001*(2*width k) := raw hk (by omega) _
  have hb : (height x-height b)*k ≤ 5001*(u+(2^k)^40) :=
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right
      (monotone_primeCounting (increase h hu)) _)).trans (raw_pad hk u _)
  have hc : (2^k)^40*k ≤ width k := by
    apply (Nat.mul_le_mul_left _ (enough_power k)).trans
    rw [← pow_add]
    exact le_rfl
  rw [sq,← mul_assoc]
  have ht := Nat.mul_le_mul_right k hb
  rw [mul_assoc 5001,add_mul] at ht
  omega

theorem positive (h : b ≤ x) (hi : height b < height x) :
    ∃ y ∈ Ioc b x, (intervalCount y).Prime := by
  have hh := levels h (le_refl x)
  have he : 0 < (good b x).card := by unfold height at hi;omega
  obtain ⟨y,hy⟩ := card_pos.mp he
  exact ⟨y,mem_filter.mp hy⟩

def near (H t j : ℕ) := ∃ x, Cyclic.Pack t x ∧ j*H ≤ x+t*H ∧ x ≤ j*H+t*H

theorem plus (h : near H t j) (h' : near H m n) : near H (t+m) (j+n) := by
  obtain ⟨x,hx,ha,hb⟩ := h
  obtain ⟨y,hy,hc,hd⟩ := h'
  refine ⟨x+y,hx.join hy,?_⟩
  simp only [add_mul]
  omega

theorem origin (H t : ℕ) : near H t 0 := ⟨0,Cyclic.empty_pack t,by simp⟩

theorem base1 (H : ℕ) : near H 1 1 := ⟨0,Cyclic.empty_pack 1,by simp⟩

def blocks (H t r : ℕ) := (Ioc 0 r).filter (near H t)

theorem mem_prefix : j ∈ blocks H t r ↔ 0 < j ∧ j ≤ r ∧ near H t j := by
  simp [blocks,and_assoc]

end
end A239428.Coarse
