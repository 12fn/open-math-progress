import J71
namespace A239428.Partial
open OMA.S_oeis_a239428 Finset Sift
open Coarse Spread Frequency Filter
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M : ℕ} {A U : Finset ℕ}

theorem covers (hh : 0 < H) (hd : H ∣ N) (hp : p ∈ missed N L)
    (hi : y < w) : p+y ∈ windows H (cells N H L) w := by
  obtain ⟨hp,hl,hu,hn⟩ := missed_info hp
  obtain ⟨r,hr⟩ := hd
  have he : r*H=N := by rw [hr,mul_comm]
  have ht : 2*r*H=2*N := by rw [mul_assoc,he]
  obtain ⟨j,hj,hj',h₁,h₂⟩ := cross_blocks (by omega : r ≤ 2*r)
    (by rwa [he] : intervalCount (r*H) < p)
    (by rwa [ht] : p ≤ intervalCount (2*r*H))
  have hx : j*H ≤ (j+1)*H := Nat.mul_le_mul_right H (Nat.le_succ _)
  have ha : N ≤ j*H := he.ge.trans (Nat.mul_le_mul_right _ hj)
  have hb : (j+1)*H ≤ 2*N := (Nat.mul_le_mul_right H hj').trans ht.le
  obtain ⟨x,hx',he',hc⟩ := Edge.first_in_level hx h₁ h₂
  obtain ⟨hx₁,hx₂⟩ := mem_Ioc.mp hx'
  have hm : x ∈ enters N := mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,he'.symm ▸ hp⟩,hc.trans he'.symm⟩
  have hn' : x ∈ long N L := Finset.mem_sdiff.mpr ⟨hm,fun h => hn _ h he'⟩
  have hjc : j+1 ∈ cells N H L := by
    have := Nat.le_mul_of_pos_right (j+1) hh
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hb,x,hn',by simpa using hx₁, hx₂⟩
  refine mem_biUnion.mpr ⟨j+1,hjc,?_⟩
  rw [Nat.add_sub_cancel,events_card]
  have he'' := increase hx₁.le (by rw [← Nat.succ_mul j H];exact hx₂)
  exact mem_Ioc.mpr (by omega)

theorem many_cells (hk : 8 ≤ k) (hn : (2^k)^80 ≤ N)
    (ho : order N ≤ 90*k) (hh : k^2 ≤ H) (hd : H ∣ N)
    (hm : N ≤ 16*(order N)^2*(missed N L).card) :
    2*N ≤ 2^124*(H*(cells N H L).card) := by
  have hp : 0 < H := lt_of_lt_of_le (by positivity) hh
  apply distribute (k:=k) (U:=missed N L) (by omega) (by omega) hh
    (fun _ h => cells_info h) missed_sub (fun _ h _ hi => covers hp hd h hi)
  have ht := hm.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16
    (Nat.pow_le_pow_left ho 2)))
  linarith only [ht,Nat.zero_le (k^2*(missed N L).card)]

end
end A239428.Partial
