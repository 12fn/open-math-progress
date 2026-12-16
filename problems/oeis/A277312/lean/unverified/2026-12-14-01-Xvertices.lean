import Xdouble
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma next_distance {m x q r n J : ℕ}
    (hx : x ≤ m) (hd : J*m ≤ J*x + n*m) (hq : J^2 ≤ q)
    (h : q ≤ r+J) : J*(m*q) ≤ J*(x*r) + (n+1)*(m*q) := by
  have h1 : J*q ≤ J*r+q := by nlinarith
  linarith only [Nat.mul_le_mul_right q hd,Nat.mul_le_mul_left x h1,
    Nat.mul_le_mul_right q hx]

lemma tile_vertices {n R W J k : ℕ} {P : ℕ → Prop} (ht : Tile n P W k)
    (hn : n ≤ occ (eligible R) k) (hw : W^(4^n : ℕ) ≤ J^2)
    (hj : J^2 ≤ towerCut R) (hs : ∀ x, P x → Squarefree x) :
    ∃ S : Finset ℕ, S.card = 2^n ∧ ∀ x ∈ S,
      P x ∧ x ≤ k ∧ J*k ≤ J*x + n*k ∧ ∀ f, ByPrime P f → f x ≤ f k := by
  classical
  induction n generalizing P W k with
  | zero =>
    refine ⟨{k},by simp,fun x hx => ?_⟩
    rw [mem_singleton.mp hx]
    exact ⟨tile_base ht,le_rfl,by simp,fun _ _ => le_rfl⟩
  | succ n ih =>
    have hocc : 0 < occ (eligible R) k := by omega
    obtain ⟨q,hq⟩ := card_pos.mp hocc
    obtain ⟨hq,hqR⟩ := mem_filter.mp hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqJ := hj.trans (le_of_lt (show towerCut R < q from hqR))
    obtain ⟨hW,hW'⟩ := width_next hw
    have hwq : W ≤ q := hW.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hqJ)
    have hk0 := Nat.pos_of_ne_zero (hs k (tile_base ht)).ne_zero
    obtain ⟨m,hm⟩ := Nat.dvd_of_mem_primeFactors hq
    rw [mul_comm] at hm
    have hm0 := Nat.pos_of_dvd_of_pos (show m ∣ k by rw [hm]; exact dvd_mul_right ..) hk0
    subst k
    obtain ⟨r,hr,hqr,hrp,hu⟩ := ht.2 m q rfl hqp hwq
    have hnm : n ≤ occ (eligible R) m := by
      have := occ_remove (R:=R) hm0 hqp
      omega
    have hs' (x : ℕ) (h : P (x*q) ∧ P (x*r)) := (hs _ h.1).of_mul_left
    obtain ⟨S,hS,hmem⟩ := ih hu hnm hW' hs'
    have hf : ∀ x ∈ S, Squarefree (x*q) := fun x hx => hs _ (hmem x hx).1.1
    refine ⟨combineFaces S q r,by rw [face_count hqp hrp hr hf,hS,pow_succ'],?_⟩
    intro y hy
    rcases mem_union.mp hy with h|h
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨hp,hxm,hd,hf⟩ := hmem x hx
      refine ⟨hp.1,Nat.mul_le_mul_right _ hxm,next_distance hxm hd hqJ (by omega),?_⟩
      exact fun f h => hf _ (by_prime_mul h (fun _ h' => h'.1))
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨hp,hxm,hd,hf⟩ := hmem x hx
      refine ⟨hp.2,Nat.mul_le_mul hxm hr.le,next_distance hxm hd hqJ (by omega),?_⟩
      intro f h
      exact (hf _ (by_prime_mul h (q:=r) (fun _ h' => h'.2))).trans
        (h m r q hrp hqp hr.le (tile_base hu).2 (tile_base hu).1)
#print axioms tile_vertices
end OMA.A277312
