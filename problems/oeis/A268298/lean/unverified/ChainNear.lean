import Balance
open Finset OMA.S_oeis_a268298
namespace A268298

def nearDyad (t L : ℕ) : Prop :=
  ∃ f g i j : ℕ, f ∣ L ∧ g ∣ L ∧ f*g ≠ L ∧
    3*(f*2^i) < 4*(t*g*2^j) ∧ 3*(t*g*2^j) < 4*(f*2^i)

lemma make_near {L t r P x y u v a c : ℕ} (hL : 0 < L) (he : x*y=L) (hf : u*v=L)
    (hl : 512*L^2 ≤ P) (hs : 11520000 ≤ P)
    (ha : Leader P 3 x a (-chain r x (t*y))) (hc : Leader P 3 (t*v) c (chain r u (t*v)))
    (h1 : -chain r x (t*y) ≤ L.divisorsAntidiagonal.card*chain r u (t*v))
    (h2 : chain r u (t*v) ≤ L.divisorsAntidiagonal.card*(-chain r x (t*y))) : nearDyad t L := by
  have h0 := ha.pos
  have h0' := hc.pos
  have hne : x*v ≠ L := by
    intro h
    have hx : 0 < x := Nat.pos_of_dvd_of_pos (show x ∣ L from ⟨y,he.symm⟩) hL
    have hv : 0 < v := Nat.pos_of_dvd_of_pos (show v ∣ L from ⟨u,by rw [mul_comm,hf]⟩) hL
    have hy := Nat.eq_of_mul_eq_mul_left hx (he.trans h.symm)
    have hu := Nat.eq_of_mul_eq_mul_right hv (hf.trans h.symm)
    rw [hy] at h0
    rw [hu] at h0'
    omega
  have hcard : (L.divisorsAntidiagonal.card:ℤ) ≤ L := by exact_mod_cast card_anti_le L
  have h3 := ha.near hc hs hl (h1.trans (mul_le_mul_of_nonneg_right hcard h0'.le))
  have h4 := hc.near ha hs hl (h2.trans (mul_le_mul_of_nonneg_right hcard h0.le))
  obtain ⟨i,_,rfl⟩ := ha.index
  obtain ⟨j,_,rfl⟩ := hc.index
  exact ⟨x,v,i,j,⟨y,he.symm⟩,⟨u,by rw [mul_comm,hf]⟩,hne,h3,h4⟩

lemma sum_near {L t r : ℕ} (ho : Odd L) (h3 : ¬3 ∣ L) (ht : Odd t)
    (ht3 : 3 ∣ t) (hb : 128*(t*L) ≤ 2^r) (hs : 11520000 ≤ t*(L*2^r))
    (he : ∑ z ∈ L.divisorsAntidiagonal, chain r z.1 (t*z.2) = 0) : nearDyad t L := by
  have ht' : 3 ≤ t := Nat.le_of_dvd ht.pos ht3
  have hl : 512*L^2 ≤ t*(L*2^r) := by
    have hh := Nat.mul_le_mul_left (t*L) hb
    have hm := Nat.pow_le_pow_left (Nat.mul_le_mul_right L ht') 2
    nlinarith only [hh,hm,Nat.zero_le (L^2)]
  have h := ho.pos
  have hne : L.divisorsAntidiagonal.Nonempty :=
    ⟨(L,1),Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _,h.ne'⟩⟩
  have aux {f g : ℕ} := large_chain (f:=f) (g:=g) ho h3 ht ht3
    (by decide : 1 ≤ 3) hb rfl (by omega : 524288 ≤ t*(L*2^r))
  have hn (z : ℕ × ℕ) (hz : z ∈ L.divisorsAntidiagonal) : chain r z.1 (t*z.2) ≠ 0 := by
    rcases aux (Nat.mem_divisorsAntidiagonal.mp hz).1 with ⟨a,ha⟩|⟨a,ha⟩ <;>
      have := ha.pos <;> omega
  obtain ⟨x,hx,y,hy,hx',hy',h1,h2⟩ := balanced_extremes _ _ he hne hn
  have ex := (Nat.mem_divisorsAntidiagonal.mp hx).1
  have ey := (Nat.mem_divisorsAntidiagonal.mp hy).1
  rcases aux ex with ⟨a,ha⟩|⟨a,ha⟩
  · rcases aux ey with ⟨c,hc⟩|⟨c,hc⟩
    · have := hc.pos;omega
    exact make_near h ex ey hl hs ha hc h1 h2
  have := ha.pos
  omega

theorem chain_near {L k r : ℕ} (ho : Odd L) (h3 : ¬3 ∣ L) (hb : 128*(3^(k+1)*L) ≤ 2^r)
    (hs : 11520000 ≤ 3^(k+1)*(L*2^r)) (he : a (3^k*(L*2^r))=1) :
    nearDyad (3^(k+1)) L := by
  apply sum_near ho h3 ((by decide : Odd 3).pow) (dvd_pow_self _ (by omega : k+1 ≠ 0)) hb hs
  rw [← chain_residual ho h3,he,sub_self]
#print axioms chain_near
