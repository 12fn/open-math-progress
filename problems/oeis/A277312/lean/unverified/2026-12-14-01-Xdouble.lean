import Wregular
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def combineFaces (S : Finset ℕ) (q r : ℕ) := S.image (· * q) ∪ S.image (· * r)

lemma face_count {S : Finset ℕ} {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hlt : r < q) (hs : ∀ x ∈ S, Squarefree (x*q)) :
    (combineFaces S q r).card = 2*S.card := by
  have hd : Disjoint (S.image (· * q)) (S.image (· * r)) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy'
    obtain ⟨u,_,he⟩ := mem_image.mp hy
    have hqv : q ∣ v*r := dvd_of_mul_left_eq _ he
    have hqv' := hq.dvd_mul.mp hqv |>.resolve_right (fun h => hlt.not_ge (Nat.le_of_dvd hr.pos h))
    have hc := Nat.coprime_of_squarefree_mul (hs v hv)
    exact hq.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hqv' (dvd_refl q))
  have hi (p : ℕ) (hp : p.Prime) : Set.InjOn (· * p) (S:Set ℕ) :=
    fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_right hp.pos he
  rw [combineFaces,card_union_of_disjoint hd,card_image_of_injOn (hi q hq),
    card_image_of_injOn (hi r hr),two_mul]

def ByPrime (P : ℕ → Prop) (f : ℕ → ℕ) : Prop :=
  ∀ m a b : ℕ, a.Prime → b.Prime → a ≤ b → P (m*a) → P (m*b) → f (m*a) ≤ f (m*b)

lemma by_prime_mul {P Q : ℕ → Prop} {f : ℕ → ℕ} {q : ℕ}
    (h : ByPrime P f) (he : ∀ x, Q x → P (x*q)) :
    ByPrime Q (fun x => f (x*q)) := by
  intro m a b ha hb hab h1 h2
  have h3 := he _ h1
  have h4 := he _ h2
  dsimp only
  rw [mul_right_comm m a] at h3 ⊢
  rw [mul_right_comm m b] at h4 ⊢
  exact h _ _ _ ha hb hab h3 h4

lemma width_next {W n J : ℕ} (hw : W^(4^(n+1) : ℕ) ≤ J^2) :
    W ≤ J ∧ (W^4)^(4^n : ℕ) ≤ J^2 := by
  constructor
  · by_contra! h
    have h1 : 2 ≤ 4^(n+1) := le_trans (by decide : 2 ≤ 4) (Nat.le_self_pow (by omega) _)
    exact (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)).not_ge
      ((Nat.pow_le_pow_right (by omega) h1).trans hw)
  · rw [← pow_mul,← pow_succ']
    exact hw
#print axioms face_count
end OMA.A277312
