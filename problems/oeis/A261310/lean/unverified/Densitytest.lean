import Sieve
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def sieveD (S : Finset ℕ) := ∏ p ∈ S, p
def sieveA (S : Finset ℕ) := ∏ p ∈ S, (p-1)

theorem sieve_le (S : Finset ℕ) : sieveA S ≤ sieveD S :=
  prod_le_prod' (fun i _ => Nat.sub_le i 1)

def Accurate (D A E c N : ℕ) :=
  D*c+D ≤ A*N+D*E ∧ A*N+D ≤ D*c+D*E

theorem accuracy_step {D A E p c c' w N M : ℕ} (h0 : A ≤ D) (hp : 0 < p)
    (hc : c'+w=c) (hm : N ≤ p*M+p ∧ p*M ≤ N+p)
    (h1 : Accurate D A E c N) (h2 : Accurate D A E w M) :
    Accurate (p*D) ((p-1)*A) (2*E) c' N := by
  subst c
  have h3 : (p-1)*A*N+A*N=p*A*N := by
    rw [←add_mul,←Nat.succ_mul,show (p-1).succ=p by omega]
  have h4 := Nat.mul_le_mul_left p h1.1
  have h5 := Nat.mul_le_mul_left p h1.2
  have h6 := Nat.mul_le_mul_left p h2.1
  have h7 := Nat.mul_le_mul_left p h2.2
  have h8 := Nat.mul_le_mul_left A hm.1
  have h9 := Nat.mul_le_mul_left A hm.2
  have h10 := Nat.mul_le_mul_left p h0
  constructor
  · linarith only [h4,h7,h8,h10,h3]
  · linarith only [h5,h6,h9,h10,h3]


theorem sieve_accuracy (S : Finset ℕ) (u d N : ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ p.Coprime d) :
    Accurate (sieveD S) (sieveA S) (2^S.card) (survivors S u d N).card N := by
  induction S using Finset.induction_on generalizing u d N with
  | empty => simp [sieveD,sieveA,Accurate,survivors]
  | @insert p S hn ih =>
    obtain ⟨hp,hd⟩ := hs p (mem_insert_self _ _)
    obtain ⟨z,hz,hc⟩ := survivors_insert S u d N hp.pos hd
    have hs' : ∀ q ∈ S, Nat.Prime q ∧ Nat.Coprime q d := fun q hq =>
      hs q (mem_insert_of_mem hq)
    have hs'' : ∀ q ∈ S, Nat.Prime q ∧ Nat.Coprime q (d*p) := by
      intro q hq
      obtain ⟨hq',hco⟩ := hs' q hq
      exact ⟨hq',hco.mul_right ((Nat.coprime_primes hq' hp).mpr (by rintro rfl;contradiction))⟩
    rw [show sieveD (insert p S) = p*sieveD S by rw [sieveD,prod_insert hn];rfl,
      show sieveA (insert p S) = (p-1)*sieveA S by rw [sieveA,prod_insert hn];rfl,
      card_insert_of_notMem hn,pow_succ']
    exact accuracy_step (sieve_le S) hp.pos hc (residueLen_error hz N)
      (ih _ _ _ hs') (ih _ _ _ hs'')

theorem smallSet_data (H : ℕ) : ∀ p ∈ smallSet H, Nat.Prime p ∧ Nat.Coprime p 5 := by
  intro p hp
  obtain ⟨_,h1,h2⟩ := smallSet_mem.mp hp
  exact ⟨h1,h2.of_dvd_right (by decide)⟩


theorem sieve_charge {R H N u : ℕ} (hr : R*sieveD (smallSet H) ≤ H*sieveA (smallSet H)) :
    R*N + H ≤ H*(survivors (smallSet H) u 5 N).card + H*2^(smallSet H).card := by
  have hd : 0 < sieveD (smallSet H) :=
    prod_pos fun i hi => ((smallSet_data _ i hi).1.pos)
  have h1 := Nat.mul_le_mul_right N hr
  have h2 := Nat.mul_le_mul_left H (sieve_accuracy _ u _ N (smallSet_data H)).2
  apply Nat.le_of_mul_le_mul_left _ hd
  linarith only [h1,h2]

theorem Cycle.time_sieve {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime)
    {R H : ℕ} (hr : R*sieveD (smallSet H) ≤ H*sieveA (smallSet H)) :
    (2*R+1)*T b n+H ≤ (R+1)*X b + R*B b + H*2^(smallSet H).card := by
  have hv := h.crossing_sieve hc H
  have hh := sieve_charge (u:=6*X b+5) (N:=excessTime b n) hr
  have hg := Nat.mul_le_mul_left R (show 2*T b n ≤ excessTime b n+X b+B b by unfold excessTime;omega)
  linarith only [hv,hh,hg]

end ZeroSpacing

