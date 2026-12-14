import R3j
open OMA.S_oeis_a262954
namespace A262954

namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section

variable {S T : Finset ℕ} {f : ℕ → ℝ} {m U : ℝ} {p N : ℕ}
variable {d e : Finset ℕ} {n : ℕ}

def size (s : Finset ℕ) : ℝ := 20^s.card
def delta (d e : Finset ℕ) := if d = e then mass d else 0

theorem coprime_set (hs : S ⊆ primes N) (hp : p ∈ primes N) (hn : p ∉ S) :
    ∀ q ∈ S, q.Coprime p := by
  intro q hq
  exact (Nat.coprime_primes (mem_primes.mp (hs hq)).1 (mem_primes.mp hp).1).mpr
    (fun he => hn (he ▸ hq))

theorem Yd_insert (h : p ∉ d) (n x : ℕ) :
    Yd n (insert p d) x = Y n p x * Yd n d x := prod_insert h

theorem size_insert (h : p ∉ d) : size (insert p d) = 20*size d := by
  rw [size,size,card_insert_of_notMem h,pow_succ']

theorem approx_both (hs : S ⊆ primes N) (hp : p ∈ primes N)
    (hn : p ∉ S) (hd : d ∈ S.powerset) (he : e ∈ S.powerset)
    (h : Approx S (fun x => Yd n d x*Yd n e x) (delta d e) (size d*size e)) :
    Approx (insert p S) (fun x => Yd n (insert p d) x*Yd n (insert p e) x)
      (delta (insert p d) (insert p e)) (size (insert p d)*size (insert p e)) := by
  have ha : p ∉ d := fun h => hn (mem_powerset.mp hd h)
  have hb : p ∉ e := fun h => hn (mem_powerset.mp he h)
  have hc : insert p d = insert p e ↔ d=e := by
    constructor
    · intro hi
      simpa only [erase_insert ha,erase_insert hb] using congrArg (fun s : Finset ℕ => s.erase p) hi
    · rintro rfl; rfl
  have hm : delta (insert p d) (insert p e) = odds p * delta d e := by
    simp [delta,hc,mass,prod_insert ha,mul_ite]
  have hh (x : ℕ) : Yd n (insert p d) x*Yd n (insert p e) x =
      Y n p x^2*(Yd n d x*Yd n e x) := by rw [Yd_insert ha,Yd_insert hb]; ring
  simp only [hh,hm,size_insert ha,size_insert hb]
  exact (h.Y_double hp (coprime_set hs hp hn) n).mono (Subset.refl _)
    (by linarith only [h.nn])


theorem approx_left (hs : S ⊆ primes N) (hp : p ∈ primes N)
    (hn : p ∉ S) (hd : d ∈ S.powerset) (he : e ∈ S.powerset)
    (h : Approx S (fun x => Yd n d x*Yd n e x) (delta d e) (size d*size e)) :
    Approx (insert p S) (fun x => Yd n (insert p d) x*Yd n e x)
      (delta (insert p d) e) (size (insert p d)*size e) := by
  have ha : p ∉ d := fun h => hn (mem_powerset.mp hd h)
  have hb : p ∉ e := fun h => hn (mem_powerset.mp he h)
  have hc : insert p d ≠ e := by rintro rfl; exact hb (mem_insert_self ..)
  simp only [delta,if_neg hc,Yd_insert ha,size_insert ha,mul_assoc]
  exact h.Y_single hp (coprime_set hs hp hn) n

theorem delta_comm (d e : Finset ℕ) : delta d e = delta e d := by
  by_cases h : d=e
  · rw [h]
  · simp [delta,h,Ne.symm h]

theorem approx_pair (n : ℕ) (hs : S ⊆ primes N)
    (hd : d ∈ S.powerset) (he : e ∈ S.powerset) :
    Approx S (fun x => Yd n d x*Yd n e x) (delta d e) (size d*size e) := by
  induction S using Finset.induction_on generalizing d e with
  | empty =>
    simp at hd he
    subst d e
    simpa [delta,size,mass,Yd] using approx_one ∅
  | @insert p S hn ih =>
    obtain ⟨hp,hs⟩ := insert_subset_iff.mp hs
    simp only [powerset_insert,mem_union,mem_image] at hd he
    rcases hd with hd|⟨d,hd,rfl⟩ <;> rcases he with he|⟨e,he,rfl⟩
    · exact (ih hs hd he).mono (subset_insert ..) le_rfl
    · rw [delta_comm,mul_comm (size d)]
      simp only [mul_comm (Yd n d _)]
      exact approx_left hs hp hn he hd (ih hs he hd)
    · exact approx_left hs hp hn hd he (ih hs hd he)
    · exact approx_both hs hp hn hd he (ih hs hd he)


abbrev Weight := Finset ℕ → ℝ

def F (n : ℕ) (S : Finset ℕ) (w : Weight) (x : ℕ) :=
  ∑ d ∈ S.powerset, w d * Yd n d x

def second (S : Finset ℕ) (w : Weight) := ∑ d ∈ S.powerset, mass d * (w d)^2
def cost (S : Finset ℕ) (w : Weight) := ∑ d ∈ S.powerset, |w d| * size d

theorem approx_F (n : ℕ) (hs : S ⊆ primes N) (w : Weight) :
    Approx S (fun x => F n S w x ^ 2) (second S w) (cost S w ^ 2) := by
  have ht (d : Finset ℕ) (hd : d ∈ S.powerset) (e : Finset ℕ) (he : e ∈ S.powerset) :
      Approx S (fun x => w d*Yd n d x * (w e*Yd n e x))
        (if d=e then mass e * (w e)^2 else 0) (|w d| * size d * (|w e| * size e)) := by
    have ha := (approx_pair n hs hd he).scale (w d*w e)
    have hm : w d*w e*delta d e = if d=e then mass e * (w e)^2 else 0 := by
      unfold delta
      split
      next h => rw [h]; ring
      next => ring
    rw [hm,abs_mul,mul_mul_mul_comm |w d|] at ha
    simp only [mul_mul_mul_comm (w d) (w e)] at ha
    exact ha
  have ha := approx_sum fun d hd => approx_sum (ht d hd)
  simp only [sum_ite_eq] at ha
  have he : (∑ d ∈ S.powerset, if d ∈ S.powerset then mass d * (w d)^2 else 0) =
      second S w := sum_congr rfl fun d hd => if_pos hd
  simp only [F,cost,sq,sum_mul_sum]
  rw [he] at ha
  exact ha


def diffW (p : ℕ) (w : Weight) := fun s : Finset ℕ => w s - w (insert p s)

theorem F_reduce {x : ℕ} (hp : p ∈ S) (hx : x%p ∈ padded n p) (w : Weight) :
    F n S w x = F n (S.erase p) (diffW p w) x := by
  unfold F
  conv_lhs => rw [← insert_erase hp,sum_powerset_insert (notMem_erase p S),← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have ha : p ∉ d := fun h => notMem_erase p S (mem_powerset.mp hd h)
  rw [Yd_insert ha,one_Y n x hx,diffW]
  ring

theorem approx_F_internal (n : ℕ) (hp : p ∈ primes N) (w : Weight) :
    Approx (primes N) (fun x => I n p x * F n (primes N) w x ^ 2)
      (g p * second ((primes N).erase p) (diffW p w))
      (4*cost ((primes N).erase p) (diffW p w) ^ 2) := by
  have h := (approx_F n (erase_subset p (primes N)) (diffW p w)).hit hp
    (coprime_set (erase_subset ..) hp (notMem_erase p (primes N))) n
  rw [insert_erase hp] at h
  have he (x : ℕ) : I n p x * F n (primes N) w x ^ 2 =
      I n p x * F n ((primes N).erase p) (diffW p w) x ^ 2 := by
    by_cases hx : x%p ∈ padded n p
    · rw [F_reduce hp hx]
    · simp [I,hx]
  simp only [he]
  exact h

theorem approx_F_external (n : ℕ) (hn : 0 < N) (hp : p ∈ band N) (w : Weight) :
    Approx (insert p (primes N)) (fun x => I n p x * F n (primes N) w x ^ 2)
      (g p * second (primes N) w) (4*cost (primes N) w ^ 2) := by
  have ha := (band_bounds hn hp).1
  exact (approx_F n (Subset.refl (primes N)) w).hit ha
    (coprime_set (primes_mono (Nat.le_self_pow (by decide) N)) ha (mem_sdiff.mp hp).2) n

def first (S : Finset ℕ) (w : Weight) := ∑ d ∈ S.powerset, mass d * w d

theorem F_free {x : ℕ} (hx : ∀ p ∈ S, x%p ∉ padded n p) (w : Weight) :
    F n S w x = first S w := by
  refine sum_congr rfl fun d hd => ?_
  have he : Yd n d x = mass d :=
    prod_congr rfl fun p hp => zero_Y n x (hx p (mem_powerset.mp hd hp))
  rw [he,mul_comm]

end
end SplitSieve

end A262954
