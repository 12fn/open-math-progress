import EdgeReturn
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R P : ℕ} {l u v w : List ℕ} {A S : Finset ℕ}

def offers (A : Finset ℕ) (l : List ℕ) := ∀ x ∈ l, ∃ p ∈ A, p ∣ x

def loadAt (A : Finset ℕ) (x c : ℕ) := ∑ p ∈ A, if marked x p c then 1 else 0

def register (A : Finset ℕ) (x c : ℕ) (l : List ℕ) := ∑ p ∈ A, visits x p c l

def edgePaid (S A : Finset ℕ) (c : ℕ) (l : List ℕ) :=
  ∑ x ∈ S, (x-1)*register A x c l

theorem load_pos (h : Word c (x::y::l)) (ha : offers A (x::y::l)) :
    1 ≤ loadAt A x c := by
  obtain ⟨p,hp,hd⟩ := ha y (by simp)
  apply le_trans _ (single_le_sum (f:=fun q => if marked x q c then 1 else 0)
    (fun _ _ => Nat.zero_le _) hp)
  rw [if_pos (h.marked_head hd)]

theorem register_cons (A : Finset ℕ) (r x c : ℕ) (l : List ℕ) :
    register A r c (x::l) = loadAt A r c + register A r (c+10*(x-1)) l := by
  simp only [register,visits,sum_add_distrib,loadAt]

theorem paid_cons (h : Word c (x::y::l)) (ha : offers A (x::y::l)) (hx : x ∈ S) :
    x-1 + edgePaid S A (c+10*(x-1)) (y::l) ≤ edgePaid S A c (x::y::l) := by
  simp only [edgePaid,register_cons,mul_add,sum_add_distrib]
  apply Nat.add_le_add_right
  apply le_trans _ (single_le_sum (f:=fun r => (r-1)*loadAt A r c) (fun _ _ => Nat.zero_le _) hx)
  exact Nat.le_mul_of_pos_right _ (h.load_pos ha)

theorem offers.tail (ha : offers A (x::l)) : offers A l :=
  fun y hy => ha y (List.mem_cons_of_mem _ hy)

theorem paid_distance (h : Word c l) (ha : offers A l)
    (hs : ∀ x ∈ l, x ∈ S) (hb : ∀ x ∈ S, x ≤ R) :
    distance l ≤ edgePaid S A c l+R := by
  induction l generalizing c with
  | nil => simp
  | cons x l ih =>
    have := ih h.next ha.tail (fun y hy => hs y (List.mem_cons_of_mem _ hy))
    have hx := hs x (by simp)
    rw [distance_cons]
    cases l with
    | nil => have := hb x hx;simp only [distance_nil];omega
    | cons y l => have := h.paid_cons ha hx;omega

theorem registered (h : Word c l) (ha : offers A l) (x : ℕ) :
    l.count x ≤ register A x c l+1 := by
  induction l generalizing c with
  | nil => simp
  | cons z l ih =>
    have := ih h.next ha.tail
    rw [register_cons]
    by_cases hz : z=x
    · subst z
      rw [List.count_cons_self]
      cases l with
      | nil => simp
      | cons y l => have := h.load_pos ha;omega
    rw [List.count_cons_of_ne hz]
    omega


theorem register_upper (h : Word c l) (hs : ∀ p ∈ A, P ≤ p) (x : ℕ) :
    2*P*((x-1)*register A x c l) ≤ A.card*(distance l+2*P*(x-1)) := by
  have hh := sum_le_sum (s:=A) (fun p hp => h.mark_charge x (hs p hp))
  rwa [←mul_sum,←mul_sum,sum_const,smul_eq_mul] at hh

theorem paid_upper (h : Word c l) (hs : ∀ p ∈ A, P ≤ p) (S : Finset ℕ) :
    2*P*edgePaid S A c l ≤ S.card*A.card*distance l+2*P*(A.card*∑ x ∈ S, (x-1)) := by
  have hh := sum_le_sum (s:=S) (fun x _ => h.register_upper hs x)
  rw [←mul_sum,←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,←mul_sum] at hh
  unfold edgePaid
  apply hh.trans
  exact le_of_eq (by ring)

end ZeroSpacing.Word

