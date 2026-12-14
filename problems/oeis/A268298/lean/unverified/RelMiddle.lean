import RelPair
open Finset OMA.S_oeis_a268298
namespace A268298

def tripleRel (X Y Z : ℕ) : Prop :=
  ∀ m : ℕ, 3^m ∣ X → 3^m ∣ Y → 3^m ∣ Z → 3^(m+1) ∣ X+Y+Z

def middleTest (p q J : ℕ) : Prop :=
  tripleRel (2*q*(q-1)*(p*q+1)) (p*(p-1)^2*(p-2)*(p*q+1)) (2*(p-1)*(q-1)*J)

lemma rel_middle_shift {p q t : ℕ} (hp : 5 ≤ p) (ho : Odd p) (hpt : p<t)
    (hl : 2*t<t*p+1-q) (hu : 2*(t*p+1-q)<5*t) :
    F (p-1) ((q-2)/t+1) * 2 = ↑((p-1)*(p-2):ℕ) := by
  have h : (q-2)/t=p-3 := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.sub_mul,mul_comm p];omega
    rw [add_mul,one_mul,Nat.sub_mul,mul_comm p];omega
  have he : Even (p-3) := by obtain ⟨u,hu⟩ := ho;exact ⟨u-1,by omega⟩
  rw [h,F,Nat.add_sub_cancel,he.neg_one_pow,one_mul,← show p-1-2=p-3 by omega,
    Nat.choose_symm (by omega : 2 ≤ p-1)]
  exact_mod_cast (show (p-1).choose 2*2=(p-1)*(p-2) by
    rw [show 2=1+1 by rfl,Nat.choose_succ_right_eq,Nat.choose_one_right,show p-1-1=p-2 by omega])

theorem rel_middle {p q t k : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p)
    (ht : t=3^(k+1)) (hpt : p<t) (htq : t<q)
    (hl : 2*t<t*p+1-q) (hu : 2*(t*p+1-q)<5*t) (he : a (3^k*(p*q))=1) :
    middleTest p q ((p*q+1)/t) := by
  let W := 2*(p-1)*(q-1)*(p*q+1)
  have h := semi_variable (k:=k) hp hq (by omega) (by omega) (by omega)
  rw [← ht,he,sub_self,G_F hp.one_lt (by nlinarith),G_F hq.one_lt (by omega),
    G_swap t,G_F (by omega : 1<t) (by nlinarith)] at h
  intro m hx hy hz
  refine rel_pair_sum (by omega : 0<t) (A:=F (t*q) p) (B:=F (t*p) q) (C:=-F (p*q) t)
    (u:=W) (v:=W) (w:=W) ?_ ?_ ?_ ?_ hx hy hz _ ht
  · have h1 := rel_pair_front hp.one_lt hq.pos ht (2*(q-1)*(p*q+1))
    rw [Nat.div_eq_of_lt (by omega : p-2<t),show F (q-1) (0+1)=1 by simp [F],one_mul] at h1
    convert! h1 using 1
    · unfold W;ring_nf
    push_cast;ring
  · have h2 := rel_pair_front hq.one_lt hp.pos ht (2*(p-1)*(p*q+1))
    have ha := rel_middle_shift hp5 (hp.odd_of_ne_two (by omega)) hpt hl hu
    convert! h2 using 1
    · unfold W;ring_nf
    push_cast at ha ⊢
    linear_combination (t:ℤ)*p*↑(p-1:ℕ)*((p:ℤ)*q+1)*ha
  · have h3 := rel_pair_rear (M:=p*q) ht (2*(p-1)*(q-1))
    convert! h3 using 1
    · unfold W;ring_nf
    push_cast;ring
  rw [← add_mul,← add_mul,← h,zero_mul]
