import RateSpacing
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R : ℕ} {l u v w : List ℕ} {S : Finset ℕ}

theorem stride_sum (hl : ∀ x ∈ l, x ∈ S) : distance l = ∑ x ∈ S, (x-1)*l.count x := by
  induction l with
  | nil => simp
  | cons r l ih =>
    have hr := hl r (by simp)
    have he (x : ℕ) : (x-1)*(r::l).count x=(x-1)*l.count x + if r=x then r-1 else 0 := by
      by_cases hx : r=x
      · subst x; simp [Nat.mul_succ]
      simp [List.count_cons_of_ne hx,hx]
    rw [distance_cons,ih (fun x hx => hl x (by simp [hx]))]
    simp_rw [he]
    rw [sum_add_distrib,add_comm]
    simp [hr]

theorem stride_charge (h : Word c l) (hh : ∀ x ∈ l, s ∣ x-1) (r : ℕ) :
    s*((r-1)*l.count r) ≤ distance l+s*(r-1) := by
  have hv := h.stride_count hh r
  cases he : l.count r with
  | zero => simp
  | succ k =>
    rw [he,Nat.mul_succ] at hv
    rw [Nat.mul_succ,mul_add]
    apply Nat.add_le_add_right
    rw [←mul_assoc]
    apply (Nat.mul_le_mul_right k (Nat.mul_le_mul_left s (Nat.sub_le r 1))).trans
    omega

theorem stride_mass (h : Word c l) (hh : ∀ x ∈ l, s ∣ x-1)
    (hl : ∀ x ∈ l, x ∈ S) :
    s*distance l ≤ S.card*distance l+s*∑ x ∈ S, (x-1) := by
  have hv := sum_le_sum (s:=S) (fun x _ => h.stride_charge hh x)
  rw [←mul_sum,←stride_sum hl,sum_add_distrib,sum_const,smul_eq_mul,←mul_sum] at hv
  exact hv

theorem stride_max (h : Word c l) (hh : ∀ x ∈ l, s ∣ x-1)
    (hl : ∀ x ∈ l, x ∈ S) (hs : 2*S.card ≤ s) (hp : 0<s) (hr : 0<R)
    (hb : ∀ x ∈ S, x ≤ R) :
    distance l < s*R ∧ l.count R ≤ 1 := by
  have hv := h.stride_mass hh hl
  have hu : ∑ x ∈ S, (x-1) ≤ S.card*(R-1) := by
    simpa using sum_le_sum (s:=S) (fun x hx => Nat.sub_le_sub_right (hb x hx) 1)
  have hh' : distance l ≤ s*(R-1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<s-S.card by omega)
    rw [Nat.sub_mul]
    have hv' := Nat.mul_le_mul_left s
      (hu.trans (Nat.mul_le_mul_right (R-1) (show S.card ≤ s-S.card by omega)))
    rw [mul_left_comm] at hv'
    omega
  have hd := hh'.trans_lt (Nat.mul_lt_mul_of_pos_left (show R-1<R by omega) hp)
  refine ⟨hd,?_⟩
  by_contra! hn
  have := (Nat.mul_le_mul_left (s*R) (show 2 ≤ l.count R by omega)).trans (h.stride_count hh R)
  omega

theorem stride_len (h : Word c l) (hh : ∀ x ∈ S, s ∣ x-1)
    (hl : ∀ x ∈ l, x ∈ S) (hs : 2*S.card ≤ s) (hp : 0<s)
    (hb : ∀ x ∈ S, 0<x) :
    l.length+1 ≤ 2^S.card := by
  induction S using Finset.strongInductionOn generalizing c l with
  | _ S ih =>
    by_cases he : S.Nonempty
    · let R := S.max' he
      have hr : R ∈ S := max'_mem _ _
      have hcard := card_erase_of_mem hr
      have hlen := h.stride_max (fun x hx => hh x (hl x hx)) hl hs hp (hb R hr) (fun x hx => le_max' S x hx)
      have hc : (S.erase R).card+1=S.card := by have := card_pos.mpr he;omega
      rw [←hc,pow_succ']
      have hm : ∀ {d u}, Word d u → (∀ x ∈ u, x ∈ S.erase R) →
          u.length+1 ≤ 2^(S.erase R).card := by
        intro d u hw hu
        apply ih (S.erase R) (erase_ssubset hr) hw _ hu (by omega) hp
          (fun x hx => hb x (mem_erase.mp hx).2)
        intro x hx
        exact hh x (mem_erase.mp hx).2
      exact (h.divide_at hl hm).trans (Nat.mul_le_mul_right _ (by omega))
    have : l=[] := by
      by_contra hn
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil l hn
      exact he ⟨_,hl x hx⟩
    simp [this,Nat.one_le_pow]

end ZeroSpacing.Word

