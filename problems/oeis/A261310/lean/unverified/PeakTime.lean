import SumWait
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

namespace Word
variable {c : ℕ} {l : List ℕ}

theorem peak_once (h : Word c l) (hp : 1<p) (hq : p<q) (hr : q<r) (h3 : 2*p+q < r)
    (hl : ∀ x ∈ l, x ≠ r → pairLetters p q x) : l.count r ≤ 1 := by
  by_contra! hh
  obtain ⟨a,b,rfl,ha⟩ := stride_first (List.count_pos_iff.mp (by omega : 0<l.count r))
  rw [List.count_append,List.count_eq_zero_of_not_mem ha,List.count_cons_self] at hh
  obtain ⟨u,d,rfl,hu⟩ := stride_first (List.count_pos_iff.mp (by omega : 0<b.count r))
  have := h.split.2.peak_forms hp hq hr
    (fun x hx => hl x (by simp [hx]) (by rintro rfl;contradiction))
  omega

theorem wait_peaks (h : Word c l) (hq : p<q) (hr : q<r)
    (hl : ∀ x ∈ l, x ≠ r → pairLetters p q x) :
    waitSum l ≤ l.length*q + l.count r*(r-q) := by
  induction l generalizing c with
  | nil => simp
  | cons x l ih =>
    specialize ih h.next (fun y hy => hl y (by simp [hy]))
    have hx := Nat.minFac_le_of_dvd h.first (dvd_refl x)
    rw [waitSum_cons,List.length_cons,Nat.succ_mul]
    by_cases he : x=r
    · subst x
      rw [List.count_cons_self,Nat.succ_mul]
      omega
    have hh := hl x (by simp) he
    unfold pairLetters at hh
    rw [List.count_cons_of_ne he]
    omega

theorem peak_total (h : Word c l) (hq : p<q) (hr : q<r)
    (hl : ∀ x ∈ l, x ≠ r → pairLetters p q x) (hc : l.count r ≤ k) :
    waitSum l ≤ ((k+1)*4-1)*q + k*(r-q) := by
  have he : ∀ x ∈ l, x ∈ ({p,q,r}:Finset ℕ) := by
    intro x hx
    by_cases hh : x=r
    · simp [hh]
    have := hl x hx hh
    simp [pairLetters] at this ⊢
    tauto
  have hb : ∀ {d u}, Word d u → (∀ x ∈ u, x ∈ ({p,q,r}:Finset ℕ).erase r) → u.length+1 ≤ 4 := by
    intro d u hu ha
    have h3 := hu.size {p,q} (by
      intro x hx
      obtain ⟨hne,hx'⟩ := mem_erase.mp (ha x hx)
      simp at hx' ⊢
      tauto)
    rw [card_pair hq.ne,show bound 2=3 by decide] at h3
    omega
  have hm := h.divide_at he hb
  exact (h.wait_peaks hq hr hl).trans (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
    (Nat.mul_le_mul_right _ hc))
end Word
end ZeroSpacing
