import GridLower
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R P : ℕ} {l u v w : List ℕ} {A S : Finset ℕ}

def shortLight (S : Finset ℕ) (m L : ℕ) :=
  ∀ {d : ℕ} {w : List ℕ}, Word d w → (∀ x ∈ w, x ∈ S) → distance w < m ∧ w.length+1 ≤ L

theorem max_once {L : ℕ} (h : Word c l) (hh : shortLight S m L)
    (hl : ∀ x ∈ l, x=R ∨ x ∈ S) (hr : m ≤ R) : l.count R ≤ 1 := by
  by_contra! hn
  obtain ⟨a,b,rfl,ha⟩ := stride_first (List.count_pos_iff.mp (by omega : 0<l.count R))
  rw [List.count_append,List.count_eq_zero_of_not_mem ha,List.count_cons_self] at hn
  obtain ⟨u,w,rfl,hu⟩ := stride_first (List.count_pos_iff.mp (by omega : 0<b.count R))
  have hd := (hh h.split.2.next.split.1 (by
    intro x hx
    exact (hl x (by simp [hx])).resolve_left (by rintro rfl;contradiction))).1
  have hw := h.split.2
  have ht : Word (c+10*distance a) ((R::u)++R::w) := hw
  have hp := Nat.le_of_dvd (ht.split.1.positive (by simp))
    (twice_odd hw.first_odd hw.between ht.split.1.even_size)
  rw [distance_cons] at hp
  omega

theorem top_multiplicity (h : Word c l) (hr : R ∈ A) (hh : smallOffsets A m l)
    (ha : ∀ x ∈ A, 2*A.card^2*m ≤ x) (hb : ∀ x ∈ A, x ≤ R) (hm : 0 < m) :
    l.count R+1 ≤ 10*A.card^2*m := by
  have hc := card_pos.mpr (show A.Nonempty from ⟨R,hr⟩)
  have hv : 0<A.card^2 := by positivity
  have hq : m ≤ 2*A.card^2*m := Nat.le_mul_of_pos_left _ (by positivity)
  have hd := h.tight20 hm hh (fun x hx => ⟨ha x hx,hb x hx⟩) hq le_rfl
  have hp := hq.trans (ha R hr)
  have he := h.stride_count (s:=2) (by
    intro x hx
    have h2 : ¬2 ∣ x := fun hd => absurd ((h.letter_info hx).2.of_dvd_left hd) (by decide)
    omega) R
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*R by omega)
  have ht : R ≤ A.card^2*m*R := Nat.le_mul_of_pos_left _ (by positivity)
  rw [mul_add, mul_one,show 2*R*(10*A.card^2*m)=20*(A.card^2*m*R) by ring]
  rw [show 2*A.card^2*m*R=2*(A.card^2*m*R) by ring] at hd
  omega

theorem light_cut {B : ℕ} (h : Word c l) (hl : ∀ x ∈ l, x ∈ S ∨ x ∈ A)
    (hb : ∀ {d u}, Word d u → (∀ x ∈ u, x ∈ S ∨ x ∈ A.erase R) → u.length+1 ≤ B) :
    l.length+1 ≤ (l.count R+1)*B := by
  apply h.divide_at (S:=S ∪ A) (fun x hx => mem_union.mpr (hl x hx))
  intro d w hw hs
  apply hb hw
  intro x hx
  obtain ⟨hne,hy⟩ := mem_erase.mp (hs x hx)
  exact (mem_union.mp hy).imp_right fun h => mem_erase.mpr ⟨hne,h⟩

end ZeroSpacing.Word

