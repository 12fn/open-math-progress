import HighParam5
namespace FourSquareRefinement.High
open Finset Real Window
variable {p q L M N : ℕ}
lemma margin (hl : 10^7≤L) {d : ℕ} (hd : d≤131) : 4*L^d<L^144 := by
  have hL : 0<L := by omega
  exact (Nat.mul_lt_mul_of_pos_right (show 4<L by omega) (by positivity : 0<L^d)).trans_le
    (by rw [← pow_succ'];exact Nat.pow_le_pow_right hL (by omega))


lemma pay (hl : 10^7≤L) (hp : 100^256*p≤L^256) (hn : L^123≤N) :
    (10000+32^64)*100000^64*p≤(L^68)^2*N := by
  have ht : (10000+32^64)*100000^64≤(100:ℕ)^256 := by decide
  have hL : 0<L := by omega
  calc
    _ ≤ 100^256*p := Nat.mul_le_mul_right _ ht
    _ ≤ L^256 := hp
    _ ≤ (L^68)^2*L^123 := by rw [← pow_mul,← pow_add];exact Nat.pow_le_pow_right hL (by decide)
    _ ≤ _ := Nat.mul_le_mul_left _ hn

variable [Fact p.Prime]
theorem full_count (hp : p%4=3) (h₁ : 100^256*p≤L^256) (h₂ : L^256≤200^256*p)
    (hl : 0<L) (he : 30≤log L) :
    4999*(L^68)^2≤10000*(outliers p (L^68)).card := by
  classical
  have ht := giant hl he
  have hh := power_room ht h₂
  have h₃ (d : ℕ) (hd : d≤131) := (margin ht hd).trans_le hh
  have h₄ : 2*(2*L^68*L^63)<p := by
    rw [mul_assoc 2 (L^68),← pow_add]
    have := h₃ 131 le_rfl
    change 2*(2*L^131)<p
    omega
  have h₅ : 80000*(L^63*L^4)≤L^68 := by
    rw [← pow_add,show 68=67+1 by decide,pow_succ' L 67]
    exact Nat.mul_le_mul_right _ (by omega)
  have h₆ : 2*(L^68)^2<(L^124)^4 := by
    rw [← pow_mul,← pow_mul]
    exact (Nat.mul_lt_mul_of_pos_right (show 2<L by omega) (by positivity : 0<L^136)).trans_le
      (by rw [← pow_succ']; exact Nat.pow_le_pow_right hl (by decide))
  obtain ⟨A,ha,hq⟩ := make_supply (L:=L) (by omega) he
  obtain ⟨i,hi⟩ := field_exists p hp
  let : Fintype (GaloisField p 2) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField p 2)=p^2 := by
    rw [← Nat.card_eq_fintype_card];exact GaloisField.card _ _ (by decide)
  have h₇ := Nat.le_self_pow (by decide : 123≠0) L
  have h₈ := h₃ 1 (by decide)
  rw [pow_one] at h₈
  exact many hc hp (by omega) hi (by have := h₃ 63 (by decide);omega)
    (by have := h₃ 68 (by decide);omega) h₄ (by have := h₃ 4 (by decide);omega)
    (by rw [← pow_mul];exact le_trans (Nat.le_mul_of_pos_left _ (by positivity)) h₁) (by positivity) (by have := Nat.le_self_pow (by decide : 124≠0) L;omega)
    h₆ A hq (by omega) (pay ht h₁ ha) (inner_sub _ _ _) (inner_size h₅) (fun _ hz => inner_mem hz)


end FourSquareRefinement.High
