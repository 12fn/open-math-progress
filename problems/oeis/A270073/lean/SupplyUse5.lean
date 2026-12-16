import SupplyParam5
namespace FourSquareRefinement.Window
open Finset Moment Boxes
variable {F : Type*} [Field F] {p K U V L M N q : ℕ} {i : F} {z w u v : ℤ × ℤ}

open Real

lemma margin (hl : 10^10≤L) {d : ℕ} (hd : d≤54) : 4*L^d<L^60 := by
  have hL : 0<L := by omega
  exact (Nat.mul_lt_mul_of_pos_right (show 4<L by omega) (by positivity : 0<L^d)).trans_le
    (by rw [← pow_succ'];exact Nat.pow_le_pow_right hL (by omega))

lemma pay (hl : 10^10≤L) (hp : p≤L^100) (hn : L^23≤N) :
    204*100000^4*p≤(L^40)^2*N := by
  have ht : 204*100000^4≤L^3 :=
    (by decide : 204*100000^4≤(10^10:ℕ)^3).trans (Nat.pow_le_pow_left hl 3)
  calc
    _ ≤ L^3*L^100 := Nat.mul_le_mul ht hp
    _ = (L^40)^2*L^23 := by rw [← pow_mul,← pow_add,← pow_add]
    _ ≤ _ := Nat.mul_le_mul_left _ hn

variable [Fact p.Prime]

lemma field_exists (p : ℕ) [Fact p.Prime] (hp : p%4=3) :
    ∃ i : GaloisField p 2, i^2= -1 := by
  classical
  let F := GaloisField p 2
  let : Fintype F := Fintype.ofFinite _
  have hc : Fintype.card F=p^2 := by rw [← Nat.card_eq_fintype_card];exact GaloisField.card _ _ (by decide)
  have h : IsSquare (-1:F) := FiniteField.isSquare_neg_one_iff.mpr (by rw [hc,sq,Nat.mul_mod,hp];decide)
  obtain ⟨i,hi⟩ := h
  exact ⟨i,by rw [sq];exact hi.symm⟩

theorem full_count (hp : p%4=3) (h₁ : p≤L^100) (h₂ : L^100≤2^100*p)
    (hl : 0<L) (he : 100≤log L) :
    4999*(L^40)^2≤10000*(outliers p (L^40)).card := by
  classical
  have ht := giant hl he
  have hh := power_room ht h₂
  have h₃ (d : ℕ) (hd : d≤54) := (margin ht hd).trans_le hh
  have h₄ : 2*(2*L^40*L^14)<p := by
    rw [mul_assoc 2 (L^40),← pow_add]
    have := h₃ 54 le_rfl
    change 2*(2*L^54)<p
    omega
  have h₅ : 80000*(L^14*L^25)≤L^40 := by
    rw [← pow_add,show 40=39+1 by decide,pow_succ' L 39]
    exact Nat.mul_le_mul_right _ (by omega)
  have h₆ : 2*(L^40)^2<(L^24)^4 := by
    rw [← pow_mul,← pow_mul]
    exact (Nat.mul_lt_mul_of_pos_right (show 2<L by omega) (by positivity : 0<L^80)).trans_le
      (by rw [← pow_succ']; exact Nat.pow_le_pow_right hl (by decide))
  obtain ⟨A,ha,hq⟩ := make_supply (L:=L) (by omega) he
  obtain ⟨i,hi⟩ := field_exists p hp
  let : Fintype (GaloisField p 2) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField p 2)=p^2 := by
    rw [← Nat.card_eq_fintype_card];exact GaloisField.card _ _ (by decide)
  have h₇ := Nat.le_self_pow (by decide : 23≠0) L
  have h₈ := h₃ 1 (by decide)
  rw [pow_one] at h₈
  exact many hc hp (by omega) hi (by have := h₃ 14 (by decide);omega)
    (by have := h₃ 40 (by decide);omega) h₄ (by have := h₃ 25 (by decide);omega)
    (by rw [← pow_mul];exact h₁) (by positivity) (by have := Nat.le_self_pow (by decide : 24≠0) L;omega)
    h₆ A hq (by omega) (pay ht h₁ ha) (inner_sub _ _ _) (inner_size h₅) (fun _ hz => inner_mem hz)

end FourSquareRefinement.Window
