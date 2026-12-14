import Peel
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def gapTime (b n i : ℕ) := i-previousAt (events b n) b i
def gapProd (b n : ℕ) := ∏ i ∈ events b n, gapTime b n i
def fast (b n s : ℕ) := (events b n).filter fun i => 2^s*(B b+1) < g i

theorem gapPos {b n i : ℕ} (hi : i ∈ events b n) : 0 < gapTime b n i :=
  Nat.sub_pos_of_lt (previousAt_bound _ (mem_events.mp hi).1.1).2

theorem gapProd_pos (b n : ℕ) : 0 < gapProd b n := prod_pos (fun _ hi => gapPos hi)

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem gap_window {i : ℕ} (hi : b < i) (hn : i ≤ n) : windowBound i (gapTime b n i) := by
  induction i,hi using Nat.le_induction with
  | base =>
    rw [gapTime,previousAt_base _ le_rfl,show b.succ-b=1 by omega]
    exact windowBound.self _
  | succ i hi ih =>
    specialize ih (by omega)
    rw [gapTime,previousAt.eq_2]
    split
    · rw [show i+1-i=1 by omega]; exact windowBound.self _
    · rename_i hh
      have hg : g i = 1 := by
        have := h.pos_g hi hn
        by_contra! hne
        have hv : 1 < g i := by omega
        exact hh ⟨hi,mem_events.mpr ⟨⟨hi,hn⟩,hv⟩,hv⟩
      have ha : a (i+1)+1 = a i := by have := h.advance hi hn; omega
      have hc : C (i+1) = C i := by unfold C X; omega
      intro q hq hd
      rw [hc] at hd
      have hv := ih q hq hd
      have hnd : ¬ q ∣ a (i+1)+1 := by
        rw [ha]
        intro hq'
        have hqd : q ∣ g i := Nat.dvd_gcd hq'
          ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hq' 10)).mpr hd)
        rw [hg] at hqd
        have := Nat.eq_one_of_dvd_one hqd
        omega
      rw [← ha,dec_mod hq hnd] at hv
      unfold gapTime at hv
      have := (previousAt_bound (events b n) (show b < i from hi)).2
      omega

theorem gap_control {i : ℕ} (hi : i ∈ events b n) :
    gapTime b n i ≤ g i ∧ gapTime b n i*g i ≤ C i := by
  obtain ⟨⟨hb,hn⟩,hg⟩ := mem_events.mp hi
  have hw := h.gap_window hb hn.le
  have hd := (jump_coords.mp (dvd_refl (g i))).2
  obtain ⟨q,hq⟩ := hd
  have hc : g i < C i := by
    have := Nat.le_of_dvd (by unfold X; omega : 0 < X i) (Nat.gcd_dvd_right (a i) _)
    change g i ≤ X i at this
    have := h.mid i hb hn
    unfold C; omega
  have hq' : 1 < q := by
    by_contra! hn'
    have := Nat.mul_le_mul_left (g i) hn'
    omega
  have hv := hw _ hg ⟨_,hq⟩
  have hv' := hw _ hq' ⟨_,hq.trans (mul_comm _ _)⟩
  refine ⟨by omega,?_⟩
  rw [hq,mul_comm (g i)]
  exact Nat.mul_le_mul_right _ (by omega)

theorem fast_jump {i s : ℕ} (hi : i ∈ fast b n s) :
    2^(2*s)*gapTime b n i < g i := by
  obtain ⟨hi,hg⟩ := mem_filter.mp hi
  obtain ⟨⟨hb,hn⟩,hp⟩ := mem_events.mp hi
  have hc : gapTime b n i*g i < (B b+1)^2 :=
    (h.gap_control hi).2.trans_lt ((h.candidate_cap hb hn.le).trans_lt
      (by rw [sq]; exact Nat.lt_succ_sqrt _))
  have hv := Nat.pow_lt_pow_left hg (by decide : 2 ≠ 0)
  rw [mul_pow,← pow_mul,mul_comm s 2] at hv
  apply Nat.lt_of_mul_lt_mul_right
  rw [mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_left hc (by positivity : 0 < (2:ℕ)^(2*s))).trans
    (hv.trans_eq (sq _))


theorem fast_product (s : ℕ) :
    2^(2*s*(fast b n s).card)*gapProd b n ≤ volume b n := by
  let p := fun i => 2^s*(B b+1) < g i
  have hv (i : ℕ) (hi : i ∈ events b n) :
      (if p i then 2^(2*s) else 1)*gapTime b n i ≤ g i := by
    split
    · rename_i hp
      exact (h.fast_jump (s:=s) (mem_filter.mpr ⟨hi,hp⟩)).le
    · rw [one_mul]; exact (h.gap_control hi).1
  have hh := prod_le_prod' hv
  rw [prod_mul_distrib,← prod_filter,prod_const,← pow_mul] at hh
  exact hh

theorem fast_log {k : ℕ} (hc : ¬(X n).Prime) (hk : K b n+1 ≤ 2^k) (s : ℕ) :
    Nat.log 2 (X b) < 10*max (fast b n s).card.sqrt 2+24+2*k+2*s := by
  let r := max (fast b n s).card.sqrt 2
  have h1 : 20 ≤ B b := by
    have := h.starts_after hc
    apply Nat.le_sqrt.mpr
    unfold N₂ at this
    unfold X; omega
  have hs : B b^2 ≤ 12*X b := by
    rw [sq]
    apply (Nat.sqrt_le _).trans
    have := h.pos
    unfold X; omega
  have h2 : n-(b+1) ≤ 2^k*B b :=
    (h.time_bound hc).trans (Nat.mul_le_mul_right _ hk)
  have h3 : kept (fast b n s) b n ≤ K b n*(2^s*(B b+1)) := by
    apply kept_cap h.lt
    intro i hi hn
    by_contra! hh
    exact hn (mem_filter.mpr ⟨hi,hh⟩)
  have ht : 2^k ≤ 2^(k+s) := Nat.pow_le_pow_right (by decide) (by omega)
  have hd : expense (fast b n s) b n ≤ 16*2^(k+s)*B b := by
    have hv := (Nat.mul_le_mul_right (B b) ht)
    have hu : K b n*(2^s*(B b+1)) ≤ 2^(k+s)*(2*B b) := by
      rw [pow_add,mul_assoc]
      exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
    have hr := Nat.le_mul_of_pos_left (B b) (show 0 < 2^k by positivity)
    unfold expense
    linarith only [h1,h2,h3,hu,hv,hr]
  have hx := (h.precise_drop (fast b n s)).trans_le (Nat.mul_le_mul_left _ hd)
  have hp : 0 < X b := by unfold X;omega
  apply log_from_power hp
  apply Nat.lt_of_mul_lt_mul_right
  calc
    X b * X b = (X b)^2 := (sq _).symm
    _ < (2^(5*(r+1)+1)*(16*2^(k+s)*B b))^2 := Nat.pow_lt_pow_left hx (by decide)
    _ = 2^((5*(r+1)+1)*2+(k+s)*2)*(16^2*(B b)^2) := by rw [pow_add _ _ ((k+s)*2),pow_mul _ _ 2,pow_mul _ (k+s) 2]; ring
    _ ≤ 2^((5*(r+1)+1)*2+(k+s)*2)*(16^2*(12*X b)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)
    _ ≤ 2^(10*r+24+2*k+2*s)*X b := by
      rw [show 10*r+24+2*k+2*s=(5*(r+1)+1)*2+(k+s)*2+12 by omega,pow_add _ _ 12]
      linarith only [Nat.zero_le (2^((5*(r+1)+1)*2+(k+s)*2)*X b)]

end Cycle
end ZeroSpacing
