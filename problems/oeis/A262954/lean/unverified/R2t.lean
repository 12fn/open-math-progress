import R2s
open OMA.S_oeis_a262954
namespace A262954

namespace Moment
open Finset Wave Local
open scoped ComplexConjugate
noncomputable section

theorem rect (s d : ℕ) {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ k ∈ range (s*d), f k = ∑ u ∈ range s, ∑ j ∈ range d, f (u+s*j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib]
    simp_rw [add_comm (s*d)]

theorem mass_congr {q n m : ℕ} (hm : n ≡ m [MOD q]) (H : ℕ) :
    mass H q n = mass H q m := by
  unfold mass
  apply sum_congr rfl
  intro x _
  rw [Arc.trace,Arc.trace,ram_congr (Nat.ModEq.refl _) ((hm.mul_left _).add_right _)]

theorem ram_progress {q s : ℕ} (ho : q%2=1) (hs : ¬q ∣ s) (u t : ℕ) :
    ∑ j ∈ range q, ram q t (8*(u+s*j)+1) = 0 := by
  unfold ram
  rw [sum_comm]
  apply sum_eq_zero
  intro a ha
  have hc : q.Coprime (a*8) :=
    (mem_red.mp ha).2.mul_right
      ((show q.Coprime 2 from (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm).pow_right 3)
  have hd : ¬q ∣ a*8*s := fun h => hs (hc.dvd_of_dvd_mul_left h)
  have he (j : ℕ) : chord q a t (8*(u+s*j)+1) =
      chord q a t (8*u+1)*conj (psi q (j*(a*8*s))) := by
    rw [chord,chord,show a*(8*(u+s*j)+1)=a*(8*u+1)+j*(a*8*s) by ring,
      psi_add,map_mul]
    ring
  simp_rw [he]
  rw [← mul_sum,← map_sum,psi_ortho (by omega),if_neg hd,map_zero,mul_zero]

theorem mass_progress {q s : ℕ} (_hq : 0 < q) (hs : ¬q ∣ s) (u H : ℕ) :
    ∑ j ∈ range q, mass H q (u+s*j) = 0 := by
  by_cases ho : q%2=1
  · simp_rw [mass_eq,traceR]
    rw [← mul_sum,← Complex.re_sum,sum_comm]
    simp_rw [ram_progress ho hs u]
    simp
  · simp [mass_eq,Arc.kernelL,Arc.char2,ho]


variable {α : Type} [DecidableEq α]

def term (I : Finset α) (H : ℕ) (q : α → ℕ) (n : ℕ) := ∏ i ∈ I, mass H (q i) n

def paired (I : Finset α) (q : α → ℕ) := ∀ i ∈ I, q i ∣ ∏ j ∈ I.erase i, q j

omit [DecidableEq α] in
theorem term_congr {I : Finset α} {q : α → ℕ} {n m : ℕ} (he : n ≡ m [MOD I.prod q])
    (H : ℕ) : term I H q n = term I H q m :=
  prod_congr rfl fun _ hi => mass_congr (he.of_dvd (dvd_prod_of_mem q hi)) _

theorem term_zero {I : Finset α} {q : α → ℕ} (hq : ∀ i ∈ I, 0 < q i)
    (hn : ¬paired I q) (H : ℕ) :
    ∑ n ∈ range (I.prod q), term I H q n = 0 := by
  unfold paired at hn
  push Not at hn
  obtain ⟨i,hi,hd⟩ := hn
  let s := (I.erase i).prod q
  rw [← prod_erase_mul _ _ hi,rect]
  apply sum_eq_zero
  intro u _
  have he (j : ℕ) :
      term I H q (u+s*j) = term (I.erase i) H q u * mass H (q i) (u+s*j) := by
    have h : u+s*j ≡ u [MOD s] := by rw [Nat.ModEq,Nat.add_mul_mod_self_left]
    rw [term,← prod_erase_mul _ _ hi]
    exact congrArg (· * mass H (q i) (u+s*j)) (term_congr (I:=I.erase i) (q:=q) h H)
  change ∑ j ∈ range (q i), term I H q (u+s*j) = 0
  simp_rw [he]
  rw [← mul_sum,mass_progress (hq i hi) hd,mul_zero]

theorem term_segment {I : Finset α} {q : α → ℕ} (hq : ∀ i ∈ I, 0 < q i)
    (hn : ¬paired I q) (H N : ℕ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ n, term I H q n ≤ B) :
    ∑ n ∈ range N, term I H q n ≤ (↑(I.prod q):ℝ)*B := by
  let P := I.prod q
  have hp : 0 < P := prod_pos hq
  conv_lhs => rw [← Nat.div_add_mod N P,sum_range_add,rect]
  have he (u j : ℕ) : term I H q (u+P*j) = term I H q u :=
    term_congr (show u+P*j ≡ u [MOD P] by rw [Nat.ModEq,Nat.add_mul_mod_self_left]) _
  simp_rw [he]
  rw [sum_comm,sum_eq_zero (f:=fun _ => ∑ u ∈ range P, term I H q u)
    (fun _ _ => term_zero hq hn _),zero_add]
  apply le_trans (sum_le_sum (g:=fun _ => B) (fun i _ => h _))
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt N hp).le) hb


theorem half {R : ℕ} (hR : 0 < R) (h : ∀ p : ℕ, p.Prime → p ∣ R → p^2 ∣ R) :
    ∃ s : ℕ, 0 < s ∧ s^2 ≤ R ∧ R ∣ s^3 := by
  induction R using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    by_cases hk : k=0
    · exact ⟨1,by simp [hk]⟩
    have h₂ := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
      (h p hp (dvd_pow_self _ hk))
    refine ⟨p^(k/2),pow_pos hp.pos _,?_,?_⟩
    · rw [← pow_mul]
      exact Nat.pow_le_pow_right hp.pos (by omega)
    · rw [← pow_mul]
      exact pow_dvd_pow _ (by omega)
  | coprime a b ha hb hc ih ih' =>
    obtain ⟨u,hu,he,hd⟩ := ih (by omega) (fun p hp h₁ =>
      ((hc.of_dvd_left h₁).pow_left _).dvd_of_dvd_mul_right
        (h p hp (dvd_mul_of_dvd_left h₁ _)))
    obtain ⟨v,hv,hf,hg⟩ := ih' (by omega) (fun p hp h₁ =>
      ((hc.symm.of_dvd_left h₁).pow_left _).dvd_of_dvd_mul_left
        (h p hp (dvd_mul_of_dvd_right h₁ _)))
    exact ⟨u*v,Nat.mul_pos hu hv,by rw [mul_pow]; exact Nat.mul_le_mul he hf,
      by rw [mul_pow]; exact mul_dvd_mul hd hg⟩

theorem paired_cover {I : Finset α} {q : α → ℕ} {B r : ℕ}
    (hk : I.card = 2*r) (hq : ∀ i ∈ I, 0 < q i)
    (hb : ∀ i ∈ I, height (q i) ≤ B) (hm : paired I q) :
    ∃ s ∈ Icc 1 (B^r), ∀ i ∈ I, q i ∣ s^12 := by
  let g (i : α) := height (q i)
  have hg : 0 < I.prod g := prod_pos fun i hi => (height_spec (hq i hi)).1
  have hh : ∀ p : ℕ, p.Prime → p ∣ I.prod g → p^2 ∣ I.prod g := by
    intro p hp hd
    obtain ⟨i,hi,he⟩ := (hp.prime.dvd_finsetProd_iff g).mp hd
    have h₁ := height_prime hp (hq i hi) he
    obtain ⟨j,hj,h₂⟩ := (hp.prime.dvd_finsetProd_iff q).mp (h₁.trans (hm i hi))
    have h₃ : p ∣ g j := hp.dvd_of_dvd_pow
      (h₂.trans (height_spec (hq j (mem_of_mem_erase hj))).2)
    rw [sq,← prod_erase_mul _ g hi]
    exact mul_dvd_mul (h₃.trans (dvd_prod_of_mem _ hj)) he
  obtain ⟨s,hs,hs',hd⟩ := half hg hh
  have hlt : I.prod g ≤ (B^r)^2 := by
    apply (prod_le_prod' hb).trans
    rw [prod_const,hk,mul_comm 2,pow_mul]
  have hs'' : s ≤ B^r := by
    by_contra! h
    exact (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)).not_ge (hs'.trans hlt)
  refine ⟨s,mem_Icc.mpr ⟨hs,hs''⟩,fun i hi => ?_⟩
  rw [show 12=3*4 by decide,pow_mul]
  exact (height_spec (hq i hi)).2.trans (pow_dvd_pow_of_dvd ((dvd_prod_of_mem g hi).trans hd) _)

end
end Moment
end A262954
