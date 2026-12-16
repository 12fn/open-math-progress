import Counting
namespace A270706.Level
open Finset Real Filter Moment
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

open Grid

lemma agg_step {a b c d A B f F p : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hp : 7 ≤ p) (hf : 0 ≤ f)
    (h1 : d*p ≤ c*4) (h2 : (1+21/(5*p))^4*f ≤ F)
    (ha : |a-c| ≤ A+c*f) (he : 4 ≤ F ∨ |b-d| ≤ B+d*(3*f)) (hab : 0 ≤ a-b) :
    |a-b-(c-d)| ≤ A+B+(c-d)*F := by
  let t := d/c
  have ht : 0 ≤ t := by unfold t;positivity
  have eq : d = c*t := by
    by_cases hz : c = 0
    · have : d = 0 := by nlinarith
      rw [hz,this,zero_mul]
    · exact (mul_div_cancel₀ d hz).symm
  have htp : t*p ≤ 4 := by
    unfold t
    by_cases hz : c=0
    · simp [hz]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  have h := rel_factor hp ht htp hf h2
  have heq : 0 ≤ c-d := by nlinarith
  have h3 := abs_le.mp ha
  rcases he with he|he
  · have hl := mul_le_mul_of_nonneg_left (h.2 he) hc
    rw [mul_add,mul_one,←mul_assoc,mul_sub,mul_one,←eq] at hl
    apply abs_le.mpr
    constructor
    · nlinarith
    · linarith
  · have hl := mul_le_mul_of_nonneg_left h.1 hc
    rw [←mul_assoc,←mul_assoc,mul_add,mul_one,mul_left_comm c 3,←eq,mul_sub,mul_one,←eq] at hl
    rw [sub_sub_sub_comm]
    apply (abs_sub _ _).trans
    linarith

def inc5 (s : Finset ℕ) : Finset ℕ := insert 5 s

lemma adm5 {s : Finset ℕ} (hs : admissible s) : admissible (inc5 s) := by
  intro p hp
  rcases mem_insert.mp hp with rfl|h
  · decide
  exact hs _ h

lemma wa {B : ℕ} {s : Finset ℕ} (hw : Window B s) : admissible (inc5 s) :=
  adm5 fun p hp => ⟨(hw.2 p hp).1, le_trans (by decide) (hw.2 p hp).2.1⟩

lemma inc5_insert (p : ℕ) (s : Finset ℕ) :
    inc5 (insert p s) = insert p (inc5 s) := insert_comm ..


theorem preliminary (E : Finset ℕ) (X D : ℕ) (s : Finset ℕ) (B : ℕ) (hw : Window B s)
    (d : ℕ) (hd : 0 < d) (hD : d ≤ D) (h5 : d.Coprime 5) (hc : ∀ p ∈ s, d.Coprime p) :
    |C E X d (inc5 s) - M E X d (inc5 s)| ≤ charge E X (D*5) d (inc5 s) +
      M E X d (inc5 s) * rel (sizeW B s) (1+log ((D:ℝ)/d)) := by
  have hn : 1 ≤ (D:ℝ)/d := by
    rw [le_div_iff₀ (by positivity : (0:ℝ)<d),one_mul]
    exact_mod_cast hD
  induction s using Finset.induction_on_max generalizing B d with
  | empty =>
    exact (base5 (Nat.mul_le_mul_right 5 hD) h5 E X).trans
      (le_add_of_nonneg_right (mul_nonneg (M_nn (wa hw) E X d) (rel_nn ..)))
  | insert p s hmax ih =>
    have hne : p ∉ s := fun h => (lt_irrefl p) (hmax p h)
    obtain ⟨hp,hp7,hpb⟩ := hw.2 p (mem_insert_self ..)
    have hs : Window p s := ⟨hp7,fun q h => by
      obtain ⟨h1,hq,_⟩ := hw.2 q (mem_insert_of_mem h)
      exact ⟨h1,hq,(hmax q h).le⟩⟩
    have hco := hc p (mem_insert_self ..)
    have hcc : ∀ q ∈ s, d.Coprime q := fun q hq => hc q (mem_insert_of_mem hq)
    have hcp : ∀ q ∈ s, (d*p).Coprime q := by
      intro q hq
      exact Nat.coprime_mul_iff_left.mpr ⟨hcc q hq,
        (Nat.coprime_primes hp (hs.2 q hq).1).mpr (hmax q hq).ne'⟩
    have hc5 := Nat.coprime_mul_iff_left.mpr
      ⟨h5,(Nat.coprime_primes hp (show Nat.Prime 5 by decide)).mpr (by omega)⟩
    let N := (D:ℝ)/d
    let L := 1+log N
    let W := sizeW B (insert p s)
    let w := sizeW p s
    have h7 : (7:ℝ) ≤ p := by exact_mod_cast hp7
    have hp0 : (0:ℝ) < p := by linarith
    have hn0 : 0 < N := by unfold N; linarith
    have hl : 0 < L := by unfold L; linarith [Real.log_nonneg (show 1 ≤ N from hn)]
    have hw0 : 0 ≤ w := by unfold w; linarith [(size_bound hs).1,log_large hp7]
    have hrel := rel_grow hw0 h7 hl (size_step hw hs hne)
    have hprev := ih p hs d hd hD h5 hcc hn
    have hnot : p ∉ inc5 s := by simp [inc5,hne,show p ≠ 5 by omega]
    rw [inc5_insert,C_step hco,M_step hnot hco,charge_add hnot]
    refine agg_step (C_nn ..) (M_nn (wa hs) ..) (M_nn (wa hs) ..) (charge_nn ..) (charge_nn ..)
      h7 (rel_nn ..) (M_charge (wa hs) hco hp (by omega) E X) hrel hprev ?_ ?_
    · by_cases hshort : L ≤ 44*W
      · left
        have h1 : 1 ≤ 44*W/L := (le_div_iff₀ hl).mpr (by linarith)
        exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ h1)
      right
      have hlarge : 44*log p < L := by
        have hb := Real.log_le_log hp0 (show (p:ℝ) ≤ B by exact_mod_cast hpb)
        dsimp [W] at hshort
        linarith [(size_bound hw).1]
      have hxl : d*p ≤ D := by
        have hpN : (p:ℝ) ≤ N := by
          apply (Real.log_le_log_iff hp0 hn0).mp
          dsimp [L] at hlarge
          linarith [log_large hp7]
        unfold N at hpN
        rw [le_div_iff₀ (by positivity : (0:ℝ)<d),mul_comm] at hpN
        exact_mod_cast hpN
      have hn1 : 1 ≤ (D:ℝ)/(d*p:ℕ) := by
        rw [le_div_iff₀ (by positivity : (0:ℝ)<(d*p:ℕ)),one_mul]
        exact_mod_cast hxl
      have hj := ih p hs (d*p) (Nat.mul_pos hd hp.pos) hxl hc5 hcp hn1
      have el : 1+log ((D:ℝ)/(d*p:ℕ)) = L - log p := by
        rw [Nat.cast_mul,←div_div,Real.log_div hn0.ne' hp0.ne']
        exact (add_sub_assoc ..).symm
      rw [el] at hj
      exact hj.trans (by gcongr; exact M_nn (wa hs) ..; exact rel_shift (by linarith [log_large hp7]) hlarge)
    · rw [←C_step hco]
      exact C_nn ..


lemma prelim_small {N : ℝ} {B : ℕ} {s : Finset ℕ} (hw : Window B s)
    (h : (B:ℝ)^240 ≤ N) : rel (sizeW B s) (1+log N) ≤ 1/10^12 := by
  have hb := hw.1
  have hl := log_large hb
  have hlog := Real.log_le_log (by positivity : (0:ℝ)<(B:ℝ)^240) h
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have he : 44*sizeW B s/(1+log N) ≤ 1/2 :=
    (div_le_iff₀ (by linarith : (0:ℝ) < 1+log N)).mpr (by linarith [(size_bound hw).2])
  have hw0 : 0 ≤ sizeW B s := by linarith [(size_bound hw).1]
  have hn : 0 < 1+log N := by linarith
  unfold rel
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 44)
    (by norm_num : (0:ℝ) ≤ 4)).trans (by norm_num)

end
end A270706.Level
