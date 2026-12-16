import Change
namespace A270706
open Finset
noncomputable section

lemma wave_trunc {P D n : ℕ} {m : ℤ} (hp : 0 < P) (hm : 0 ≤ m)
    (hc : m ≡ shift n (selector n P) [ZMOD (P:ℤ)]) :
    divisorWave P D m = truncSum D m.toNat := by
  have h (u : ℕ) (hu : (u:ℤ) ∣ m) : u.Coprime P := by
    apply Nat.coprime_of_dvd
    intro p hpr hpu hpp
    apply selector_unit hp hpr hpp (n := n)
    exact (hc.of_dvd (Int.natCast_dvd_natCast.mpr hpp)).dvd_iff.mp
      (dvd_trans (Int.natCast_dvd_natCast.mpr hpu) hu)
  unfold divisorWave denoms truncSum
  rw [sum_filter]
  refine sum_congr rfl fun d _ => ?_
  simp only [show d ∣ m.toNat ↔ (d:ℤ) ∣ m by rw [←Int.natCast_dvd_natCast,Int.toNat_of_nonneg hm]]
  by_cases hd : (d:ℤ) ∣ m
  · simp [h d hd,hd]
  · simp [hd]

lemma term_shift {M P : ℕ} (h : P = 8*M) (n j A x : ℕ) :
    term P A (8*n+1) j x = shift (n+M*j) (A+P*x:ℕ) := by
  unfold term G shift
  rw [h]
  push_cast
  ring

lemma term_visible {M n P j A x : ℕ} (h : P = 8*M) (hp : 0 < P)
    (ha : 0 < A) (he : (A:ℤ) ≡ selector n P [ZMOD (P:ℤ)])
    (hg : G (A+P*x) < cutoff (n+M*j))
    (hv : divisorWave P (cutoff (n+M*j)) (term P A (8*n+1) j x) ≠ 0) :
    visible (n+M*j) (A+P*x) := by
  have hm : 0 ≤ shift (n+M*j) (A+P*x:ℕ) := by
    have h1 := Nat.sqrt_le_self (8*(n+M*j)+1)
    unfold cutoff at hg
    have h2 : G (A+P*x) < 8*(n+M*j)+1 := hg.trans_le h1
    unfold G at h2
    unfold shift
    apply sub_nonneg.mpr
    exact_mod_cast h2.le
  have hc : shift (n+M*j) (A+P*x:ℕ) ≡ shift n (selector n P) [ZMOD (P:ℤ)] := by
    have h1 : ((A+P*x:ℕ):ℤ) ≡ selector n P [ZMOD (P:ℤ)] := by
      apply Int.ModEq.trans _ he
      apply Int.modEq_of_dvd
      exact ⟨-(x:ℤ),by push_cast; ring⟩
    apply Int.ModEq.trans _ (shift_congr h1)
    apply Int.modEq_of_dvd
    exact ⟨-(j:ℤ),by unfold shift; rw [h]; push_cast; ring⟩
  rw [term_shift h,wave_trunc hp hm hc] at hv
  exact ⟨by omega,hg,hv⟩


def startX (P X A b : ℕ) := A+P*(b*X)

lemma startX_congr {P X A b : ℕ} : (startX P X A b:ℤ) ≡ (A:ℤ) [ZMOD (P:ℤ)] := by
  apply Int.modEq_of_dvd
  exact ⟨-((b:ℤ)*X),by unfold startX; push_cast; ring⟩

lemma startX_lt {P X A b c i j : ℕ} (hp : 0 < P) (h : b < c) (hi : i < X) :
    startX P X A b + P*i < startX P X A c + P*j := by
  have he := Nat.mul_le_mul_right X h
  rw [Nat.succ_mul] at he
  have : b*X+i < c*X+j := by omega
  unfold startX
  simpa only [Nat.mul_add,add_assoc] using
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left this hp) A

lemma blank_block {M n P j A X : ℕ} (h : P = 8*M) (hp : 0 < P)
    (ha : 0 < A) (ham : A ≤ P)
    (he : (A:ℤ) ≡ selector n P [ZMOD (P:ℤ)])
    (hg : G (P*(3*X+1)) < cutoff n) (hf : ¬ DoubleRep (n+M*j)) :
    ∃ b ∈ range 3, ∀ x ∈ range X,
      divisorWave P (cutoff (n+M*j)) (term P (startX P X A b) (8*n+1) j x) = 0 := by
  by_contra! hx
  classical
  choose! f hfx hfv using hx
  let g := fun b => startX P X A b + P*f b
  have hs (b) (hb : b ∈ range 3) : visible (n+M*j) (g b) := by
    apply term_visible h hp (by unfold startX; positivity)
      (startX_congr.trans he) _ (hfv b hb)
    have h1 : b*X+f b ≤ 3*X := by
      have h2 := Nat.mul_le_mul_right X (mem_range.mp hb)
      rw [Nat.succ_mul] at h2
      have h3 := mem_range.mp (hfx b hb)
      omega
    have h2 : startX P X A b + P*f b ≤ P*(3*X+1) := by
      unfold startX
      rw [add_assoc,←Nat.mul_add,Nat.mul_add P (3*X),Nat.mul_one,add_comm (P*(3*X))]
      exact Nat.add_le_add ham (Nat.mul_le_mul_left P h1)
    exact (G_mono h2).trans_lt (hg.trans_le (Nat.sqrt_le_sqrt (by nlinarith)))
  have hi : Set.InjOn g (range 3) := by
    intro b hb c hc heq
    rcases lt_trichotomy b c with hlt|heq'|hgt
    · exact False.elim ((startX_lt hp hlt (mem_range.mp (hfx b hb))).ne heq)
    · exact heq'
    · exact False.elim ((startX_lt hp hgt (mem_range.mp (hfx c hc))).ne heq.symm)
  have h3 := visible_bound hf ((range 3).image g) (by
    intro i hi; obtain ⟨b,hb,rfl⟩ := mem_image.mp hi; exact hs b hb)
  rw [card_image_of_injOn hi,card_range] at h3
  omega


lemma cutoff_progression {n M D H N j : ℕ} (hD : cutoff n = D) (hh : 1 ≤ H)
    (hm : 8*M*N ≤ H*D) (hj : j ≤ N) :
    D ≤ cutoff (n+M*j) ∧ cutoff (n+M*j) ≤ D+H := by
  constructor
  · rw [←hD]
    exact Nat.sqrt_le_sqrt (by nlinarith)
  · have hs : 8*n+1 < (D+1)*(D+1) := by rw [←hD]; exact Nat.lt_succ_sqrt _
    apply Nat.le_of_lt_succ
    rw [cutoff,Nat.sqrt_lt]
    nlinarith [Nat.mul_le_mul_left (8*M) hj]

theorem few_failures {n M D H N R X T P : ℕ} {U w δ : ℝ} {E : Finset ℕ}
    (hP : P = 8*M) (hp : 0 < P) (hw : 0 < w)
    (hr : ∀ {D X A Y N : ℕ} {E : Finset ℕ}, T ≤ D → T ≤ N → 0 < N → 0 < X →
      D^2 ≤ R*N → U*(1+Real.log D) ≤ X → E ⊆ Icc 1 N →
      ‖block P D X A Y E‖ ≤ E.card*(X:ℝ)*w/2 → (E.card:ℝ) ≤ δ*N)
    (hD : cutoff n = D) (hd : 0 < D) (hT : T ≤ D)
    (hN : D ≤ N) (hR : D^2 ≤ R*N) (hh : 1 ≤ H) (hm : P*N ≤ H*D)
    (hb : 6*(H:ℝ) ≤ δ*w*D) (hx : 0 < X) (hu : U*(1+Real.log D) ≤ X)
    (hg : G (P*(3*X+1)) < D)
    (hE : E ⊆ Icc 1 N) (hf : ∀ j ∈ E, ¬ DoubleRep (n+M*j)) :
    (E.card:ℝ) ≤ 3*(δ*N) := by
  classical
  obtain ⟨A,ha,ham,he⟩ := positive_lift (selector n P) hp
  let F := fun b => E.filter fun j => ∀ x ∈ range X,
    divisorWave P (cutoff (n+M*j)) (term P (startX P X A b) (8*n+1) j x) = 0
  have hs : E ⊆ (range 3).biUnion F := by
    intro j hj
    obtain ⟨b,hb',hz⟩ := blank_block hP hp ha ham he (hg.trans_eq hD.symm) (hf j hj)
    exact mem_biUnion.mpr ⟨b,hb',mem_filter.mpr ⟨hj,hz⟩⟩
  have h1 (b : ℕ) : ((F b).card:ℝ) ≤ δ*N := by
    have hsub : F b ⊆ Icc 1 N := (filter_subset _ _).trans hE
    apply deduce_rare (T := fun j => cutoff (n+M*j)) (P := P)
      (A := startX P X A b) (Y := 8*n+1) hw hsub hd hN hx _
      (fun j hj => (mem_filter.mp hj).2) hb
    · exact hr hT (hT.trans hN) (hd.trans_le hN) hx hR hu hsub
    · intro j hj
      exact cutoff_progression hD hh (by rwa [←hP]) (mem_Icc.mp (hsub hj)).2
  calc
    _ ≤ ∑ b ∈ range 3, ((F b).card:ℝ) := by
      exact_mod_cast (card_le_card hs).trans card_biUnion_le
    _ ≤ ∑ _b ∈ range 3, δ*N := sum_le_sum (fun b _ => h1 b)
    _ = _ := by simp

end
end A270706
