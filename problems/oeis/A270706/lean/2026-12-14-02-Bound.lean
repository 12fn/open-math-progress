import Power

namespace A270706
open Finset Real

theorem relative_sieve (n X : ℕ) (s : Finset ℕ) (B : ℕ) (hw : Window B s)
    (M a : ℕ) (hM : 0 < M) (hX : M ≤ X) (hc : ∀ p ∈ s, M.Coprime p) :
    |((survivors n X s M a).card : ℝ) - (X:ℝ)/M * density n s| ≤
      (X:ℝ)/M * density n s * err (weight B s) (1+log ((X:ℝ)/M)) := by
  have hn : 1 ≤ (X:ℝ)/M := by
    rw [le_div_iff₀ (by positivity : (0:ℝ)<M),one_mul]
    exact_mod_cast hX
  induction s using Finset.induction_on_max generalizing B M a with
  | empty =>
    have hh : 1 ≤ weight B ∅ := by linarith [(weight_bounds hw).1,log_large hw.1]
    rw [show density n ∅ = 1 by simp [density],mul_one]
    exact (empty_estimate n X M a hM).trans (err_base hh hn)
  | insert p s hmax ih =>
    have hne : p ∉ s := fun h => (lt_irrefl p) (hmax p h)
    obtain ⟨hp,hp7,hpb⟩ := hw.2 p (mem_insert_self ..)
    have hs : Window p s := ⟨hp7,fun q h => by
      obtain ⟨hp,hq,_⟩ := hw.2 q (mem_insert_of_mem h)
      exact ⟨hp,hq,(hmax q h).le⟩⟩
    have hco := hc p (mem_insert_self ..)
    have hcc : ∀ q ∈ s, M.Coprime q := fun q hq => hc q (mem_insert_of_mem hq)
    have hcp : ∀ q ∈ s, (M*p).Coprime q := by
      intro q hq
      exact Nat.coprime_mul_iff_left.mpr ⟨hcc q hq,
        (Nat.coprime_primes hp (hs.2 q hq).1).mpr (hmax q hq).ne'⟩
    let N := (X:ℝ)/M
    let L := 1+log N
    let W := weight B (insert p s)
    let w := weight p s
    let T := N*density n s
    let t := ((rootsAt n p).card:ℝ)/p
    have h7 : (7:ℝ) ≤ p := by exact_mod_cast hp7
    have hp0 : (0:ℝ) < p := by linarith
    have ht : 0 ≤ t := by unfold t; positivity
    have htp : t*p ≤ 4 := by
      unfold t
      rw [div_mul_cancel₀ _ hp0.ne']
      exact_mod_cast roots_bound hp (by omega)
    have ht1 : 0 ≤ 1-t := by nlinarith
    have hn0 : 0 < N := by unfold N; linarith
    have hT : 0 ≤ T := by
      refine mul_nonneg hn0.le (density_pos (s := s) ?_ n).le
      intro q hq
      exact ⟨(hs.2 q hq).1,le_trans (by decide) (hs.2 q hq).2.1⟩
    have hl : 0 < L := by unfold L; linarith [Real.log_nonneg (show 1 ≤ N from hn)]
    have hw0 : 0 ≤ w := by unfold w; linarith [(weight_bounds hs).1,log_large hp7]
    have hrel := err_step hw0 h7 hl (weight_step hw hs hne)
    have hfac := error_factor h7 ht htp (err_nonneg ..) hrel
    have hmain : (X:ℝ)/M * density n (insert p s) = T*(1-t) := by
      unfold T t N density
      rw [prod_insert hne]
      ring
    rw [hmain]
    have hprev := ih p hs M a hM hX hcc hn
    by_cases hshort : L ≤ 256*W
    · have hF : 4 ≤ err W L := by
        have h1 : 1 ≤ 256*W/L := (le_div_iff₀ hl).mpr (by linarith)
        exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ h1)
      apply step_short (by positivity) _ hT ht1 hF hprev (hfac.2 hF)
      apply Nat.cast_le.mpr
      have := survivor_partition hco hp.pos n X a s
      omega
    · have hlarge : 256*log p < L := by
        have hb := Real.log_le_log hp0 (show (p:ℝ) ≤ B by exact_mod_cast hpb)
        dsimp [W] at hshort
        linarith [(weight_bounds hw).1]
      have hxl : M*p ≤ X := by
        have hpN : (p:ℝ) ≤ N := by
          apply (Real.log_le_log_iff hp0 hn0).mp
          dsimp [L] at hlarge
          linarith [log_large hp7]
        unfold N at hpN
        rw [le_div_iff₀ (by positivity : (0:ℝ)<M),mul_comm] at hpN
        exact_mod_cast hpN
      let g := fun j => ((survivors n X s (M*p) (Nat.chineseRemainder hco a j).val).card : ℝ)
      refine step_long (rootsAt n p) g hT hprev ?_ ?_ hfac.1
      · intro j _
        have hn1 : 1 ≤ (X:ℝ)/(M*p:ℕ) := by
          rw [le_div_iff₀ (by positivity : (0:ℝ)<(M*p:ℕ)),one_mul]
          exact_mod_cast hxl
        have hj := ih p hs (M*p) (Nat.chineseRemainder hco a j).val
          (Nat.mul_pos hM hp.pos) hxl hcp hn1
        have e : (X:ℝ)/(M*p:ℕ)*density n s = T/p := by
          unfold T N; rw [Nat.cast_mul]; ring
        have el : 1+log ((X:ℝ)/(M*p:ℕ)) = L - log p := by
          rw [Nat.cast_mul,← div_div, Real.log_div hn0.ne' hp0.ne']
          exact (add_sub_assoc ..).symm
        rw [e,el] at hj
        exact hj.trans (mul_le_mul_of_nonneg_left
          (err_shift (by linarith [log_large hp7]) hlarge) (div_nonneg hT hp0.le))
      · unfold g; exact_mod_cast survivor_partition hco hp.pos n X a s



lemma weight_gain {w W p r : ℝ} (hw : 0 ≤ w) (hp : 7 ≤ p) (hr : r ≤ 4)
    (h : w*(1+1/(4*p)) ≤ W) : w^40 ≤ (1-r/p)*W^40 := by
  have hp0 : 0 < p := by linarith
  have hh : 1+10/p ≤ (1+1/(4*p))^40 := by
    have h1 := one_add_mul_le_pow (a := 1/(4*p)) (by
      have : (0:ℝ) < 1/(4*p) := by positivity
      linarith) 40
    rw [show (↑(40:ℕ):ℝ) * (1/(4*p)) = 10/p by push_cast; ring] at h1
    exact h1
  have hh2 : 1 ≤ (1-r/p)*(1+10/p) := by
    field_simp
    nlinarith
  have hpos : 0 ≤ 1-r/p := sub_nonneg.mpr ((div_le_iff₀ hp0).mpr (by linarith))
  calc
    _ ≤ (1-r/p)*(1+10/p)*w^40 := le_mul_of_one_le_left (by positivity) hh2
    _ ≤ (1-r/p)*(1+1/(4*p))^40*w^40 := by gcongr
    _ ≤ _ := by
      rw [mul_assoc,←mul_pow,mul_comm _ w]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 40) hpos

lemma weighted_density (n : ℕ) {B : ℕ} {s : Finset ℕ} (hw : Window B s) :
    1 ≤ density n s * (weight B s)^40 := by
  induction s using Finset.induction_on_max generalizing B with
  | empty =>
    rw [show density n ∅ = 1 by simp [density],one_mul]
    exact one_le_pow₀ (by linarith [(weight_bounds hw).1,log_large hw.1])
  | insert p s hmax ih =>
    have hne : p ∉ s := fun h => (lt_irrefl p) (hmax p h)
    obtain ⟨hp,hp7,_⟩ := hw.2 p (mem_insert_self ..)
    have hs : Window p s := ⟨hp7,fun q h => by
      obtain ⟨hq,h7,_⟩ := hw.2 q (mem_insert_of_mem h)
      exact ⟨hq,h7,(hmax q h).le⟩⟩
    have hd := density_pos (s := s) (fun q hq => ⟨(hs.2 q hq).1,
      le_trans (by decide) (hs.2 q hq).2.1⟩) n
    have hh := weight_gain (by linarith [(weight_bounds hs).1,log_large hp7] : 0 ≤ weight p s)
      (by exact_mod_cast hp7 : (7:ℝ) ≤ p)
      (by exact_mod_cast roots_bound hp (by omega) : ((rootsAt n p).card:ℝ) ≤ 4)
      (weight_step hw hs hne)
    apply (ih hs).trans
    unfold density
    rw [prod_insert hne,mul_comm (1-_),mul_assoc]
    exact mul_le_mul_of_nonneg_left hh hd.le


lemma relative_small {N : ℝ} {B : ℕ} {s : Finset ℕ} (hw : Window B s)
    (h : (B:ℝ)^2048 ≤ N) : err (weight B s) (1+log N) ≤ 1/2 := by
  have hb := hw.1
  have hl := log_large hb
  have hlog := Real.log_le_log (by positivity : (0:ℝ)<(B:ℝ)^2048) h
  rw [Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have he : 256*weight B s/(1+log N) ≤ 1/2 :=
    (div_le_iff₀ (by linarith : (0:ℝ) < 1+log N)).mpr (by linarith [(weight_bounds hw).2])
  have hw0 : 0 ≤ weight B s := by linarith [(weight_bounds hw).1]
  have hn : 0 ≤ 1+log N := by linarith
  unfold err
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 128)
    (by norm_num : (0:ℝ) ≤ 4)).trans (by norm_num)

lemma window_small {B : ℕ} (hb : 7 ≤ B) : Window B (small B) := by
  refine ⟨hb,fun q hq => ?_⟩
  obtain ⟨hle,⟨hp,h⟩,h5⟩ := small_spec.mp hq
  exact ⟨hp,by omega,hle⟩

lemma survivors_lower (n a : ℕ) {B X : ℕ} (hb : 7 ≤ B) (hX : 5*B^2048 ≤ X) :
    (X:ℝ) / (10*(4*log B)^40) ≤ (survivors n X (small B) 5 a).card := by
  have hw := window_small hb
  have hc : ∀ p ∈ small B, Nat.Coprime 5 p := by
    intro p hp
    obtain ⟨_,h,h5⟩ := small_spec.mp hp
    exact (Nat.coprime_primes (by decide) h.1).mpr h5.ne
  have hX5 : 5 ≤ X := le_trans (by
    exact le_mul_of_one_le_right (by decide) (one_le_pow₀ (by omega))) hX
  have h := relative_sieve n X (small B) B hw 5 a (by decide) hX5 hc
  norm_num only [Nat.cast_ofNat] at h
  have hd := density_pos (small_admissible B) n
  have he := relative_small hw (N := (X:ℝ)/5) (by
    rw [le_div_iff₀ (by norm_num),mul_comm]
    exact_mod_cast hX)
  have hm := mul_le_mul_of_nonneg_left he
    (show 0 ≤ (X:ℝ)/5*density n (small B) by positivity)
  have h1 : (X:ℝ)/10 * density n (small B) ≤ (survivors n X (small B) 5 a).card := by
    linarith only [(abs_le.mp (h.trans hm)).1]
  apply le_trans _ h1
  have hl := log_large hb
  have hl0 : 0 < log B := by linarith
  have hw0 : 0 ≤ weight B (small B) := by linarith [(weight_bounds hw).1]
  have h2 := (weighted_density n hw).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0 (weight_bounds hw).2 40) hd.le)
  rw [← div_div,div_le_iff₀ (by positivity : 0 < (4*log B)^40),mul_assoc]
  exact le_mul_of_one_le_right (by positivity) h2


theorem failure_large_pairs {B X n : ℕ} (hb : 7 ≤ B) (hlen : 5*B^2048 ≤ X)
    (hX : X^4 < n) (hf : ¬DoubleRep n) :
    ∃ S : Finset ℕ, (X:ℝ)/(10*(4*log B)^40) ≤ S.card + (1:ℝ) ∧
      ∀ i ∈ S, i < X ∧ Avoids n (small B) i ∧ PairAt n B i ∧
        ¬ (5:ℤ) ∣ shift n (i+1) ∧ ¬ ∃ u : ℤ, shift n (i+1) = u^2 := by
  classical
  obtain ⟨a,ha⟩ := choose_progression n
  let W := survivors n X (small B) 5 a
  let S := W.filter (PairAt n B)
  let T := W.filter (fun i => ¬PairAt n B i)
  have good (i : ℕ) (hi : i ∈ T) :
      ∃ t, OMA.S_oeis_a270706.Represents n t ∧ t.1 = i+1 := by
    obtain ⟨hs,hn⟩ := mem_filter.mp hi
    obtain ⟨h1,h2,h3⟩ := mem_survivors.mp hs
    obtain ⟨hz,hu⟩ := ha i h2
    exact (pair_or_rep (positive_window hX h1) h3 hz hu).resolve_left hn
  have ht : T.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨u,hu,eu⟩ := good i hi
    obtain ⟨v,hv,ev⟩ := good j hj
    have e : u = v := by by_contra ne; exact hf ⟨u,v,hu,hv,ne⟩
    rw [e,ev] at eu
    omega
  have hc : W.card ≤ S.card + 1 := by
    have he : S.card + T.card = W.card := card_filter_add_card_filter_not _
    omega
  refine ⟨S,(survivors_lower n a hb hlen).trans (by exact_mod_cast hc),?_⟩
  intro i hi
  obtain ⟨hs,hp⟩ := mem_filter.mp hi
  obtain ⟨h1,h2,h3⟩ := mem_survivors.mp hs
  obtain ⟨hz,hu⟩ := ha i h2
  refine ⟨h1,h3,hp,fun hd => hz ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hd),?_⟩
  rintro ⟨u,he⟩
  exact hu u (by rw [he]; push_cast; rfl)


end A270706
