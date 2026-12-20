import Entropy
open Finset Filter Topology Real
namespace Allocation
variable {I : Type} [DecidableEq I]

lemma strict_weighted (s : Finset ℕ) (p q r : ℕ → ℝ) (ha : Antitone r)
    (h : ∀ {k t}, k ≤ t → q k * p t ≤ q t * p k)
    (h0 : 0 ∈ s) (h1 : 1 ∈ s) (hr : r 1 < r 0) (hd : q 0 * p 1 < q 1 * p 0) :
    (∑ k ∈ s, r k * q k) * (∑ k ∈ s, p k) < (∑ k ∈ s, r k * p k) * (∑ k ∈ s, q k) := by
  let F := fun k t => r k * q k * p t + r t * q t * p k
  let G := fun k t => r k * p k * q t + r t * p t * q k
  have a (k t : ℕ) : F k t ≤ G k t := by
    unfold F G
    rcases le_total k t with u|u
    · linarith only [mul_nonneg (sub_nonneg.mpr (ha u)) (sub_nonneg.mpr (h u))]
    · linarith only [mul_nonneg (sub_nonneg.mpr (ha u)) (sub_nonneg.mpr (h u))]
  have b : F 0 1 < G 0 1 := by
    unfold F G
    linarith only [mul_pos (sub_pos.mpr hr) (sub_pos.mpr hd)]
  have e : ∑ k ∈ s, ∑ t ∈ s, F k t < ∑ k ∈ s, ∑ t ∈ s, G k t :=
    sum_lt_sum (fun k _ => sum_le_sum (fun t _ => a k t))
      ⟨0,h0,sum_lt_sum (fun t _ => a 0 t) ⟨1,h1,b⟩⟩
  simp only [F,G,sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum] at e
  linarith only [e]

def Ordered (l : Boxes I) (f : W I) (i j : I) := ∀ {k t : ℕ}, k ≤ t →
    Z l (S j (cut i k f)) * Z l (cut i t f) ≤ Z l (S j (cut i t f)) * Z l (cut i k f)

def Fall (f : W I) (i : I) := ∃ r : ℕ → ℝ, Antitone r ∧ r 1 < r 0 ∧
    ∀ x, S i f x = r (x i) * f x

lemma strict_nc {l : Boxes I} {f : W I} {i j : I} (h : Ordered l f i j) (hf : Fall f i)
    (hd : Z l (S j (cut i 0 f)) * Z l (cut i 1 f) < Z l (S j (cut i 1 f)) * Z l (cut i 0 f)) :
    Z l (S j (S i f)) * Z l f < Z l (S i f) * Z l (S j f) := by
  obtain ⟨r,ha,hr,hs⟩ := hf
  have idb (x : Load I) (u : I) : id x u ≤ x u + 1 := Nat.le_succ _
  have jb (x : Load I) (u : I) : bump j x u ≤ x u + 1 := by unfold bump; split <;> omega
  have a := zsplit l i id idb f (fun _ => 1)
  have b := zsplit l i (bump j) jb f (fun _ => 1)
  have c := zsplit l i id idb f r
  have d := zsplit l i (bump j) jb f r
  simp only [id_eq,one_mul,← hs] at a b c d
  change Z l (fun x => S i f (bump j x)) * Z l f < Z l (S i f) * Z l (fun x => f (bump j x))
  rw [d,a,c,b]
  exact strict_weighted _ (fun k => Z l (cut i k f)) (fun k => Z l (S j (cut i k f))) r ha
    h (by simp) (by simp) hr hd

lemma ord_cut (l : Boxes I) {f : W I} (hf : Good f) (i j : I) :
    Ordered l (cut i 0 f) j j := by
  let g := taper i 0 f
  have e : g 0 = cut i 0 f := by
    funext x
    simp [g,taper,cut,zero_pow_eq]
  rw [← e]
  have ct (b : ℝ → W I) (ch : ∀ x, Continuous (fun t => b t x)) :
      Tendsto (fun t => Z l (b t)) (𝓝[>] (0:ℝ)) (𝓝 (Z l (b 0))) :=
    (zcont l b ch).continuousWithinAt
  have hc (k : ℕ) (x : Load I) : Continuous (fun t => cut j k (g t) x) := by
    unfold cut
    split
    · exact continuous_const.mul (continuous_id.pow _)
    · exact continuous_const
  intro k u h
  apply le_of_tendsto_of_tendsto
    ((ct (fun t => S j (cut j k (g t))) (fun _ => hc _ _)).mul (ct _ (hc u)))
    ((ct (fun t => S j (cut j u (g t))) (fun _ => hc _ _)).mul (ct _ (hc k)))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht hu
  exact ordered (fun m _ => allocation m) (good_taper hf i 0 ht (le_of_lt hu)) j j h

lemma zskip (l : Boxes I) {f : W I} (hn : ∀ x, 0 ≤ f x) (hp : 0 < f 0) : 0 < Z l f := by
  induction l with
  | nil => exact hp
  | cons p l ih =>
    rw [Z,za]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg ih (znonneg _ (fun _ => hn _)))
      (znonneg _ (fun _ => hn _))

lemma strict_cut (l : Boxes I) {f : W I} (hf : Good f) {i j : I} (hij : i ≠ j)
    (hj : Fall f j) :
    Z l (S j (S j (cut i 0 f))) * Z l (cut i 0 f) < Z l (S j (cut i 0 f)) * Z l (S j (cut i 0 f)) := by
  apply strict_nc (ord_cut l hf i j)
  · obtain ⟨r,ha,hr,hs⟩ := hj
    refine ⟨r,ha,hr,fun x => ?_⟩
    have e : f (bump j x) = r (x j) * f x := hs x
    simp [S,cut,bump_ne (Ne.symm hij),e,mul_ite]
  · have e : S j (cut j 0 (cut i 0 f)) = 0 := by funext x; simp [S,cut]
    rw [e,zzero,zero_mul]
    apply mul_pos
    · apply zskip
      · intro x
        simp only [S,cut]
        split <;> first | exact le_rfl | split <;> first | exact le_rfl | exact (hf.1 _).le
      · simp [S,cut,bump_ne (Ne.symm hij),hf.1]
    · apply zskip
      · intro x
        unfold cut
        split <;> first | exact le_rfl | exact cup hf _ _ _
      · simp [cut,hf.1]

lemma strict_pair {f : W I} (hf : Good f) {i j : I} (hij : i ≠ j)
    (hi : Fall f i) (hj : Fall f j) (m : Boxes I) :
    let l := (i,j)::m
    Z l (S j (S i f)) * Z l f < Z l (S i f) * Z l (S j f) := by
  intro l
  apply strict_nc (fun h => ordered (fun b _ => allocation b) hf i j h) hi
  obtain ⟨r,hr,_,hs⟩ := hf.2 i
  have eq := count_marked hs l 0
  have le := count_aug hs hf.1 l j 0
  simp only [Nat.cast_zero,zero_add,one_mul] at eq le
  rw [eq]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right le (znonneg _ (cup hf i 0)))
  rw [mul_left_comm, mul_assoc (r 0)]
  apply mul_lt_mul_of_pos_left _ (hr _)
  rw [← List.sum_map_mul_left,← List.sum_map_mul_right]
  apply List.sum_lt_sum
  · intro b hb
    exact side hb (nc_cut (allocation b) hf i 0) j
  · refine ⟨m,by simp [l,D],?_⟩
    change Z ((i,j)::m) _ * _ < _ * Z ((i,j)::m) _
    rw [Z,Z,za,za,add_mul,add_mul,mul_add,mul_add]
    exact add_lt_add_of_le_of_lt (add_le_add le_rfl (nc_cut (allocation m) hf i 0 j i))
      (strict_cut m hf hij hj)

end Allocation

open Allocation
noncomputable section
namespace Gasket
variable {N : ℕ} {v : Row}

def Strict (N : ℕ) (v : Row) := LC N v ∧ v 0 * v 2 < v 1 * v 1

lemma drop_ratio (h : 2 ≤ N) (hv : Strict N v) : ratio N v 1 < ratio N v 0 := by
  rw [ratio_eq 1 h, ratio_eq 0 (by omega),div_lt_div_iff₀
    (hv.1.1 _ (by omega)) (hv.1.1 _ (by omega)),mul_comm]
  exact hv.2

lemma falls (h : 2 ≤ N) (hv : Strict N v) {T : Pattern N} {i : Site N} (hi : i ∉ T) :
    Fall (weight (liftRow N v) T) i := by
  refine ⟨_,ratio_anti hv.1,drop_ratio h hv,fun x => ?_⟩
  simpa [hi] using (lift_shift (v := v) T i x)

lemma strict_minor (h : 2 ≤ N) (hv : Strict N v) (k : ℕ) (hk : k+2 ≤ N) :
    glue N v k * glue N v (k+2) < glue N v (k+1) * glue N v (k+1) := by
  let T := initial N k
  let i : Site N := ⟨k,by omega⟩
  let j : Site N := ⟨k+1,by omega⟩
  have hij : i < j := by simp [i,j,Fin.lt_def]
  have hi : i ∉ T := by simp [T,i,initial]
  have hj : j ∉ T := by simp [T,j,initial]
  have hj' : j ∉ insert i T := by simp [hj,hij.ne']
  have ht : T.card = k := initial_card _ (by omega)
  let a := liftRow N v
  have eq (U : Pattern N) : Z (pairs N) (weight a U) = glue N v U.card :=
    (glue_eq _ _).symm.trans (glue_lift hv.1 _).symm
  have pm := List.perm_cons_erase ((pairs_mem (i,j)).mpr hij)
  have e := strict_pair (good_weight (by omega) hv.1 T) hij.ne
    (falls h hv hi) (falls h hv hj) ((pairs N).erase (i,j))
  dsimp only at e
  rw [← zperm pm,← zperm pm,← zperm pm,← zperm pm,← insert_eq _ hi,← insert_eq _ hj',
    ← insert_eq _ hj] at e
  change Z _ (weight a _) * Z _ (weight a _) < Z _ (weight a _) * Z _ (weight a _) at e
  rw [eq,eq,eq,eq,card_insert_of_notMem hj',card_insert_of_notMem hi,card_insert_of_notMem hj,ht,mul_comm] at e
  exact e

lemma all_strict (h : 2 ≤ N) (hv : Strict N v) (n : ℕ) : Strict N (stages N v n) := by
  induction n with
  | zero => exact hv
  | succ n ih => exact ⟨glue_lc (by omega) ih.1,strict_minor h ih 0 h⟩

lemma zstrict (l : Boxes (Site N)) {f g : W (Site N)} (hle : ∀ x, f x ≤ g x) (hlt : f 0 < g 0) :
    Z l f < Z l g := by
  induction l with
  | nil => exact hlt
  | cons p l ih =>
    rw [Z,Z,za,za]
    exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le ih (zmono _ _ _ (fun _ _ => hle _)))
      (zmono _ _ _ (fun _ _ => hle _))

lemma inside (h : 2 ≤ N) (hv : Strict N v) (k : ℕ) (hk : k < N) :
    gamma N v < glue N v (k+1) / glue N v k ∧ glue N v (k+1) / glue N v k < alpha v := by
  let T := initial N k
  let f := weight (liftRow N v) T
  let i : Site N := ⟨k,hk⟩
  have hi : i ∉ T := by simp [i,T,initial]
  have ht : T.card = k := initial_card _ hk.le
  have eq : glue N v (k+1) = Z (pairs N) (S i f) := by
    unfold f
    rw [← insert_eq _ hi, ← glue_eq, card_insert_of_notMem hi,ht,glue_lift hv.1]
  have hg : ratio N v (N-1) = gamma N v := by
    unfold gamma
    rw [ratio_eq _ (by omega), Nat.sub_add_cancel (show 1 ≤ N by omega)]
  have ha : ratio N v 0 = alpha v := ratio_eq _ (by omega)
  have hp : ∀ x, 0 < f x := (good_weight (by omega) hv.1 T).1
  have sh (x) : S i f x = ratio N v (x i) * f x := by
    simpa [hi] using lift_shift (v := v) T i x
  have hr (n : ℕ) : ratio N v (N-1) ≤ ratio N v n := by
    have e : ratio N v (min n (N-1)) = ratio N v n := by simp [ratio]
    exact (ratio_anti hv.1 (min_le_right _ _)).trans_eq e
  have hp' := glue_pos (by omega) hv.1 k
  rw [lt_div_iff₀ hp',div_lt_iff₀ hp',eq,glue_lift hv.1 k,← hg,← ha]
  change ratio N v (N-1) * Z _ f < _ ∧ _ < ratio N v 0 * Z _ f
  rw [← zscale,← zscale]
  constructor
  · apply zstrict
    · intro x
      rw [sh]
      exact mul_le_mul_of_nonneg_right (hr _) (hp _).le
    · rw [sh]
      exact mul_lt_mul_of_pos_right ((ratio_anti hv.1 (show 1 ≤ N-1 by omega)).trans_lt
        (drop_ratio h hv)) (hp _)
  · have le (x) : S i f x ≤ (ratio N v 0 • f) x := by
      rw [sh]
      exact mul_le_mul_of_nonneg_right (ratio_anti hv.1 (Nat.zero_le _)) (hp _).le
    have ex : ∃ p ∈ pairs N, p.1 = i ∨ p.2 = i := by
      let a : Site N := ⟨0,by omega⟩
      let b : Site N := ⟨1,by omega⟩
      have ab : a < b := by simp [a,b,Fin.lt_def]
      rcases lt_or_ge a i with ai|ai
      · exact ⟨(a,i),(pairs_mem _).mpr ai,Or.inr rfl⟩
      · exact ⟨(i,b),(pairs_mem _).mpr (ai.trans_lt ab),Or.inl rfl⟩
    obtain ⟨p,hp1,hi1⟩ := ex
    have pm := List.perm_cons_erase hp1
    let l := (pairs N).erase p
    let g := ratio N v 0 • f
    have less : Z l (S i (S i f)) < Z l (S i g) := by
      apply zstrict _ (fun _ => le _)
      change S i f (bump i 0) < g (bump i 0)
      rw [sh,bump_self]
      exact mul_lt_mul_of_pos_right (drop_ratio h hv) (hp _)
    have weak (j : Site N) : Z l (S j (S i f)) ≤ Z l (S j g) :=
      zmono _ _ _ (fun _ _ => le _)
    have weak0 := zmono l (S i f) g (fun _ _ => le _)
    rw [zperm pm,zperm pm,Z,Z,za,za]
    rcases hi1 with e|e
    · rw [e]
      exact add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt weak0 less) (weak _)
    · rw [e]
      exact add_lt_add_of_le_of_lt (add_le_add weak0 (weak _)) less

lemma end_strict (h : 0 < N) (m : ℕ) {a b r s : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hab : a ≤ b) (hrs : r < s) : endpoint N m a r < endpoint N m b s := by
  apply div_lt_div_of_pos_right _ (by positivity)
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (log_le_log ha hab) (by norm_num))
    (mul_lt_mul_of_pos_left (log_lt_log (by positivity) (by linarith)) (by positivity))

theorem strict_sandwich (h : 2 ≤ N) (hv : Strict N v) (n : ℕ) :
    lower N v n < entropy N v ∧ entropy N v < upper N v n := by
  have hn : 0 < N := by omega
  have hw := all_strict h hv n
  have hp := hw.1.1 0 (Nat.zero_le _)
  have ha := pos_a hn hw.1
  have hg := pos_g hw.1
  have g := (inside h hw (N-1) (by omega)).1
  rw [Nat.sub_add_cancel hn] at g
  have a := (inside h hw 0 hn).2
  obtain ⟨l,u⟩ := sandwich hn hv.1 (n+1)
  constructor
  · apply lt_of_lt_of_le _ l
    unfold lower
    rw [← invariant hn _ hp hg]
    exact end_strict hn _ (by unfold amp; positivity) hg (amp_bounds hn hw.1).1 g
  · apply lt_of_le_of_lt u
    unfold upper
    rw [← invariant hn _ hp ha]
    exact end_strict hn _ (glue_pos hn hw.1 _) (pos_a hn (glue_lc hn hw.1)) (amp_bounds hn hw.1).2 a

#print axioms strict_sandwich
end Gasket
