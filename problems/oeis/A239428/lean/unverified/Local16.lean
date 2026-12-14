import Local15
namespace A239428.Basis
open OMA.S_oeis_a239428 A239428.Sift
open Finset Filter
open scoped Classical

theorem last_gap (k n : ℕ) :
    ((occupied k n).card = 0 ∧ (occupied 1 n).card ≤ (occupied (k+1) n).card) ∨
    ∃ t < n, (occupied k n).card = (occupied k t).card+1 ∧
      (occupied (k+1) t).card+1+(occupied 1 (n-(t+1))).card ≤ (occupied (k+1) n).card := by
  rcases (occupied k n).eq_empty_or_nonempty with he|he
  · refine Or.inl ⟨by simp [he],card_le_card ?_⟩
    intro x hx
    obtain ⟨hx,hx',hp⟩ := mem_prefix.mp hx
    exact mem_prefix.mpr ⟨hx,hx',by simpa using plus (origin k) hp⟩
  let z := (occupied k n).max' he
  obtain ⟨hz,hzn,hp⟩ := mem_prefix.mp ((occupied k n).max'_mem he)
  let t := z-1
  have he' : z=t+1 := by unfold t;omega
  have ha (j) : z ∉ occupied j t := fun h => by
    have := (mem_prefix.mp h).2.1
    omega
  have hf : occupied k n = insert z (occupied k t) := by
    ext x
    rw [mem_insert]
    constructor
    · intro h
      have hx : x ≤ z := le_max' _ _ h
      obtain ⟨hl,_,hp⟩ := mem_prefix.mp h
      rcases lt_or_eq_of_le hx with h | h
      · exact Or.inr (mem_prefix.mpr ⟨hl,by omega,hp⟩)
      · exact Or.inl h
    · rw [mem_prefix,mem_prefix]
      rintro (rfl|⟨h,hu,hp⟩) <;> exact ⟨by omega,by omega,hp⟩
  refine Or.inr ⟨t,by omega,by rw [hf,card_insert_of_notMem (ha k)],?_⟩
  let L := insert z (occupied (k+1) t)
  let R := (occupied 1 (n-(t+1))).image (z+·)
  have hdis : Disjoint L R := by
    rw [disjoint_left]
    intro i hi hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    have hx' := (mem_prefix.mp hx).1
    rcases mem_insert.mp hi with h|h
    · omega
    · have := (mem_prefix.mp h).2.1
      omega
  have hsub : L ∪ R ⊆ occupied (k+1) n := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · rcases mem_insert.mp h with rfl|h
      · exact mem_prefix.mpr ⟨hz,hzn,by simpa using plus hp base0⟩
      obtain ⟨h,h',hh⟩ := mem_prefix.mp h
      exact mem_prefix.mpr ⟨h,by omega,hh⟩
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨hx,hx',hh⟩ := mem_prefix.mp hx
      exact mem_prefix.mpr ⟨by omega, by omega,plus hp hh⟩
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdis] at hcard
  unfold L R at hcard
  rw [card_insert_of_notMem (ha _),card_image_of_injective _ (add_right_injective z)] at hcard
  exact hcard

theorem enlarge {d : ℝ} (hd : ∀ n : ℕ, d*n ≤ (occupied 1 n).card) (k n : ℕ) :
    d*n + (1-d)*(occupied k n).card ≤ (occupied (k+1) n).card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases last_gap k n with h|⟨t,ht,h₁,h₂⟩
    · rw [h.1,Nat.cast_zero,mul_zero,add_zero]
      exact (hd n).trans (Nat.cast_le.mpr h.2)
    have hh := hd (n-(t+1))
    rw [Nat.cast_sub ht,Nat.cast_add_one] at hh
    have h₃ := Nat.cast_le (α := ℝ) |>.mpr h₂
    push_cast at h₃
    rw [h₁,Nat.cast_add_one]
    linarith only [h₃,hh,ih t ht]

theorem repeated {d : ℝ} (hle : d ≤ 1) (hd : ∀ n : ℕ, d*n ≤ (occupied 1 n).card)
    (k n : ℕ) : (1-(1-d)^k)*n ≤ (occupied k n).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    linarith only [enlarge hd k n,mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hle)]

theorem fill {k n : ℕ} (hn : n < 2*(occupied k n).card) : P (k+k) n := by
  by_contra h
  let A := occupied k n
  have he : A ⊆ Ioc 0 n := filter_subset ..
  have ht : A.card ≤ (Ioc 0 n \ A).card := by
    apply card_le_card_of_injOn (fun x => n-x)
    · intro x hx
      obtain ⟨hx,hx',hp⟩ := mem_prefix.mp hx
      have hl : x < n := by
        rcases lt_or_eq_of_le hx' with hl|rfl
        · exact hl
        · exact (h (by simpa using plus hp (origin k))).elim
      exact mem_sdiff.mpr ⟨mem_Ioc.mpr ⟨by dsimp;omega,by dsimp;omega⟩,fun hh =>
        h (by simpa [Nat.add_sub_of_le hx'] using plus hp (mem_prefix.mp hh).2.2)⟩
    · intro x hx y hy he'
      have h₁ := (mem_prefix.mp hx).2.1
      have h₂ := (mem_prefix.mp hy).2.1
      dsimp at he'
      omega
  rw [card_sdiff_of_subset he,Nat.card_Ioc] at ht
  unfold A at ht
  omega

theorem finite_order (h : ¬Runs) :
    ∃ b > 0, ∀ n ≥ 6*b, represents b n := by
  obtain ⟨d,h₁,h₂,h₃⟩ := basis_density h
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr h₂)
    (show 1-d < 1 by linarith)
  obtain ⟨k,hk,hk'⟩ := ((hl.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))).and
    (eventually_gt_atTop 0)).exists
  have hfull (n : ℕ) : P (k+k) n := by
    rcases Nat.eq_zero_or_pos n with he|he
    · rw [he]; exact origin _
    have hh := repeated h₂ h₃ k n
    have ht : (n:ℝ) < 2*(occupied k n).card := by
      linarith only [hh,mul_lt_mul_of_pos_right hk (Nat.cast_pos.mpr he)]
    exact fill (by exact_mod_cast ht)
  refine ⟨2*(k+k),by omega,?_⟩
  intro n hn
  have hu := hfull (n-12*(k+k))
  unfold P at hu
  rwa [Nat.sub_add_cancel (by omega)] at hu

theorem sum_or_difference :
    (∃ b > 0, ∀ n ≥ 6*b, represents b n) ∨
    (∀ d B : ℕ, ∃ x > B, (intervalCount x).Prime ∧ (intervalCount (x+d)).Prime) := by
  by_cases h : Runs
  · right
    intro d B
    obtain ⟨x,hx⟩ := h (B+1+d)
    exact ⟨x+(B+1),by omega,hx _ (by omega),by rw [add_assoc]; exact hx _ le_rfl⟩
  · exact Or.inl (finite_order h)
end A239428.Basis
