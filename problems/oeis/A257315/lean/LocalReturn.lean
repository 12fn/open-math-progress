import ShortBand
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {H J : ℝ}

lemma MarkUp.triple_local (h : MarkUp H i) (w : LogWindow B J H) (hf : FastRange B H)
    (hr : r.Prime) (hr' : H < lg r) (ht : 2 ≤ t) (he : a (i+1) = joint i * (r*t)) :
    MarkDown J (i+1) := by
  have hi := h.1
  have hs := joint_spec (by omega : 2 ≤ i)
  have hp := hs.2.1
  have hl := h.log_floor.1
  have hh := (h.high_local w hf).1
  have hbl := w.base_lt.1.trans hh
  have htop := (hf.at_low hi h.2.1).2.2 _ hp.two_le hs.2.2.1
  rw [max_eq_right hbl.le,he,lg_prod hp.pos (Nat.mul_pos hr.pos (by omega)),
    lg_prod hr.pos (by omega)] at htop
  have htd : t ∣ a (i+1) := by rw [he]; exact (dvd_mul_left _ _).trans (dvd_mul_left _ _)
  have hf' := hf.2 (i+1) (by omega) _ hp hs.2.2.2 hl
  have hy := hf'.2 t ht htd
  have hsmall : lg (a (i+1+1)) < lg (joint i) := by
    have := lg_pos hp.one_lt
    rcases le_total (lg B) (lg t) with h1|h1
    · rw [max_eq_right h1] at hy; linarith
    rw [max_eq_left h1] at hy; linarith [w.base]
  have hs' := joint_spec (by omega : 2 ≤ i+1)
  have hz := hs'.2.1
  have hy' := (a_odd_and_ge_35 (by omega : 2 ≤ i+1+1)).2
  have hzl := (lg_le hz.pos (Nat.le_of_dvd (by omega) hs'.2.2.2)).trans_lt hsmall
  have hz' : joint (i+1) ≠ joint i := fun he' => hzl.ne (congrArg lg he')
  have hzr : joint (i+1) ≠ r := fun he' => (hzl.trans (hl.trans_lt hr')).ne (congrArg lg he')
  have hd := hs'.2.2.1
  rw [he] at hd
  have hzt := (hz.dvd_mul.mp ((hz.dvd_mul.mp hd).resolve_left
    (fun hd' => hz' ((Nat.prime_dvd_prime_iff_eq hz hp).mp hd')))).resolve_left
    (fun hd' => hzr ((Nat.prime_dvd_prime_iff_eq hz hr).mp hd'))
  have hzt' := lg_le hz.pos (Nat.le_of_dvd (by omega) hzt)
  obtain ⟨q,hq,hqd,hql⟩ := h.2.2
  exact w.fast_down_local hf' (by omega) ⟨q,hq,hqd,w.base_lt.2.trans hql⟩
    (by linarith [w.lo,w.pos]) (by linarith [w.pos])


def PairedUp (H : ℝ) (i : ℕ) : Prop :=
  MarkUp H i ∧ ∃ r : ℕ, r.Prime ∧ H < lg r ∧ a (i+1) = joint i*r

lemma MarkUp.paired_or_return (h : MarkUp H i) (w : LogWindow B J H) (hf : FastRange B H) :
    PairedUp H i ∨ MarkDown J (i+1) := by
  obtain ⟨r,t,hr,hr',ht,he⟩ := h.pair
  by_cases ht1 : t = 1
  · rw [ht1,mul_one] at he
    exact Or.inl ⟨h,r,hr,hr',he⟩
  exact Or.inr (h.triple_local w hf hr hr' (by omega) he)

lemma Mark.mono (h : Mark H i) (hle : J ≤ H) : Mark J i := by
  obtain ⟨q,hq,hd,hl⟩ := h
  exact ⟨q,hq,hd,hle.trans_lt hl⟩

lemma final_paired (hn : ¬Perm) (w : LogWindow B J H) (hf : FastRange B H) :
    ∃ i, PairedUp H i ∧ ∀ j > i, Mark H j := by
  classical
  obtain ⟨N,hN,ht⟩ := mark_tail hn H
  let T := (Finset.range N).filter (fun i => 3 ≤ i ∧ ¬Mark H i)
  have h3 : 3 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (lt_of_not_ge (fun hh => Mark.init w.init (ht _ hh))),le_rfl,Mark.init w.init⟩
  let i := T.max' ⟨3,h3⟩
  have hi : i ∈ T := T.max'_mem _
  have hu (j : ℕ) (hj : i < j) : Mark H j := by
    have h3 := (Finset.mem_filter.mp hi).2.1
    rcases lt_or_ge j N with hl|hl
    · by_contra hno
      exact hj.not_ge (T.le_max' j
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl,by omega,hno⟩))
    exact ht _ hl
  obtain ⟨h3,hno⟩ := (Finset.mem_filter.mp hi).2
  have hm : MarkUp H i := ⟨h3,hno,hu _ (Nat.lt_succ_self _)⟩
  refine ⟨i,(hm.paired_or_return w hf).resolve_right ?_,hu⟩
  exact fun hh => hh.2.2 ((hu _ (by omega)).mono w.base_lt.2.le)


lemma MarkUp.cost_local (h : MarkUp H i) (w : LogWindow B J H) (hf : FastRange B H)
    (hc : PairedUp H i → (faults (joint i)).Nonempty) :
    ∃ k, MarkDown J k ∧ MarkCost H i k := by
  rcases h.paired_or_return w hf with h1|h1
  · obtain ⟨c,hc⟩ := hc h1
    obtain ⟨k,hk,hg,_⟩ := h.fault_local w hf (mem_faults.mp hc)
    refine ⟨k,hk,Or.inr ⟨?_,hg⟩⟩
    rintro ⟨q,hq,hd,hl⟩
    exact hl.not_ge ((lg_le hq.pos (hg.2.2 q hq hd)).trans h.log_floor.1)
  exact ⟨_,h1,Or.inl ⟨rfl,h.2.2⟩⟩

lemma MarkCost.unique_local (h : MarkCost H i k) (h' : MarkCost H j k)
    (hi : MarkUp H i) (hj : MarkUp H j) (w : LogWindow B J H) (hf : FastRange B H) :
    i = j := by
  rcases h with ⟨he,hm⟩|⟨hm,hl⟩ <;> rcases h' with ⟨he',hm'⟩|⟨hm',hl'⟩
  · omega
  · contradiction
  · contradiction
  have he := hl.unique hl'
  rcases lt_trichotomy i j with h1|h1|h1
  · exact (hi.distinct_local hj w hf h1 he).elim
  · exact h1
  exact (hj.distinct_local hi w hf h1 he.symm).elim

lemma mark_cost_local (hn : ¬Perm) (w : LogWindow B J H) (hf : FastRange B H)
    (hc : ∀ i, PairedUp H i → (faults (joint i)).Nonempty) :
    markCount H + 1 ≤ markCount J := by
  classical
  obtain ⟨S,heS,hS⟩ := mark_up_set hn w.init
  have he (i : ℕ) (hi : i ∈ S) := (hS i hi).cost_local w hf (hc i)
  choose! g hg using he
  have hd := marks_finite hn J
  rw [← heS,markCount,Set.ncard_eq_toFinset_card _ hd]
  apply Finset.card_le_card_of_injOn g
  · exact fun i hi => hd.mem_toFinset.mpr (hg i hi).1
  intro i hi j hj hij
  have h1 := (hg i hi).2
  rw [hij] at h1
  exact h1.unique_local (hg j hj).2 (hS i hi) (hS j hj) w hf

lemma UpSource.fault_cap (hs : UpSource H p) (hn : ¬Perm)
    (w : LogWindow B J H) (hf : FastRange B H) :
    (faults p).card ≤ markCount J := by
  simpa using sum_faults_le hn w hf {p} (by
    intro q hq
    rwa [Finset.mem_singleton.mp hq])

#print axioms mark_cost_local
#print axioms final_paired

