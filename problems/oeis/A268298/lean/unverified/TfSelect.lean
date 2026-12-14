import TfWeight
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

noncomputable def tfSel (L : ℕ) (c : ℝ) :=
  L.divisorsAntidiagonal.filter (fun w => c*w.2=w.1)

noncomputable def tfOther (L : ℕ) (c : ℝ) :=
  L.divisorsAntidiagonal.filter (fun w => ¬c*w.2=w.1)

noncomputable def tfPart (L : ℕ) (c : ℝ) (t q : ℕ) :=
  tfBase L (t*q) + ∑ w ∈ tfSel L c, G (t*w.2) (q*w.1)

lemma tfSel_unique {L : ℕ} {c : ℝ} (hc : 0<c) {w z : ℕ × ℕ}
    (hw : w∈tfSel L c) (hz : z∈tfSel L c) : w=z := by
  obtain ⟨hw,he⟩ := mem_filter.mp hw
  obtain ⟨hz,he'⟩ := mem_filter.mp hz
  have h1 : (w.1:ℝ)*w.2=L := by exact_mod_cast (tf_div_info hw).2.2.2.2
  have h2 : (z.1:ℝ)*z.2=L := by exact_mod_cast (tf_div_info hz).2.2.2.2
  have h3 : c*(w.2:ℝ)^2=c*(z.2:ℝ)^2 := by
    rw [sq,sq,←mul_assoc,←mul_assoc,he,he',h1,h2]
  have h4 := mul_left_cancel₀ hc.ne' h3
  have h5 : (w.2:ℝ)=z.2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) w.2,Nat.cast_nonneg (α:=ℝ) z.2]
  exact Prod.ext (by exact_mod_cast he.symm.trans ((congrArg (c*·) h5).trans he')) (by exact_mod_cast h5)

lemma tf_part_props {t q : ℕ → ℕ} {c : ℝ} (s : TfSeq t q c) {L : ℕ} (hL : 2<L) :
    TfThin q (fun i => tfPart L c (t i) (q i)) ∧
    ∀ᶠ i in atTop, tfPart L c (t i) (q i) ≠ 0 := by
  have hL' : 1<L := by omega
  rcases (tfSel L c).eq_empty_or_nonempty with h|⟨w,hw⟩
  · simpa only [tfPart,h,sum_empty,add_zero] using And.intro (tf_base_thin s hL') (tf_base_ne s hL')
  have he : tfSel L c={w} := by
    ext z
    exact ⟨fun hz => mem_singleton.mpr (tfSel_unique s.pc hz hw),
      fun hz => (mem_singleton.mp hz).symm ▸ hw⟩
  obtain ⟨ha,hb⟩ := mem_filter.mp hw
  simp only [tfPart,he,sum_singleton]
  exact ⟨tf_thin_add s.tq (tf_base_thin s hL') (tf_thin_G s ha hb), tf_base_ne_pair s hL ha hb⟩

lemma tf_part_eq {q L k t : ℕ} (hq : q.Prime) (hc : L.Coprime q) (h3 : ¬3 ∣ L*q)
    (hL : 0<L) (ht : t=3^(k+1)) (c : ℝ) :
    a (3^k*(L*q))-1 = tfPart L c t q + ∑ w ∈ tfOther L c, G (t*w.2) (q*w.1) := by
  have h := sum_prime_factor hq hc 1 (fun f g => G (t*g) f)
  simp only [pow_one] at h
  rw [residual (Nat.mul_pos hL hq.pos) h3,←ht,h,tfPart,tfOther,tfSel,tfBase,add_assoc,
    sum_filter_add_sum_filter_not,←sum_add_distrib]
  apply sum_congr rfl
  intro w _
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.sub_zero,pow_zero,pow_one,
    Nat.sub_self,mul_one,mul_assoc,mul_comm q]

lemma tf_part_dvd {q L k t : ℕ} (hq : q.Prime) (hc : L.Coprime q) (h3 : ¬3 ∣ L*q)
    (hL : 0<L) (ht : t=3^(k+1)) {c : ℝ} (he : a (3^k*(L*q))=1)
    {ℓ : ℕ} (hd : ∀ w ∈ tfOther L c, (ℓ:ℤ) ∣ G (t*w.2) (q*w.1)) :
    ℓ ∣ (tfPart L c t q).natAbs := by
  have h := tf_part_eq hq hc h3 hL ht c
  rw [he,sub_self] at h
  have h1 : (ℓ:ℤ) ∣ tfPart L c t q := by
    rw [eq_neg_of_add_eq_zero_left h.symm]
    exact dvd_neg.mpr (Finset.dvd_sum hd)
  simpa using Int.natAbs_dvd_natAbs.mpr h1
