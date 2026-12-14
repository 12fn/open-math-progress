import Drop
open OMA.S_oeis_a261310 Finset

namespace ZeroSpacing

def thin (b n w : ℕ) : Prop :=
  ∀ S : Finset ℕ, S ⊆ sizes b n →
    (∀ r ∈ S, ∀ s ∈ S, r ∣ s → r=s) → S.card ≤ w

theorem card_events {b t : ℕ} (ht : b < t) : (events b t).card = K b t := by
  induction t,ht using Nat.le_induction with
  | base => simp [events,K]
  | succ t ht ih =>
    have hj := jmono (show b+1 ≤ t from ht)
    by_cases hg : 1 < g t
    · have he : events b (t+1) = insert t (events b t) := by
        ext i
        rw [mem_events,mem_insert,mem_events]
        by_cases h : i = t
        · subst i; simp [show b < t from ht,hg]
        · simp [h,show i < t+1 ↔ i < t by omega]
      rw [he,card_insert_of_notMem (by simp [mem_events]),ih,K,K,J.eq_2 t,if_pos hg]
      omega
    · have he : events b (t+1) = events b t := by
        ext i
        rw [mem_events,mem_events]
        by_cases h : i = t
        · subst i; simp [hg]
        · simp [show i < t+1 ↔ i < t by omega]
      rw [he,ih,K,K,J.eq_2 t,if_neg hg,add_zero]

variable {b n w : ℕ}

theorem thin.large (h : thin b n w) : (exceptional b n).card ≤ w := by
  rw [← card_image_of_injOn (unique_exceptional b n)]
  apply h
  · exact image_mono g (filter_subset _ _)
  intro r hr s hs hd
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
  by_cases he : i=j
  · rw [he]
  exact ((exceptional_apart hi hj he).1 hd).elim

theorem thin.band {d : ℕ} {S : Finset ℕ} (h : thin b n w)
    (hs : S ⊆ ordinary b n)
    (hb : ∀ i ∈ S, T b n < 2*d*g i ∧ d*g i ≤ T b n) :
    ∑ i ∈ S, g i ≤ w*(2*T b n) := by
  have hw : (S.image g).card ≤ w := by
    apply h
    · exact image_mono g (hs.trans sdiff_subset)
    intro r hr s hs' hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hs'
    obtain ⟨a,ha⟩ := hd
    by_cases hh : a = 1
    · rw [ha,hh,mul_one]
    have hg := (mem_ordinary.mp (hs hj)).1.2
    have h2 : 2 ≤ a := by by_contra! h; rw [show a=0 by omega,mul_zero] at ha; omega
    have hle : 2*d*g i ≤ d*g j := by
      rw [ha,← mul_assoc,mul_comm 2, mul_right_comm d]
      exact Nat.mul_le_mul_left _ h2
    exact (not_le_of_gt (hb i hi).1 (hle.trans (hb j hj).2)).elim
  rw [← sum_fiberwise_of_maps_to (s:=S) (t:=S.image g) (g:=g)
    (fun i hi => mem_image_of_mem _ hi) g]
  calc
    _ ≤ ∑ _r ∈ S.image g, 2*T b n := by
      apply sum_le_sum
      intro r _
      exact (sum_le_sum_of_subset (filter_subset_filter _ hs)).trans (ordinary_sum b n r)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (2*T b n) hw


def smallAt (b n k : ℕ) := (ordinary b n).filter (fun i => 2^k*g i ≤ T b n)

theorem thin.decompose (h : thin b n w) (k : ℕ) :
    ∑ i ∈ ordinary b n, g i ≤ (∑ i ∈ smallAt b n k, g i)+k*(w*(2*T b n)) := by
  induction k with
  | zero =>
    have he : smallAt b n 0 = ordinary b n :=
      filter_eq_self.mpr (fun i hi => by simpa using (mem_ordinary.mp hi).2)
    simp [he]
  | succ k ih =>
    let f := fun i => 2^(k+1)*g i ≤ T b n
    let S := (smallAt b n k).filter (fun i => ¬ f i)
    have hb : ∑ i ∈ S, g i ≤ w*(2*T b n) := by
      apply h.band (d:=2^k) ((filter_subset _ _).trans (filter_subset _ _))
      intro i hi
      obtain ⟨hi,hv⟩ := mem_filter.mp hi
      exact ⟨by rw [← pow_succ']; exact lt_of_not_ge hv,(mem_filter.mp hi).2⟩
    have he : (smallAt b n k).filter f = smallAt b n (k+1) := by
      ext i
      simp only [smallAt,f,mem_filter]
      have hv := Nat.mul_le_mul_right (g i) (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show k ≤ k+1 by omega))
      exact ⟨fun hh => ⟨hh.1.1,hh.2⟩,fun hh => ⟨⟨hh.1,hv.trans hh.2⟩,hh.2⟩⟩
    have hh := sum_filter_add_sum_filter_not (smallAt b n k) f g
    rw [he] at hh
    change _ + (∑ i ∈ S, g i) = _ at hh
    rw [Nat.succ_mul]
    omega

theorem thin.mass (h : thin b n w) (ht : b < n) {k : ℕ} (hk : K b n ≤ 2^k) :
    kept (exceptional b n) b n ≤ (1+2*w*k)*T b n := by
  have he : kept (exceptional b n) b n = ∑ i ∈ ordinary b n, g i := by
    have hu : ordinary b n = (Ico (b+1) n).filter (fun i => 1 < g i ∧ i ∉ exceptional b n) := by
      ext i
      simp [ordinary,events,and_assoc]
    rw [kept,hu,sum_filter]
  have hc : (smallAt b n k).card ≤ 2^k :=
    (card_le_card (show smallAt b n k ⊆ events b n from
      (filter_subset _ _).trans sdiff_subset)).trans ((card_events ht).le.trans hk)
  have hh : ∑ i ∈ smallAt b n k, g i ≤ T b n := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos k)
    rw [mul_sum]
    calc
      _ ≤ ∑ _i ∈ smallAt b n k, T b n := sum_le_sum fun _ hi => (mem_filter.mp hi).2
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (T b n) hc
  rw [he]
  exact (h.decompose k).trans ((Nat.add_le_add_right hh _).trans (by apply le_of_eq; ring))


def growth (w : ℕ) := min (2^w) (65536^(10*(w.sqrt+1)))

namespace Cycle
variable (h : Cycle b n)
include h

theorem narrow {k : ℕ} (hw : thin b n w) (hk : K b n ≤ 2^k) :
    X b ≤ growth w*(20+(12+2*w*k)*T b n) := by
  have hr := hw.mass h.lt hk
  have hm : 20+11*T b n+kept (exceptional b n) b n ≤ 20+(12+2*w*k)*T b n :=
    by linarith only [hr]
  rw [growth,min_mul_of_nonneg _ _ (Nat.zero_le _)]
  apply le_min
  · exact (h.relaxed_total (exceptional b n)).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hw.large) (by omega))
  · exact (h.drop_bound (exceptional b n)).le.trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
        (Nat.add_le_add_right (Nat.sqrt_le_sqrt hw.large) _))) hm)

theorem narrow_bad {k : ℕ} (hc : ¬(X n).Prime) (hw : thin b n w) (hk : K b n ≤ 2^k) :
    X b ≤ 12*(growth w*(14+2*w*k)*(K b n+1))^2 := by
  have hp : 0 < X b := by unfold X; omega
  have hh : X b ≤ (growth w*(14+2*w*k)*(K b n+1))*B b := by
    apply (h.narrow hw hk).trans
    rw [mul_assoc _ (K b n+1),mul_assoc (growth w)]
    apply Nat.mul_le_mul_left
    have ht : T b n ≤ (K b n+1)*B b := h.time_bound hc
    have hb : 10 ≤ B b := Nat.le_sqrt.mpr (by unfold X; omega)
    have hs := Nat.le_mul_of_pos_left (B b) (show 0 < K b n+1 by omega)
    linarith only [Nat.mul_le_mul_left (12+2*w*k) ht,hb,hs]
  have hb : B b ^ 2 ≤ 12*X b := by
    have := h.pos
    rw [sq]
    exact (Nat.sqrt_le _).trans (by unfold X; omega)
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [← sq]
  apply (Nat.pow_le_pow_left hh 2).trans
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ hb).trans
  exact le_of_eq (by ring)

end Cycle
end ZeroSpacing
