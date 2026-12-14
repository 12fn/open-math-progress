import Support
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def bucket (E : Finset ℕ) (u v : ℕ) := (Ico u v).filter (· ∈ E)
def expense (E : Finset ℕ) (b n : ℕ) := 20+11*(n-(b+1))+kept E b n
def selected (E : Finset ℕ) (b Q x i : ℕ) := i ∈ E ∧ X b ≤ Q^x * g i

theorem mem_bucket {E : Finset ℕ} {i u v : ℕ} :
    i ∈ bucket E u v ↔ (u ≤ i ∧ i < v) ∧ i ∈ E := by simp [bucket]

theorem mono_ignored (E : Finset ℕ) : Monotone (ignored E) := by
  intro u v hu
  apply card_le_card; intro i hi; exact mem_filter.mpr ⟨(mem_filter.mp hi).1,((mem_filter.mp hi).2).trans_le hu⟩

theorem mono_kept (E : Finset ℕ) (b : ℕ) : Monotone (kept E b) := by
  intro u v huv
  exact sum_le_sum_of_subset (Ico_subset_Ico_right huv)

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem bucket_grow (E : Finset ℕ) {u v : ℕ} (hu : b < u) (huv : u ≤ v) (hv : v ≤ n) :
    H v + kept E b u ≤ H u+11*(v-u)+kept E b v+∑ i ∈ bucket E u v, g i := by
  induction v, huv using Nat.le_induction with
  | base => simp [bucket]
  | succ v huv ih =>
    specialize ih (by omega)
    have hs := (h.hstep (hu.trans_le huv) hv).1
    rw [next_kept E (hu.trans_le huv)]
    by_cases he : v ∈ E
    · have hp : bucket E u (v+1) = insert v (bucket E u v) := by
        ext i
        rw [mem_bucket,mem_insert,mem_bucket]
        by_cases hv : i=v
        · subst i; simp [he,huv]
        · simp [hv,show i < v+1 ↔ i < v by omega]
      rw [hp,sum_insert (by simp [bucket]),if_neg (by simp [he])]
      omega
    · have hp : bucket E u (v+1) = bucket E u v := by
        ext i
        rw [mem_bucket,mem_bucket]
        by_cases hv : i=v
        · subst i; simp [he]
        · simp [show i < v+1 ↔ i < v by omega]
      rw [hp]
      by_cases hg : 1 < g v
      · rw [if_pos ⟨hg,he⟩]; omega
      · rw [if_neg (fun hh => hg hh.1)]; omega

theorem bucket_total (E : Finset ℕ) :
    X b ≤ expense E b n + ∑ i ∈ bucket E (b+1) n, g i := by
  have hs := h.bucket_grow E (u:=b+1) (by omega) h.lt le_rfl
  have h0 : H (b+1) = 10 := by rw [H, reset h.pos h.start]; unfold X; omega
  have hn : X b ≤ H n := by have := h.lt; rw [H, h.stop]; unfold X; omega
  unfold expense
  omega


theorem bucket_inside {E : Finset ℕ} {Q N i j x y : ℕ} (lo : b < i) (ij : i < j) (hi : j < n)
    (hq : 65536 ≤ Q) (hc : Q^N * expense E b n ≤ X b)
    (hx : selected E b Q x i) (hy : selected E b Q y j) (hxy : x+y+1 ≤ N) :
    1024 * X b < Q^(x+y+1) * ∑ w ∈ bucket E (i+1) j, g w := by
  let D := H j - (H i + g i)
  have hp : 0 < X b := by unfold X; omega
  have hm : X b ≤ 12 * Q^(x+y) * D := by
    apply Nat.le_of_mul_le_mul_left _ hp
    calc
      _ ≤ Q^x * g i * (Q^y * g j) := Nat.mul_le_mul hx.2 hy.2
      _ = Q^(x+y) * (g i * g j) := by rw [pow_add]; ring
      _ ≤ Q^(x+y) * (12*X b * D) :=
        Nat.mul_le_mul_left _ ((h.separation lo ij hi).trans
          (Nat.mul_le_mul_right _ (h.size lo (ij.trans hi).le).2))
      _ = X b * (12 * Q^(x+y) * D) := by ring
  have hh := h.bucket_grow E (u := i+1) (v := j) (by omega) ij hi.le
  have hh' := mono_kept E b hi.le
  have hj := (h.hstep lo (ij.trans hi)).1
  let S := ∑ w ∈ bucket E (i+1) j, g w
  have hd : D ≤ expense E b n + S := by unfold D S expense; omega
  have hw := (Nat.mul_le_mul_right (expense E b n)
    (Nat.pow_le_pow_right (show 0 < Q by omega) hxy)).trans hc
  have h1 : Q*X b ≤ 12*(Q^(x+y+1)*(expense E b n+S)) := by
    calc
      _ ≤ Q*(12*Q^(x+y)*D) := Nat.mul_le_mul_left Q hm
      _ = 12*(Q^(x+y+1)*D) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd)
  rw [Nat.mul_add] at h1
  have := Nat.mul_le_mul_right (X b) hq
  change 1024 * X b < Q^(x+y+1) * S
  omega


variable {E : Finset ℕ}
set_option maxHeartbeats 800000 in
theorem bucket_divide {Q N : ℕ} (hq : 65536 ≤ Q) (hc : Q^N*expense E b n ≤ X b) (M : ℕ)
    {i j x y : ℕ} (lo : b < i) (ij : i < j) (hi : j < n)
    (hx : selected E b Q x i) (hy : selected E b Q y j) :
    ignored E i + ((triangle M N x y).card+1) ≤ ignored E j := by
  induction len : j-i using Nat.strong_induction_on generalizing i j x y with
  | h len ih =>
    by_cases hxy : x+y+1 ≤ N
    · have hm := h.bucket_inside lo ij hi hq hc hx hy hxy
      rcases band (show 16 ≤ Q by omega) g (bucket E (i+1) j) hm with ⟨u,hu,hg⟩ | ⟨t,_,ht⟩
      · obtain ⟨⟨hil,huj⟩,hbu⟩ := mem_bucket.mp hu
        have hhu : selected E b Q (x+y+1) u := ⟨hbu,hg⟩
        have hl := ih (u-i) (by omega) lo hil (huj.trans hi) hx hhu rfl
        have hr := ih (j-u) (by omega) (by omega) huj hi hhu hy rfl
        have := tri_size M N x y
        omega
      · let z := x+y+1+t
        let R := (triangle M N z z).card+1
        let S := level Q (X b) z g (bucket E (i+1) j)
        have members (u : ℕ) (hu : u ∈ S) : i < u ∧ u < j ∧ selected E b Q z u := by
          obtain ⟨hp,hg⟩ := mem_filter.mp hu
          obtain ⟨⟨h1,h2⟩,h3⟩ := mem_bucket.mp hp
          exact ⟨h1,h2,h3,hg⟩
        have hgap : ∀ u ∈ S, ∀ v ∈ S, u < v → ignored E u+R ≤ ignored E v := by
          intro u hu v hv huv
          obtain ⟨h1,h2,h3⟩ := members u hu
          obtain ⟨h4,h5,h6⟩ := members v hv
          exact ih (v-u) (by omega) (lo.trans h1) huv (h5.trans hi) h3 h6 rfl
        obtain ⟨u,hu,v,hv,huv,hd⟩ := spread (ignored E) ht hgap
        obtain ⟨h1,h2,h3⟩ := members u hu
        obtain ⟨h4,h5,h6⟩ := members v hv
        have hl := ih (u-i) (by omega) lo h1 (h2.trans hi) hx h3 rfl
        have hr := ih (j-v) (by omega) (lo.trans h4) h5 hi h6 hy rfl
        have := pivot_budget M N x y t
        unfold R at hd
        unfold z at hd hl hr
        omega
    · rw [tri_empty (by omega : N < x+y+1), card_empty]
      have hh := mono_ignored E (show i+1 ≤ j from ij)
      rw [next_ignored, if_pos hx.1] at hh
      omega


theorem bucket_half {i : ℕ} (hi : i ∈ bucket E (b+1) n) : 2*g i ≤ X b + expense E b n := by
  obtain ⟨⟨hbi,hin⟩,_⟩ := mem_bucket.mp hi
  have hs := (h.size hbi hin.le).1
  have ha := Nat.gcd_le_left (X i) (Nat.pos_of_ne_zero (h.mid i hbi hin))
  change g i ≤ a i at ha
  have hd : g i ∣ X i - g i := Nat.dvd_sub (Nat.gcd_dvd_right _ _) (dvd_refl _)
  have := Nat.le_of_dvd (by omega : 0 < X i-g i) hd
  unfold X expense at *
  omega

theorem bucket_top {Q M : ℕ} (hq : 65536 ≤ Q) (hc : Q^(5*M)*expense E b n ≤ X b)
    (hm : 0 < M) :
    ∃ t, (if t = 0 then 1 else 64*8^t) <
      (level Q (X b) (1+t) g (bucket E (b+1) n)).card := by
  let S := bucket E (b+1) n
  have hp : 0 < X b := by unfold X; omega
  have hu : 65536*expense E b n ≤ X b := (Nat.mul_le_mul_right _
    (hq.trans (by simpa using (Nat.pow_le_pow_right (by omega : 0 < Q)
      (by omega : 1 ≤ 5*M))))).trans hc
  have hall : X b ≤ expense E b n + ∑ i ∈ S, g i := h.bucket_total E
  have h0 : 1024*X b < Q^1 * ∑ i ∈ S, g i := by
    rw [pow_one]
    have := Nat.mul_le_mul_right (∑ i ∈ S, g i) hq
    omega
  rcases band (show 16 ≤ Q by omega) g S h0 with ⟨i,hi,hgi⟩ | ⟨t,ht,hc'⟩
  · have hbucket_half := h.bucket_half hi
    have he := add_sum_erase S g hi
    have h1 : 1024*X b < Q^1 * ∑ j ∈ S.erase i, g j := by
      rw [pow_one]
      have := Nat.mul_le_mul_right (∑ j ∈ S.erase i, g j) hq
      omega
    rcases band (show 16 ≤ Q by omega) g (S.erase i) h1 with ⟨j,hj,hgj⟩ | ⟨t,ht,hc'⟩
    · refine ⟨0, ?_⟩
      rw [if_pos rfl, Nat.add_zero]
      exact one_lt_card.mpr ⟨j,mem_filter.mpr ⟨mem_of_mem_erase hj,hgj⟩,i,
        mem_filter.mpr ⟨hi,hgi⟩,(mem_erase.mp hj).1⟩
    · refine ⟨t,?_⟩
      rw [if_neg ht.ne']
      exact hc'.trans_le (card_le_card (filter_subset_filter _ (erase_subset _ _)))
  · exact ⟨t, by rw [if_neg ht.ne']; exact hc'⟩


theorem bucket_quadratic {Q M : ℕ} (hq : 65536 ≤ Q)
    (hc : Q^(5*M)*expense E b n ≤ X b) :
    M^2 ≤ 4*E.card := by
  by_cases hm : M = 0
  · simp [hm]
  obtain ⟨t,ht⟩ := h.bucket_top hq hc (Nat.pos_of_ne_zero hm)
  let S := level Q (X b) (1+t) g (bucket E (b+1) n)
  let R := (triangle M (5*M) (1+t) (1+t)).card+1
  have members (i : ℕ) (hi : i ∈ S) : b < i ∧ i < n ∧ selected E b Q (1+t) i := by
    obtain ⟨hp,hg⟩ := mem_filter.mp hi
    obtain ⟨⟨h1,h2⟩,h3⟩ := mem_bucket.mp hp
    exact ⟨h1,h2,h3,hg⟩
  have gap : ∀ i ∈ S, ∀ j ∈ S, i < j → ignored E i+R ≤ ignored E j := by
    intro i hi j hj hij
    exact h.bucket_divide hq hc M (members i hi).1 hij (members j hj).2.1
      (members i hi).2.2 (members j hj).2.2
  obtain ⟨i,hi,j,hj,_,hd⟩ := spread (ignored E) ht gap
  have := mono_ignored E (show b+1 ≤ i from (members i hi).1)
  have := mono_ignored E (members j hj).2.1.le
  have he := many_fit M t
  unfold R at hd
  have hv : ignored E n ≤ E.card := card_filter_le _ _
  omega





theorem duration_at (E : Finset ℕ) {t q : ℕ} (ht : b < t) (hi : t ≤ n)
    (hq : 1 < q) (hd : q ∣ C t) :
    t-(b+1)+1 ≤ ignored E t*B b + kept E b t+q := by
  induction t using Nat.strong_induction_on generalizing q with
  | h t ih =>
    obtain ⟨u,hu,hut,_,_,hh,hv⟩ := h.previous ht hi
    specialize hv q hq hd
    rcases hh with rfl|⟨i,h1,h2,rfl⟩
    · omega
    have h3 := h1.trans_le hut
    have h4 := h.advance h1 (hut.trans_le hi)
    have hk := mono_kept E b hut
    have he := Nat.mul_le_mul_right (B b) (mono_ignored E hut)
    rw [next_ignored] at he
    rw [next_kept E h1] at hk
    by_cases hmem : i ∈ E
    · have hpt : 1 < C i := by unfold C X; omega
      have hq' := (Nat.minFac_prime hpt.ne').one_lt
      have hc := h.jump_comp h1 (hut.trans_le hi) h2
      have hsq : (C i).minFac ≤ B b :=
        (Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hc)).trans
          (Nat.sqrt_le_sqrt (h.candidate_cap h1 (by omega)))
      specialize ih i hut h1 (by omega) hq' (Nat.minFac_dvd _)
      rw [if_pos hmem,Nat.add_mul,one_mul] at he
      omega
    · have hv : g i ∣ C i := dvd_add (Nat.gcd_dvd_right _ _)
        (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)
      specialize ih i hut h1 (by omega) h2 hv
      rw [if_pos ⟨h2,hmem⟩] at hk
      rw [if_neg hmem,Nat.add_zero] at he
      omega

theorem drop_time (hc : ¬(X n).Prime) (E : Finset ℕ) :
    T b n + 1 ≤ (E.card+1)*B b + kept E b n := by
  have hx : 1 < X n := by unfold X; omega
  have hm := (Nat.minFac_prime hx.ne').one_lt
  have hsq : (X n).minFac ≤ B b := by
    apply (Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hc)).trans
    have hh := h.candidate_cap h.lt le_rfl
    rw [C,h.stop,mul_zero,add_zero] at hh
    exact Nat.sqrt_le_sqrt hh
  have hf := h.duration_at E h.lt le_rfl hm
    (by rw [C,h.stop,mul_zero,add_zero]; exact Nat.minFac_dvd _)
  have he := Nat.mul_le_mul_right (B b) (show ignored E n ≤ E.card from card_filter_le _ _)
  rw [Nat.add_mul,one_mul,T]
  omega

theorem drop_bound (E : Finset ℕ) :
    X b < 65536^(10*(E.card.sqrt+1))*expense E b n := by
  by_contra! hh
  rw [show 10*(E.card.sqrt+1)=5*(2*(E.card.sqrt+1)) by omega] at hh
  have hv := h.bucket_quadratic (le_refl 65536) hh
  have := Nat.lt_succ_sqrt E.card
  nlinarith

theorem drop_necessary (hc : ¬(X n).Prime) (E : Finset ℕ) :
    X b < 65536^(10*(E.card.sqrt+1))*((11*E.card+31)*B b+12*kept E b n) := by
  apply (h.drop_bound E).trans_le
  apply Nat.mul_le_mul_left
  have hv := h.drop_time hc E
  have hb : 1 ≤ B b := Nat.le_sqrt.mpr (by omega)
  unfold expense
  unfold T at hv
  nlinarith only [hv,hb]

end Cycle
end ZeroSpacing

