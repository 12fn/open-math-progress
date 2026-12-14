import Words
open OMA.S_oeis_a261310 Finset

namespace ZeroSpacing

theorem size_spacing {i j r : ℕ} (hi : g i = r) (hj : g j = r) (hij : i < j) :
    i+r ≤ j := by
  have di : r ∣ X i := hi ▸ (Nat.gcd_dvd_right (a i) (X i) : g i ∣ X i)
  have dj : r ∣ X j := hj ▸ (Nat.gcd_dvd_right (a j) (X j) : g j ∣ X j)
  have hx : (X i).Coprime 10 := by rw [X,add_comm,Nat.coprime_add_mul_left_left]; decide
  have hd := Nat.dvd_sub dj di
  rw [show X j-X i = 10*(j-i) by unfold X; omega] at hd
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) ((hx.of_dvd_left di).dvd_of_dvd_mul_left hd)
  omega

def events (b n : ℕ) := (Ico (b+1) n).filter fun i => 1 < g i

def sizes (b n : ℕ) := (events b n).image g

def exceptional (b n : ℕ) := (events b n).filter fun i => T b n < g i

def ordinary (b n : ℕ) := (events b n) \ exceptional b n


variable {b n i : ℕ}

theorem mem_events : i ∈ events b n ↔ (b < i ∧ i < n) ∧ 1 < g i := by
  simp [events]

theorem mem_ordinary : i ∈ ordinary b n ↔ ((b < i ∧ i < n) ∧ 1 < g i) ∧ g i ≤ T b n := by
  simp only [ordinary,exceptional,mem_sdiff,mem_filter,mem_events,not_and,not_lt]
  tauto

theorem unique_exceptional (b n : ℕ) : Set.InjOn g (exceptional b n : Set ℕ) := by
  intro i hi j hj he
  obtain ⟨hi,h1⟩ := mem_filter.mp hi
  obtain ⟨hj,h2⟩ := mem_filter.mp hj
  rw [mem_events] at hi hj
  unfold T at h1 h2
  rcases lt_trichotomy i j with h|h|h
  · have := size_spacing he rfl h; omega
  · exact h
  · have := size_spacing rfl he h; omega

theorem sizes_card (b n : ℕ) :
    (sizes b n).card = (exceptional b n).card + ((ordinary b n).image g).card := by
  have hu : (sizes b n) = (exceptional b n).image g ∪ (ordinary b n).image g := by
    have he : events b n = exceptional b n ∪ ordinary b n := by
      unfold ordinary
      exact (union_sdiff_of_subset (filter_subset _ _)).symm
    rw [sizes,he,image_union]
  have hd : Disjoint ((exceptional b n).image g) ((ordinary b n).image g) := by
    rw [disjoint_left]
    intro r hr ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    obtain ⟨j,hj,hg⟩ := mem_image.mp ha
    have := (mem_filter.mp hi).2
    have := (mem_ordinary.mp hj).2
    omega
  rw [hu,card_union_of_disjoint hd,card_image_of_injOn (unique_exceptional b n)]

theorem ordinary_sum (b n r : ℕ) :
    ∑ i ∈ (ordinary b n).filter (fun j => g j = r), g i ≤ 2*T b n := by
  let S := (ordinary b n).filter (fun j => g j = r)
  have hs (i) (hi : i ∈ S) := mem_filter.mp hi
  suffices S.card*r ≤ 2*T b n by
    calc
      ∑ i ∈ S, g i = ∑ _i ∈ S, r := sum_congr rfl (fun i hi => (hs i hi).2)
      _ ≤ _ := by simpa using this
  by_cases he : S.card = 0
  · rw [he,zero_mul]; omega
  obtain ⟨i,hi,j,hj,_,hd⟩ := spread (R := r) id (S := S) (show S.card-1<S.card by omega)
    (fun i hi j hj => size_spacing (hs i hi).2 (hs j hj).2)
  have hy := mem_ordinary.mp (hs i hi).1
  have hz := mem_ordinary.mp (hs j hj).1
  have := (hs i hi).2
  simp only [id_eq, Nat.mul_sub_right_distrib,one_mul] at hd
  unfold T at *
  omega


theorem ordinary_bound (b n : ℕ) :
    kept (exceptional b n) b n ≤ ((ordinary b n).image g).card*(2*T b n) := by
  have he : kept (exceptional b n) b n = ∑ i ∈ ordinary b n, g i := by
    have hu : ordinary b n = (Ico (b+1) n).filter (fun i => 1 < g i ∧ i ∉ exceptional b n) := by
      ext i
      simp [ordinary,events, and_assoc]
    rw [kept,hu,sum_filter]
  have hh := sum_fiberwise_of_maps_to (s := ordinary b n) (t := (ordinary b n).image g)
    (g := g) (fun i hi => mem_image_of_mem _ hi) g
  rw [he,← hh]
  simpa using sum_le_sum (s := (ordinary b n).image g) (fun r _ => ordinary_sum b n r)

namespace Cycle
variable (h : Cycle b n)
include h

theorem relaxed (E : Finset ℕ) {t : ℕ} (ht : b+1 ≤ t) (hi : t ≤ n) :
    H t ≤ 2^ignored E t * (10+11*(t-(b+1))+kept E b t) := by
  induction t, ht using Nat.le_induction with
  | base =>
    have he : H (b+1) = 10 := by rw [H,reset h.pos h.start]; unfold X; omega
    rw [he]
    exact le_trans (by omega : 10 ≤ 10+11*(b+1-(b+1))+kept E b (b+1))
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  | succ t ht ih =>
    specialize ih (by omega)
    obtain ⟨he,hle⟩ := h.hstep ht hi
    have hp := Nat.one_le_iff_ne_zero.mpr (Nat.two_pow_pos (ignored E t)).ne'
    rw [next_kept E ht,next_ignored E t]
    rw [show 10+11*(t+1-(b+1))=10+11*(t-(b+1))+11 by omega]
    by_cases hm : t ∈ E
    · rw [if_pos hm,if_neg (show ¬(1 < g t ∧ t ∉ E) from fun ha => ha.2 hm),add_zero,
        pow_succ',mul_assoc, add_right_comm (10+11*(t-(b+1))) 11,Nat.mul_add _ _ 11]
      omega
    · rw [if_neg hm,add_zero (ignored E t)]
      by_cases hj : 1 < g t
      · rw [if_pos ⟨hj,hm⟩,add_add_add_comm,Nat.mul_add _ _ (11+g t)]
        have := Nat.le_mul_of_pos_left (11+g t) hp
        omega
      · rw [if_neg (show ¬(1 < g t ∧ t ∉ E) from fun ha => hj ha.1),add_zero,
          add_right_comm (10+11*(t-(b+1))) 11,Nat.mul_add _ _ 11]
        omega

theorem relaxed_total (E : Finset ℕ) :
    X b ≤ 2^E.card * (10+11*T b n+kept E b n) := by
  have hl : X b ≤ H n := by have := h.lt; rw [H,h.stop]; unfold X; omega
  exact (hl.trans (h.relaxed E h.lt le_rfl)).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (card_filter_le _ _)))


theorem few_values :
    X b ≤ 2^(sizes b n).card * (10+11*T b n) := by
  apply (h.relaxed_total (exceptional b n)).trans
  rw [sizes_card,pow_add,mul_assoc]
  apply Nat.mul_le_mul_left
  let s := ((ordinary b n).image g).card
  have hn : s+1 ≤ 2^s := Nat.lt_two_pow_self
  have hh := Nat.mul_le_mul_right (10+11*T b n) hn
  rw [Nat.add_mul,one_mul,Nat.mul_add s,mul_left_comm s] at hh
  have hk := ordinary_bound b n
  change _ ≤ s * (2*T b n) at hk
  rw [mul_left_comm s] at hk
  change _ ≤ 2^s*(10+11*T b n)
  omega

theorem size_bound (hc : ¬ (X n).Prime) :
    X b ≤ 2^(sizes b n).card * (12*(K b n+1))*B b := by
  have hr : T b n ≤ (K b n+1)*B b := h.time_bound hc
  have hpos : 10 ≤ B b := Nat.le_sqrt.mpr (by unfold X; omega)
  have := Nat.le_mul_of_pos_left (B b) (show 0 < K b n+1 by omega)
  apply h.few_values.trans
  rw [mul_assoc,mul_assoc 12]
  exact Nat.mul_le_mul_left _ (by omega)

theorem length_bound :
    K b n ≤ Word.bound (sizes b n).card :=
  h.bound_by_sizes _ (fun _i hi ht hg => mem_image_of_mem _ (mem_events.mpr ⟨⟨hi,ht⟩,hg⟩))

theorem size_product (hc : ¬ (X n).Prime) (hb : N₁ ≤ b) :
    2^100 ≤ 2^(sizes b n).card * (K b n+1) := by
  have hp : 0 < X b := by unfold X; omega
  have hx := h.size_bound hc
  have hs : B b * B b ≤ 12*X b := by
    have hbnd := Nat.sqrt_le (11*X b+10)
    have := h.pos
    unfold B X at *
    omega
  by_contra! hh
  rw [mul_left_comm _ 12] at hx
  have hle : X b ≤ (12*2^100)*B b :=
    hx.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh.le))
  have hm := Nat.mul_le_mul hle hle
  rw [mul_mul_mul_comm (12*2^100)] at hm
  have ha := hm.trans (Nat.mul_le_mul_left _ hs)
  rw [← mul_assoc] at ha
  have hl := Nat.le_of_mul_le_mul_right ha hp
  norm_num at hl
  unfold N₁ at hb
  unfold X at hl
  omega


theorem five_sizes (hc : ¬ (X n).Prime) (hb : N₁ ≤ b) :
    5 ≤ (sizes b n).card := by
  have hm := h.size_product hc hb
  have hh := h.length_bound
  by_contra! hr
  have hle : Word.bound (sizes b n).card ≤ 30502389939975 := by
    interval_cases (sizes b n).card <;> decide +kernel
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show (sizes b n).card ≤ 4 by omega)
  have ht := Nat.mul_le_mul hpow (show K b n + 1 ≤ 30502389939976 by omega)
  exact (by decide : ¬ (2:ℕ)^100 ≤ 2^4*30502389939976) (hm.trans ht)

theorem many_sizes (hc : ¬ (X n).Prime) (hb : N₁ ≤ b) (hk : K b n ≤ 10^9) :
    71 ≤ (sizes b n).card := by
  by_contra! hr
  have ht := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show (sizes b n).card ≤ 70 by omega)) (Nat.add_le_add_right hk 1)
  exact (by decide : ¬ (2:ℕ)^100 ≤ 2^70*(10^9+1)) ((h.size_product hc hb).trans ht)
end Cycle

theorem of_size_product
    (h : ∀ b n, N₁ ≤ b → Cycle b n → (X b).Prime →
      2^(sizes b n).card * (12*(K b n+1))*B b < X b) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  intro n hn hz
  by_contra hc
  obtain ⟨b,m,hl,hh,hp,hbad,_⟩ := obstruction ⟨n,hn,hz,hc⟩
  exact (not_le_of_gt (h b m hl hh hp)) (hh.size_bound hbad)
end ZeroSpacing


#print axioms ZeroSpacing.Cycle.five_sizes
#print axioms ZeroSpacing.Cycle.many_sizes
