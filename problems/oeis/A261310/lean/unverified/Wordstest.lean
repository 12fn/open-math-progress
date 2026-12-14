import Cells
open OMA.S_oeis_a261310 Finset

namespace ZeroSpacing

inductive Word : ℕ → List ℕ → Prop
  | nil (c : ℕ) : Word c []
  | link {c r : ℕ} {l : List ℕ} (hr : 1 < r) (hc : 10 ≤ c)
    (hd : r ∣ c-10) (hp : r.Coprime 10) (tail : Word (c+10*(r-1)) l) : Word c (r::l)

def distance (l : List ℕ) := (l.map (fun r => r-1)).sum

@[simp] theorem distance_nil : distance [] = 0 := rfl

@[simp] theorem distance_cons (r : ℕ) (l : List ℕ) :
    distance (r::l) = r - 1 + distance l := by simp [distance]

namespace Word
variable {c d : ℕ} {l u w : List ℕ}

theorem split (h : Word c (u++l)) : Word c u ∧ Word (c+10*distance u) l := by
  induction u generalizing c with
  | nil => exact ⟨.nil c, by simpa using h⟩
  | cons r u ih =>
    cases h with
    | link hr hc hd hp ht =>
      obtain ⟨h₁,h₂⟩ := ih ht
      exact ⟨.link hr hc hd hp h₁, by rw [distance_cons,Nat.mul_add,← Nat.add_assoc]; exact h₂⟩

theorem cut (h : Word c l) (i : ℕ) : Word c (l.take i) ∧ Word (c+10*distance (l.take i)) (l.drop i) :=
  split (by rw [List.take_append_drop]; exact h)

theorem positive (h : Word c l) (hn : l ≠ []) : 0 < distance l := by
  cases h with
  | nil => contradiction
  | link hr hc hd hp ht => rw [distance_cons]; omega

theorem divides (h : Word c w) (hh : Word (c+10*d) w) :
    ∀ r ∈ w, r ∣ d := by
  induction h with
  | nil => simp
  | @link c r l hr hc hd hp ht ih =>
    cases hh with
    | link _ _ hd' _ ht' =>
      intro s hs
      rcases List.mem_cons.mp hs with rfl|hs
      · have hv := Nat.dvd_sub hd' hd
        rw [show c+10*d-10-(c-10)=10*d by omega] at hv
        exact hp.dvd_of_dvd_mul_left hv
      · exact ih (by rwa [add_right_comm] at ht') s hs


theorem modulus (h : Word c l) (hd : ∀ r ∈ l, r ∣ d) :
    ∃ m, 0 < m ∧ m.Coprime 10 ∧ m ∣ d ∧ ∀ r ∈ l, r ∣ m := by
  induction h with
  | nil => exact ⟨1, by decide,by decide,one_dvd _,by simp⟩
  | @link c r l hr hc hv hp ht ih =>
    obtain ⟨m,hm,ha,hb,he⟩ := ih (fun s hs => hd _ (List.mem_cons_of_mem _ hs))
    refine ⟨r.lcm m,Nat.lcm_pos (by omega) hm,
      (hp.mul_left ha).of_dvd_left (Nat.lcm_dvd_mul _ _),
      Nat.lcm_dvd (hd _ (by simp)) hb,?_⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl|hs
    · exact Nat.dvd_lcm_left _ _
    · exact (he s hs).trans (Nat.dvd_lcm_right _ _)

theorem spend (h : Word c l) {m z : ℕ} (hz : m ∣ 10*z+c)
    (hd : ∀ r ∈ l, r ∣ m) : distance l ≤ z := by
  induction h generalizing z with
  | nil => simp
  | @link c r l hr hc hv hp ht ih =>
    have hy := (hd r (by simp)).trans hz
    have he := Nat.dvd_sub hy hv
    rw [show 10*z+c-(c-10) = 10*(z+1) by omega] at he
    have hle := Nat.le_of_dvd (Nat.succ_pos z) (hp.dvd_of_dvd_mul_left he)
    have hz' : m ∣ 10*(z+1-r)+(c+10*(r-1)) := by
      rwa [show 10*(z+1-r)+(c+10*(r-1))=10*z+c by omega]
    have := ih hz' (fun s hs => hd s (List.mem_cons_of_mem _ hs))
    rw [distance_cons]
    omega

theorem under (h : Word c l) (hd : ∀ r ∈ l, r ∣ d) (hp : 0 < d) : distance l < d := by
  obtain ⟨m,hm,ha,hb,he⟩ := h.modulus hd
  obtain ⟨z,hz,hv⟩ := negative_residue hm ha c
  exact lt_of_le_of_lt (h.spend hv he) (hz.trans_le (Nat.le_of_dvd hp hb))

theorem no_repeat (h : Word c u) (hu : u ≠ []) (h₁ : Word c w)
    (h₂ : Word (c+10*distance u) w) : ¬u ⊆ w :=
  fun hs => lt_irrefl _ (h.under (fun r hr => h₁.divides h₂ r (hs hr)) (h.positive hu))

theorem different {x y : ℕ} (h : Word c (x::y::l)) : x ≠ y := by
  rintro rfl
  have hh := split (u := [x]) (l := x::l) h
  exact hh.1.no_repeat (by simp) hh.1 (split (u := [x]) (l := l) hh.2).1 (by simp)


def tails (S : Finset ℕ) (x : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k+1 => (S.erase x).biUnion fun y => (tails S y k).image (List.cons y)

def windows (S : Finset ℕ) (k : ℕ) :=
  S.biUnion fun x => (tails S x k).image (List.cons x)

theorem count_tails {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) (k : ℕ) :
    (tails S x k).card ≤ (S.card-1)^k := by
  induction k generalizing x with
  | zero => simp [tails]
  | succ k ih =>
    rw [tails, pow_succ']
    apply card_biUnion_le.trans
    apply (sum_le_sum (g := fun _ => (S.card-1)^k) (fun y hy =>
      card_image_le.trans (ih (mem_erase.mp hy).2))).trans
    simp [card_erase_of_mem hx]

theorem count_windows (S : Finset ℕ) (k : ℕ) :
    (windows S k).card ≤ S.card*(S.card-1)^k := by
  unfold windows
  apply card_biUnion_le.trans
  apply (sum_le_sum (g := fun _ => (S.card-1)^k) (fun x hx =>
      card_image_le.trans (count_tails hx k))).trans
  simp

theorem mem_tails {S : Finset ℕ} {x : ℕ} (h : Word c (x::l)) (hs : ∀ y ∈ l, y ∈ S) :
    l ∈ tails S x l.length := by
  induction l generalizing c x with
  | nil => simp [tails]
  | cons y l ih =>
    have hh := h.different
    cases h with
    | link _ _ _ _ ht =>
      rw [List.length_cons,tails]
      exact mem_biUnion.mpr ⟨y,mem_erase.mpr ⟨hh.symm,hs _ (by simp)⟩,mem_image.mpr
        ⟨l,ih ht (fun r hr => hs r (List.mem_cons_of_mem _ hr)),rfl⟩⟩

theorem mem_windows {S : Finset ℕ} {k : ℕ} (h : Word c l) (hs : ∀ y ∈ l, y ∈ S)
    (hl : l.length=k+1) : l ∈ windows S k := by
  cases l with
  | nil => simp at hl
  | cons x l =>
    rw [List.length_cons] at hl
    rw [← Nat.succ.inj hl]
    exact mem_biUnion.mpr ⟨x,hs _ (by simp),mem_image.mpr
      ⟨_,h.mem_tails (fun r hr => hs r (List.mem_cons_of_mem _ hr)),rfl⟩⟩


def window (l : List ℕ) (k i : ℕ) := (l.drop i).take (k+1)

theorem distinct_windows (h : Word c l) {i j k : ℕ} (ij : i < j) (hj : j ≤ l.length)
    (hs : l ⊆ window l k i) : window l k i ≠ window l k j := by
  intro he
  have hh := (h.cut i).2
  have h₁ := (hh.cut (k+1)).1
  have h₂ := hh.cut (j-i)
  have h₃ := (h₂.2.cut (k+1)).1
  rw [List.drop_drop,Nat.add_sub_of_le ij.le] at h₃
  unfold window at he hs
  rw [← he] at h₃
  apply h₂.1.no_repeat _ h₁ h₃
  · exact fun {_} hx => hs (List.drop_subset _ _ (List.take_subset _ _ hx))
  · intro hd
    have := congrArg List.length hd
    rw [List.length_take,List.length_drop,List.length_nil] at this
    omega

def bound : ℕ → ℕ
  | 0 => 0
  | s+1 => bound s + (s+1)*s^(bound s)

theorem size (h : Word c l) (S : Finset ℕ) (hs : ∀ y ∈ l, y ∈ S) :
    l.length ≤ bound S.card := by
  induction eqs : S.card generalizing l c S with
  | zero =>
    have he := card_eq_zero.mp eqs
    cases l with
    | nil => simp
    | cons x l =>
      have := hs x (by simp)
      simp [he] at this
  | succ s ih =>
    let k := bound s
    have sub (i) : window l k i ⊆ l :=
      fun {_} hx => List.drop_subset _ _ (List.take_subset _ _ hx)
    have hw (i) (hi : i ∈ range (l.length-k)) : (window l k i).length = k+1 := by
      rw [window,List.length_take,List.length_drop]
      have := mem_range.mp hi
      omega
    have hb (i) (hi : i ∈ range (l.length-k)) : l ⊆ window l k i := by
      intro y hy
      by_contra hn
      have hl := ((h.cut i).2.cut (k+1)).1
      have hh : (window l k i).length ≤ bound s :=
        ih hl (S.erase y) (by
          intro r hr
          refine mem_erase.mpr ⟨?_,hs r (sub i hr)⟩
          rintro rfl
          exact hn hr)
          (by rw [card_erase_of_mem (hs _ hy),eqs]; omega)
      rw [hw i hi] at hh
      exact Nat.not_succ_le_self k hh
    have hle : (range (l.length-k)).card ≤ (windows S k).card := by
      apply card_le_card_of_injOn (window l k)
      · exact fun i hi => mem_windows ((h.cut i).2.cut (k+1)).1
          (fun r hr => hs r (sub i hr)) (hw i hi)
      · intro i hi j hj he
        have := mem_range.mp hi
        have := mem_range.mp hj
        rcases lt_trichotomy i j with hh|hh|hh
        · exact False.elim (h.distinct_windows hh (by omega) (hb i hi) he)
        · exact hh
        · exact False.elim (h.distinct_windows hh (by omega) (hb j hj) he.symm)
    have hcard := hle.trans (count_windows S k)
    rw [card_range,eqs,Nat.add_sub_cancel] at hcard
    rw [bound]
    change l.length ≤ k + (s+1)*s^k
    omega



end Word

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem word {t : ℕ} (ht : b+1 ≤ t) (hi : t ≤ n) :
    ∃ l, Word (C t) l ∧ l.length = K b t ∧
      ∀ r ∈ l, ∃ i, b < i ∧ i < t ∧ 1 < g i ∧ r = g i := by
  induction t,ht using Nat.le_induction with
  | base => exact ⟨[],.nil _, by simp [K],by simp⟩
  | succ t ht ih =>
    obtain ⟨l,hw,hl,he⟩ := ih (by omega)
    have hs := h.advance ht hi
    have hg := h.pos_g ht hi
    have hj := jmono ht
    by_cases he' : 1 < g t
    · have hx : (X t).Coprime 10 := by
        rw [X,add_comm,Nat.coprime_add_mul_left_left]; decide
      have hd : g t ∣ X t := Nat.gcd_dvd_right _ _
      have hv : g t ∣ a (t+1) :=
        (Nat.dvd_add_iff_left (dvd_refl (g t))).mpr
          (hs.symm ▸ (Nat.gcd_dvd_left (a t) (X t) : g t ∣ a t))
      refine ⟨g t::l,Word.link he' (by unfold C X; omega) ?_ (hx.of_dvd_left hd) ?_,?_,?_⟩
      · rw [show C (t+1)-10=X t+10*a (t+1) by unfold C X; omega]
        exact dvd_add hd (dvd_mul_of_dvd_right hv _)
      · rwa [show C (t+1)+10*(g t-1)=C t by unfold C X; omega]
      · rw [List.length_cons,hl,K,K,J.eq_2 t,if_pos he']; omega
      · intro r hr
        rcases List.mem_cons.mp hr with rfl|hr
        · exact ⟨t,ht,by omega,he',rfl⟩
        obtain ⟨i,h1,h2,h3,h4⟩ := he r hr
        exact ⟨i,h1,by omega,h3,h4⟩
    · refine ⟨l,?_,?_,?_⟩
      · rwa [show C (t+1)=C t by unfold C X; omega]
      · rw [hl,K,K,J.eq_2 t,if_neg he',add_zero]
      · intro r hr
        obtain ⟨i,h1,h2,h3,h4⟩ := he r hr
        exact ⟨i,h1,by omega,h3,h4⟩

theorem bound_by_sizes (S : Finset ℕ) (hs : ∀ i, b < i → i < n → 1 < g i → g i ∈ S) :
    K b n ≤ Word.bound S.card := by
  obtain ⟨l,hw,hl,he⟩ := h.word h.lt le_rfl
  rw [← hl]
  apply hw.size
  intro r hr
  obtain ⟨i,h1,h2,h3,rfl⟩ := he r hr
  exact hs i h1 h2 h3

theorem four_sizes (hk : 28 ≤ K b n) (S : Finset ℕ)
    (hs : ∀ i, b < i → i < n → 1 < g i → g i ∈ S) : 4 ≤ S.card := by
  have hb := h.bound_by_sizes S hs
  by_contra! he
  have ha : Word.bound S.card ≤ 27 := by interval_cases S.card <;> decide
  omega

end Cycle
end ZeroSpacing


#print axioms ZeroSpacing.Cycle.four_sizes
