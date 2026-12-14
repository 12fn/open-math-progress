import Exact
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem Records.contains {u t i : ℕ} {l : List ℕ} (h : Records u t l)
    (hu : u ≤ i) (ht : i < t) (hi : 1 < g i) : g i ∈ l := by
  induction h with
  | start => omega
  | @idle t l h hg ih =>
    have hn : i ≠ t := by rintro rfl;omega
    exact ih (by omega)
  | @hit t l h hg ih =>
    rcases eq_or_lt_of_le (show i ≤ t by omega) with rfl|hl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hl)

theorem closePrime.exact {b n w i : ℕ} (h : closePrime b n w i) (hl : g i ≤ w+1) :
    gapTime b n i = g i := by
  obtain ⟨_,e,he,he',_⟩ := h
  by_cases hp : 0 < e
  · have := Nat.le_mul_of_pos_right (w+1) hp
    omega
  omega

theorem Records.primes {b n w u t : ℕ} {l : List ℕ} (h : Records u t l)
    (he : ∀ i, u ≤ i → i < t → 1 < g i → closePrime b n w i) :
    ∀ p ∈ l.toFinset, Nat.Prime p ∧ Nat.Coprime p 5 := by
  intro p hp
  obtain ⟨i,h1,h2,h3,rfl⟩ := h.mem (List.mem_toFinset.mp hp)
  have hx : (X i).Coprime 10 := by rw [X,add_comm,Nat.coprime_add_mul_left_left];decide
  exact ⟨(he i h1 h2 h3).1,(hx.of_dvd_left (Nat.gcd_dvd_right _ _)).of_dvd_right (by decide)⟩

theorem Cycle.short_exact {b n w u t : ℕ} {l : List ℕ} (h : Cycle b n)
    (hu : b < u) (ht : t ≤ n) (hr : Records u t l)
    (he : ∀ i, u ≤ i → i < t → 1 < g i → closePrime b n w i) :
    Word.shortSmall l w (4^l.toFinset.card) := by
  intro v hv ha
  obtain ⟨x,y,hx,hy,hv'⟩ := hr.block hv
  have hc : ∀ i, x ≤ i → i < y → 1 < g i → gapTime b n i = g i := by
    intro i h1 h2 hg
    exact (he i (hx.trans h1) (h2.trans_le hy) hg).exact ((ha _ (hv'.contains h1 h2 hg)).trans (by omega))
  have hh := (h.exact_cover hv' (hu.trans_le hx) (hy.trans ht) hc).2
  apply covered_length (hr.primes he) (u:=nextLevel b n x)
  intro j hj
  obtain ⟨p,hp,hd⟩ := hh j hj
  exact ⟨p,List.mem_toFinset.mpr (hv.subset hp),hd⟩


def alphabetBase (s : ℕ) := 40*(s+1)^2*4^s
def alphabetBound (s : ℕ) := alphabetBase s ^ (s*(s+2))

theorem base_pos (s : ℕ) : 0 < alphabetBase s := by unfold alphabetBase; positivity

theorem alphabet_mono {s r : ℕ} (hs : s ≤ r) : alphabetBound s ≤ alphabetBound r := by
  apply le_trans (Nat.pow_le_pow_left (show alphabetBase s ≤ alphabetBase r from
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      (Nat.pow_le_pow_right (by decide) hs)) _)
  exact Nat.pow_le_pow_right (base_pos _) (Nat.mul_le_mul hs (by omega))

theorem Cycle.diverse {b n z : ℕ} (h : Cycle b n) (hs : PrimeStretch b n z) :
    ∃ S : Finset ℕ, S ⊆ sizes b n ∧ (∀ p ∈ S, Nat.Prime p) ∧ 2^z < alphabetBound S.card := by
  obtain ⟨u,t,hu,hut,ht,hj,he⟩ := hs
  obtain ⟨l,hr,hw⟩ := h.full_record hu hut ht
  let S := l.toFinset
  have hp := hr.primes he
  refine ⟨S,?_,fun p hv => (hp p hv).1,?_⟩
  · intro p hv
    obtain ⟨i,h1,h2,hg,rfl⟩ := hr.mem (List.mem_toFinset.mp hv)
    exact mem_image_of_mem _ (mem_events.mpr ⟨⟨hu.trans_le h1,h2.trans_le ht⟩,hg⟩)
  have hl : 2^z ≤ l.length := by have := hr.size;omega
  by_cases hc : alphabetBase S.card^S.card ≤ 2^(2*z)
  · have hh := h.short_exact hu ht hr he
    have h1 := hw.guarded_count hh (fun _ hx => List.mem_toFinset.mpr hx)
      (fun p h => (hp p h).1.one_lt) (by positivity) le_rfl hc
    exact (Nat.lt_succ_of_le hl).trans_le h1
  · have hh : 2^z ≤ (2:ℕ)^(2*z) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (hh.trans_lt (not_le.mp hc)).trans_le (Nat.pow_le_pow_right (base_pos _)
      (Nat.le_mul_of_pos_right _ (by omega)))

def primeEvents (b n : ℕ) := (sizes b n).filter Nat.Prime

theorem Cycle.diverse_count {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime)
    (hr : RatioFour b n) : 2^(stretchExp b) < alphabetBound (primeEvents b n).card := by
  obtain ⟨S,h1,h2,h3⟩ := h.diverse (h.prime_stretch hc hr)
  exact h3.trans_le (alphabet_mono (card_le_card (show S ⊆ primeEvents b n from
    fun p hp => mem_filter.mpr ⟨h1 hp,h2 p hp⟩)))

end ZeroSpacing

