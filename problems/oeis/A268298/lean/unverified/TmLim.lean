import TmRatio
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

def TmLim (q n : ℕ → ℕ) (a : ℝ) : Prop :=
  Tendsto (fun i => (n i:ℝ)/q i) atTop (𝓝 a)

lemma tm_lim_sub {q n k : ℕ → ℕ} {a b : ℝ} (hn : TmLim q n a) (hk : TmLim q k b)
    (h : ∀ᶠ i in atTop, k i≤n i) : TmLim q (fun i => n i-k i) (a-b) := by
  unfold TmLim at *
  refine (hn.sub hk).congr' ?_
  filter_upwards [h] with i hi
  rw [Nat.cast_sub hi,sub_div]

lemma tm_lim_min {q n k : ℕ → ℕ} {a : ℝ} (hn : TmLim q n a) (hk : TmLim q k a)
    (hq : Tendsto q atTop atTop) : TmLim q (fun i => min (n i) (k i)) a := by
  unfold TmLim at *
  have h := hn.min hk
  rw [min_self] at h
  refine h.congr' ?_
  filter_upwards [hq.eventually (eventually_gt_atTop 0)] with i hi
  rw [Nat.cast_min,min_div_div_right (by positivity)]

lemma tm_choose_identity {n m k j : ℕ} (hj : j≤k) (hm : j≤ m) :
    n.choose k*(k.choose j*(n-j).choose (m-j)) =
    m.choose j*(n.choose m*(n-j).choose (k-j)) := by
  rw [←mul_assoc,Nat.choose_mul hj,mul_right_comm,←Nat.choose_mul hm]
  ring

lemma tm_ratio_choose_le {q n k m j : ℕ → ℕ} {a b : ℝ} (hq : Tendsto q atTop atTop)
    (ha : 0<a) (hab : a<b) (hn : TmLim q n b) (hk : TmLim q k a)
    (hm : TmLim q m b) (hj : TmLim q j a)
    (he : ∀ᶠ i in atTop, j i≤k i ∧ k i≤n i ∧ j i≤ m i ∧ m i≤n i) :
    TmRatio q (fun i => (n i).choose (k i)) (fun i => (m i).choose (j i)) := by
  have h1 := tm_lim_sub hn hj (by filter_upwards [he] with i hi using hi.1.trans hi.2.1)
  have h2 := tm_lim_sub hm hj (by filter_upwards [he] with i hi using hi.2.2.1)
  have h3 := tm_lim_sub hn hk (by filter_upwards [he] with i hi using hi.2.1)
  have h4 := tm_thin_close hq (sub_pos.mpr hab) h1 h3
  have h5 : TfThin q (fun i => ((n i-j i).choose (k i-j i):ℤ)) := by
    refine tf_thin_congr h4 ?_
    filter_upwards [he] with i hi
    rw [←Nat.choose_symm (by omega : k i-j i≤n i-j i),show n i-j i-(k i-j i)=n i-k i by omega]
  refine ⟨_,_,tm_thin_mul (tm_thin_close hq ha hk hj) (tm_thin_close hq (sub_pos.mpr hab) h1 h2),
    tm_thin_mul (tm_thin_close hq (ha.trans hab) hn hm) h5,?_⟩
  filter_upwards [he] with i hi
  constructor
  · have h6 := Nat.choose_pos hi.1
    have h7 := Nat.choose_pos (show m i-j i≤n i-j i by omega)
    positivity
  · exact_mod_cast tm_choose_identity hi.1 hi.2.2.1 (n:=n i)

lemma tm_ratio_choose {q n k m j : ℕ → ℕ} {a b : ℝ} (hq : Tendsto q atTop atTop)
    (ha : 0<a) (hab : a<b) (hn : TmLim q n b) (hk : TmLim q k a)
    (hm : TmLim q m b) (hj : TmLim q j a)
    (he : ∀ᶠ i in atTop, k i≤n i ∧ j i≤ m i) :
    TmRatio q (fun i => (n i).choose (k i)) (fun i => (m i).choose (j i)) := by
  have h1 := tm_lim_min hn hm hq
  have h2 := tm_lim_min hk hj hq
  have h3 := tm_ratio_choose_le hq ha hab hn hk h1 h2 (by filter_upwards [he] with i hi;omega)
  have h4 := tm_ratio_choose_le hq ha hab hm hj h1 h2 (by filter_upwards [he] with i hi;omega)
  exact tm_ratio_trans h3 (tm_ratio_rev h4 (by
    filter_upwards [he] with i hi
    exact_mod_cast (Nat.choose_pos hi.2).ne'))

lemma tm_thin_primes {q : ℕ → ℕ} {v : ℕ → ℤ} (hq : Tendsto q atTop atTop)
    (hv : TfThin q v) {u δ : ℝ} (hu : 0<u) (hd : 0<δ) :
    ∀ᶠ i in atTop, (∀ ℓ : ℕ, ℓ.Prime → (q i:ℝ)/u<ℓ →
      (ℓ:ℝ)<(1+δ)*((q i:ℝ)/u) → (ℓ:ℤ) ∣ v i) → v i=0 := by
  let w := fun i => if v i=0 then (1:ℤ) else v i
  have hw : TfThin q w := by
    intro ε hε
    filter_upwards [hv ε hε,tm_thin_one q ε hε] with i hi hj
    unfold w
    split <;> assumption
  have hn : ∀ᶠ i in atTop, w i≠0 := by filter_upwards with i;unfold w;split <;> simp_all
  filter_upwards [tf_thin_exclude hq hw hn hu hd] with i hi he
  by_contra hf
  apply hi
  intro ℓ hl h1 h2
  rw [show w i=v i from if_neg hf]
  simpa using Int.natAbs_dvd_natAbs.mpr (he ℓ hl h1 h2)

lemma tm_ratio_primes {q : ℕ → ℕ} {v b : ℕ → ℤ} (hq : Tendsto q atTop atTop)
    (hv : TmRatio q v b) {u δ : ℝ} (hu : 0<u) (hd : 0<δ) :
    ∀ᶠ i in atTop, (∀ ℓ : ℕ, ℓ.Prime → (q i:ℝ)/u<ℓ →
      (ℓ:ℝ)<(1+δ)*((q i:ℝ)/u) → (ℓ:ℤ) ∣ v i ∧ ¬(ℓ:ℤ) ∣ b i) → v i=0 := by
  obtain ⟨D,N,_,hN,he⟩ := hv
  filter_upwards [he,tm_thin_primes hq hN hu hd] with i hi hf hh
  have h0 : N i=0 := by
    apply hf
    intro ℓ hl h1 h2
    obtain ⟨hv,hb⟩ := hh ℓ hl h1 h2
    have h3 := dvd_mul_of_dvd_left hv (D i)
    rw [hi.2] at h3
    exact ((Nat.prime_iff_prime_int.mp hl).dvd_or_dvd h3).resolve_left hb
  exact (mul_eq_zero.mp (hi.2.trans (by rw [h0,mul_zero]))).resolve_right hi.1
