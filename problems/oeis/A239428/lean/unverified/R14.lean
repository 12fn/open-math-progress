import R13
namespace A239428.Four
open OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Nat hiding log
open Finset
open Real (log)

def candidates (Y t j k : ℕ) (a b c d : Bool) :=
  (Triple.candidates Y t j a b c).filter fun x => gateAt k d (t-x)

theorem back_avoid {p x t : ℕ} {c : Bool} (hpp : p.Prime) (hl : 2 < p)
    (hu : p < t-x) (hc : gateAt 0 c (t-x)) :
    x%p ≠ back p (t%p) (rootAt p c) := by
  intro he
  have hh : rootAt p c + x%p ≡ t-x + x%p [MOD p] := by
    unfold Nat.ModEq
    rw [Nat.add_mod_mod (t-x),Nat.sub_add_cancel (by omega),he]
    exact back_add (Nat.mod_lt t hpp.pos) (rootAt_lt hl c)
  have hg := Nat.ModEq.add_right_cancel' _ hh
  exact rootAt_avoid hpp hl hu hc
    ((show (t-x)%p = rootAt p c % p from hg.symm).trans (Nat.mod_eq_of_lt (rootAt_lt hl c)))

theorem roots {K Y t j k p : ℕ} (_hk : 8 ≤ K) (hj : 0 < j) (hk' : 0 < k)
    (hK : 2*j+1 ≤ K) (hK' : 2*k+1 ≤ K) (hp : p ∈ allowed K Y t j k)
    (a b c d : Bool) :
    (support (candidates Y t j k a b c d) p).card + 4 ≤ p := by
  obtain ⟨hpp,hl,hu⟩ := prime_info.mp (allowed_sub _ _ _ _ _ hp)
  obtain ⟨hp₁,hp₂⟩ := mem_inter.mp hp
  have h₁ := rootAt_lt (by omega : 2 < p) a
  have h₂ := rootAt_lt (by omega : 2 < p) b
  have h₃ := rootAt_lt (by omega : 2 < p) c
  have h₄ := rootAt_lt (by omega : 2 < p) d
  let v := back p (rootAt p b) j
  let w := back p (t%p) (rootAt p c)
  let z := back p ((t+k)%p) (rootAt p d)
  have hv : v < p := Nat.mod_lt _ hpp.pos
  have hw : w < p := Nat.mod_lt _ hpp.pos
  have hz : z < p := Nat.mod_lt _ hpp.pos
  have hv' : j+v ≡ rootAt p b [MOD p] :=
    (back_add h₂ (by omega : j < p)).trans (Nat.mod_eq_of_lt h₂).symm
  have hw' : rootAt p c + w ≡ t [MOD p] := back_add (Nat.mod_lt _ hpp.pos) h₃
  have hz' : rootAt p d + z ≡ t+k [MOD p] := back_add (Nat.mod_lt _ hpp.pos) h₄
  obtain ⟨hc₁,hc₂⟩ := cross_neq (a := a) hp₁ hv' c
  obtain ⟨hd₁,hd₂⟩ := cross_neq (a := a) hp₂ hv' d
  refine support_four h₁ hv hw hz ?_ hc₁ hd₁ hc₂ hd₂ ?_ ?_
  · intro he
    rw [← he] at hv'
    exact separated hj (by omega) a b hv'
  · intro he
    have h := (hw'.add (Nat.ModEq.refl k)).trans hz'.symm
    rw [← he, show rootAt p c + w + k = k + rootAt p c + w by omega] at h
    exact separated hk' (by omega) c d (Nat.ModEq.add_right_cancel' _ h)
  intro x hx
  obtain ⟨hx,hd⟩ := mem_filter.mp hx
  obtain ⟨hx,hb⟩ := mem_filter.mp hx
  obtain ⟨hx,hxl,hyl,ha,hc⟩ := mem_filter.mp hx
  have he := mem_range.mp hx
  refine ⟨rootAt_avoid hpp (by omega) (by omega) ha,?_,
    back_avoid hpp (by omega) (by omega) hc,?_⟩
  · intro h
    apply rootAt_avoid (b := b) hpp (by omega) (by omega : p < x+j)
      (show gateAt 0 b (x+j) from hb)
    rw [add_comm,Nat.add_mod,Nat.mod_eq_of_lt (by omega : j < p),h]
    exact back_add h₂ (by omega)
  · apply back_avoid (t := t+k) (c := d) hpp (by omega) (by omega)
    rw [show t+k-x=t-x+k by omega]
    exact hd

structure Settings (K Y X h : ℕ) : Prop extends Triple.Settings K Y X h where
  bound : 32 * Nat.log 2 (discriminant (2*X)) ≤ K

noncomputable def error (K Y X : ℕ) : ℝ :=
  2048 * X * (1+10*log K)^4 / (Triple.base 8 * log Y)^4

theorem candidate_bound {K Y X h t j k : ℕ} (s : Settings K Y X h)
    (ht : 2 ≤ t) (ht' : t < X) (hj : 1 ≤ j) (hj' : j ≤ 2*h)
    (hk : 1 ≤ k) (hk' : k ≤ 2*h) (hz : t+k+j ≤ 2*X) (a b c d : Bool) :
    ((candidates Y t j k a b c d).card:ℝ) ≤ error K Y X := by
  have hs := allowed_sub K Y t j k
  have he := omitted_card (Y := Y) s.hk ht hz s.bound
  have hr := reciprocal_bound s.hk he (fun _ h => (prime_info.mp (mem_sdiff.mp h).1).2.1.le)
  have hA : candidates Y t j k a b c d ⊆ range X :=
    (filter_subset ..).trans ((filter_subset ..).trans ((filter_subset ..).trans (range_mono ht')))
  have ht := sieve4 s.hk s.hy hs hr s.hx hA
    (fun _ h => roots s.hk hj hk (by have := s.hh;omega) (by have := s.hh;omega) h a b c d)
  have hl := Real.log_pos (by exact_mod_cast (show 1 < Y from
      lt_of_lt_of_le (by have := s.hk;omega) s.hy) : (1:ℝ) < Y)
  have := Triple.base_pos 8
  apply (le_div_iff₀ (by positivity : (0:ℝ) < (Triple.base 8 * log Y)^4)).mpr
  have h₁ := Real.log_natCast_nonneg K
  have hu := pow_le_pow_left₀ (mul_nonneg this.le hl.le)
    (mul_le_mul_of_nonneg_right (Triple.base_lower s.hk) hl.le) 4
  rw [← Triple.base_sq] at ht
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) (candidates Y t j k a b c d).card),
    mul_le_mul_of_nonneg_right ht (show 0 ≤ (1+10*log K)^4 by positivity)]
end A239428.Four
