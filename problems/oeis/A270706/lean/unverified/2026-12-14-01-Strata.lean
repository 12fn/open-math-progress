import Dyad
namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

lemma direct_fine {N : ℝ} {B : ℕ} {s : Finset ℕ} (hw : Window B s)
    (h : (B:ℝ)^144 ≤ N) : rel (sizeW B s) (1+log N) ≤ 1/25 := by
  have hb := hw.1
  have hl := log_large hb
  have hlog := Real.log_le_log (by positivity : (0:ℝ)<(B:ℝ)^144) h
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have he : 44*sizeW B s/(1+log N) ≤ 4/5 :=
    (div_le_iff₀ (by linarith : (0:ℝ) < 1+log N)).mpr (by linarith [(size_bound hw).2])
  have hw0 : 0 ≤ sizeW B s := by linarith [(size_bound hw).1]
  have hn : 0 < 1+log N := by linarith
  unfold rel
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 44)
    (by norm_num : (0:ℝ) ≤ 4)).trans (by norm_num)


lemma accurate_explicit {B X M : ℕ} (hm : 0 < M) (hx : 100*M ≤ X)
    (h : 7 ≤ B → M*B^144 ≤ X) (hc : ∀ p ∈ small B,M.Coprime p) (n a : ℕ) :
    |((survivors n X (small B) M a).card:ℝ) - (X:ℝ)/M * density n (small B)| ≤
      (X:ℝ)/M * density n (small B) * (1/25) := by
  by_cases hb : 7 ≤ B
  · apply (direct_sieve n X _ B (window_small hb) M a hm (by omega) hc).trans
    apply mul_le_mul_of_nonneg_left _ (mass_nn ..)
    apply direct_fine (window_small hb)
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast h hb
  · have he : small B = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp,⟨_,hi⟩,h5⟩ := small_spec.mp hp
      omega
    rw [he,show density n ∅ = 1 by simp [density],mul_one]
    apply (empty_estimate n X M a hm).trans
    have hh : (100:ℝ) ≤ (X:ℝ)/M := by rw [le_div_iff₀ (by positivity)];exact_mod_cast hx
    linarith

lemma edge_size {B H : ℕ} (hb : 7 ≤ B) : edge B H ≤ B^144 := by
  have h1 : (B+1)^8 ≤ B^9 := by
    have h := Nat.pow_le_pow_left (by omega : 7*(B+1) ≤ 8*B) 8
    rw [mul_pow,mul_pow] at h
    rw [pow_succ]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 7^8)
    apply h.trans
    have hh : 8^8 ≤ 7^8*B := le_trans (by decide) (Nat.mul_le_mul_left _ hb)
    exact (Nat.mul_le_mul_right _ hh).trans_eq (by ring)
  apply (min_le_left ..).trans
  rw [floorP,max_eq_right (by omega)]
  have h := Nat.pow_le_pow_left h1 16
  rw [←pow_mul,←pow_mul] at h;exact h

def measure (n H B : ℕ) := (↑(5*H:ℕ):ℝ)/5 * density n (small B)
lemma measure_pos {H : ℕ} (ht : 100000 ≤ H) (n B : ℕ) : 0 < measure n H B :=
  mul_pos (by positivity) (density_pos (small_admissible _) _)

open Sift (share_coprime)
lemma per_prime {B H p : ℕ} (ht : 100000 ≤ H) (hs : B^288 ≤ H) (hp : p ∈ basket B (edge B H)) (n a : ℕ) :
    (((track n H B a).filter (fun i : ℕ => (p:ℤ) ∣ shift n (i+1))).card:ℝ)
      ≤ (26/25)*measure n H B*4/p := by
  classical
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
  obtain ⟨hp1,hpi,hp5⟩ := small_spec.mp h1
  have hp4 : B < p := lt_of_not_ge fun h => h2 (small_spec.mpr ⟨h,hpi,hp5⟩)
  have hp0 : 0 < p := hpi.1.pos
  have hco := (Nat.coprime_primes (by decide : Nat.Prime 5) hpi.1).mpr hp5.ne
  have hc : ∀ q ∈ small (B), (5*p).Coprime q := by
    intro q hq
    obtain ⟨hq1,hqi,_⟩ := small_spec.mp hq
    exact Nat.coprime_mul_iff_left.mpr ⟨share_coprime _ q hq,
      (Nat.coprime_primes hpi.1 hqi.1).mpr (by omega)⟩
  have hlen : 7 ≤ B → 5*p*B^144 ≤ 5*H := by
    intro hb
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    apply (Nat.mul_le_mul_right _ (hp1.trans (edge_size hb))).trans
    rw [←pow_add];exact hs
  have hshort : 100*(5*p) ≤ 5*H := by
    have := hp1.trans (min_le_right ..)
    omega
  let r (j : ℕ) := survivors n (5*H) (small (B)) (5*p) (Nat.chineseRemainder hco a j).val
  have hr (j) : ((r j).card:ℝ) ≤ (26/25)*measure n H B/p := by
    have h := accurate_explicit (by positivity) hshort hlen hc n (Nat.chineseRemainder hco a j).val
    have h' : (↑(5*H:ℕ):ℝ)/(↑(5*p:ℕ):ℝ)*density n (small (B)) = measure n H B/p := by
      rw [measure,Nat.cast_mul]; norm_num;ring
    rw [h'] at h
    unfold r
    rw [mul_div_assoc]
    linarith [(abs_le.mp h).2]
  have he : ((track n H B a).filter (fun i : ℕ => ¬(p:ℤ) ∣ shift n (i+1))) =
      survivors n (5*H) (insert p (small (B))) 5 a := by
    ext i
    simp only [track,mem_filter,mem_survivors,Avoids,forall_mem_insert]
    tauto
  have hc' := card_filter_add_card_filter_not (s := track n H B a)
    (fun i : ℕ => (p:ℤ) ∣ shift n (i+1))
  rw [he] at hc'
  have hpart :
      (survivors n (5*H) (insert p (small (B))) 5 a).card +
        ∑ j ∈ rootsAt n p, (r j).card = (track n H B a).card :=
    survivor_partition hco hp0 .. 
  have eq : ((track n H B a).filter (fun i : ℕ => (p:ℤ) ∣ shift n (i+1))).card =
      ∑ j ∈ rootsAt n p, (r j).card := by omega
  rw [eq,Nat.cast_sum]
  apply (sum_le_sum fun j _ => hr j).trans
  rw [sum_const,nsmul_eq_mul,mul_comm (↑(rootsAt n p).card:ℝ),div_mul_eq_mul_div]
  have hh := measure_pos ht n B
  gcongr
  exact_mod_cast roots_bound hpi.1 hp5.le


lemma bulk_direct {H B : ℕ} (ht : 100000 ≤ H) (hs : B^288 ≤ H) (n a : ℕ) :
    24/25 * measure n H B ≤ (track n H B a).card ∧
      ((track n H B a).card:ℝ) ≤ 26/25 * measure n H B := by
  have hlen : 7 ≤ B → 5*B^144 ≤ 5*H := fun h => Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_right (by omega : 0 < B) (by decide : 144 ≤ 288)).trans hs)
  have h := accurate_explicit (by decide) (by omega) hlen (share_coprime _) n a
  have h1 := abs_le.mp h
  norm_num only [Nat.cast_ofNat] at h1
  unfold measure track
  constructor <;> linarith

def cost (n B H i : ℕ) := ((basket B (edge B H)).filter (fun p : ℕ => (p:ℤ) ∣ shift n (i+1))).card

lemma cost_sum {H B : ℕ} (ht : 100000 ≤ H) (hs : B^288 ≤ H) (n a : ℕ) :
    (∑ i ∈ track n H B a, (cost n B H i:ℝ)) ≤ 6656/125 * measure n H B := by
  have he (s : Finset ℕ) (f : ℕ → Prop) [DecidablePred f] :
      ((s.filter f).card:ℝ) = ∑ i ∈ s, if f i then (1:ℝ) else 0 := by simp
  simp only [cost,he]
  rw [sum_comm]
  have hm := measure_pos ht n B
  calc
    _ ≤ ∑ p ∈ basket B (edge B H), 26/25 * measure n H B * 4 / p := by
      refine sum_le_sum fun p hp => ?_
      rw [←he]
      exact per_prime ht hs hp n a
    _ = (26/25 * measure n H B * 4) * (∑ p ∈ basket B (edge B H), (1:ℝ)/p) := by
      rw [mul_sum]
      simp only [mul_one_div]
    _ ≤ _ := by
      apply le_trans (mul_le_mul_of_nonneg_left (basket_bound B H)
        (by positivity : (0:ℝ) ≤ 26/25 * measure n H B * 4))
      exact le_of_eq (by ring)

end
end A270706.Grid
