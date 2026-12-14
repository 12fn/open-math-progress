import R3i
open OMA.S_oeis_a262954
namespace A262954

namespace SplitSieve
open Finset DivSum Sift
open ArithmeticFunction
noncomputable section

theorem padded_exists (n p : ℕ) (hp : p.Prime ∧ p%4=3) :
    ∃ u : Finset ℕ, blocked n p ⊆ u ∧ u ⊆ range p ∧ u.card = 2 :=
  exists_subsuperset_card_eq (filter_subset ..) (bad_roots hp.1 hp.2 n)
    (by rw [card_range]; exact hp.1.two_le)

def padded (n p : ℕ) := if h : p.Prime ∧ p%4=3 then (padded_exists n p h).choose else ∅

theorem pad_spec (n : ℕ) {N p : ℕ} (hp : p ∈ primes N) :
    blocked n p ⊆ padded n p ∧ padded n p ⊆ range p ∧ (padded n p).card = 2 := by
  have ha := mem_primes.mp hp
  have h : p.Prime ∧ p%4=3 := ⟨ha.1,ha.2.1⟩
  rw [padded,dif_pos h]
  exact (padded_exists n p h).choose_spec

def I (n p x : ℕ) : ℝ := if x%p ∈ padded n p then 1 else 0

def Approx (S : Finset ℕ) (f : ℕ → ℝ) (m U : ℝ) : Prop :=
  |m| ≤ U ∧ ∀ a k H : ℕ, (∀ q ∈ S, q.Coprime k) →
    |(∑ i ∈ range H, f (a+k*i)) - H*m| ≤ U

theorem approx_one (S : Finset ℕ) : Approx S (fun _ => 1) 1 1 := by
  simp [Approx]

theorem len_real {p H r : ℕ} (hp : 0 < p) : |(len p H r:ℝ) - H/(p:ℝ)| ≤ 1 := by
  have h := (Rat.cast_le (K:=ℝ)).mpr (len_error (H:=H) (r:=r) hp)
  push_cast at h
  exact h

theorem sum_class (f : ℕ → ℝ) (a k H : ℕ) {p j : ℕ} (hj : j < p) :
    (∑ i ∈ range H with i%p=j, f (a+k*i)) =
    ∑ i ∈ range (len p H j), f (a+k*j+k*p*i) := by
  symm
  apply sum_bij (fun i _ => j+p*i)
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr ((len_spec hj).mp (mem_range.mp hi)),
      by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]⟩
  · intro i _ i' _ e
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) (Nat.add_left_cancel e)
  · intro i hi
    obtain ⟨hi,hr⟩ := mem_filter.mp hi
    have he : j+p*(i/p) = i := by rw [← hr,Nat.mod_add_div]
    exact ⟨i/p,mem_range.mpr ((len_spec hj).mpr (he.symm ▸ mem_range.mp hi)),he⟩
  · intro i _
    congr 1
    ring


variable {S T : Finset ℕ} {f : ℕ → ℝ} {m U : ℝ} {p N : ℕ}

theorem Approx.nn (h : Approx S f m U) : 0 ≤ U := (abs_nonneg _).trans h.1

theorem Approx.residue (h : Approx S f m U) (hp : p ∈ primes N)
    (hs : ∀ q ∈ S, q.Coprime p) (a k H : ℕ) (hk : ∀ q ∈ insert p S, q.Coprime k)
    (r : ℕ) (hr : r < p) :
    |(∑ i ∈ range H with (a+k*i)%p=r, f (a+k*i)) - H/(p:ℝ)*m| ≤ 2*U := by
  obtain ⟨j,hj,he⟩ := index_residue (a:=a) (hk p (mem_insert_self ..)) hr
  simp only [he]
  rw [sum_class f a k H hj]
  have ht := h.2 (a+k*j) (k*p) (len p H j) fun q hq =>
    Nat.coprime_mul_iff_right.mpr ⟨hk q (mem_insert_of_mem hq),hs q hq⟩
  have hl : |((len p H j:ℝ) - H/(p:ℝ))*m| ≤ U := by
    rw [abs_mul]
    exact (mul_le_mul (len_real (mem_primes.mp hp).1.pos) h.1 (abs_nonneg _) zero_le_one).trans
      (by simp)
  rw [abs_le] at *
  constructor <;> linarith

theorem Approx.hit (h : Approx S f m U) (hp : p ∈ primes N)
    (hs : ∀ q ∈ S, q.Coprime p) (n : ℕ) :
    Approx (insert p S) (fun x => I n p x * f x) (g p*m) (4*U) := by
  constructor
  · rw [abs_mul,abs_of_pos (g_range hp).1]
    apply le_trans (mul_le_mul (g_range hp).2.le h.1 (abs_nonneg _) zero_le_one)
    linarith [h.nn]
  intro a k H hk
  have h₁ := pad_spec n hp
  let v := fun r => (∑ i ∈ range H with (a+k*i)%p=r, f (a+k*i)) - H/(p:ℝ)*m
  have he : |∑ r ∈ padded n p, v r| ≤ 4*U := by
    apply le_trans (abs_sum_le_sum_abs ..)
    apply le_trans (sum_le_sum fun r hr => h.residue hp hs a k H hk r (mem_range.mp (h₁.2.1 hr)))
    rw [sum_const,h₁.2.2,nsmul_eq_mul,Nat.cast_ofNat]
    linarith
  unfold v at he
  rw [sum_sub_distrib,sum_fiberwise_eq_sum_filter,sum_const,h₁.2.2,
    nsmul_eq_mul,Nat.cast_ofNat] at he
  simp only [I,ite_mul,one_mul,zero_mul,← sum_filter]
  rw [g,show H*((2:ℝ)/p*m) = 2*(H/(p:ℝ)*m) by ring]
  exact he


theorem Approx.mono (h : Approx S f m U) {V : ℝ} (hs : S ⊆ T) (hv : U ≤ V) :
    Approx T f m V :=
  ⟨h.1.trans hv,fun a k H hk => (h.2 a k H fun q hq => hk q (hs hq)).trans hv⟩

theorem Approx.scale (h : Approx S f m U) (c : ℝ) :
    Approx S (fun x => c*f x) (c*m) (|c| * U) := by
  constructor
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h.1 (abs_nonneg _)
  intro a k H hk
  rw [← mul_sum,mul_left_comm (H:ℝ),← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (h.2 a k H hk) (abs_nonneg _)

theorem Approx.add (h : Approx S f m U) {f' : ℕ → ℝ} {m' V : ℝ} (h' : Approx S f' m' V) :
    Approx S (fun x => f x + f' x) (m+m') (U+V) := by
  constructor
  · exact (abs_add_le ..).trans (add_le_add h.1 h'.1)
  intro a k H hk
  rw [sum_add_distrib,mul_add,add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add (h.2 a k H hk) (h'.2 a k H hk))

theorem approx_sum {ι : Type*} {d : Finset ι} {F : ι → ℕ → ℝ} {M V : ι → ℝ}
    (h : ∀ i ∈ d, Approx S (F i) (M i) (V i)) :
    Approx S (fun x => ∑ i ∈ d, F i x) (∑ i ∈ d, M i) (∑ i ∈ d, V i) := by
  constructor
  · exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => (h i hi).1)
  intro a k H hk
  rw [sum_comm,mul_sum,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => (h i hi).2 a k H hk)

theorem Approx.linear (h : Approx S f m U) (hp : p ∈ primes N)
    (hs : ∀ q ∈ S, q.Coprime p) (n : ℕ) {a b : ℝ} (ha : |a| ≤ 4) (hb : |b| ≤ 4) :
    Approx (insert p S) (fun x => (a+b*I n p x)*f x) ((a+b*g p)*m) (20*U) := by
  have he := ((h.mono (subset_insert p S) le_rfl).scale a).add ((h.hit hp hs n).scale b)
  simp only [add_mul,mul_assoc]
  exact he.mono (Subset.refl _) (by linarith only [mul_le_mul_of_nonneg_right ha h.nn,mul_le_mul_of_nonneg_right hb h.nn])


def Y (n p x : ℕ) := odds p - (1+odds p)*I n p x

def Yd (n : ℕ) (s : Finset ℕ) (x : ℕ) := ∏ p ∈ s, Y n p x

theorem odds_le (hp : p ∈ primes N) : odds p ≤ 2 := by
  have ht := (mem_primes.mp hp).2.1
  have hg : g p ≤ 2/3 := by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by exact_mod_cast (show 3 ≤ p by omega))
  rw [odds,div_le_iff₀ (sub_pos.mpr (g_range hp).2)]
  linarith

theorem one_Y (n x : ℕ) (hp : x%p ∈ padded n p) : Y n p x = -1 := by
  rw [Y,I,if_pos hp]; ring

theorem zero_Y (n x : ℕ) (hp : x%p ∉ padded n p) : Y n p x = odds p := by
  rw [Y,I,if_neg hp]; ring

theorem Approx.Y_single (h : Approx S f m U) (hp : p ∈ primes N)
    (hs : ∀ q ∈ S, q.Coprime p) (n : ℕ) :
    Approx (insert p S) (fun x => Y n p x*f x) 0 (20*U) := by
  have he := h.linear hp hs n (a:=odds p) (b:=-(1+odds p))
    (by rw [abs_of_pos (odds_pos hp)]; linarith [odds_le hp])
    (by rw [abs_le]; constructor <;> linarith [odds_le hp,odds_pos hp])
  have hi : odds p + -(1+odds p)*g p = 0 := by linarith [g_mul_odds hp]
  rw [hi,zero_mul] at he
  simpa only [Y,neg_mul,sub_eq_add_neg] using he

theorem Approx.Y_double (h : Approx S f m U) (hp : p ∈ primes N)
    (hs : ∀ q ∈ S, q.Coprime p) (n : ℕ) :
    Approx (insert p S) (fun x => Y n p x^2*f x) (odds p*m) (20*U) := by
  have hu : odds p ^ 2 ≤ 4 := by nlinarith [odds_pos hp,odds_le hp]
  have he := h.linear hp hs n (a:=odds p^2) (b:=1-odds p^2)
    (by rw [abs_of_nonneg (sq_nonneg _)]; exact hu)
    (by rw [abs_le]; constructor <;> linarith [sq_nonneg (odds p)])
  have hi : odds p^2 + (1-odds p^2)*g p = odds p := by
    linarith only [g_mul_odds hp,congrArg (fun x => odds p*x) (g_mul_odds hp)]
  have hh (x : ℕ) : Y n p x^2 = odds p^2 + (1-odds p^2)*I n p x := by
    unfold Y I
    split <;> ring
  simp only [hh]
  rwa [hi] at he

end
end SplitSieve

end A262954
