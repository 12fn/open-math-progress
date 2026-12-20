import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Finset
namespace Seeds

abbrev Word := ℕ → ℤ
def Signs (x : Word) := ∀ i, x i * x i = 1

def corr (x y : Word) (L k : ℕ) := ∑ i ∈ range (L - k), x i * y (i+k)
def ac (x : Word) (L k : ℕ) := corr x x L k
def lprod (x : Word) (L k : ℕ) := ∏ i ∈ range (L - k), x i * x (i+k)
def mir (x : Word) (N i : ℕ) := x i * x (N-i)

def Blocks (a b : Word) (n : ℕ) :=
  ∀ k, 0 < k → k < n → ac a (n-1) k + ac b (n+1) k = 0


variable {a b x : Word} {n L k : ℕ}

lemma unit_prod {s t : ℤ} (hs : s*s=1) (ht : t*t=1) : (s*t)*(s*t)=1 := by
  rw [show (s*t)*(s*t) = (s*s)*(t*t) by ring, hs, ht, one_mul]

lemma mir_unit (hx : Signs x) (N i : ℕ) : mir x N i * mir x N i = 1 :=
  unit_prod (hx i) (hx _)

lemma mir_sym (x : Word) {N i : ℕ} (h : i ≤ N) : mir x N (N-i) = mir x N i := by
  unfold mir
  rw [Nat.sub_sub_self h, mul_comm]

lemma count_neg (f : Word) (hf : Signs f) (len : ℕ) :
    ∃ r : ℕ, (∑ i ∈ range len, f i) = (len:ℤ) - 2*r ∧
      (∏ i ∈ range len, f i) = (-1:ℤ)^r := by
  induction len with
  | zero => exact ⟨0, by simp⟩
  | succ l ih =>
    obtain ⟨r,hs,hp⟩ := ih
    rw [sum_range_succ,prod_range_succ,hs,hp]
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp (hf l) with h|h
    · exact ⟨r, by rw [h.1]; omega, by rw [h.1, mul_one]⟩
    · exact ⟨r+1, by rw [h.1]; omega, by rw [h.1,pow_succ]⟩

lemma prod_zero (hx : Signs x) (L : ℕ) : lprod x L 0 = 1 := by
  unfold Signs at hx
  simp [lprod, hx]

lemma prod_step (hx : Signs x) (hk : k < L) :
    lprod x L k * lprod x L (k+1) = mir x (L-1) k := by
  let d := L-(k+1)
  have hd : L-k = d+1 := by unfold d; omega
  have cancel (f : Word) (hf : Signs f) :
      (∏ i ∈ range d, f i)*(∏ i ∈ range d, f i) = 1 := by
    rw [← prod_mul_distrib]
    unfold Signs at hf
    simp [hf]
  unfold lprod mir
  rw [hd, prod_mul_distrib, prod_mul_distrib, prod_range_succ,
    prod_range_succ' (fun i => x (i+k)), Nat.zero_add]
  simp only [show L-1-k=d by unfold d; omega, show ∀ i, i+1+k=i+(k+1) by intros; omega]
  let p := ∏ i ∈ range d, x i
  let q := ∏ i ∈ range d, x (i+(k+1))
  change (p*x d)*(q*x k)*(p*q) = x k*x d
  have hp : p*p=1 := cancel x hx
  have hq : q*q=1 := cancel (fun i => x (i+(k+1))) (fun i => hx _)
  calc
    _ = (p*p)*(q*q)*(x k*x d) := by ring
    _ = _ := by rw [hp,hq,one_mul,one_mul]

lemma balanced (ha : Signs a) (hb : Signs b) (h : Blocks a b n)
    (lo : 0 < k) (hi : k < n) :
    lprod a (n-1) k * lprod b (n+1) k = (-1:ℤ)^(n-k) := by
  obtain ⟨r,hr,pr⟩ := count_neg (fun i => a i * a (i+k))
    (fun i => unit_prod (ha i) (ha _)) (n-1-k)
  obtain ⟨s,hs,ps⟩ := count_neg (fun i => b i * b (i+k))
    (fun i => unit_prod (hb i) (hb _)) (n+1-k)
  have H := h k lo hi
  unfold ac corr at H
  rw [hr,hs] at H
  unfold lprod
  rw [pr,ps, ← pow_add, show r+s=n-k by omega]

lemma adjacent (ha : Signs a) (hb : Signs b) (hk : k < n-1) :
    mir a (n-2) k * mir b n k =
      (lprod a (n-1) k * lprod b (n+1) k) *
      (lprod a (n-1) (k+1) * lprod b (n+1) (k+1)) := by
  have hq := prod_step hb (show k<n+1 by omega)
  rw [Nat.add_sub_cancel] at hq
  rw [show n-2=n-1-1 by omega, ← prod_step ha hk, ← hq]
  ring


lemma mirror_rule (ha : Signs a) (hb : Signs b) (h : Blocks a b n)
    (hk : k < n-1) :
    mir a (n-2) k * mir b n k = if k=0 then (-1:ℤ)^(n-1) else -1 := by
  rw [adjacent ha hb hk]
  by_cases hk0 : k=0
  · subst k
    rw [if_pos rfl, prod_zero ha,prod_zero hb,one_mul,one_mul]
    exact balanced ha hb h (by omega) (by omega)
  rw [if_neg hk0, balanced ha hb h (by omega) (by omega),
    balanced ha hb h (by omega) (by omega), ← pow_add, neg_one_pow_eq_pow_mod_two,
    show (n-k+(n-(k+1)))%2=1 by omega, pow_one]

lemma mirror_one (ha : Signs a) (hb : Signs b) (h : Blocks a b n) (hn : 3 ≤ n) :
    mir b n 1 = -mir b n 0 := by
  have H := balanced ha hb h (show 0<n-1 by omega) (by omega)
  unfold lprod at H
  rw [Nat.sub_self, prod_range_zero, one_mul, show n+1-(n-1)=1+1 by omega,
      prod_range_succ, prod_range_succ, prod_range_zero, one_mul,
      Nat.zero_add, show 1+(n-1)=n by omega, show n-(n-1)=1 by omega, pow_one] at H
  have prod : mir b n 1 * mir b n 0 = -1 := by
    unfold mir
    rw [Nat.sub_zero, ← H]
    ring
  calc
    _ = mir b n 1 * (mir b n 0 * mir b n 0) := by rw [mir_unit hb,mul_one]
    _ = _ := by rw [← mul_assoc, prod, neg_one_mul]

lemma mirror_two_step (ha : Signs a) (hb : Signs b) (h : Blocks a b n) (i : ℕ)
    (hi : i+2 < n) :
    mir b n (i+2) = if i=0 then -((-1:ℤ)^(n-1))*mir b n 0 else mir b n i := by
  have H := mirror_rule ha hb h (show i<n-1 by omega)
  have G := mirror_rule ha hb h (show n-2-i<n-1 by omega)
  rw [if_neg (by omega),mir_sym a (show i≤n-2 by omega),
      show n-2-i=n-(i+2) by omega, mir_sym b (show i+2≤n by omega)] at G
  apply mul_left_cancel₀ (show mir a (n-2) i ≠ 0 from
    fun h0 => by have := mir_unit ha (n-2) i; rw [h0,zero_mul] at this; omega)
  rw [G]
  by_cases hi0 : i=0
  · subst i
    rw [if_pos rfl] at H ⊢
    rw [mul_left_comm,H,neg_mul,← mul_pow,neg_mul_neg,one_mul,one_pow]
  · rw [if_neg hi0] at H ⊢
    exact H.symm

theorem mirrors (ha : Signs a) (hb : Signs b) (h : Blocks a b n) (hn : 3 ≤ n) :
    (∀ i, 0 < i → i < n → mir b n i =
      (if n%2=1 then -1 else (-1:ℤ)^i) * mir b n 0) ∧
    (∀ i, i ≤ n-2 → mir a (n-2) i =
      (if n%2=1 then 1 else -((-1:ℤ)^i)) * mir b n 0) := by
  have q (i : ℕ) (lo : 0<i) (hi : i<n) :
      mir b n i = (if n%2=1 then -1 else (-1:ℤ)^i) * mir b n 0 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      match i with
      | 0 => omega
      | 1 => simp [mirror_one ha hb h hn]
      | j+2 =>
        rw [mirror_two_step ha hb h j hi]
        by_cases hz : j=0
        · subst j
          rw [if_pos rfl, neg_one_pow_eq_pow_mod_two (n-1)]
          split
          · rw [show (n-1)%2=0 by omega, pow_zero]
          · rw [show (n-1)%2=1 by omega, pow_one]; ring
        · rw [if_neg hz, ih j (by omega) (by omega) (by omega), pow_add]
          simp
  refine ⟨q, ?_⟩
  intro i hi
  have H := mirror_rule ha hb h (show i<n-1 by omega)
  have sq := mir_unit hb n i
  have I : mir a (n-2) i = (if i=0 then (-1:ℤ)^(n-1) else -1)*mir b n i := by
    rw [← H,mul_assoc,sq,mul_one]
  rw [I]
  by_cases hz : i=0
  · subst i
    rw [if_pos rfl,neg_one_pow_eq_pow_mod_two (n-1)]
    split
    · rw [show (n-1)%2=0 by omega, pow_zero]
    · rw [show (n-1)%2=1 by omega, pow_one,pow_zero]
  rw [if_neg hz,q i (by omega) (by omega)]
  split <;> ring

theorem even_end (ha : Signs a) (hb : Signs b) (h : Blocks a b n)
    (hn : 3 ≤ n) (even : n%2=0) : mir b n 0 = (-1:ℤ)^(n/2) := by
  have mid := (mirrors ha hb h hn).1 (n/2) (by omega) (by omega)
  rw [if_neg (by omega), show mir b n (n/2)=1 by
    unfold mir; rw [show n-n/2=n/2 by omega]; exact hb _] at mid
  calc
    _ = (-1:ℤ)^(n/2) * ((-1:ℤ)^(n/2)*mir b n 0) := by
      rw [← mul_assoc, ← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]
    _ = _ := by rw [← mid, mul_one]

def conv (x : Word) (r : ℕ) := ∑ i ∈ range (r+1), x i * x (r-i)

lemma back (hx : Signs x) (N i : ℕ) : x (N-i) = mir x N i * x i := by
  unfold mir
  rw [mul_comm, ← mul_assoc,hx,one_mul]

lemma conv_unique (ha : Signs a) (hb : Signs b)
    (H : ∀ i, i<n → conv a i = conv b i) (i : ℕ) (hi : i<n) :
    a i * a 0 = b i * b 0 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => rw [ha,hb]
    | succ r =>
      have E := H (r+1) hi
      unfold conv at E
      rw [sum_range_succ, sum_range_succ', sum_range_succ (fun i => b i * b (r+1-i)),
          sum_range_succ' (fun i => b i * b (r+1-i)), Nat.sub_self,Nat.sub_zero] at E
      have HH : (∑ i ∈ range r, a (i+1)*a (r+1-(i+1))) =
                (∑ i ∈ range r, b (i+1)*b (r+1-(i+1))) := by
        apply sum_congr rfl
        intro j hj
        have hj' := mem_range.mp hj
        let s := r+1-(j+1)
        change a (j+1)*a s = b (j+1)*b s
        calc
          _ = a (j+1)*a s*(a 0*a 0) := by rw [ha,mul_one]
          _ = (a (j+1)*a 0)*(a s*a 0) := by ring
          _ = (b (j+1)*b 0)*(b s*b 0) := by
              rw [ih (j+1) (by omega) (by omega), ih s (by unfold s; omega) (by unfold s; omega)]
          _ = b (j+1)*b s*(b 0*b 0) := by ring
          _ = _ := by rw [hb,mul_one]
      rw [HH,mul_comm (a 0),mul_comm (b 0)] at E
      omega

lemma odd_convs (ha : Signs a) (hb : Signs b) (h : Blocks a b n)
    (hn : 3 ≤ n) (odd : n%2=1) (r : ℕ) (hr : r<n-2) :
    conv a r = conv (fun i => b (i+1)) r := by
  let k := n-2-r
  have hk : 0<k := by unfold k; omega
  have hkn : k<n := by unfold k; omega
  obtain ⟨q,p⟩ := mirrors ha hb h hn
  simp only [odd, if_true,one_mul,neg_one_mul] at q p
  let e := mir b n 0
  have A : ac a (n-1) k = e * conv a r := by
    unfold ac corr conv
    rw [show n-1-k=r+1 by unfold k; omega, mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [show j+k=n-2-(r-j) by unfold k; omega, back ha, p _ (by omega)]
    unfold e
    ring
  have B : ac b (n+1) k = -(e * conv (fun i => b (i+1)) r) := by
    unfold ac corr conv
    rw [show n+1-k=r+1+1+1 by unfold k; omega, sum_range_succ, sum_range_succ',
        Nat.zero_add,show r+1+1+k=n by unfold k; omega]
    have edges : b 0*b k+b (r+1+1)*b n = 0 := by
      rw [show k=n-(r+1+1) by unfold k; omega,back hb,q _ (by omega) (by omega)]
      unfold mir
      rw [Nat.sub_zero]
      calc
        _ = -(b 0*b 0)*(b (r+1+1)*b n) + b (r+1+1)*b n := by ring
        _ = _ := by rw [hb,neg_one_mul,neg_add_cancel]
    rw [add_assoc, edges, add_zero, ← neg_mul, mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [show j+1+k=n-(r-j+1) by unfold k; omega, back hb, q _ (by omega) (by omega)]
    unfold e
    ring
  have eq := h k hk hkn
  rw [A,B,← sub_eq_add_neg,sub_eq_zero] at eq
  apply mul_left_cancel₀ _ eq
  intro hz
  have he : e*e=1 := mir_unit hb n 0
  rw [hz,zero_mul] at he
  omega

theorem odd_excluded (ha : Signs a) (hb : Signs b) (h : Blocks a b n)
    (hn : 5 ≤ n) (odd : n%2=1) : False := by
  have U := conv_unique ha (b:=fun i => b (i+1)) (fun i => hb _)
    (odd_convs ha hb h (by omega) odd)
  have one := U 1 (by omega)
  have other := U (n-2-1) (by omega)
  have I : mir a (n-2) 1 = mir b n 2 := by
    unfold mir
    calc
      _ = a 1 * a (n-2-1) * (a 0 * a 0) := by rw [ha,mul_one]
      _ = (a 1*a 0) * (a (n-2-1)*a 0) := by ring
      _ = (b 2*b 1) * (b (n-2)*b 1) := by
        rw [one,other,show n-2-1+1=n-2 by omega]
      _ = b 2*b (n-2) * (b 1*b 1) := by ring
      _ = _ := by rw [hb,mul_one]
  obtain ⟨q,p⟩ := mirrors ha hb h (by omega)
  rw [p _ (by omega),q 2 (by omega) (by omega),if_pos odd,if_pos odd,one_mul,neg_one_mul] at I
  have zero : mir b n 0 = 0 := by omega
  have H := mir_unit hb n 0
  rw [zero,zero_mul] at H
  omega

-- In the even-n case the reversal condition alone kills every odd lag.
lemma odd_lag (hx : Signs x) (s : ℤ) (hs : s*s=1)
    (rev : ∀ i, i<L → mir x (L-1) i = (-1:ℤ)^i * s)
    (hk : k%2=1) : ac x L k = 0 := by
  let f := fun i => x i*x (i+k)
  have Z : (∑ i ∈ range (L-k), f i) = -(∑ i ∈ range (L-k), f i) := by
    conv_lhs => rw [← sum_range_reflect]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    have hj := mem_range.mp hi
    unfold f
    rw [show L-k-1-i+k=L-1-i by omega, show L-k-1-i=L-1-(i+k) by omega,
        back hx (L-1) (i+k),back hx (L-1) i,rev _ (by omega),rev _ (by omega)]
    calc
      _ = ((-1:ℤ)^(i+k) * (-1)^i)*(s*s)*(x i*x (i+k)) := by ring
      _ = _ := by
        rw [← pow_add,neg_one_pow_eq_pow_mod_two,show (i+k+i)%2=1 by omega,
            pow_one,hs,mul_one,neg_one_mul]
  change (∑ i ∈ range (L-k), f i) = 0
  omega

def join (a b : Word) (cut : ℕ) : Word :=
  fun i => if i < cut then a i else b (i-cut)
def negWord (b : Word) : Word := fun i => -b i

-- Definition 3, using positive magnitudes. Negative lags interchange x and y.
def CZCP (c d : Word) (M Z : ℕ) : Prop :=
  (∀ k, (1 ≤ k ∧ k ≤ Z) ∨ (M-Z ≤ k ∧ k < M) → ac c M k + ac d M k = 0) ∧
  (∀ k, M-Z ≤ k → k < M → corr c d M k + corr d c M k = 0)

def Seed (a b : Word) (n : ℕ) : Prop :=
  Signs a ∧ Signs b ∧ CZCP (join a b (n-1)) (join a (negWord b) (n-1)) (2*n) (n-1)

lemma front_sum (a b : Word) (hn : 3 ≤ n) (hk : k<n) :
    ac (join a b (n-1)) (2*n) k + ac (join a (negWord b) (n-1)) (2*n) k =
    2*(ac a (n-1) k + ac b (n+1) k) := by
  unfold ac corr
  rw [← sum_add_distrib,show 2*n-k=(n-1)+(n+1-k) by omega,sum_range_add,
      mul_add,mul_sum,mul_sum]
  congr 1
  · rw [show n-1=(n-1-k)+k by omega] -- also rewrites the cuts, restore them
    rw [sum_range_add]
    suffices (∑ i ∈ range k,
       (join a b (n-1-k+k) (n-1-k+i) * join a b (n-1-k+k) (n-1-k+i+k) +
        join a (negWord b) (n-1-k+k) (n-1-k+i) *
        join a (negWord b) (n-1-k+k) (n-1-k+i+k))) = 0 by
      rw [this,add_zero]
      apply sum_congr (by rw [show n-1-k+k=n-1 by omega])
      intro i hi
      have := mem_range.mp hi
      simp only [join,if_pos (show i<n-1-k+k by omega),if_pos (show i+k<n-1-k+k by omega)]
      ring
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    simp only [join,negWord,if_pos (show n-1-k+i<n-1-k+k by omega),
      if_neg (show ¬n-1-k+i+k<n-1-k+k by omega)]
    ring
  · apply sum_congr rfl
    intro i _
    simp only [join,negWord,if_neg (show ¬n-1+i<n-1 by omega),
      if_neg (show ¬n-1+i+k<n-1 by omega),Nat.add_sub_cancel_left,
      show n-1+i+k-(n-1)=i+k by omega]
    ring

lemma tail (a b : Word) (hn : 3 ≤ n) (hk : n+1 ≤ k) :
    let c := join a b (n-1)
    let d := join a (negWord b) (n-1)
    ac c (2*n) k + ac d (2*n) k = 0 ∧ corr c d (2*n) k + corr d c (2*n) k = 0 := by
  dsimp only
  unfold ac corr
  constructor <;> rw [← sum_add_distrib] <;> apply sum_eq_zero <;> intro i hi <;>
    have := mem_range.mp hi <;>
    simp only [join,negWord,if_pos (show i<n-1 by omega),if_neg (show ¬i+k<n-1 by omega)] <;>
    ring

theorem reduction (ha : Signs a) (hb : Signs b) (hn : 3 ≤ n) :
    Seed a b n ↔ Blocks a b n := by
  constructor
  · intro H k hk hi
    have eq := H.2.2.1 k (.inl ⟨hk,by omega⟩)
    rw [front_sum a b hn hi] at eq
    omega
  intro h
  refine ⟨ha,hb,?_,?_⟩
  · intro k hzone
    rcases hzone with H|H
    · rw [front_sum a b hn (by omega),h k H.1 (by omega),mul_zero]
    · exact (tail a b hn (show n+1 ≤ k by omega)).1
  · intro k hk _
    exact (tail a b hn (show n+1 ≤ k by omega)).2

theorem no_odd_seed (hn : 5 ≤ n) (odd : n%2=1) : ¬ Seed a b n := by
  intro H
  exact odd_excluded H.1 H.2.1 ((reduction H.1 H.2.1 (by omega)).mp H) hn odd

theorem even_search (ha : Signs a) (hb : Signs b) (hn : 3 ≤ n) (even : n%2=0) :
    Seed a b n ↔
      (∀ i, i<n-1 → mir a (n-2) i = (-1:ℤ)^i * -((-1:ℤ)^(n/2))) ∧
      (∀ i, i<n+1 → mir b n i = (-1:ℤ)^i * (-1:ℤ)^(n/2)) ∧
      (∀ k, 0<k → k<n → k%2=0 → ac a (n-1) k + ac b (n+1) k = 0) := by
  rw [reduction ha hb hn]
  constructor
  · intro h
    obtain ⟨q,p⟩ := mirrors ha hb h hn
    have E := even_end ha hb h hn even
    refine ⟨?_, ?_, fun k lo hi _ => h k lo hi⟩
    · intro i hi
      rw [p _ (by omega), if_neg (by omega), E]
      ring
    intro i hi
    by_cases lo : i=0
    · subst i; rw [E,pow_zero,one_mul]
    by_cases last : i=n
    · subst i
      rw [show mir b n n = mir b n 0 by unfold mir; rw [Nat.sub_self,Nat.sub_zero,mul_comm],
          E,neg_one_pow_eq_pow_mod_two n,even,pow_zero,one_mul]
    rw [q _ (by omega) (by omega),if_neg (by omega),E]
  rintro ⟨p,q,H⟩ k lo hi
  by_cases he : k%2=0
  · exact H k lo hi he
  have hu : (-1:ℤ)^(n/2)*(-1:ℤ)^(n/2)=1 := by
    rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
  have hk : k%2=1 := by omega
  have A := odd_lag (L:=n-1) ha _ (by rw [neg_mul_neg,hu]) p hk
  have B := odd_lag (L:=n+1) hb _ hu q hk
  rw [A,B,add_zero]

#print axioms no_odd_seed
#print axioms even_search
end Seeds
