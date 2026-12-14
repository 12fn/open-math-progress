import precise
namespace PrimeCollision.RationalGrid
open PairGrid RealGrid
variable {A B P R r D U p q d e N v L K i j i' j' : ℕ}

theorem pow_relative (h : A ≤ B) (hg : U*(B-A) ≤ B) (r : ℕ) :
    U*(B^r-A^r) ≤ r*B^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have he : B^(r+1)-A^(r+1) = (B^r-A^r)*B + A^r*(B-A) := by
      rw [pow_succ,pow_succ,Nat.sub_mul,Nat.mul_sub]
      have := Nat.mul_le_mul_right B (Nat.pow_le_pow_left h r)
      have := Nat.mul_le_mul_left (A^r) h
      omega
    rw [he,pow_succ]
    nlinarith only [Nat.mul_le_mul_right B ih, Nat.mul_le_mul
      (Nat.pow_le_pow_left h r) hg]

theorem lift_ratio (hB : 0 < B) (h : A ≤ B) (hg : 2^(32*D)*(B-A) ≤ B)
    (hr : r ≤ 2^(16*D)) (he : P*B^r = R*A^r) :
    P ≤ R ∧ 2^(16*D)*(R-P) ≤ R := by
  have hb := pow_pos hB r
  have h1 : P ≤ R := Nat.le_of_mul_le_mul_right (he.trans_le
    (Nat.mul_le_mul_left R (Nat.pow_le_pow_left h r))) hb
  refine ⟨h1,?_⟩
  have hu := pow_relative h hg r
  rw [show 32*D=16*D+16*D by omega,pow_add] at hu
  have hh : 2^(16*D)*(B^r-A^r) ≤ B^r := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(16*D))
    rw [← mul_assoc]; exact hu.trans (Nat.mul_le_mul_right _ hr)
  apply Nat.le_of_mul_le_mul_right _ hb
  rw [mul_assoc,Nat.sub_mul,he,← Nat.mul_sub,mul_left_comm]
  exact Nat.mul_le_mul_left R hh

theorem collide_id (hp : 0 < p) (hi : i ≤ N*r+i') (hj : j' ≤ v*r+j)
    (he : 2^i*p^j*d^r = 2^i'*p^j'*e^r) :
    p^(v*r+j-j')*(2^N*d)^r = 2^(N*r+i'-i)*(p^v*e)^r := by
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2^i*p^j')
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
  calc
    _ = p^(v*r+j-j')*p^j'*2^(N*r)*(2^i*d^r) := by ring
    _ = 2^(N*r)*p^(v*r)*(2^i*p^j*d^r) := by
      rw [← pow_add,Nat.sub_add_cancel hj,pow_add]; ring
    _ = 2^(N*r+i'-i)*2^i*(p^(v*r)*e^r)*p^j' := by
      rw [← pow_add,Nat.sub_add_cancel hi,pow_add,he]; ring
    _ = _ := by ring

def side (L : ℕ) := 2^128*L^12
def prec (L : ℕ) := 2^155*L^15

structure Near (p d e v N L : ℕ) : Prop where
  lo : 2 ≤ L
  ppos : 2 ≤ p
  ord : e < d
  epos : 0 < e
  cap : d ≤ 2^L
  vcap : v ≤ 2^L
  ncap : N ≤ 2^L
  coeff : N ≤ L*v
  vbig : 2^180*L^18 ≤ v
  nbig : side L ≤ N
  low : p^v*e ≤ 2^N*d
  high : 2^(32*prec L)*(2^N*d-p^v*e) ≤ 2^N*d

theorem Near.lower (h : Near p d e v N L) : 2*side L ≤ v ∧ 2*(2^40*(4*L)^2) ≤ v := by
  have hl := h.lo
  constructor
  · unfold side
    rw [← mul_assoc]
    exact (Nat.mul_le_mul (by decide : 2*2^128 ≤ 2^180)
      (Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 12 ≤ 18))).trans h.vbig
  · apply le_trans _ h.vbig
    nlinarith only [Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 2 ≤ 18),sq_nonneg L]

theorem Near.precise (h : Near p d e v N L) :
    L ≤ 16*prec L ∧ 2^44*(4*L)^3 ≤ 16*prec L := by
  have hl := h.lo
  unfold prec
  constructor
  · nlinarith only [Nat.le_self_pow (by decide : 15 ≠ 0) L,show 0 ≤ L^15 by positivity]
  · nlinarith only [Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 3 ≤ 15),
      show 0 ≤ L^15 by positivity]

theorem collide_absurd (h : Near p d e v N L) (hq : q.Prime) (hqp : q ∣ p) (hq2 : ¬ q ∣ 2)
    (hr : 0 < r) (hr' : r ≤ side L)
    (hi : i ≤ side L) (hi' : i' ≤ side L) (hj' : j' ≤ side L)
    (he : 2^i*p^j*d^r = 2^i'*p^j'*e^r) : False := by
  let M := N*r+i'-i
  let V := v*r+j-j'
  have h1 := h.lower.1
  have h2 := h.lower.2
  have h3 := h.nbig
  have h4 := Nat.le_mul_of_pos_right N hr
  have h5 := Nat.le_mul_of_pos_right v hr
  have hp := h.ppos
  have he' := collide_id (by omega : 0 < p)
    (by omega : i ≤ N*r+i') (by omega : j' ≤ v*r+j) he
  have hd : 0 < d := h.epos.trans h.ord
  have hl := h.lo
  have hr2 := hr'.trans (h.nbig.trans h.ncap)
  obtain ⟨hlo,hhi⟩ := lift_ratio (by positivity) h.low h.high
    (hr2.trans (Nat.pow_le_pow_right (by decide) h.precise.1)) he'
  have hM : M ≤ 2^(4*L) := by
    have hu := Nat.mul_le_mul h.ncap hr2
    rw [← pow_add] at hu
    have hu' := hi'.trans (h.nbig.trans (h.ncap.trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : L ≤ L+L))))
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : L+L+1 ≤ 4*L))
    rw [pow_succ]; unfold M; omega
  have hV : 2^40*(4*L)^2 ≤ V := by unfold V; omega
  have hv : v*r ≤ 2*V := by unfold V; omega
  have hm : M ≤ 4*L*V := by
    have hu := Nat.mul_le_mul_right r h.coeff
    have hb : M ≤ 2*(N*r) := by unfold M; omega
    nlinarith only [hb,hu,Nat.mul_le_mul_left L hv]
  exact (near_power_relative (by omega) hM hp hq hqp hq2 hlo hm
    ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h.precise.2)).trans hhi)).not_ge hV

def mult (d e K k : ℕ) := d^k*e^(K-k)
def ordinate (p d e K i j k : ℕ) := 2^i*p^j*mult d e K k

theorem mult_pos (hd : 0 < d) (he : 0 < e) (K k : ℕ) : 0 < mult d e K k := by
  unfold mult; positivity

theorem mult_strict (he : 0 < e) (hd : e < d) {i j K : ℕ} (hij : i < j) (hj : j ≤ K) :
    mult d e K i < mult d e K j := by
  unfold mult
  rw [show K-i=(j-i)+(K-j) by omega,pow_add,← mul_assoc,
    show d^j=d^i*d^(j-i) by rw [← pow_add,Nat.add_sub_of_le hij.le]]
  exact Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hd (by omega : j-i ≠ 0))
      (pow_pos (he.trans hd) _)) (by positivity)

theorem unequal_last (h : Near p d e v N L) (hq : q.Prime) (hqp : q ∣ p) (hq2 : ¬ q ∣ 2)
    {k k' : ℕ} (hi : i ≤ side L) (hi' : i' ≤ side L) (hj' : j' ≤ side L)
    (hk : k ≤ side L) (hk' : k' < k)
    (he : ordinate p d e (side L) i j k = ordinate p d e (side L) i' j' k') : False := by
  have he' := h.epos
  have hd := he'.trans h.ord
  apply collide_absurd h hq hqp hq2 (by omega : 0 < k-k') (by omega) hi hi' hj' (j := j)
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < d^k'*e^(side L-k))
  unfold ordinate mult at he
  rw [show d^k = d^(k-k')*d^k' by rw [← pow_add,Nat.sub_add_cancel hk'.le],
    show e^(side L-k') = e^(k-k')*e^(side L-k) by rw [← pow_add]; congr 1; omega] at he
  nlinarith only [he]

abbrev Cube (K : ℕ) := Box K K K
def y (p d e : ℕ) (i : Cube K) := ordinate p d e K i.1.val i.2.1.val i.2.2.val

theorem y_injective (h : Near p d e v N L) (hq : q.Prime) (hqp : q ∣ p) (hq2 : ¬ q ∣ 2) :
    Function.Injective (y (K := side L) p d e) := by
  intro a b he
  have he' := h.epos
  have hd := he'.trans h.ord
  have h3 : a.2.2 = b.2.2 := by
    apply Fin.ext
    rcases lt_trichotomy a.2.2.val b.2.2.val with hl|hl|hl
    · exact (unequal_last h hq hqp hq2 b.1.isLt.le a.1.isLt.le a.2.1.isLt.le b.2.2.isLt.le hl he.symm).elim
    · exact hl
    · exact (unequal_last h hq hqp hq2 a.1.isLt.le b.1.isLt.le b.2.1.isLt.le a.2.2.isLt.le hl he).elim
  unfold y ordinate at he
  rw [h3] at he
  have heq := Nat.eq_of_mul_eq_mul_right (mult_pos hd he' _ _) he
  have hp := h.ppos
  have hc := ZeroGrid.yy_inj (by omega : 0 < p) hq hqp hq2
    (i := (a.1.val,a.2.1.val)) (j := (b.1.val,b.2.1.val)) heq
  exact Prod.ext (Fin.ext (congrArg Prod.fst hc))
    (Prod.ext (Fin.ext (congrArg Prod.snd hc)) h3)

end PrimeCollision.RationalGrid
