import ProjectShape
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
open Local (psi chord ram psi_add psi_eq psi_cancel chord_sum mem_red red)
open scoped ComplexConjugate

def multiples (c n D q : ℕ) := ∑ d ∈ roughSet 2 D, if q∣d then coeff c n d else 0

def tracePrefix (c n D W i : ℕ) :=
  ∑ d ∈ roughSet 2 D, tone (fun k => band k W) c n d i

theorem odd_divs (hd : d ∈ roughSet 2 X) :
    d.divisors = (roughSet 2 X).filter (fun q => q∣d) := by
  obtain ⟨hp,hm,ho⟩ := odd_mem.mp hd
  ext q
  rw [Nat.mem_divisors,mem_filter,odd_mem]
  refine ⟨fun hh => ?_,fun hh => ⟨hh.2,hp.ne'⟩⟩
  have he : q%2=1 := by
    by_contra! h
    have hv : 2∣d := dvd_trans (by omega : 2∣q) hh.1
    omega
  exact ⟨⟨Nat.pos_of_dvd_of_pos hh.1 hp,(Nat.le_of_dvd hp hh.1).trans hm,he⟩,hh.1⟩

theorem packed (hw : shallow n X) (hm : d≤X) (c W i : ℕ) :
    tracePrefix c n d W i = ∑ q ∈ roughSet 2 d,
      (multiples c n d q:ℂ)*reducedWaves c n W q i := by
  have hh (j) (hj : j ∈ roughSet 2 d) : tone (fun k => band k W) c n j i =
      ∑ q ∈ roughSet 2 d, ((if q∣j then coeff c n j else 0:ℝ):ℂ)*
        reducedWaves c n W q i := by
    obtain ⟨_,hl,ho⟩ := odd_mem.mp hj
    rw [tone_shape hw (hl.trans hm) ho,odd_divs hj,sum_filter,mul_sum]
    exact sum_congr rfl fun q _ => by split <;> simp
  simp only [tracePrefix,multiples,Complex.ofReal_sum,sum_mul]
  rw [sum_congr rfl hh,sum_comm]

theorem front_trace (n i d : ℕ) : front n i d =
    (tracePrefix 1 n d (grid n) i + tracePrefix 2 n d (grid n) i).re := by
  unfold front BoxSum.block rowTerm tracePrefix
  rw [← sum_filter,← sum_add_distrib,Complex.re_sum,
    show Ioc 0 d = Icc 1 d by ext;simp;omega]
  rfl

def spanWave (c n W q a b : ℕ) := ∑ i ∈ Ico a b, reducedWaves c n W q i
def sumWave (c n W d a b : ℕ) :=
  ∑ q ∈ roughSet 2 d,(multiples c n d q:ℂ)*spanWave c n W q a b

theorem packed_interval (hw : shallow n X) (hm : d≤X) (c W a b : ℕ) :
    ∑ i ∈ Ico a b, tracePrefix c n d W i = sumWave c n W d a b := by
  simp_rw [packed hw hm]
  unfold sumWave spanWave
  simp only [mul_sum]
  rw [sum_comm]

theorem front_interval (hw : shallow n X) (hm : d≤X) (a b : ℕ) :
    ∑ i ∈ Ico a b, front n i d =
      (sumWave 1 n (grid n) d a b + sumWave 2 n (grid n) d a b).re := by
  simp_rw [front_trace]
  rw [← Complex.re_sum,sum_add_distrib,packed_interval hw hm,packed_interval hw hm]

end
end A262954.Wide
