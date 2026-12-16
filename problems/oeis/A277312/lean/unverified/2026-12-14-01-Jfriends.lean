import Jearly
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


noncomputable def neighbors (B p k : ℕ) (S : Finset ℕ) :=
  (Nat.primesLE p).filter fun u =>
    let v := u + carmichael k
    u < p ∧ B * (p-u) < carmichael k ∧ v < u^2 ∧
    v.totient = k.totient ∧ carmichael v = carmichael k ∧ S ⊆ v.primeFactors

lemma bin_width {a b h B : ℕ} (hh : 0 < h) (he : b*B/h = a*B/h) :
    B * (a-b) < h := by
  have h1 := (Nat.div_lt_iff_lt_mul hh).mp (Nat.lt_succ_self (a*B/h))
  rw [← he,Nat.succ_mul] at h1
  rw [Nat.mul_sub,mul_comm B a,mul_comm B b]
  have h2 := Nat.div_mul_le_self (b*B) h
  omega

lemma neighbor_of_mark {R p u k : ℕ} {S : Finset ℕ} (hs : Squarefree k)
    (hS : S ⊆ k.primeFactors) (hkp : k - carmichael k = p) (hu : u < p)
    (hm : Realizes R (marker R k S) u) :
    u ∈ neighbors (peers R) p k S := by
  obtain ⟨hp,v,hv,he,hφ,hr,hb,hf⟩ := hm
  have h0 := Nat.pos_of_ne_zero hs.ne_zero
  have hl := lam_pos h0
  have h1 := hp.pos
  have h2 := Nat.totient_pos.mpr h0
  have hd := carmichael_dvd_totient k
  have hg := Nat.div_pos (Nat.le_of_dvd h2 hd) hl
  change v.totient = (recordList k S).prod at hφ
  rw [record_product hs hS] at hφ
  change carmichael v * (k.totient / carmichael k) = v.totient at hr
  have hh : carmichael v = carmichael k :=
    Nat.eq_of_mul_eq_mul_right hg ((hr.trans hφ).trans (Nat.mul_div_cancel' hd).symm)
  change v * peers R / carmichael v = k * peers R / carmichael k at hb
  rw [hh] at hb he
  have heq : u + carmichael k = v := by omega
  have hw := bin_width hl hb
  rw [show k-v = p-u by omega] at hw
  refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hu.le,hp⟩,?_⟩
  dsimp only
  rw [heq]
  refine ⟨hu,hw,hv,hφ,hh,?_⟩
  intro q hq
  have hpr := Nat.prime_of_mem_primeFactors (hS hq)
  have hdq := hf (q-1) (record_contains hS hq)
  rw [Nat.sub_add_cancel hpr.pos] at hdq
  exact Nat.mem_primeFactors.mpr ⟨hpr,hdq,by omega⟩

lemma many_neighbors {R Y p k : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hk : k < p^2) (he : k - carmichael k = p) (hs : Squarefree k)
    (hy : k ≤ Y) (hS : S ⊆ k.primeFactors) (hc : S.card = R/1000)
    (hw : (R:ℝ)^2/4 ≤ ((carmichael k).primeFactors.card:ℝ))
    (hbig : k ≤ peers R * carmichael k) (hout : p ∉ earlyMarks R Y) :
    peers R ≤ (neighbors (peers R) p k S).card := by
  classical
  let z := marker R k S
  have hmark : z ∈ allMarks R Y := at_mark hs hS hc hy hw hbig
  have hm : p ∈ marked R Y z :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,by omega⟩,
      mark_true hp hk he hs hS⟩
  have hl : peers R ≤ ((marked R Y z).filter (· < p)).card :=
    le_of_not_gt fun ht => hout (mem_biUnion.mpr ⟨z,hmark,mem_filter.mpr ⟨hm,ht⟩⟩)
  refine hl.trans (card_le_card ?_)
  intro u hu
  obtain ⟨hu,hle⟩ := mem_filter.mp hu
  exact neighbor_of_mark hs hS he hle (mem_filter.mp hu).2
#print axioms many_neighbors

end OMA.A277312
