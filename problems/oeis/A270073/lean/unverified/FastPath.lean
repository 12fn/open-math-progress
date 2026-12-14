import DropBoth
namespace FourSquareRefinement.Path
open Point

inductive Grow (k : ℤ) : ℕ → Point → Prop
  | start (b : Bool) (s : Orient) : Grow k 0 (rotate (seed k b) s)
  | next {p q : Point} {j : ℕ} (h : Grow k j p) (hw : Walk q.N 5 p q)
      (hs : 0 ≤ q.x*q.y) (hn : 6*p.N ≤ 5*q.N) : Grow k (j+1) q

theorem grow {p : Point} (hp : Valid p) : ∃ k j, 0 < k ∧ Grow k j p := by
  obtain ⟨s,hs⟩ := sortPoint hp
  rcases dropSorted (rotValid hp s) hs with ⟨k,b,hk,he⟩|⟨q,hq,hm,hn⟩
  · exact ⟨k,0,hk,by simpa only [← he,rotateTwice] using Grow.start (k:=k) b s⟩
  rw [(invariants p s).2.2.1] at hq hn
  have ht : Walk p.N 5 p q := (pose p s hp.2.2.le).trans hq
  obtain ⟨k,j,hk,h⟩ := grow (ht.valid hp hm)
  exact ⟨k,j+1,hk,h.next ht.symm hp.2.1 hn⟩
termination_by p.N.toNat
decreasing_by
  rw [(invariants p s).2.2.1] at hn
  have := hp.2.2
  omega

lemma Grow.valid {p : Point} {j : ℕ} {k : ℤ} (h : Grow k j p) (hk : 0<k) :
    Valid p ∧ 6^j*k^2 ≤ 5^j*p.N ∧ ∃ q, p=dilate k q := by
  induction h with
  | start b s =>
    obtain ⟨hv,hn,_⟩ := seedInfo hk b
    exact ⟨rotValid hv s,by rw [(invariants _ _).2.2.1,hn]; simp,
      (Reach.base (k:=k) b s).multiple⟩
  | @next p q j h hw hs hn ih =>
    obtain ⟨hp,hi,hk'⟩ := ih
    refine ⟨hw.valid hp hs,?_,hw.multiple hk'⟩
    rw [pow_succ,pow_succ]
    linear_combination 6*hi+(5:ℤ)^j*hn

lemma unitFactor {n : ℕ} {k : ℤ} {p : Point} (hk : 0 < k) (hs : Squarefree n)
    (hn : p.N=n) (hm : ∃ q, p=dilate k q) : k=1 := by
  obtain ⟨q,rfl⟩ := hm
  have hd : k.natAbs*k.natAbs ∣ n := by
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_mul,← sq,Int.natAbs_sq,← hn]
    exact ⟨q.N,by simp only [dilate,N]; ring⟩
  have := Nat.isUnit_iff.mp (hs _ hd)
  omega

theorem fastIff {n : ℕ} (hs : Squarefree n) :
    Good n ↔ ∃ (j : ℕ) (p : Point), Grow 1 j p ∧ p.N=n ∧ 6^j ≤ 5^j*n := by
  constructor
  · intro hg
    obtain ⟨p,hq,hxy,hn⟩ := Spin.pointOfGood hg
    have := hs.ne_zero
    obtain ⟨k,j,hk,h⟩ := grow (p:=p) ⟨hq,hxy,by omega⟩
    obtain ⟨_,hd,hm⟩ := h.valid hk
    have := unitFactor hk hs hn hm
    subst k
    refine ⟨j,p,h,hn,?_⟩
    rw [hn,one_pow,mul_one] at hd
    exact_mod_cast hd
  rintro ⟨j,p,h,hn,_⟩
  have hv := (h.valid (by decide)).1
  exact Spin.ofPoint hv.1 hv.2.1 hn

end FourSquareRefinement.Path
#print axioms FourSquareRefinement.Path.fastIff
